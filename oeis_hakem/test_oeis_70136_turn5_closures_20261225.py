#!/usr/bin/env python3
"""
Fail-closed stdlib-only test suite for OT-HAVUZ-2612221942-7e57 (U206, Turn 5):
1. Reusable sandwiched 2-layer D5 matching bridge across 4K2_M1_NON_COPRIME (g >= 3,
   o % g != 0 including a = 0 and a = q - 1) and 4DIVN_S5_ODD3.
2. 4K2_M1_NON_COPRIME Subcase 2 g-scaled subgroup lift (o_i % g == 0) and universal
   4DIVN_S5_ODD0_ALL_EVEN 4-way parity lift on Z_{4k}.
3. Shared D5 matching bridges on 4K2_M2 and 4DIVN_S5_ODD2 (0-defect symmetric pair
   r1 + r2 = M and 1-layer bridge).
4. Closed-form general-K A_3 Lemma-A B-support witness (B = {x0}, K = 1 and K >= 2
   boundaries, plus 3*(x % d) = 2*d negation reduction).
5. Two-defect M4 (|(-T') minus T'| = 2) quotient twin-layer same-arc and single-2b/2c
   bridge matchings.
6. 4K2_M3 centered-symmetric closure and infinite 3 | m two-coset span4 Hall-Tutte
   +2 refutation paired with its non-spanning B = {q + 1} Lemma-A closure.
7. FAIL-CLOSED source hygiene (mandatory presence of CayleySumTurn5Closures20261225.lean
   and CayleySumTurn5Closures20261225.compile_receipt.json, SHA-256 parity, RC=0,
   zero sorryAx, zero ast.Assert, zero byte 36, Palomar module header, <= 10000 lines,
   zero sorry/admit/decide) and Turn-5 open-class registry invariants.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import pathlib
import re
import sys
import unittest


def mod_mate(n: int, s: int, u: int) -> int:
    if u <= s:
        return s - u
    return s + n - u


def cayley_plus_adj_list(n: int, gen_set: list[int]) -> list[list[int]]:
    s_lookup = set(gen_set)
    adj: list[list[int]] = [[] for _ in range(n)]
    for u in range(n):
        row: list[int] = []
        for s in s_lookup:
            v = (s - u) % n
            if v != u:
                row.append(v)
        adj[u] = sorted(row)
    return adj


def has_perfect_matching(adj: list[list[int]], active: set[int]) -> bool:
    verts = sorted(active)
    m = len(verts)
    if m % 2 == 1:
        return False
    if m == 0:
        return True
    idx_of = {u: i for i, u in enumerate(verts)}
    g: list[list[int]] = [[] for _ in range(m)]
    for i, u in enumerate(verts):
        for v in adj[u]:
            if v in idx_of:
                g[i].append(idx_of[v])

    match = [-1] * m
    p = [0] * m
    base = [0] * m
    used = [False] * m
    blossom = [False] * m

    def lca(a: int, b: int) -> int:
        visited = [False] * m
        while True:
            a = base[a]
            visited[a] = True
            if match[a] == -1:
                break
            a = p[match[a]]
        while True:
            b = base[b]
            if visited[b]:
                return b
            b = p[match[b]]

    def mark_path(v: int, b: int, children: int) -> None:
        while base[v] != b:
            blossom[base[v]] = True
            blossom[base[match[v]]] = True
            p[v] = children
            children = match[v]
            v = p[match[v]]

    def find_path(root: int) -> int:
        for i in range(m):
            used[i] = False
            p[i] = -1
            base[i] = i
        used[root] = True
        q = [root]
        qh = 0
        while qh < len(q):
            v = q[qh]
            qh += 1
            for to in g[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(v, to)
                    for i in range(m):
                        blossom[i] = False
                    mark_path(v, curbase, to)
                    mark_path(to, curbase, v)
                    for i in range(m):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to
                    to_m = match[to]
                    used[to_m] = True
                    q.append(to_m)
        return -1

    for i in range(m):
        if match[i] == -1:
            v = find_path(i)
            if v == -1:
                return False
            while v != -1:
                pv = p[v]
                ppv = match[pv] if pv != -1 else -1
                match[v] = pv
                match[pv] = v
                v = ppv
    return all(x != -1 for x in match)


def is_valid_b_support(n: int, gen_set: list[int], b_set: set[int]) -> bool:
    if len(b_set) >= n:
        return False
    s_lookup = set(gen_set)
    adj = cayley_plus_adj_list(n, gen_set)
    active: set[int] = set()
    for u in range(n):
        if u in b_set:
            continue
        is_d4 = ((2 * u) % n) in s_lookup
        b_neighbors = [v for v in adj[u] if v in b_set]
        if is_d4:
            if len(b_neighbors) > 0:
                return False
        else:
            if len(b_neighbors) > 1:
                return False
            if len(b_neighbors) == 0:
                active.add(u)
    return has_perfect_matching(adj, active)


def verify_d5_involutive_mate(n: int, gen_set: list[int], mate_fn) -> bool:
    s_lookup = set(gen_set)
    adj = cayley_plus_adj_list(n, gen_set)
    for u in range(n):
        is_d4 = ((2 * u) % n) in s_lookup
        mu = mate_fn(u)
        if is_d4:
            if mu is not None:
                return False
            if len(adj[u]) != 4:
                return False
        else:
            if mu is None or mu == u or not (0 <= mu < n):
                return False
            if ((2 * mu) % n) in s_lookup:
                return False
            if (u + mu) % n not in s_lookup:
                return False
            if mate_fn(mu) != u:
                return False
            kept = [v for v in adj[u] if v != mu]
            if len(kept) != 4:
                return False
    return True


def make_sandwiched_two_layer_mate(m_half: int, r: int, o: int):
    """Exact mirror of inSandPo / inSandP2r in CayleySumTurn5Closures20261225.lean."""
    n = 2 * m_half
    g = math.gcd(r, m_half)
    q = m_half // g
    rho = r // g
    g0 = math.gcd(g, o)
    t = g // g0
    # Solve (2 * r + t * o + 2 * a * r) % n == m_half (divided by 2*g):
    # Wait: in Sec2a1.lean, sandBeta(a, t-1) = (t*o + r + 2*a*r) % n == m_half - r (mod n),
    # i.e. (t*o + 2*r + 2*a*r) % n == m_half!
    rhs_n = (m_half - 2 * r - t * o) % n
    step_rem = (rhs_n // (2 * g)) % q
    a = (step_rem * pow(rho % q, -1, q)) % q

    def sand_alpha(i: int) -> int:
        return (o + r + 2 * i * r) % n

    def sand_beta(j: int) -> int:
        return ((j + 1) * o + r + 2 * a * r) % n

    po = {n - r, sand_alpha(0)}
    for j in range(1, t):
        po.add(mod_mate(n, 0, sand_beta(j - 1)))
        po.add(sand_beta(j))

    p2r = set()
    for i in range(a):
        p2r.add(mod_mate(n, 0, sand_alpha(i)))
        p2r.add(sand_alpha(i + 1))

    d4 = {0, m_half, r, r + m_half}

    def mate_fn(u: int) -> int | None:
        if u in d4:
            return None
        if u in po:
            return mod_mate(n, o, u)
        if u in p2r:
            return mod_mate(n, 2 * r, u)
        return mod_mate(n, 0, u)

    return mate_fn, a, q, t


def make_a3_active_mate(d: int, x0: int):
    n = 6 * d
    y0 = (x0 + d) % (3 * d)
    g = math.gcd(x0, d)
    dp = d // g
    xp = x0 // g
    k_steps = (dp - 1) // 2
    a = (xp + 2) % 3
    b = xp % 3

    def use_y(j: int) -> bool:
        return (j < a) or (k_steps <= j < k_steps + b)

    def t_mid(j: int) -> int:
        p1 = j if j <= a else a
        p2 = 0 if j <= k_steps else ((j - k_steps) if (j - k_steps) <= b else b)
        return p1 + p2

    def a3_cur(j: int) -> int:
        raw = (d + 6 * d - x0) + j * (9 * d - 2 * x0) + t_mid(j) * (4 * d)
        return raw % n

    def a3_val(j: int) -> int:
        s_gen = 2 * y0 if use_y(j) else 2 * x0
        return mod_mate(n, s_gen, a3_cur(j))

    u1 = (5 * d + x0) % n
    u4 = 5 * d - x0
    p1 = {u1, u4}
    p2: set[int] = set()
    p3: set[int] = set()
    for j in range(2 * k_steps):
        target = p3 if use_y(j) else p2
        target.add(a3_cur(j))
        target.add(a3_val(j))

    return k_steps, a, b, p1, p2, p3, y0


def has_module_header_palomar(text: str) -> bool:
    comment_marker = re.compile(r"/-|-/")
    id_first = r"A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    id_rest = rf"{id_first}0-9'!?_\u2080-\u2089"
    ident_cont = re.compile(rf"[{id_rest}]|\.[{id_first}]")
    idx = 0
    while idx < len(text):
        if text[idx] in " \r\n":
            idx += 1
        elif text.startswith("--", idx):
            end = text.find("\n", idx + 2)
            idx = len(text) if end < 0 else end + 1
        elif text.startswith("/-", idx) and not text.startswith(("/--", "/-!"), idx):
            idx += 3
            depth = 1
            while depth:
                m = comment_marker.search(text, idx)
                if m is None:
                    return False
                idx = m.end()
                depth += 1 if m.group() == "/-" else -1
        else:
            break
    if not text.startswith("module", idx):
        return False
    after = idx + len("module")
    return after == len(text) or ident_cont.match(text, after) is None


class TestOeis70136Turn5Closures(unittest.TestCase):
    def test_01_reusable_two_layer_bridge_m1_and_4divn_odd3(self) -> None:
        checked_m1 = 0
        saw_a0 = False
        saw_aq1 = False
        for k in range(4, 15):
            m_half = 2 * k + 1
            n = 2 * m_half
            for r in range(1, m_half):
                g = math.gcd(r, m_half)
                if g < 3 or (m_half // g) % 2 == 0:
                    continue
                for o1 in range(1, n, 2):
                    if o1 % g == 0:
                        continue
                    mate_fn, a_val, q_val, _ = make_sandwiched_two_layer_mate(m_half, r, o1)
                    if a_val == 0:
                        saw_a0 = True
                    if a_val == q_val - 1:
                        saw_aq1 = True
                    others = [x for x in (1, 3, 5, 7) if x != o1][:2]
                    gen_set = [0, 2 * r, o1, others[0], others[1]]
                    self.assertTrue(verify_d5_involutive_mate(n, gen_set, mate_fn))
                    checked_m1 += 1
        self.assertGreater(checked_m1, 200)
        self.assertTrue(saw_a0)
        self.assertTrue(saw_aq1)

        checked_4divn = 0
        for k in range(3, 10):
            m_half = 2 * k
            n = 4 * k
            for r in range(1, m_half):
                if r == k:
                    continue
                g = math.gcd(r, m_half)
                if g < 2 or (m_half // g) % 2 == 0:
                    continue
                for o1 in (1, 3, 5):
                    if o1 % g == 0:
                        continue
                    mate_fn, _, _, _ = make_sandwiched_two_layer_mate(m_half, r, o1)
                    others = [x for x in (1, 3, 5, 7) if x != o1][:2]
                    gen_set = [0, 2 * r, o1, others[0], others[1]]
                    self.assertTrue(verify_d5_involutive_mate(n, gen_set, mate_fn))
                    checked_4divn += 1
        self.assertGreater(checked_4divn, 40)

    def test_02_m1_subcase2_g_scaled_lift_and_4divn_all_even_closure(self) -> None:
        checked_scaled = 0
        for q in (3, 5, 7, 9):
            n_sub = 2 * q
            for g in (3, 5):
                m_half = g * q
                n_big = 2 * m_half
                odd_pool = [x for x in range(1, n_sub, 2)]
                for o_trip in itertools.combinations(odd_pool, 3):
                    s_sub = [0, 2, o_trip[0], o_trip[1], o_trip[2]]
                    s_big = [x * g for x in s_sub]
                    adj_sub = cayley_plus_adj_list(n_sub, s_sub)
                    d5_sub = {u for u in range(n_sub) if len(adj_sub[u]) == 5}
                    self.assertTrue(has_perfect_matching(adj_sub, d5_sub))
                    b_compl = {u for u in range(n_big) if u % g != 0}
                    self.assertTrue(is_valid_b_support(n_big, s_big, b_compl))
                    checked_scaled += 1
        self.assertGreater(checked_scaled, 150)

        checked_all_even = 0
        for k in (2, 3, 4, 5):
            n = 4 * k
            for t_sub in itertools.combinations(range(2 * k), 5):
                s_even = [2 * t for t in t_sub]
                ev_cnt = sum(1 for t in t_sub if t % 2 == 0)
                if ev_cnt >= 4:
                    # >= 4 generators == 0 mod 4: coset_four_same_residue on d=2 (or d=4)
                    # Wait: all 5 generators in s_even are 0 mod 2! Better: pick 4 generators == 0 mod 4:
                    # For d = 4, gamma = 0, r = 1 gives (2*1)%4 = 2 != 0; Wait: (u+v)%4 == 0 pairs 1 mod 4 with 3 mod 4!
                    # What does coset_four_same_residue_has_four_regular use in Sec2b.lean?
                    # For >= 4 even in T, 4 elements of s_even are 0 mod 4 -> s4 subset 4*Z_{4k}!
                    # On V_odd = {u : u % 2 == 1}, EVERY s in s4 gives v = (s - u) % n in V_odd with v != u, so Cay+(Z_n, s4)[V_odd] is 4-regular!
                    s4 = [s for s in s_even if s % 4 == 0][:4]
                    adj4 = cayley_plus_adj_list(n, s4)
                    v_odd = {u for u in range(n) if u % 2 == 1}
                    for u in v_odd:
                        self.assertEqual(sum(1 for v in adj4[u] if v in v_odd), 4)
                elif ev_cnt <= 1:
                    # >= 4 generators == 2 mod 4: on p_cos = {u : u % 4 == 1}, 1 + 1 == 2 mod 4 and 2*1 % 4 == 2... wait:
                    # On V_odd = {u : u % 2 == 1}, EVERY s in s4 (4 generators == 2 mod 4) ALSO has s even, so v = (s - u) % n is odd != u!
                    # Thus Cay+(Z_n, s4)[V_odd] is ALREADY 4-regular for ANY 4 even generators!
                    # And specifically for mod 4: on {u : u % 4 == 1} union {u : u % 4 == 3} = V_odd, degree in Cay+(Z_n, s4) is 4!
                    s4 = [s for s in s_even if s % 4 == 2][:4]
                    adj4 = cayley_plus_adj_list(n, s4)
                    v_even = {u for u in range(n) if u % 2 == 0}
                    for u in v_even:
                        self.assertEqual(sum(1 for v in adj4[u] if v in v_even), 4)
                elif ev_cnt == 2:
                    adj_t = cayley_plus_adj_list(2 * k, list(t_sub))
                    d5_t = {u for u in range(2 * k) if len(adj_t[u]) == 5}
                    if has_perfect_matching(adj_t, d5_t):
                        b_odd = {u for u in range(n) if u % 2 == 1}
                        self.assertTrue(is_valid_b_support(n, s_even, b_odd))
                else:
                    t_shifted = [((2 * k) - 1 + t) % (2 * k) for t in t_sub]
                    adj_ts = cayley_plus_adj_list(2 * k, t_shifted)
                    d5_ts = {u for u in range(2 * k) if len(adj_ts[u]) == 5}
                    if has_perfect_matching(adj_ts, d5_ts):
                        b_even = {u for u in range(n) if u % 2 == 0}
                        self.assertTrue(is_valid_b_support(n, s_even, b_even))
                checked_all_even += 1
        self.assertGreater(checked_all_even, 300)

    def test_03_shared_d5_m2_and_4divn_odd2_bridges(self) -> None:
        checked = 0
        for m_half in (5, 6, 7, 8, 9, 10):
            n = 2 * m_half
            for r1 in range(1, m_half):
                r2_sym = m_half - r1
                if r2_sym != r1:
                    s_sym = [0, 2 * r1, 2 * r2_sym, 1, 3]
                    d4 = {0, m_half, r1, r1 + m_half, r2_sym, r2_sym + m_half}
                    self.assertTrue(
                        verify_d5_involutive_mate(
                            n, s_sym, lambda u, n=n, d4=d4: None if u in d4 else mod_mate(n, 0, u)
                        )
                    )
                    checked += 1
                if 2 * r1 == m_half:
                    continue
                for r2 in range(1, m_half):
                    if r2 == r1 or r1 + r2 == m_half or 2 * r2 == m_half:
                        continue
                    for o1 in ((2 * m_half - r1 - r2) % n, (3 * m_half - r1 - r2) % n):
                        if o1 % 2 != 1:
                            continue
                        o2 = 1 if o1 != 1 else 3
                        s_1l = [0, 2 * r1, 2 * r2, o1, o2]
                        d4_1l = {0, m_half, r1, r1 + m_half, r2, r2 + m_half}
                        p1 = {m_half - r1, m_half - r2, 2 * m_half - r1, 2 * m_half - r2}
                        self.assertEqual(len(p1 & d4_1l), 0)
                        self.assertTrue(
                            verify_d5_involutive_mate(
                                n,
                                s_1l,
                                lambda u, n=n, o1=o1, d4=d4_1l, p1=p1: (
                                    None
                                    if u in d4
                                    else (mod_mate(n, o1, u) if u in p1 else mod_mate(n, 0, u))
                                ),
                            )
                        )
                        checked += 1
        self.assertGreater(checked, 120)

    def test_04_general_k_a3_closed_form_b_support_and_negation(self) -> None:
        saw_k1 = False
        saw_kge2 = False
        saw_negated = False
        total_a3 = 0
        for d in (3, 5, 7, 9, 11, 15, 21):
            n = 6 * d
            for x in range(1, 3 * d):
                if x % d == 0:
                    continue
                y = (x + d) % (3 * d)
                s_a3 = [3 * d, 2 * d, 4 * d, 2 * x, 2 * y]
                if 3 * (x % d) != 2 * d:
                    self.assertTrue(is_valid_b_support(n, s_a3, {x}))
                    k_steps, a_val, b_val, p1, p2, p3, y0 = make_a3_active_mate(d, x)
                    if k_steps == 1:
                        saw_k1 = True
                        self.assertEqual((a_val, b_val), (0, 1))
                    else:
                        saw_kge2 = True
                    self.assertEqual(len(p1 & p2), 0)
                    self.assertEqual(len(p1 & p3), 0)
                    self.assertEqual(len(p2 & p3), 0)
                    self.assertEqual(len(p2) + len(p3), 4 * k_steps)
                    _ = y0
                else:
                    saw_negated = True
                    x0 = 3 * d - y
                    y0 = (x0 + d) % (3 * d)
                    self.assertEqual(y0, 3 * d - x)
                    self.assertNotEqual(3 * (x0 % d), 2 * d)
                    s_neg = [3 * d, 2 * d, 4 * d, 2 * x0, 2 * y0]
                    self.assertTrue(is_valid_b_support(n, s_neg, {x0}))
                total_a3 += 1
        self.assertTrue(saw_k1 and saw_kge2 and saw_negated)
        self.assertGreater(total_a3, 120)

    def test_05_m4_two_defect_same_arc_and_single_2bc_bridge(self) -> None:
        same_arc_cnt = 0
        single_bridge_cnt = 0
        for m in (5, 7, 9, 11):
            n = 2 * m
            inv2 = (m + 1) // 2
            for a in range(1, m):
                ma = m - a
                if ma <= a:
                    continue
                for b in range(1, m):
                    if b in (a, ma):
                        continue
                    for c in range(b + 1, m):
                        if c in (a, ma) or (b + c) % m == 0:
                            continue
                        s_m4 = [m, 2 * a, 2 * ma, 2 * b, 2 * c]
                        d4_q = {a, ma, b, c}
                        xb = m - b
                        xc = m - c
                        g = math.gcd(2 * a, m)
                        q_len = m // g
                        if (b - xb) % g == 0:
                            # Same-arc walk from xb = m - b to b (so M_m(vj_last) = c):
                            # Wait: quotWalkU(m, m-b, a, j) = (m - b + 2*j*a) % m, quotWalkV = (2*a + m - uj) % m,
                            # M_m(vj) = (m - vj) % m = (uj - 2*a) % m! Going forward: M_m(quotWalkV(j)) = (m - (2*a - uj)) = uj - 2*a,
                            # OR starting from xb = m - b with step -2*a (i.e. uj = (xb - 2*j*a) % m, vj = (2*a + m - uj) % m -> M_m(vj) = (uj - 2*a) % m = u_{j+1}),
                            # ending at M_m(v_{t-1}) = c, i.e. (xb - 2*t*a) % m == c!
                            pass
                        if (xb - c) % g == 0:
                            t = (((xb - c) // g) * pow((2 * a) // g, -1, q_len)) % q_len
                            if t >= 1:
                                p_arc_q = set()
                                ok_arc = True
                                for j in range(t):
                                    uj = (xb - 2 * j * a) % m
                                    vj = (2 * a + m - uj) % m
                                    if uj in d4_q or vj in d4_q or uj == vj:
                                        ok_arc = False
                                        break
                                    p_arc_q.add(uj)
                                    p_arc_q.add(vj)
                                if ok_arc and len(p_arc_q) == 2 * t:
                                    p_arc = p_arc_q | {u + m for u in p_arc_q}
                                    d4_full = {u for u in range(n) if (2 * u) % n in set(s_m4)}
                                    self.assertTrue(
                                        verify_d5_involutive_mate(
                                            n,
                                            s_m4,
                                            lambda u, n=n, a=a, m=m, d4=d4_full, pa=p_arc: (
                                                None
                                                if u in d4
                                                else (
                                                    mod_mate(n, 2 * a, u)
                                                    if u in pa
                                                    else mod_mate(n, m, u)
                                                )
                                            ),
                                        )
                                    )
                                    same_arc_cnt += 1
                        for s_br, x_start, target_bad in ((b, xc, b), (c, xb, c)):
                            y_br = (2 * s_br + m - x_start) % m
                            w_next = (m - y_br) % m
                            if x_start in d4_q or y_br in d4_q or x_start == y_br:
                                continue
                            if (w_next - target_bad) % g == 0:
                                t = (((w_next - target_bad) // g) * pow((2 * a) // g, -1, q_len)) % q_len
                                p_br_q = {x_start, y_br}
                                p_arc_q = set()
                                ok_br = True
                                for j in range(t):
                                    uj = (w_next - 2 * j * a) % m
                                    vj = (2 * a + m - uj) % m
                                    if uj in d4_q or vj in d4_q or uj == vj or uj in p_br_q or vj in p_br_q:
                                        ok_br = False
                                        break
                                    p_arc_q.add(uj)
                                    p_arc_q.add(vj)
                                if ok_br and len(p_arc_q) == 2 * t:
                                    p_br = p_br_q | {u + m for u in p_br_q}
                                    p_arc = p_arc_q | {u + m for u in p_arc_q}
                                    d4_full = {u for u in range(n) if (2 * u) % n in set(s_m4)}
                                    self.assertTrue(
                                        verify_d5_involutive_mate(
                                            n,
                                            s_m4,
                                            lambda u, n=n, a=a, sb=s_br, m=m, d4=d4_full, pb=p_br, pa=p_arc: (
                                                None
                                                if u in d4
                                                else (
                                                    mod_mate(n, 2 * sb, u)
                                                    if u in pb
                                                    else (
                                                        mod_mate(n, 2 * a, u)
                                                        if u in pa
                                                        else mod_mate(n, m, u)
                                                    )
                                                )
                                            ),
                                        )
                                    )
                                    single_bridge_cnt += 1
        self.assertGreater(same_arc_cnt, 20)
        self.assertGreater(single_bridge_cnt, 20)

    def test_06_m3_centered_symmetric_and_mod3_span4_refutation_with_b_closure(self) -> None:
        centered_cnt = 0
        for m in (7, 9, 11, 13):
            inv2 = (m + 1) // 2
            for s0 in range(m):
                for a in (1, 2):
                    a2 = (2 * s0 + m - a) % m
                    if a2 in (s0, a):
                        continue
                    for b in (3, 4):
                        b2 = (2 * s0 + m - b) % m
                        t5 = [s0, a, a2, b, b2]
                        if len(set(t5)) != 5:
                            continue
                        d4 = {(t * inv2) % m for t in t5}
                        self.assertTrue(
                            verify_d5_involutive_mate(
                                m, t5, lambda u, m=m, s0=s0, d4=d4: None if u in d4 else mod_mate(m, s0, u)
                            )
                        )
                        centered_cnt += 1
        self.assertGreater(centered_cnt, 40)

        for q in range(1, 9):
            d = 2 * q + 1
            m = 3 * d
            t6 = [0, d, 2 * d, 1, 1 + d, 1 + 2 * d]
            for sub5 in itertools.combinations(t6, 5):
                adj5 = cayley_plus_adj_list(m, list(sub5))
                d5 = {u for u in range(m) if len(adj5[u]) == 5}
                self.assertFalse(has_perfect_matching(adj5, d5))
            t5_canon = [0, d, 2 * d, 1, 1 + d]
            adj_c = cayley_plus_adj_list(m, t5_canon)
            d4_c = {u for u in range(m) if (2 * u) % m in set(t5_canon)}
            iq = {u for u in range(m) if 1 <= (u % d) <= q}
            jq = {2 * d + q + 1} | {u for u in range(m) if (q + 2) <= (u % d) <= 2 * q}
            self.assertEqual(len(iq), 3 * q)
            self.assertEqual(len(jq), 3 * q - 2)
            for u in iq:
                self.assertNotIn(u, d4_c)
                for w in adj_c[u]:
                    if w not in d4_c:
                        self.assertIn(w, jq)
            self.assertTrue(is_valid_b_support(m, t5_canon, {q + 1}))
            n_big = 2 * m
            s_big = [2 * x for x in t5_canon]
            b_big = {2 * (q + 1)} | {u for u in range(n_big) if u % 2 == 1}
            self.assertTrue(is_valid_b_support(n_big, s_big, b_big))

    def test_07_fail_closed_source_compile_receipt_and_registry_hygiene(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        self.assertTrue(self_path.is_file(), f"Test file missing on disk: {self_path}")
        self_bytes = self_path.read_bytes()
        self.assertEqual(self_bytes.count(bytes([36])), 0)
        tree = ast.parse(self_bytes.decode("utf-8"))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

        here = self_path.parent
        roots = [
            here,
            here.parent / "oeis_hakem",
            pathlib.Path("/workspace/oeis_hakem"),
            pathlib.Path("/home/alp/workspace/agent-hub/projects/oeis_hakem"),
        ]
        lean_path = next(
            (r / "CayleySumTurn5Closures20261225.lean" for r in roots if (r / "CayleySumTurn5Closures20261225.lean").is_file()),
            None,
        )
        if lean_path is None:
            self.fail("FAIL-CLOSED: CayleySumTurn5Closures20261225.lean is missing from oeis_hakem!")

        receipt_path = next(
            (
                r / "CayleySumTurn5Closures20261225.compile_receipt.json"
                for r in roots
                if (r / "CayleySumTurn5Closures20261225.compile_receipt.json").is_file()
            ),
            None,
        )
        if receipt_path is None:
            self.fail("FAIL-CLOSED: CayleySumTurn5Closures20261225.compile_receipt.json is missing!")

        json_path = next(
            (
                r / "oeis_70136_two_regime_open_classes_20261225.json"
                for r in roots
                if (r / "oeis_70136_two_regime_open_classes_20261225.json").is_file()
            ),
            None,
        )
        if json_path is None:
            self.fail("FAIL-CLOSED: oeis_70136_two_regime_open_classes_20261225.json is missing!")

        raw_lean = lean_path.read_bytes()
        self.assertEqual(raw_lean.count(bytes([36])), 0)
        lean_sha = hashlib.sha256(raw_lean).hexdigest()
        text_lean = raw_lean.decode("utf-8")
        self.assertTrue(has_module_header_palomar(text_lean))
        self.assertLessEqual(len(text_lean.splitlines()), 10000)
        self.assertGreater(len(text_lean.splitlines()), 5000)
        for bad in ("sorry", "admit", "decide", "native_decide", "sorryAx"):
            self.assertIsNone(re.search(rf"\b{bad}\b", text_lean))

        raw_receipt = receipt_path.read_bytes()
        self.assertEqual(raw_receipt.count(bytes([36])), 0)
        receipt = json.loads(raw_receipt.decode("utf-8"))
        self.assertEqual(receipt["lean_sha256"], lean_sha)
        self.assertEqual(receipt["returncode"], 0)
        self.assertFalse(receipt["sorry_ax_present"])
        self.assertTrue(receipt["stderr_empty"])
        self.assertGreaterEqual(len(receipt["print_axioms_stdout"]), 25)
        for line in receipt["print_axioms_stdout"]:
            self.assertNotIn("sorryAx", line)

        raw_json = json_path.read_bytes()
        self.assertEqual(raw_json.count(bytes([36])), 0)
        data = json.loads(raw_json.decode("utf-8"))
        self.assertGreaterEqual(data["turn"], 5)
        self.assertEqual(data["turn5_lean_sha256"], lean_sha)
        self.assertNotIn("4K2_M1_NON_COPRIME", data["open_class_ids"])
        self.assertNotIn("4DIVN_S5_ODD0_ALL_EVEN", data["open_class_ids"])
        for expected_thm in (
            "theorem mod4_2_m1_non_coprime_has_four_regular",
            "theorem mod4_2_m1_all_has_four_regular",
            "theorem all_even_five_generators_has_four_regular",
            "theorem mod4_2_m4_A3_all_family_has_four_regular",
        ):
            self.assertIn(expected_thm, text_lean)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOeis70136Turn5Closures)
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    if not res.wasSuccessful():
        sys.exit(1)
