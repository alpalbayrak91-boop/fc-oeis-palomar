#!/usr/bin/env python3
"""
Reproducible stdlib-only verifier for OT-HAVUZ-2612221942-7e57 (U206, Turn 4):
1. General two-way B-support characterization (Lemma A) and k=9 d=3 coset-4 sets.
2. 4 | n (n = 4k): Theorem C defect-pair formula, universal v_2(r) <= v_2(k)
   (mate4kV2Le) AND universal v_2(r) > v_2(k) (mate4kV2Gt across t=2, a=0, a=q-1),
   plus true E3_true = 2 * F3 survivor family past n > 100.
3. n = 4k + 2: Arithmetic reduction, universal coprime M1 mates, second extremal
   family S_2 = [0, 2, 4, 6, 2k+3] Hall-Tutte +2 confinement, and Turn-4 M4
   closures (M4.2 T'=-T', full B_3 family via B={0,3d}, and A_3 m=9r via B={r}).
"""

from __future__ import annotations

import itertools
import json
import math
import pathlib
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


def has_perfect_matching(n: int, adj: list[list[int]], active: set[int]) -> bool:
    _ = n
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
    return has_perfect_matching(n, adj, active)


def has_nonempty_4core_or_4regular_exact(n: int, gen_set: list[int]) -> bool:
    if len(set(gen_set)) != 5:
        raise ValueError("Exact |S|=5 solver expects 5 distinct generators")
    adj = cayley_plus_adj_list(n, gen_set)
    deg = [len(adj[u]) for u in range(n)]
    d5 = [u for u in range(n) if deg[u] == 5]
    if len(d5) % 2 == 0 and has_perfect_matching(n, adj, set(d5)):
        return True
    for d in range(2, n):
        if n % d != 0:
            continue
        by_res: dict[int, list[int]] = {}
        for s in gen_set:
            by_res.setdefault(s % d, []).append(s)
        for gamma, items in by_res.items():
            if len(items) >= 4:
                for r in range(d):
                    if (2 * r) % d != gamma:
                        return True
    if n <= 20:
        for r_size in range(1, n - 4):
            for b_tuple in itertools.combinations(range(n), r_size):
                if is_valid_b_support(n, gen_set, set(b_tuple)):
                    return True
        return False
    raise ValueError("Fallback search reached only for small n without span4/coset4")


def verify_mate_witness(
    n: int,
    gen_set: list[int],
    p_pred: set[int],
    mate_fn,
) -> bool:
    if not p_pred:
        return False
    s_lookup = set(gen_set)
    adj = cayley_plus_adj_list(n, gen_set)
    for u in p_pred:
        mu = mate_fn(u)
        if mu is not None:
            if mu not in p_pred or mu == u:
                return False
            if (u + mu) % n not in s_lookup:
                return False
            if mate_fn(mu) != u:
                return False
        nbrs_h = [v for v in adj[u] if v in p_pred and v != mu]
        if len(nbrs_h) != 4:
            return False
    return True


def mate_4k_v2_le(d: int, q: int, rho: int, u: int) -> int | None:
    k = d * q
    r = d * rho
    n = 4 * k
    if u in (0, 2 * k, r, r + 2 * k):
        return None
    if u % d == 0 and ((u // d) % 2 == 1):
        return mod_mate(n, 2 * r, u)
    return mod_mate(n, 0, u)


def make_mate_4k_v2_gt(d: int, q: int, s: int, o: int):
    k = d * q
    n = 4 * k
    r = d * (2 * s)
    g = math.gcd(d, o)
    t = 2 * (d // g)
    rhs = (2 * k - 2 * r - t * o) % n
    m_val = rhs // (4 * d)
    a = (m_val * pow(s, -1, q)) % q

    def alpha(i: int) -> int:
        return (o + r + 2 * i * r) % n

    def beta(j: int) -> int:
        return ((j + 1) * o + r + 2 * a * r) % n

    po = {n - r, alpha(0)}
    for j in range(1, t):
        po.add(mod_mate(n, 0, beta(j - 1)))
        po.add(beta(j))
    p2r = set()
    for i in range(a):
        p2r.add(mod_mate(n, 0, alpha(i)))
        p2r.add(alpha(i + 1))

    def mate_fn(u: int) -> int | None:
        if u in (0, 2 * k, r, r + 2 * k):
            return None
        if u in po:
            return mod_mate(n, o, u)
        if u in p2r:
            return mod_mate(n, 2 * r, u)
        return mod_mate(n, 0, u)

    return mate_fn, a, t


def mate_mod42_low(k: int, j: int, u: int) -> int | None:
    n = 4 * k + 2
    if u in (0, 1, 2 * k + 1, 2 * k + 2):
        return None
    if u == 2 * j + 2:
        return 4 * k + 1
    if u == 4 * k + 1:
        return 2 * j + 2
    if u % 2 == 1:
        return mod_mate(n, 0, u)
    if 2 * j + 2 < u and u + 2 * j <= 4 * k:
        return mod_mate(n, 2, u)
    return mod_mate(n, 0, u)


def mate_mod42_high(k: int, j: int, u: int) -> int | None:
    n = 4 * k + 2
    if u in (0, 1, 2 * k + 1, 2 * k + 2):
        return None
    if u == 2:
        return 2 * k + 3 + 2 * j
    if u == 2 * k + 3 + 2 * j:
        return 2
    if u % 2 == 0:
        return mod_mate(n, 2, u)
    if (2 * k + 3 <= u < 2 * k + 3 + 2 * j) or (2 * k <= u + 2 * j and u + 1 <= 2 * k):
        return mod_mate(n, 0, u)
    return mod_mate(n, 2, u)


def mate_f3_doubled(m: int, u: int) -> int | None:
    if u % 2 == 1:
        return None
    v = u // 2
    n0 = 8 * m + 4
    k0 = 2 * m + 1
    if v in (
        2 * m,
        0,
        4 * m + 2,
        m + 1,
        5 * m + 3,
        2 * m + 1,
        6 * m + 3,
        6 * m + 4,
        6 * m + 5,
        4 * m + 3,
        2,
        2 * m + 2,
    ):
        return None
    if v == 1:
        return 2 * (4 * m + 1)
    if v == 4 * m + 1:
        return 2
    return 2 * mod_mate(n0, k0 + 1, v)


class TestOeis70136TwoRegimeBridge(unittest.TestCase):
    def test_01_general_b_support_lemma_a_and_d4_intersection(self) -> None:
        self.assertFalse(has_nonempty_4core_or_4regular_exact(12, [0, 1, 4, 6, 7]))
        self.assertFalse(has_nonempty_4core_or_4regular_exact(12, [0, 1, 4, 6, 10]))
        self.assertTrue(has_nonempty_4core_or_4regular_exact(12, [0, 1, 2, 3, 4]))

        n = 24
        s_24 = [0, 2, 6, 12, 14]
        b_odd = {u for u in range(n) if u % 2 == 1}
        d4_24 = {u for u in range(n) if (2 * u) % n in set(s_24)}
        self.assertTrue(len(b_odd & d4_24) > 0)
        self.assertTrue(is_valid_b_support(n, s_24, b_odd))

    def test_02_k9_seven_sets_infeasible_le2_closed_by_d3_coset4(self) -> None:
        n = 36
        seven_sets = [
            [0, 3, 12, 18, 21],
            [0, 3, 12, 18, 30],
            [0, 3, 18, 21, 30],
            [0, 6, 9, 18, 24],
            [0, 6, 9, 24, 27],
            [0, 6, 15, 18, 24],
            [0, 6, 18, 24, 27],
        ]
        for s_list in seven_sets:
            found_le2 = False
            for r_size in (0, 1, 2):
                for b_tup in itertools.combinations(range(n), r_size):
                    if is_valid_b_support(n, s_list, set(b_tup)):
                        found_le2 = True
                        break
            self.assertFalse(found_le2)
            b_coset0 = {u for u in range(n) if u % 3 == 0}
            self.assertTrue(is_valid_b_support(n, s_list, b_coset0))

    def test_03_regime1_v2_le_universal_mate_k2_to_16(self) -> None:
        checked = 0
        for k in range(2, 17):
            n = 4 * k
            v_all = set(range(n))
            for r in range(1, 2 * k):
                if r == k:
                    continue
                d = r & -r
                if k % d != 0:
                    continue
                q = k // d
                rho = r // d
                self.assertEqual(rho % 2, 1)
                gen_set = [0, 2 * r, 1, 3, 5]
                ok = verify_mate_witness(
                    n,
                    gen_set,
                    v_all,
                    lambda u, d=d, q=q, rho=rho: mate_4k_v2_le(d, q, rho, u),
                )
                self.assertTrue(ok, f"Failed mate_4k_v2_le at k={k}, r={r}")
                checked += 1
        self.assertGreater(checked, 100)

    def test_04_regime1_true_e3_2f3_vs_2f4_past_n100(self) -> None:
        for m in range(2, 9):
            k = 4 * m + 2
            n = 16 * m + 8
            e3_true = [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 6]
            e3_old_2f4 = [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 8]
            self.assertEqual(sum(1 for x in e3_true if x % 4 == 0), 3)
            self.assertEqual(sum(1 for x in e3_true if x % 4 == 2), 2)
            self.assertEqual(sum(1 for x in e3_old_2f4 if x % 4 == 0), 4)
            p_support = {u for u in range(0, n, 2) if u != 4 * m}
            self.assertEqual(len(p_support), 2 * k - 1)
            ok = verify_mate_witness(
                n,
                e3_true,
                p_support,
                lambda u, m=m: mate_f3_doubled(m, u),
            )
            self.assertTrue(ok, f"Failed E3_true = 2*F3 witness at m={m}, n={n}")

    def test_05_regime2_coprime_m1_mates_past_n64(self) -> None:
        checked = 0
        for k in range(2, 21):
            n = 4 * k + 2
            v_all = set(range(n))
            for j in range(k):
                o1 = 2 * j + 1
                others = [x for x in (1, 3, 5, 7) if x != o1][:2]
                gen_set = [0, 2, o1, others[0], others[1]]
                self.assertTrue(
                    verify_mate_witness(
                        n,
                        gen_set,
                        v_all,
                        lambda u, k=k, j=j: mate_mod42_low(k, j, u),
                    )
                )
                checked += 1
            for j in range(k - 1):
                o1 = 2 * k + 5 + 2 * j
                gen_set = [0, 2, o1, 1, 3]
                self.assertTrue(
                    verify_mate_witness(
                        n,
                        gen_set,
                        v_all,
                        lambda u, k=k, j=j: mate_mod42_high(k, j, u),
                    )
                )
                checked += 1
        self.assertGreater(checked, 350)

    def test_06_regime2_second_family_s2_hall_deficiency_confinement(self) -> None:
        for k in range(4, 22):
            n = 4 * k + 2
            s2 = [0, 2, 4, 6, 2 * k + 3]
            adj = cayley_plus_adj_list(n, s2)
            d4 = {0, 1, 2, 3, 2 * k + 1, 2 * k + 2, 2 * k + 3, 2 * k + 4}
            ik = [4 + 2 * i for i in range(k - 1)] + [2 * k + 5 + 2 * i for i in range(k - 1)]
            jk = set([2 * k + 6 + 2 * i for i in range(k - 2)] + [5 + 2 * i for i in range(k - 2)])
            self.assertEqual(len(ik), 2 * k - 2)
            self.assertEqual(len(jk), 2 * k - 4)
            for u in ik:
                for w in adj[u]:
                    if w not in d4:
                        self.assertIn(w, jk)
            total_edges = sum(len(adj[u]) for u in range(n)) // 2
            self.assertEqual(total_edges, 10 * k + 1)

    def test_07_open_classes_registry_consistency_and_hygiene(self) -> None:
        candidates = [
            pathlib.Path(__file__).resolve().parent / "oeis_70136_two_regime_open_classes_20261225.json",
            pathlib.Path("/workspace/oeis_hakem/oeis_70136_two_regime_open_classes_20261225.json"),
        ]
        reg_path = next((c for c in candidates if c.exists()), None)
        if reg_path is not None:
            raw = reg_path.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0)
            data = json.loads(raw.decode("utf-8"))
            self.assertEqual(data["problem_id"], "OEIS-70136-BAE92E-1")
            self.assertEqual(data["general_b_support_bridge"]["theorem"], "hasFourRegularWitness_iff_exists_b_support")
            self.assertEqual(data["forensic_discrepancy_found_and_fixed"]["fix_theorem"], "E3_true_F3_doubled_odd_q_ge_5_has_four_regular")
            self.assertNotIn("4DIVN_S5_ODD3_V2_GT", data["open_class_ids"])
            all_4divn_ids = [c["class_id"] for c in data["regime_4divn"]["classes"]]
            self.assertNotIn("4DIVN_S5_ODD3_V2_GT", all_4divn_ids)
            self.assertIn("4DIVN_S5_ODD3_ALL", all_4divn_ids)

    def test_08_turn4_v2_gt_and_m4_sym_b3_a3_closures(self) -> None:
        saw_t2 = False
        saw_a0 = False
        saw_aq1 = False
        for k in range(3, 13):
            n = 4 * k
            v_all = set(range(n))
            for r in range(1, 2 * k):
                if r == k:
                    continue
                d = math.gcd(r, k)
                q = k // d
                rho = r // d
                if rho % 2 != 0:
                    continue
                s = rho // 2
                for o1 in range(1, n, 2):
                    mate_fn, a_val, t_val = make_mate_4k_v2_gt(d, q, s, o1)
                    if t_val == 2:
                        saw_t2 = True
                    if a_val == 0:
                        saw_a0 = True
                    if a_val == q - 1:
                        saw_aq1 = True
                    others = [x for x in (1, 3, 5, 7) if x != o1][:2]
                    gen_set = [0, 2 * r, o1, others[0], others[1]]
                    self.assertTrue(verify_mate_witness(n, gen_set, v_all, mate_fn))
        self.assertTrue(saw_t2 and saw_a0 and saw_aq1)

        for d in (3, 5, 7):
            n = 6 * d
            for c in (1, 2):
                for a0 in range(1, d):
                    s_b3 = [3 * d, 2 * (c * d), 2 * a0, 2 * (a0 + d), 2 * (a0 + 2 * d)]
                    self.assertTrue(is_valid_b_support(n, s_b3, {0, 3 * d}))

        for r_val in (1, 3, 5):
            n = 18 * r_val
            s_a3 = [9 * r_val, 6 * r_val, 12 * r_val, 2 * r_val, 8 * r_val]
            self.assertTrue(is_valid_b_support(n, s_a3, {r_val}))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOeis70136TwoRegimeBridge)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        sys.exit(1)
