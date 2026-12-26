#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed stdlib unittest suite for OEIS-70136 Turn-8 Isolated-D5 Classification & Polychromatic Walk Bridge.

Verifies:
1. Complete 2*A = A isolated-D5 classification across odd m = 7..125 (100% decompose into 31|m 5-cycle
   or 21|m (2+3)-cycle with q = m/31 or m/21 dividing every shifted generator, q >= 3 closing via coset4).
2. Explicit m = 31 doubling-invariant witness (B = {1}, s0 = 4, g1 = 16, P1 = {19, 20, 27, 28}) across
   all 930 unit-multiple/even-shift copies on Z_31, all 26 six-generator lifts [2,4,8,16,32,2*g6] on Z_62,
   all 252 (r3, r7, v0) isolated-D5 copies on Z_21, and non-isolated asymmetric m = 37 [0,1,2,3,5,7]
   witness demonstrating why 4K2_M3 remains honestly in open_class_ids until general Menger/Tutte closes.
3. Polychromatic disjoint-walk synthesis routed through L = 4 layers (`polyLayer4`), formal monochromatic
   walk refutation on m = 9, T' = [1, 2, 4, 5] (`n = 18, S = [9, 2, 4, 8, 10]`) from defect 7, explicit
   2-walk polychromatic closure on m = 9, and polychromatic walk coverage across all 132 monochromatic-
   failing 2-defect M4 sets (`1 in T'`, non-coset4, outside A_3) for odd m = 9..17.
4. Exact M_{s0}-alternating odd-defect cut obstruction (`d5_four_layer_odd_defect_cut_obstruction`) and
   Tutte odd-component barrier inequality (`d5_four_layer_tutte_barrier_inequality`, q <= |U|).
5. Fail-closed Lean 4.37.1 source/receipt/JSON SHA-256 parity, zero-sorryAx, raw and stripped forbidden-token
   hygiene, Palomar module header, zero ast.Assert, zero byte-36, and open-class JSON epistemic honesty.
"""

from __future__ import annotations

import ast
import collections
import hashlib
import itertools
import json
import math
import re
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def mod_mate(n: int, s: int, u: int) -> int:
    return s - u if u <= s else s + n - u


def mod_sub(n: int, w: int, b: int) -> int:
    return w - b if b <= w else w + n - b


def cayley_plus_adj(n: int, gens: list[int]) -> list[set[int]]:
    gset = set(gens)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for s in gset:
            v = mod_mate(n, s, u)
            if v != u:
                adj[u].add(v)
    return adj


def verify_four_regular_subgraph(
    n: int,
    gens: list[int],
    active_vertices: set[int],
    dropped_edges: set[tuple[int, int]],
) -> bool:
    if not active_vertices or not all(0 <= u < n for u in active_vertices):
        return False
    adj = cayley_plus_adj(n, gens)
    for u in active_vertices:
        nbrs = [
            v
            for v in adj[u]
            if v in active_vertices and (min(u, v), max(u, v)) not in dropped_edges
        ]
        if len(nbrs) != 4:
            return False
    return True


def is_coset4(n: int, gens: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0:
            counts: dict[int, int] = {}
            for s in gens:
                r = s % d
                counts[r] = counts.get(r, 0) + 1
            if max(counts.values()) >= 4:
                return True
    return False


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            nl = text.find("\n", i + 2)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


class TestOeis70136Turn8IsolatedAndPolychromatic(unittest.TestCase):
    def test_01_isolated_d5_2A_eq_A_classification_all_odd_m_to_125(self) -> None:
        hit_moduli: list[int] = []
        checked_sets = 0
        for m in range(7, 126, 2):
            visited: set[int] = set()
            orbits_by_len: dict[int, list[list[int]]] = {2: [], 3: [], 5: []}
            for x in range(1, m):
                if x not in visited:
                    orb: list[int] = []
                    cur = x
                    while cur not in visited:
                        visited.add(cur)
                        orb.append(cur)
                        cur = (2 * cur) % m
                    if len(orb) in orbits_by_len:
                        orbits_by_len[len(orb)].append(orb)

            five_sets: list[list[int]] = []
            for o5 in orbits_by_len[5]:
                five_sets.append(sorted(o5))
            for o2 in orbits_by_len[2]:
                for o3 in orbits_by_len[3]:
                    five_sets.append(sorted(o2 + o3))

            if not five_sets:
                continue
            hit_moduli.append(m)
            self.assertTrue(
                m % 31 == 0 or m % 21 == 0,
                f"Unexpected doubling-invariant 5-set modulus m={m}",
            )
            for a_set in five_sets:
                self.assertEqual(len(a_set), 5)
                self.assertEqual({(2 * a) % m for a in a_set}, set(a_set))
                if m % 31 == 0 and any(
                    len({(a * (2 ** i)) % m for i in range(5)}) == 5 and {(a * (2 ** i)) % m for i in range(5)} == set(a_set)
                    for a in a_set
                ):
                    q = m // 31
                    for a in a_set:
                        self.assertEqual(a % q, 0)
                    if q >= 3:
                        self.assertTrue(is_coset4(m, a_set))
                else:
                    self.assertEqual(m % 21, 0)
                    q = m // 21
                    for a in a_set:
                        self.assertEqual(a % q, 0)
                    if q >= 3:
                        self.assertTrue(is_coset4(m, a_set))
                checked_sets += 1

        self.assertEqual(hit_moduli, [21, 31, 63, 93, 105])
        self.assertEqual(checked_sets, 18)

    def test_02_m31_B1_witness_n62_six_gen_lifts_m21_all_and_m37_honesty(self) -> None:
        # 1. Exact m=31 base witness [4, 1, 2, 8, 16]: B={1}, s0=4, g1=16, P1={19, 20, 27, 28}
        s31_base = [4, 1, 2, 8, 16]
        d4_31 = {1, 2, 4, 8, 16}
        nb1_31 = {0, 3, 7, 15}
        act_31 = set(range(31)) - d4_31 - nb1_31
        self.assertEqual(len(act_31), 22)
        p1_31 = {19, 20, 27, 28}
        self.assertTrue(p1_31.issubset(act_31))
        dropped_31 = {
            (
                min(u, mod_mate(31, 16 if u in p1_31 else 4, u)),
                max(u, mod_mate(31, 16 if u in p1_31 else 4, u)),
            )
            for u in act_31
        }
        self.assertTrue(verify_four_regular_subgraph(31, s31_base, set(range(31)) - {1}, dropped_31))

        # 2. All 930 unit-multiple + even-shift copies on Z_31 via unit_mul + translate_even
        base_kept_31 = set(range(31)) - {1}
        count_31 = 0
        for r in range(1, 31):
            for v0 in range(31):
                t5 = [((r * s) % 31 + 2 * v0) % 31 for s in s31_base]
                adj_t5 = cayley_plus_adj(31, t5)
                d4_t5 = {u for u in range(31) if (2 * u) % 31 in t5}
                self.assertNotIn(v0, d4_t5)
                self.assertTrue(adj_t5[v0].issubset(d4_t5))

                kept_sh = {((r * u) % 31 + v0) % 31 for u in base_kept_31}
                dropped_sh = {
                    (
                        min(((r * u) % 31 + v0) % 31, ((r * w) % 31 + v0) % 31),
                        max(((r * u) % 31 + v0) % 31, ((r * w) % 31 + v0) % 31),
                    )
                    for (u, w) in dropped_31
                }
                self.assertTrue(verify_four_regular_subgraph(31, t5, kept_sh, dropped_sh))
                count_31 += 1
        self.assertEqual(count_31, 930)

        # 3. All 26 six-generator lifts [2, 4, 8, 16, 32, 2*g6] on Z_62
        kept_62 = {2 * u for u in base_kept_31}
        dropped_62 = {(2 * u, 2 * w) for (u, w) in dropped_31}
        for g6 in range(31):
            if g6 in d4_31:
                continue
            s62 = [2, 4, 8, 16, 32, 2 * g6]
            extra_g6_edges = {
                (min(u, mod_mate(62, 2 * g6, u)), max(u, mod_mate(62, 2 * g6, u)))
                for u in kept_62
                if mod_mate(62, 2 * g6, u) in kept_62 and mod_mate(62, 2 * g6, u) != u
            }
            self.assertTrue(
                verify_four_regular_subgraph(62, s62, kept_62, dropped_62 | extra_g6_edges)
            )

        # 4. All 252 (r3, r7, v0) isolated-D5 copies on m=21 via shift +7 and unit u in {1, 5}
        s21_orig = [16, 0, 1, 4, 14]
        act21 = {1, 4, 6, 9, 12, 13, 15, 16, 17, 18, 19, 20}
        p0_21 = {6, 16, 9, 13}
        dropped21_orig = {
            (
                min(u, mod_mate(21, 1 if u in p0_21 else 16, u)),
                max(u, mod_mate(21, 1 if u in p0_21 else 16, u)),
            )
            for u in act21
        }
        kept21_base = {(u + 7) % 21 for u in set(range(21)) - {11}}
        dropped21_base = {
            (min((u + 7) % 21, (w + 7) % 21), max((u + 7) % 21, (w + 7) % 21))
            for (u, w) in dropped21_orig
        }
        count_21 = 0
        for r3 in (1, 2):
            for r7 in range(1, 7):
                u_mult = 5 if r7 in (1, 2, 4) else 1
                for v0 in range(21):
                    a_orb = [
                        (7 * r3) % 21,
                        (14 * r3) % 21,
                        (3 * r7) % 21,
                        (6 * r7) % 21,
                        (12 * r7) % 21,
                    ]
                    t5_21 = [(a + 2 * v0) % 21 for a in a_orb]
                    kept_21 = {((u_mult * x) % 21 + v0) % 21 for x in kept21_base}
                    drop_21 = {
                        (
                            min(((u_mult * x) % 21 + v0) % 21, ((u_mult * y) % 21 + v0) % 21),
                            max(((u_mult * x) % 21 + v0) % 21, ((u_mult * y) % 21 + v0) % 21),
                        )
                        for (x, y) in dropped21_base
                    }
                    self.assertTrue(verify_four_regular_subgraph(21, t5_21, kept_21, drop_21))
                    count_21 += 1
        self.assertEqual(count_21, 252)

        # 5. Honesty witness at m=37: T=[0,1,2,3,5,7] has NO coset4 subset, NO centered-symmetric
        #    5-subset, NO 3|m structure, and NO isolated D5 vertex in any 5-subset!
        m37 = 37
        t37 = [0, 1, 2, 3, 5, 7]
        self.assertFalse(is_coset4(m37, t37))
        for sub5 in itertools.combinations(t37, 5):
            sub_list = list(sub5)
            d4_sub = {u for u in range(m37) if (2 * u) % m37 in sub_list}
            adj_sub = cayley_plus_adj(m37, sub_list)
            # Zero isolated D5 vertices
            self.assertFalse(any(u not in d4_sub and adj_sub[u].issubset(d4_sub) for u in range(m37)))
            # Not centered-symmetric (every s0 in sub5 leaves >= 2 M_{s0}-defects on D5)
            d5_sub = set(range(m37)) - d4_sub
            for s0 in sub_list:
                defects = [u for u in d5_sub if mod_mate(m37, s0, u) not in d5_sub]
                self.assertGreaterEqual(len(defects), 2)

    def test_03_polychromatic_bridge_m9_refutation_and_132_monochromatic_breakers(self) -> None:
        # 1. Formal refutation of monochromatic walks from defect 7 on m=9, T'=[1,2,4,5] (S=[9,2,4,8,10])
        n18 = 18
        s18 = [9, 2, 4, 8, 10]
        d4_18 = {u for u in range(n18) if (2 * u) % n18 in s18}
        d5_18 = set(range(n18)) - d4_18
        self.assertIn(7, d5_18)
        self.assertIn(mod_mate(n18, 9, 7), d4_18)
        for g_mono in s18:
            for m1 in range(1, 20):
                # Check walkLayerPred 18 9 g_mono 7 m1
                cur = 7
                all_in_d5 = True
                for _ in range(m1):
                    mate_g = mod_mate(n18, g_mono, cur)
                    if cur not in d5_18 or mate_g not in d5_18:
                        all_in_d5 = False
                        break
                    cur = mod_mate(n18, 9, mate_g)
                exits_to_d4 = cur not in d5_18
                self.assertFalse(all_in_d5 and exits_to_d4)

        # 2. Exact 2-walk polychromatic witness on n=18, S=[9,2,4,8,10]:
        #    W0: 7 --(g1=4)--> 15 --(M_9)--> 12 --(g0=2)--> 8 (exit M_9(8)=1 in D4)
        #    W1: 16 --(g1=4)--> 6 --(M_9)--> 3 --(g0=2)--> 17 (exit M_9(17)=10 in D4)
        g_layers = [2, 4, 8, 10]
        poly_layers: list[set[int]] = [
            {12, 8, 3, 17},  # i=0 (g=2)
            {7, 15, 16, 6},  # i=1 (g=4)
            set(),           # i=2 (g=8)
            set(),           # i=3 (g=10)
        ]
        dropped_18: set[tuple[int, int]] = set()
        for u in d5_18:
            chosen = mod_mate(n18, 9, u)
            for idx in (3, 2, 1, 0):
                if u in poly_layers[idx]:
                    chosen = mod_mate(n18, g_layers[idx], u)
                    break
            dropped_18.add((min(u, chosen), max(u, chosen)))
        self.assertTrue(verify_four_regular_subgraph(n18, s18, set(range(n18)), dropped_18))

        # 3. Verify across odd m = 9..17 (1 in T', non-coset4, outside A_3, 2-defect):
        #    all 132 monochromatic-walk failures close cleanly via polychromatic disjoint walks!
        def is_a3(m: int, tp: tuple[int, ...]) -> bool:
            if m % 3 != 0:
                return False
            d = m // 3
            res = {t % d for t in tp}
            return 0 in res and len(res) <= 2

        def has_mono_walks(n: int, gens: list[int], d5_set: set[int], defects: list[int]) -> bool:
            s0 = gens[0]
            walks: list[tuple[int, int, frozenset[int]]] = []
            for g in gens[1:]:
                for d0 in defects:
                    vis: set[int] = set()
                    cur = d0
                    while cur not in vis and cur in d5_set:
                        vis.add(cur)
                        nxt = mod_mate(n, g, cur)
                        if nxt == cur or nxt not in d5_set or nxt in vis:
                            break
                        vis.add(nxt)
                        ex = mod_mate(n, s0, nxt)
                        if ex not in d5_set:
                            walks.append((d0, nxt, frozenset(vis)))
                            break
                        cur = ex
            for i, (a1, b1, v1) in enumerate(walks):
                for a2, b2, v2 in walks[i + 1 :]:
                    if {a1, b1, a2, b2} == set(defects) and v1.isdisjoint(v2):
                        return True
            return False

        def find_poly_pair(
            n: int, gens: list[int], d5_set: set[int], defects: list[int]
        ) -> tuple[list[tuple[int, int, int]], list[tuple[int, int, int]]] | None:
            s0 = gens[0]
            g_others = gens[1:]
            cand_walks: list[tuple[int, int, list[tuple[int, int, int]], frozenset[int]]] = []
            for d0 in defects:
                q: collections.deque[tuple[int, list[tuple[int, int, int]], frozenset[int]]] = (
                    collections.deque([(d0, [], frozenset([d0]))])
                )
                seen_states: set[tuple[int, frozenset[int]]] = set()
                while q:
                    cur, steps, vis = q.popleft()
                    if len(steps) > 6:
                        continue
                    for idx, g in enumerate(g_others):
                        nxt = mod_mate(n, g, cur)
                        if nxt == cur or nxt not in d5_set or nxt in vis:
                            continue
                        nsteps = steps + [(cur, nxt, idx)]
                        nvis = vis | {nxt}
                        ex = mod_mate(n, s0, nxt)
                        if ex not in d5_set:
                            cand_walks.append((d0, nxt, nsteps, nvis))
                        elif ex not in nvis and (ex, nvis | {ex}) not in seen_states:
                            seen_states.add((ex, nvis | {ex}))
                            q.append((ex, nsteps, nvis | {ex}))
            for i, (a1, b1, st1, v1) in enumerate(cand_walks):
                for a2, b2, st2, v2 in cand_walks[i + 1 :]:
                    if {a1, b1, a2, b2} == set(defects) and v1.isdisjoint(v2):
                        return st1, st2
            return None

        mono_fail_count = 0
        poly_closed_count = 0
        for m in (9, 11, 13, 15, 17):
            n = 2 * m
            for rest in itertools.combinations(range(2, m), 3):
                tp = (1,) + rest
                neg_tp = {(m - t) % m for t in tp}
                if len(neg_tp - set(tp)) != 2:
                    continue
                gens = [m] + [2 * t for t in tp]
                if is_coset4(n, gens) or is_a3(m, tp):
                    continue
                d4 = {u for u in range(n) if (2 * u) % n in gens}
                d5_set = set(range(n)) - d4
                defects = sorted(u for u in d5_set if mod_mate(n, m, u) not in d5_set)
                self.assertEqual(len(defects), 4)
                if not has_mono_walks(n, gens, d5_set, defects):
                    mono_fail_count += 1
                    res_pair = find_poly_pair(n, gens, d5_set, defects)
                    self.assertIsNotNone(res_pair, f"Expected polychromatic pair at m={m}, T'={tp}")
                    st1, st2 = res_pair if res_pair is not None else ([], [])
                    layers4: list[set[int]] = [set(), set(), set(), set()]
                    for u_step, v_step, idx in st1 + st2:
                        layers4[idx].add(u_step)
                        layers4[idx].add(v_step)
                    for i in range(4):
                        for j in range(i + 1, 4):
                            self.assertEqual(len(layers4[i] & layers4[j]), 0)
                    g_others = gens[1:]
                    dropped: set[tuple[int, int]] = set()
                    for u in d5_set:
                        chosen = mod_mate(n, m, u)
                        for idx in (3, 2, 1, 0):
                            if u in layers4[idx]:
                                chosen = mod_mate(n, g_others[idx], u)
                                break
                        dropped.add((min(u, chosen), max(u, chosen)))
                    self.assertTrue(verify_four_regular_subgraph(n, gens, set(range(n)), dropped))
                    poly_closed_count += 1

        self.assertEqual(mono_fail_count, 132)
        self.assertEqual(poly_closed_count, 132)

    def test_04_odd_defect_cut_obstruction_and_tutte_barrier_inequality(self) -> None:
        # 1. Verify d5_four_layer_odd_defect_cut_obstruction on n=18, S=[9,2,4,8,10]:
        #    every M_9-nondefect-closed subset C subset D_5 containing 1 or 3 defects in {7,8,16,17}
        #    is crossed by at least one layer edge in poly_layers!
        n18 = 18
        g_layers = [2, 4, 8, 10]
        poly_layers: list[set[int]] = [{12, 8, 3, 17}, {7, 15, 16, 6}, set(), set()]
        defects_18 = [7, 8, 16, 17]
        m9_pairs = [(0, 9), (3, 6), (12, 15)]
        checked_cuts = 0
        for r_def in (1, 3):
            for def_sub in itertools.combinations(defects_18, r_def):
                for mask in range(1 << len(m9_pairs)):
                    c_set = set(def_sub)
                    for bit, (x, y) in enumerate(m9_pairs):
                        if (mask >> bit) & 1:
                            c_set.add(x)
                            c_set.add(y)
                    self.assertEqual(len(c_set) % 2, 1)
                    crossed = any(
                        u in c_set and mod_mate(n18, g_layers[i], u) not in c_set
                        for i in range(4)
                        for u in poly_layers[i]
                    )
                    self.assertTrue(crossed)
                    checked_cuts += 1
        self.assertEqual(checked_cuts, 64)

        # 2. Verify contrapositive of d5_four_layer_tutte_barrier_inequality (q > |U| => no L=4 layers)
        #    across A_3 (m=9), B_3 (m=9), F1 & F4 (n=20), n=14 M2, and isolated-D5 m=31!
        # Each entry gives (n, gens, independent_D5_singletons_I); U = N_{G[D5]}(I)
        indep_cases = [
            (18, [9, 2, 6, 8, 12], [2, 5, 8, 11, 14, 17]),          # M4 A_3 (q=6 > |U|=4)
            (18, [9, 2, 6, 8, 14], [2, 5, 8, 11, 14, 17]),          # M4 B_3 (q=6 > |U|=4)
            (20, [0, 1, 6, 10, 11], [1, 2, 6, 7, 11, 12, 16, 17]),  # 4DIVN ODD2 2-coset mod 5 (q=6 > |U|=4)
            (20, [0, 1, 6, 10, 16], [1, 2, 6, 7, 11, 12, 16, 17]),  # 4DIVN ODD1 2-coset mod 5 (q=8 > |U|=4)
            (14, [8, 0, 1, 3, 10], [3, 10]),                        # M2 n=14 (q=2 > |U|=0)
            (31, [4, 1, 2, 8, 16], [0]),                            # M3 m=31 (q=1 > |U|=0)
        ]
        barrier_witnesses = []
        for n_c, gens_c, indep_list in indep_cases:
            d4_c = {u for u in range(n_c) if (2 * u) % n_c in gens_c}
            d5_c = set(range(n_c)) - d4_c
            adj_c = cayley_plus_adj(n_c, gens_c)
            indep_set = set(indep_list)
            self.assertTrue(indep_set.issubset(d5_c))
            for u in indep_set:
                self.assertEqual(len(adj_c[u] & indep_set), 0)
            u_bar = {v for u in indep_set for v in adj_c[u] if v in d5_c}
            barrier_witnesses.append((n_c, gens_c, u_bar, [{u} for u in indep_list]))
        for n, gens, u_set, odd_comps in barrier_witnesses:
            d4 = {u for u in range(n) if (2 * u) % n in gens}
            d5 = set(range(n)) - d4
            adj = cayley_plus_adj(n, gens)
            self.assertTrue(u_set.issubset(d5))
            for idx, comp in enumerate(odd_comps):
                self.assertEqual(len(comp) % 2, 1)
                self.assertTrue(comp.issubset(d5 - u_set))
                for idx2, comp2 in enumerate(odd_comps):
                    if idx != idx2:
                        self.assertEqual(len(comp & comp2), 0)
                for u in comp:
                    for v in adj[u]:
                        if v in d5:
                            self.assertTrue(v in comp or v in u_set)
            self.assertGreater(len(odd_comps), len(u_set))

    def test_05_fail_closed_turn8_lean_receipt_hygiene_and_registry_honesty(self) -> None:
        required_files = [
            "CayleySumTurn5Closures20261225.lean",
            "CayleySumTurn5Closures20261225.compile_receipt.json",
            "CayleySumMultiLayerWalkBridge20261226.lean",
            "CayleySumMultiLayerWalkBridge20261226.compile_receipt.json",
            "CayleySumTurn8IsolatedD5AndPolychromatic20261226.lean",
            "CayleySumTurn8IsolatedD5AndPolychromatic20261226.compile_receipt.json",
            "oeis_70136_two_regime_open_classes_20261225.json",
            "test_oeis_70136_turn5_closures_20261225.py",
            "test_oeis_70136_turn6_multilayer_20261226.py",
            "test_oeis_70136_turn8_isolated_and_poly_20261226.py",
        ]
        for fname in required_files:
            fpath = HERE / fname
            if not fpath.is_file():
                self.fail(f"FAIL-CLOSED: Required deliverable file is missing: {fpath}")
            raw = fpath.read_bytes()
            self.assertEqual(
                raw.count(bytes([36])),
                0,
                f"KURAL-3 violation (byte 36 found) in {fname}",
            )

        for py_name in (
            "test_oeis_70136_turn5_closures_20261225.py",
            "test_oeis_70136_turn6_multilayer_20261226.py",
            "test_oeis_70136_turn8_isolated_and_poly_20261226.py",
        ):
            tree = ast.parse((HERE / py_name).read_text(encoding="utf-8"))
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"Forbidden ast.Assert found in {py_name}")

        open_json = json.loads(
            (HERE / "oeis_70136_two_regime_open_classes_20261225.json").read_text(encoding="utf-8")
        )
        self.assertEqual(open_json.get("turn"), 8)
        self.assertEqual(
            open_json.get("open_class_ids"),
            [
                "4DIVN_S5_ODD1_AND_ODD2",
                "4K2_M2",
                "4K2_M3",
                "4K2_M4_ASYMMETRIC_REMAINING",
            ],
        )

        forbidden_re = re.compile(r"\b(sorry|sorryAx|admit|axiom|decide|native_decide)\b")
        lean8_bytes = (HERE / "CayleySumTurn8IsolatedD5AndPolychromatic20261226.lean").read_bytes()
        lean8_sha = hashlib.sha256(lean8_bytes).hexdigest()
        lean8_text = lean8_bytes.decode("utf-8")
        rec8 = json.loads(
            (HERE / "CayleySumTurn8IsolatedD5AndPolychromatic20261226.compile_receipt.json").read_text(
                encoding="utf-8"
            )
        )

        self.assertEqual(lean8_sha, rec8.get("lean_sha256"))
        self.assertEqual(lean8_sha, open_json.get("turn8_lean_sha256"))
        self.assertEqual(rec8.get("returncode"), 0)
        self.assertIs(rec8.get("sorry_ax_present"), False)
        self.assertIs(rec8.get("stderr_empty"), True)
        ax8 = str(rec8.get("print_axioms_stdout", ""))
        self.assertNotIn("sorryAx", ax8)
        self.assertGreaterEqual(ax8.count("depends on axioms:"), 20)

        stripped8 = strip_lean_comments(lean8_text)
        self.assertTrue(stripped8.lstrip().startswith("module\n"))
        self.assertLessEqual(len(lean8_text.splitlines()), 10000)
        self.assertIsNone(forbidden_re.search(stripped8))
        self.assertIsNone(forbidden_re.search(lean8_text))

        expected_theorems = [
            "theorem isolated_d5_implies_shifted_doubling_invariant",
            "theorem derangement_five_cycles",
            "theorem div31_of_mul32_mod_eq",
            "theorem div21_of_mul4_and_mul8_mod_eq",
            "theorem isolated_d5_orbit_classification",
            "theorem odd_order_m31_doubling_five_has_four_regular",
            "theorem mod4_2_m3_n62_doubling_six_has_four_regular",
            "theorem odd_order_isolated_d5_all_has_four_regular",
            "theorem mod4_2_m3_any_isolated_five_subset_has_four_regular",
            "theorem polychromatic_disjoint_walks_has_four_regular",
            "theorem mod4_2_m4_m9_no_monochromatic_walk_from_7",
            "theorem mod4_2_m4_m9_polychromatic_has_four_regular",
            "theorem d5_four_layer_odd_defect_cut_obstruction",
            "theorem d5_four_layer_tutte_barrier_inequality",
        ]
        for thm in expected_theorems:
            self.assertIn(thm, stripped8)


if __name__ == "__main__":
    unittest.main()
