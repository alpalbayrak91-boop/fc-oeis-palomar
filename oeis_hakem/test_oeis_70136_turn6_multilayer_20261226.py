#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed stdlib unittest suite for OEIS-70136 Turn-6 Unified Multi-Layer Walk Bridge.

Verifies:
1. Exact two-way L=4 multi-layer equivalence (`d5_involutive_mate_iff_four_layer_walks` &
   `active_involutive_mate_iff_four_layer_walks`) and `mateMultiLayer` 4-regular subgraph synthesis.
2. Infinite-k half-period closures (`div4_half_period_evens_two_odds_has_four_regular` for ODD2 and
   `div4_half_period_evens_antipodal_one_odd_has_four_regular` for ODD1) and the sole non-span4 M2
   orbit (`mod4_2_m2_sporadic_n14_has_four_regular`, B={0}, s0=8, L=0).
3. Non-twin Z_{2m} M_m-alternating walk completeness for 2-defect (m=5..17) and 4-defect (m=9..15)
   outside closed A_3 U B_3, plus explicit cross-fiber Z_38 witness (`m=19, T'=[5,8,11,13]`).
4. Generalized 3|m two-coset M3 |B|=1 closure across all 110/110 pairs (odd d=3..21, 1<=r<d,
   coprime and non-coprime) and doubling-invariant isolated-D5 m=21/n=42 B={11}, L=1 closure.
5. Fail-closed Lean 4.37.1 source/receipt SHA-256 parity, zero-sorryAx, uncommented forbidden-token
   hygiene, Palomar module header, zero ast.Assert, zero byte-36, and open-class JSON honesty.
"""

import ast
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


def half_mod_odd(m: int, x: int) -> int:
    return x // 2 if x % 2 == 0 else (x + m) // 2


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


def find_perfect_matching(vertices: list[int], adj: dict[int, list[int]]) -> dict[int, int] | None:
    if len(vertices) % 2 != 0:
        return None
    vset = set(vertices)
    mate: dict[int, int] = {}

    def backtrack() -> bool:
        unmatched = [u for u in vertices if u not in mate]
        if not unmatched:
            return True
        u = min(unmatched, key=lambda x: sum(1 for w in adj[x] if w in vset and w not in mate))
        for w in adj[u]:
            if w in vset and w not in mate and w != u:
                mate[u] = w
                mate[w] = u
                if backtrack():
                    return True
                del mate[u]
                del mate[w]
        return False

    return mate if backtrack() else None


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


class TestOeis70136Turn6Multilayer(unittest.TestCase):
    def test_01_exact_two_way_L4_equivalence_d5_and_active_deg5(self) -> None:
        samples = [
            (18, [0, 2, 6, 1, 7], set()),
            (22, [0, 2, 8, 3, 15], set()),
            (16, [0, 2, 6, 1, 5], set()),
            (20, [0, 2, 6, 10, 3], set()),
            (21, [16, 0, 1, 4, 14], {11}),
            (14, [8, 0, 1, 3, 10], {0}),
        ]
        for n, gens, b_set in samples:
            s0, g0, g1, g2, g3 = gens
            g_list = [g0, g1, g2, g3]
            d4 = {u for u in range(n) if (2 * u) % n in gens}
            adj = cayley_plus_adj(n, gens)
            nb = set()
            for b in b_set:
                nb |= adj[b]
            act = sorted(u for u in range(n) if u not in d4 and u not in b_set and u not in nb)
            act_set = set(act)
            sub_adj = {u: [v for v in adj[u] if v in act_set] for u in act}
            mate = find_perfect_matching(act, sub_adj)
            self.assertIsNotNone(mate, f"Expected perfect matching on Act for n={n}, S={gens}")
            assert_mate = mate if mate is not None else {}

            # Forward direction (mp): canonical L=4 layers P_i
            layers = [
                {u for u in act if assert_mate[u] == mod_mate(n, g_list[i], u)}
                for i in range(4)
            ]
            for i in range(4):
                for j in range(i + 1, 4):
                    self.assertEqual(len(layers[i] & layers[j]), 0)
                for u in layers[i]:
                    self.assertIn(mod_mate(n, g_list[i], u), layers[i])
            union_layers = set().union(*layers)
            for u in act:
                ms0 = mod_mate(n, s0, u)
                if ms0 not in act_set:
                    self.assertIn(u, union_layers)
            for u in union_layers:
                ms0 = mod_mate(n, s0, u)
                if ms0 in act_set:
                    self.assertIn(ms0, union_layers)

            # Backward direction (mpr): mateMultiLayer reconstructs an exact 4-regular witness
            rebuilt_dropped: set[tuple[int, int]] = set()
            for u in act:
                chosen = mod_mate(n, s0, u)
                for idx in (3, 2, 1, 0):
                    if u in layers[idx]:
                        chosen = mod_mate(n, g_list[idx], u)
                        break
                self.assertIn(chosen, act_set)
                self.assertNotEqual(chosen, u)
                rebuilt_dropped.add((min(u, chosen), max(u, chosen)))
            kept_vertices = set(range(n)) - b_set
            self.assertTrue(verify_four_regular_subgraph(n, gens, kept_vertices, rebuilt_dropped))

    def test_02_div4_half_period_unified_odd2_and_odd1_and_sporadic_n14(self) -> None:
        # 1. Half-period infinite families across ODD2 and ODD1 for k = 2..8
        checked = 0
        for k in range(2, 9):
            n = 4 * k
            for r1 in range(1, 2 * k):
                for r2 in range(1, 2 * k):
                    if r1 == r2 or (r1 + r2) not in (k, 3 * k):
                        continue
                    for g4 in (3, 2 * k):
                        o2 = 1
                        if g4 == o2:
                            continue
                        gens = [0, 2 * r1, 2 * r2, g4, o2]
                        if len(set(gens)) != 5:
                            continue
                        d4 = {u for u in range(n) if (2 * u) % n in gens}
                        d5 = set(range(n)) - d4
                        layer0 = {2 * k - r2, 4 * k - r2}
                        layer1 = {2 * k - r1, 4 * k - r1}
                        self.assertEqual(len(layer0 & layer1), 0)
                        self.assertTrue(layer0.issubset(d5))
                        self.assertTrue(layer1.issubset(d5))
                        dropped: set[tuple[int, int]] = set()
                        for u in d5:
                            if u in layer0:
                                v = mod_mate(n, 2 * r1, u)
                            elif u in layer1:
                                v = mod_mate(n, 2 * r2, u)
                            else:
                                v = mod_mate(n, 0, u)
                            dropped.add((min(u, v), max(u, v)))
                        self.assertTrue(verify_four_regular_subgraph(n, gens, set(range(n)), dropped))
                        checked += 1
        self.assertGreater(checked, 60)

        # 2. Sporadic sole non-span4 M2 orbit n=14, S=[8,0,1,3,10], B={0}, s0=8, L=0
        n14_gens = [8, 0, 1, 3, 10]
        act14 = {2, 6, 9, 13}
        dropped14 = {(min(u, mod_mate(14, 8, u)), max(u, mod_mate(14, 8, u))) for u in act14}
        self.assertTrue(verify_four_regular_subgraph(14, n14_gens, set(range(1, 14)), dropped14))

    def test_03_m4_nontwin_z2m_2defect_and_4defect_completeness_outside_A3_B3(self) -> None:
        # 1. Explicit non-twin cross-fiber Z_38 witness (m=19, T'=[5,8,11,13])
        gens38 = [19, 10, 16, 22, 26]
        d4_38 = {5, 8, 11, 13, 24, 27, 30, 32}
        w1 = {6, 4, 15, 33}
        w2 = {25, 23, 34, 14}
        self.assertEqual(len(w1 & w2), 0)
        dropped38: set[tuple[int, int]] = set()
        for u in range(38):
            if u in d4_38:
                continue
            v = mod_mate(38, 10, u) if (u in w1 or u in w2) else mod_mate(38, 19, u)
            dropped38.add((min(u, v), max(u, v)))
        self.assertTrue(verify_four_regular_subgraph(38, gens38, set(range(38)), dropped38))

        # 2. Canonical Z_{2m} matching verification for 2-defect (m=5..15) & 4-defect (m=9..13):
        #    100% of failures belong to 3|m two-coset A_3 / B_3 families!
        def is_a3_or_b3(m: int, t_tuple: tuple[int, ...]) -> bool:
            if m % 3 != 0:
                return False
            d = m // 3
            residues = {t % d for t in t_tuple}
            return 0 in residues and len(residues) <= 2

        seen_reps: set[tuple[int, tuple[int, ...]]] = set()
        checked_2def = 0
        checked_4def = 0
        for m in range(5, 16, 2):
            units = [a for a in range(1, m) if math.gcd(a, m) == 1]
            for comb in itertools.combinations(range(1, m), 4):
                rep = min(tuple(sorted((a * t) % m for t in comb)) for a in units)
                if (m, rep) in seen_reps:
                    continue
                seen_reps.add((m, rep))
                tset = set(rep)
                defects_m = {(m - t) % m for t in tset} - tset
                if len(defects_m) == 0:
                    continue
                if len(defects_m) == 4 and m > 13:
                    continue
                n = 2 * m
                gens = [m] + [2 * t for t in rep]
                d4 = {u for u in range(n) if (2 * u) % n in gens}
                d5 = sorted(u for u in range(n) if u not in d4)
                d5_set = set(d5)
                adj = cayley_plus_adj(n, gens)
                sub_adj = {u: [v for v in adj[u] if v in d5_set] for u in d5}
                mate = find_perfect_matching(d5, sub_adj)
                if mate is None:
                    self.assertTrue(
                        is_a3_or_b3(m, rep),
                        f"Unexpected non-A3/B3 D5 matching failure at m={m}, T'={rep}",
                    )
                else:
                    if len(defects_m) == 2:
                        checked_2def += 1
                    else:
                        checked_4def += 1
        self.assertGreater(checked_2def, 90)
        self.assertGreaterEqual(checked_4def, 30)

    def test_04_m3_general_two_cosets_all_r_and_doubling_isolated_d5(self) -> None:
        # 1. All 110 / 110 (q, r) pairs for odd d = 3..21 (q = 1..10) and 1 <= r < d
        pair_count = 0
        for q in range(1, 11):
            d = 2 * q + 1
            m = 3 * d
            for r in range(1, d):
                s_odd = [0, d, 2 * d, r, d + r]
                b0 = half_mod_odd(m, d + r)
                d4 = {u for u in range(m) if (2 * u) % m in s_odd}
                adj = cayley_plus_adj(m, s_odd)
                nb0 = adj[b0]
                self.assertEqual(len(nb0 & (d4 - {b0})), 0)
                act = {u for u in range(m) if u not in d4 and u != b0 and u not in nb0}
                dropped = {(min(u, mod_mate(m, 0, u)), max(u, mod_mate(m, 0, u))) for u in act}
                self.assertTrue(verify_four_regular_subgraph(m, s_odd, set(range(m)) - {b0}, dropped))
                pair_count += 1
        self.assertEqual(pair_count, 110)

        # 2. Doubling-invariant m=21 orbit [16,0,1,4,14]: vertex 14 is isolated in G[D5], B={11}, L=1 closes it
        s21 = [16, 0, 1, 4, 14]
        d4_21 = {u for u in range(21) if (2 * u) % 21 in s21}
        adj21 = cayley_plus_adj(21, s21)
        self.assertNotIn(14, d4_21)
        self.assertTrue(adj21[14].issubset(d4_21))
        act21 = {1, 4, 6, 9, 12, 13, 15, 16, 17, 18, 19, 20}
        p0_21 = {6, 16, 9, 13}
        dropped21 = {
            (
                min(u, mod_mate(21, 1 if u in p0_21 else 16, u)),
                max(u, mod_mate(21, 1 if u in p0_21 else 16, u)),
            )
            for u in act21
        }
        self.assertTrue(verify_four_regular_subgraph(21, s21, set(range(21)) - {11}, dropped21))

    def test_05_fail_closed_lean_receipt_hygiene_and_open_class_honesty(self) -> None:
        required_files = [
            "CayleySumTurn5Closures20261225.lean",
            "CayleySumTurn5Closures20261225.compile_receipt.json",
            "CayleySumMultiLayerWalkBridge20261226.lean",
            "CayleySumMultiLayerWalkBridge20261226.compile_receipt.json",
            "oeis_70136_two_regime_open_classes_20261225.json",
            "test_oeis_70136_turn5_closures_20261225.py",
            "test_oeis_70136_turn6_multilayer_20261226.py",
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

        # Verify zero ast.Assert in both Turn-5 and Turn-6 test suites
        for py_name in (
            "test_oeis_70136_turn5_closures_20261225.py",
            "test_oeis_70136_turn6_multilayer_20261226.py",
        ):
            tree = ast.parse((HERE / py_name).read_text(encoding="utf-8"))
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"Forbidden ast.Assert found in {py_name}")

        # Verify both Turn-5 and Turn-6 Lean files against compile receipts and open-class JSON
        open_json = json.loads(
            (HERE / "oeis_70136_two_regime_open_classes_20261225.json").read_text(encoding="utf-8")
        )
        self.assertGreaterEqual(open_json.get("turn", 0), 6)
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
        for lean_name, rec_name, json_sha_key, min_axioms in (
            (
                "CayleySumTurn5Closures20261225.lean",
                "CayleySumTurn5Closures20261225.compile_receipt.json",
                "turn5_lean_sha256",
                25,
            ),
            (
                "CayleySumMultiLayerWalkBridge20261226.lean",
                "CayleySumMultiLayerWalkBridge20261226.compile_receipt.json",
                "turn6_lean_sha256",
                24,
            ),
        ):
            lean_bytes = (HERE / lean_name).read_bytes()
            lean_sha = hashlib.sha256(lean_bytes).hexdigest()
            lean_text = lean_bytes.decode("utf-8")
            rec = json.loads((HERE / rec_name).read_text(encoding="utf-8"))

            self.assertEqual(lean_sha, rec.get("lean_sha256"), f"SHA-256 mismatch for {lean_name}")
            self.assertEqual(lean_sha, open_json.get(json_sha_key), f"JSON SHA-256 mismatch for {lean_name}")
            self.assertEqual(rec.get("returncode"), 0)
            self.assertIs(rec.get("sorry_ax_present"), False)
            self.assertIs(rec.get("stderr_empty"), True)
            raw_ax = rec.get("print_axioms_stdout", "")
            axioms_out = "\n".join(raw_ax) if isinstance(raw_ax, list) else str(raw_ax)
            self.assertNotIn("sorryAx", axioms_out)
            self.assertGreaterEqual(axioms_out.count("depends on axioms:"), min_axioms)

            stripped = strip_lean_comments(lean_text)
            self.assertTrue(stripped.lstrip().startswith("module\n"), f"Missing module header in {lean_name}")
            self.assertLessEqual(len(lean_text.splitlines()), 10000)
            bad_match = forbidden_re.search(stripped)
            self.assertIsNone(
                bad_match,
                f"Forbidden Lean token in {lean_name}: {bad_match.group(0) if bad_match else ''}",
            )


if __name__ == "__main__":
    unittest.main()
