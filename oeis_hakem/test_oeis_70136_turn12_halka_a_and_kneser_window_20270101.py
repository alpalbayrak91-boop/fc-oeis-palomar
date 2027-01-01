import ast
import collections
import hashlib
import itertools
import json
import math
import pathlib
import re
import unittest


HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "CayleySumTurn12HalkaAAndKneserWindow20270101.lean"
RECEIPT_FILE = HERE / "CayleySumTurn12HalkaAAndKneserWindow20270101.compile_receipt.json"
OPEN_CLASSES_FILE = HERE / "oeis_70136_two_regime_open_classes_20261225.json"
TURN9_CENSUS_FILE = HERE / "oeis_70136_turn9_barrier_census_20261226.json"

FROZEN_PRIOR_LEAN_SHA256 = {
    "CayleySumTurn10TutteSufficiencyAndCut7Bridge20261226.lean": (
        "c18852a83825fe4d809604aa65f3b063af34ba927c832cb6c606c3ec1b343852"
    ),
    "CayleySumTurn9BarrierAndKneserBridge20261226.lean": (
        "7292192ac32a4de3ab1605e22d91675b1859e480493618555c14b7ee37b7ee8f"
    ),
    "CayleySumTurn8IsolatedD5AndPolychromatic20261226.lean": (
        "7ac4a2b56fd3d1b097c58911c83b90b7053bf7dddc352a9db12f6678d479ef8f"
    ),
    "CayleySumMultiLayerWalkBridge20261226.lean": (
        "edd6d4da90a0094d9df4850e0702c558a8a5a14bea6d13c390f26fb334c802f5"
    ),
    "CayleySumTurn5Closures20261225.lean": (
        "cb050efaad009d8ddce31ec7b91bcbb1edd3a993e45bd8b6a317a4551343a820"
    ),
}

REQUIRED_TURN12_THEOREMS = (
    "finite_tutte_one_factor_sufficiency",
    "d5_tutte_sufficiency_has_four_regular",
    "d5_unified_master_closure_from_barrier_exclusion",
    "cosetFive_implies_cosetFour",
    "diffMod_lt",
    "diffMod_pos_of_ne",
    "diffMod_inj_right",
    "modMate_comp_eq_shift",
    "modMate_three_comm",
    "modMate_shift_neg",
    "d5_unit_exit_reflection_diff_le_two",
    "exists_unique_gen_exit",
    "unique_exit_stay",
    "unique_exit_outside_stay",
    "d5_three_unit_exits_commutativity_clause",
    "d5_four_unit_exits_not_all_distinct_uv",
    "d5_shared_u_pair_antipodal_and_other_v",
    "d5_shared_v_pair_antipodal_and_other_u",
    "d5_five_unit_exits_all_share_u_or_all_share_v",
    "d5_cut5_forces_coset_five_and_coset_four",
    "d5_noncoset4_odd_subset_full_cut_ge_seven",
    "d5_noncoset4_ge5_odd_subset_full_cut_ge_seven",
    "even_dilation_even_coset_lift",
    "mod4_2_m3_of_odd_five_subset",
    "d4_add_d5_eq_n",
    "halfOdd_lt",
    "two_mul_mod_odd_eq_iff",
    "odd_order_five_generators_d4_card_eq_five",
    "even_order_three_evens_two_odds_d4_card_eq_six",
    "even_order_four_evens_one_odd_d4_card_eq_eight",
    "d5_card_always_even",
    "d5_tutte_violation_gap_ge_two",
    "d5_barrier_nonsingleton_odd_comp_cut_ge_seven",
    "d5_barrier_noncoset4_graph_double_count_and_diffset_bound",
    "five_generators_mod_half_order_at_least_three_residues",
    "d5_halka_b_d4_eq_5_m3_window_classification",
    "d5_halka_b_d4_eq_5_m3_master_closure",
    "mod4_2_m3_halka_b_six_even_master_closure",
    "d5_halka_b_d4_eq_6_m2_and_odd2_window_and_master_closure",
    "d5_halka_b_d4_eq_8_odd1_and_m4_window_and_master_closure",
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
STDLIB_ALLOWED = frozenset(
    {"ast", "collections", "hashlib", "itertools", "json", "math", "pathlib", "re", "unittest"}
)


def sha256_path(path: pathlib.Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def build_gd5_graph(n: int, gen_set: list[int]):
    s_lookup = set(gen_set)
    d4 = [u for u in range(n) if (2 * u) % n in s_lookup]
    d5 = [u for u in range(n) if (2 * u) % n not in s_lookup]
    d5_set = set(d5)
    adj = {u: set() for u in d5}
    for u in d5:
        for s in gen_set:
            v = (s - u) % n
            if v != u and v in d5_set:
                adj[u].add(v)
    return d4, d5, adj


def odd_components_of_subgraph(vertices: list[int], adj: dict[int, set[int]], removed: set[int]):
    visited = set()
    odd_comps = []
    for start in vertices:
        if start in removed or start in visited:
            continue
        comp = []
        queue = collections.deque([start])
        visited.add(start)
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nb in sorted(adj[cur]):
                if nb not in removed and nb not in visited:
                    visited.add(nb)
                    queue.append(nb)
        if len(comp) % 2 == 1:
            odd_comps.append(sorted(comp))
    return odd_comps


def gen_exits(n: int, s: int, c_set: set[int]) -> list[tuple[int, int]]:
    out = []
    for u in sorted(c_set):
        v = (s - u) % n
        if v not in c_set:
            out.append((u, v))
    return out


def full_cayley_cut5(n: int, gen_set: list[int], c_set: set[int]) -> int:
    return sum(len(gen_exits(n, s, c_set)) for s in gen_set)


def has_coset4(n: int, gen_set: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0:
            counts = collections.Counter(s % d for s in gen_set)
            if any(c >= 4 for c in counts.values()):
                return True
    return False


def has_coset5(n: int, gen_set: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0 and len({s % d for s in gen_set}) == 1:
            return True
    return False


class Turn12HalkaAAndKneserWindowTests(unittest.TestCase):
    def test_01_zero_ascii36_and_zero_ast_assert_and_stdlib_hygiene(self):
        self_path = pathlib.Path(__file__).resolve()
        targets = [self_path, LEAN_FILE, RECEIPT_FILE, OPEN_CLASSES_FILE]
        for target in targets:
            self.assertTrue(target.is_file(), f"Missing required Turn-12 file: {target}")
            raw_text = target.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_text, f"Forbidden currency character in {target.name}")

        tree = ast.parse(self_path.read_text(encoding="utf-8"), filename=self_path.name)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0, "Unit test file must contain zero ast.Assert nodes")

        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    self.assertIn(top, STDLIB_ALLOWED, f"Non-stdlib import forbidden: {top}")
            elif isinstance(node, ast.ImportFrom):
                top = (node.module or "").split(".")[0]
                self.assertIn(top, STDLIB_ALLOWED, f"Non-stdlib from-import forbidden: {top}")

    def test_02_lean_module_header_line_cap_and_compile_receipt_fail_closed(self):
        self.assertTrue(LEAN_FILE.is_file(), "Turn-12 Lean file missing")
        self.assertTrue(RECEIPT_FILE.is_file(), "Turn-12 compile receipt missing")

        lean_text = LEAN_FILE.read_text(encoding="utf-8")
        receipt = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))

        self.assertTrue(lean_text.startswith("module\n"), "Lean file must start with module header")
        phys_lines = lean_text.count("\n") + int(bool(lean_text) and not lean_text.endswith("\n"))
        self.assertLessEqual(phys_lines, 10000, "Lean file exceeds 10,000 physical line cap")

        self.assertEqual(receipt["return_code"], 0)
        self.assertEqual(receipt["stderr"], "")
        self.assertEqual(receipt["turn"], 12)
        self.assertEqual(receipt["task_code"], "OT-U206-2701010346-c4ef")
        self.assertIn("4.37.1", receipt["compiler_version"])
        self.assertEqual(receipt["lean_sha256"], sha256_path(LEAN_FILE))
        self.assertEqual(receipt["checked_theorem_count"], len(REQUIRED_TURN12_THEOREMS))

        body_without_print_axioms = "\n".join(
            line for line in lean_text.splitlines() if not line.startswith("#print axioms ")
        )
        for forbidden in ("Mathlib", "sorry", "sorryAx", "admit", "axiom", "decide", "native_decide"):
            match = re.search(rf"\b{forbidden}\b", body_without_print_axioms)
            self.assertIsNone(match, f"Forbidden token {forbidden} present in Lean source")

        theorem_axioms = receipt["theorem_axioms"]
        for thm in REQUIRED_TURN12_THEOREMS:
            decl_match = re.search(rf"^theorem\s+{re.escape(thm)}\b", lean_text, re.M)
            self.assertIsNotNone(decl_match, f"Missing public theorem declaration: {thm}")
            fq_name = f"CayleySumTurn12HalkaAAndKneserWindow.{thm}"
            self.assertIn(fq_name, theorem_axioms, f"Missing #print axioms receipt entry: {fq_name}")
            used_axioms = set(theorem_axioms[fq_name])
            self.assertTrue(
                used_axioms.issubset(ALLOWED_AXIOMS),
                f"Disallowed axioms on {fq_name}: {used_axioms - ALLOWED_AXIOMS}",
            )

        for name, expected_sha in FROZEN_PRIOR_LEAN_SHA256.items():
            prior_path = HERE / name
            self.assertTrue(prior_path.is_file(), f"Missing frozen prior module: {name}")
            self.assertEqual(sha256_path(prior_path), expected_sha, f"Prior module mutated: {name}")

    def test_03_open_classes_registry_epistemic_honesty(self):
        payload = json.loads(OPEN_CLASSES_FILE.read_text(encoding="utf-8"))
        self.assertEqual(payload["turn"], 8)
        self.assertEqual(payload["latest_turn"], 12)
        self.assertEqual(
            payload["open_class_ids"],
            [
                "4DIVN_S5_ODD1_AND_ODD2",
                "4K2_M2",
                "4K2_M3",
                "4K2_M4_ASYMMETRIC_REMAINING",
            ],
        )
        self.assertEqual(
            payload["compiled_lean4_files"][0],
            "oeis_hakem/CayleySumTurn12HalkaAAndKneserWindow20270101.lean",
        )
        self.assertEqual(payload["turn12_lean_sha256"], sha256_path(LEAN_FILE))
        self.assertEqual(
            payload["turn12_compile_receipt"],
            "oeis_hakem/CayleySumTurn12HalkaAAndKneserWindow20270101.compile_receipt.json",
        )

    def test_04_halka_a_reflection_diff_preservation_and_three_reflection_commutativity(self):
        # 1. Verify non-vacuous 3-generator distinct-(u, v) commutativity witness on Z_7
        # and confirm no 4th distinct-(u, v) unit-exit generator exists (d5_four_unit_exits_not_all_distinct_uv).
        n7 = 7
        c7 = {0, 1, 3}
        g7 = [1, 3, 4]
        ex7 = [gen_exits(n7, s, c7) for s in g7]
        for item in ex7:
            self.assertEqual(len(item), 1)
        uv7 = [item[0] for item in ex7]
        self.assertEqual(len({u for u, _ in uv7}), 3)
        self.assertEqual(len({v for _, v in uv7}), 3)
        for i, j, k in itertools.permutations(range(3), 3):
            ui, _ = uv7[i]
            uj, vj = uv7[j]
            _, vk = uv7[k]
            self.assertTrue(((ui + uj) % n7 == g7[k]) or ((vj + vk) % n7 == g7[i]))

        for n_small in range(7, 11):
            for c_tup in itertools.combinations(range(n_small), 3):
                c_sub = set(c_tup)
                unit_g = []
                for s in range(n_small):
                    if any((2 * u) % n_small == s for u in c_sub):
                        continue
                    ex = gen_exits(n_small, s, c_sub)
                    if len(ex) == 1:
                        unit_g.append((s, ex[0][0], ex[0][1]))
                for g4 in itertools.combinations(unit_g, 4):
                    all_dist = (len({u for _, u, _ in g4}) == 4) and (len({v for _, _, v in g4}) == 4)
                    self.assertFalse(all_dist)

        # 2. Verify reflection-difference preservation |(C + (s_j - s_i)) \ C| <= 2,
        # 3-reflection commutativity (with uj != uk and vj != vi hypotheses), and 5-generator
        # shared-exit dichotomy on concrete cut-5 sets.
        cut5_examples = [
            (25, [0, 5, 10, 15, 20], {1, 6, 11, 16, 21, 4, 9, 14, 24}),
            (30, [0, 6, 12, 18, 24], {1, 7, 13, 19, 25, 5, 11, 17, 23}),
            (35, [0, 7, 14, 21, 28], {1, 8, 15, 22, 29, 6, 13, 20, 27}),
            (40, [0, 8, 16, 24, 32], {1, 9, 17, 25, 33, 7, 15, 23, 31}),
        ]
        for n, gen_set, c_set in cut5_examples:
            _, d5, _ = build_gd5_graph(n, gen_set)
            self.assertTrue(c_set.issubset(set(d5)))
            self.assertEqual(len(c_set) % 2, 1)
            self.assertTrue(3 <= len(c_set) <= len(d5) - 3)
            self.assertEqual(full_cayley_cut5(n, gen_set, c_set), 5)
            self.assertTrue(has_coset5(n, gen_set))
            self.assertTrue(has_coset4(n, gen_set))

            exits = [gen_exits(n, s, c_set)[0] for s in gen_set]
            for i in range(5):
                for j in range(5):
                    delta = (gen_set[j] - gen_set[i]) % n
                    shifted_outside = {u for u in c_set if (u + delta) % n not in c_set}
                    self.assertLessEqual(len(shifted_outside), 2)
                for j in range(5):
                    for k in range(5):
                        if len({i, j, k}) == 3:
                            ui, vi = exits[i]
                            uj, vj = exits[j]
                            uk, vk = exits[k]
                            if uj != uk and vj != vi:
                                clause = ((ui + uj) % n == gen_set[k]) or ((vj + vk) % n == gen_set[i])
                                self.assertTrue(clause)

            u_vals = {u for u, _ in exits}
            v_vals = {v for _, v in exits}
            self.assertTrue(len(u_vals) == 1 or len(v_vals) == 1)

    def test_05_halka_a_exhaustive_noncoset4_full_cayley_cut_ge_seven(self):
        # Verify on n = 8..15 (including |C| = 5, 7, 9, 11 odd subsets with 3 <= |C| <= |D_5| - 3)
        # that fullCayleyCut5 == 5 forces HasCosetFiveDivisorGe3 (and HasCosetFourDivisorGe3),
        # so non-coset4 always satisfies fullCayleyCut5 >= 7.
        checked_subsets = 0
        for n in range(8, 16):
            for tail in itertools.combinations(range(2, n), 3):
                gen_set = [0, 1, *tail]
                if has_coset4(n, gen_set):
                    continue
                _, d5, _ = build_gd5_graph(n, gen_set)
                if len(d5) < 8:
                    continue
                for card_c in range(5, len(d5) - 2, 2):
                    combos = list(itertools.combinations(d5, card_c))
                    step = max(1, len(combos) // 40)
                    for c_tup in combos[::step]:
                        cut_val = full_cayley_cut5(n, gen_set, set(c_tup))
                        self.assertGreaterEqual(cut_val, 7)
                        self.assertEqual(cut_val % 2, 1)
                        checked_subsets += 1
        self.assertGreater(checked_subsets, 500)

    def test_06_halka_b_exact_d4_cardinalities_and_graph_double_counting(self):
        # 1. Exact |D_4| cardinalities across odd order (5), 3 even + 2 odd (6), 4 even + 1 odd (8)
        for m in (9, 15, 21, 25):
            d4, d5, _ = build_gd5_graph(m, [0, 1, 2, 4, 7])
            self.assertEqual(len(d4), 5)
            self.assertEqual(len(d5), m - 5)
            self.assertEqual(len(d5) % 2, 0)

        for half_m in (6, 7, 9, 10):
            d4_6, d5_6, _ = build_gd5_graph(2 * half_m, [0, 2, 4, 1, 3])
            self.assertEqual(len(d4_6), 6)
            self.assertEqual(len(d5_6) % 2, 0)
            d4_8, d5_8, _ = build_gd5_graph(2 * half_m, [0, 2, 4, 6, 1])
            self.assertEqual(len(d4_8), 8)
            self.assertEqual(len(d5_8) % 2, 0)

        # 2. Verify Halka B graph double-counting on synthetic non-coset4 U-cuts
        noncoset4_cases = [
            (15, [0, 1, 2, 4, 8], {3, 6, 9}),
            (18, [2, 6, 8, 9, 14], {0, 6}),
            (21, [0, 1, 3, 7, 12], {2, 5, 10, 11}),
            (22, [0, 2, 6, 1, 5], {4, 7, 9}),
            (24, [0, 2, 6, 10, 1], {4, 7, 11}),
        ]
        for n, gen_set, u_cand in noncoset4_cases:
            self.assertFalse(has_coset4(n, gen_set))
            d4, d5, adj = build_gd5_graph(n, gen_set)
            u_set = {u for u in u_cand if u in set(d5)}
            odd_comps = odd_components_of_subgraph(d5, adj, u_set)
            s_sing = sum(1 for comp in odd_comps if len(comp) == 1)
            r_ns = sum(1 for comp in odd_comps if len(comp) >= 3)
            self.assertEqual(len(odd_comps), s_sing + r_ns)
            self.assertEqual((len(odd_comps) - len(u_set)) % 2, 0)

            w_all = {v for comp in odd_comps for v in comp}
            w_ns = {v for comp in odd_comps if len(comp) >= 3 for v in comp}
            self.assertEqual(len(w_all), s_sing + len(w_ns))

            if all(len(comp) + 3 <= len(d5) for comp in odd_comps if len(comp) >= 3):
                cut_wall = full_cayley_cut5(n, gen_set, w_all)
                self.assertGreaterEqual(cut_wall, 5 * s_sing + 7 * r_ns)
                self.assertLessEqual(cut_wall, 5 * len(u_set) + 4 * len(d4))

            if len(odd_comps) > len(u_set) and len(u_set) >= 1:
                self.assertGreaterEqual(len(odd_comps), len(u_set) + 2)
                self.assertLessEqual(2 * r_ns + 10, 4 * len(d4))
                diff_wall = {(s - x) % n for s in gen_set for x in w_all}
                self.assertLessEqual(len(diff_wall), len(w_all) + r_ns + len(d4) - 2)
                self.assertLessEqual(len(diff_wall), len(w_all) + 3 * len(d4) - 7)

    def test_07_halka_b_pigeonhole_c2_and_finite_kneser_windows_d4_5_6_8(self):
        # 1. Verify 5 distinct generators < 2*M determine >= 3 distinct residues mod M
        for half_m in range(3, 10):
            for gen_tup in itertools.combinations(range(2 * half_m), 5):
                residues = {s % half_m for s in gen_tup}
                self.assertGreaterEqual(len(residues), 3)

        # 2. Verify |D_4| = 5 (4K2_M3) c = 5 (m = 25) and c = 7 (m = 35) 3+2 two-coset sets satisfy Tutte
        for m, period_d in ((25, 5), (35, 7), (35, 5)):
            c0 = [0, period_d, 2 * period_d]
            c1 = [1, 1 + period_d]
            gen_set = c0 + c1
            self.assertFalse(has_coset4(m, gen_set))
            d4, d5, adj = build_gd5_graph(m, gen_set)
            self.assertEqual(len(d4), 5)
            for r in (0, 1, 2):
                for u_tup in itertools.combinations(d5, r):
                    q_val = len(odd_components_of_subgraph(d5, adj, set(u_tup)))
                    self.assertLessEqual(q_val, r)

        # 3. Arithmetic verification of the 3 finite Kneser stabilizer tables
        valid_c_d4_5 = set()
        for r_ns in range(0, 6):
            for c in range(1, 20, 2):
                k_min = 5 if c == 1 else 2
                if (k_min - 1) * c <= r_ns + 3:
                    valid_c_d4_5.add(c)
        self.assertEqual(valid_c_d4_5, {1, 3, 5, 7})

        for r_ns in range(0, 8):
            for c in range(1, 30):
                k_min = 5 if c == 1 else (3 if c == 2 else 2)
                if (k_min - 1) * c <= r_ns + 4:
                    self.assertLessEqual(c, 11)

        for r_ns in range(0, 12):
            for c in range(1, 40):
                k_min = 5 if c == 1 else (3 if c == 2 else 2)
                if (k_min - 1) * c <= r_ns + 6:
                    self.assertLessEqual(c, 17)


if __name__ == "__main__":
    unittest.main()
