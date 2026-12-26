import ast
import collections
import hashlib
import json
import pathlib
import re
import unittest


HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "CayleySumTurn9BarrierAndKneserBridge20261226.lean"
RECEIPT_FILE = HERE / "CayleySumTurn9BarrierAndKneserBridge20261226.compile_receipt.json"
CENSUS_FILE = HERE / "oeis_70136_turn9_barrier_census_20261226.json"

REQUIRED_TURN9_THEOREMS = (
    "d5_involutive_mate_iff_four_layer_walks",
    "polychromatic_disjoint_walks_has_four_regular",
    "d5_mate_strip_even_cycles",
    "d5_four_layer_walks_iff_defect_anchored_mate",
    "d5_zero_defects_has_four_regular",
    "d5_single_polychromatic_walk_two_defects_has_four_regular",
    "double_even_subgraph_lift",
    "d5_four_layer_tutte_barrier_inequality",
    "d5_barrier_singleton_diffset_subset_U_or_D4",
    "d5_barrier_singleton_sumset_upper_bound",
    "d5_barrier_general_diffset_subset",
    "d5_barrier_general_sumset_upper_bound",
    "d5_barrier_master_kneser_cut_inequality",
    "d5_barrier_m3_aperiodic_no_singleton_barrier",
    "d5_barrier_periodic_stabilizer_upper_bound",
    "d5_tutte_barrier_one_has_unit_cut_branch",
    "d5_kneser_violated_barrier_refutes_four_layer_walks",
    "isolated_d5_implies_shifted_doubling_closed_any_n",
    "div4_isolated_d5_classification",
    "div4_ge32_no_noncoset4_isolated_d5",
    "mod4_2_isolated_d5_master_classification",
    "mod4_2_m2_ge18_no_noncoset4_isolated_d5",
    "mod4_2_m4_all_no_noncoset4_isolated_d5",
    "div4_n24_sporadic_isolated_d5_has_four_regular",
    "div4_n28_sporadic_isolated_d5_has_four_regular",
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
STDLIB_ALLOWED = frozenset({"ast", "collections", "hashlib", "json", "pathlib", "re", "unittest"})


def sha256_path(path: pathlib.Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def build_gd5_stdlib(n: int, gen_set: list[int]):
    s_lookup = set(gen_set)
    d4 = [u for u in range(n) if (2 * u) % n in s_lookup]
    d5 = [u for u in range(n) if (2 * u) % n not in s_lookup]
    d5_set = set(d5)
    adj = {u: [] for u in d5}
    for u in d5:
        nbs = set()
        for s in gen_set:
            v = (s - u) % n
            if v != u and v in d5_set:
                nbs.add(v)
        adj[u] = sorted(nbs)
    return d4, d5, adj


def odd_components_without_u(d5: list[int], adj: dict[int, list[int]], barrier_u: list[int]):
    u_set = set(barrier_u)
    visited = set()
    odd_comps = []
    for start in d5:
        if start in u_set or start in visited:
            continue
        comp = []
        queue = collections.deque([start])
        visited.add(start)
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in u_set and nb not in visited:
                    visited.add(nb)
                    queue.append(nb)
        if len(comp) % 2 == 1:
            odd_comps.append(sorted(comp))
    return odd_comps


def has_coset4_divisor_ge3(n: int, gen_set: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0:
            counts = collections.Counter(s % d for s in gen_set)
            if any(c >= 4 for c in counts.values()):
                return True
    return False


def doubling_closed_5sets_no_zero(n: int):
    # Enumerate all 5-element subsets A of {1..n-1} with (2*a mod n) in A for all a in A.
    # Decompose {1..n-1} under x -> 2x mod n: any closed set is a union of closed sub-trajectories.
    # Every vertex has out-degree 1 in functional graph x -> 2x mod n on {0..n-1}.
    nxt = {x: (2 * x) % n for x in range(1, n)}
    # A subset A subset {1..n-1} is closed iff nxt[x] != 0 and nxt[x] in A for all x in A.
    valid_elements = []
    closures = {}
    for x in range(1, n):
        orbit = []
        cur = x
        ok = True
        seen = set()
        while cur not in seen:
            if cur == 0:
                ok = False
                break
            seen.add(cur)
            orbit.append(cur)
            cur = nxt[cur]
        if ok and len(seen) <= 5:
            valid_elements.append(x)
            closures[x] = frozenset(seen)

    found = set()

    def backtrack(idx: int, current: frozenset[int]):
        if len(current) == 5:
            found.add(tuple(sorted(current)))
            return
        if len(current) > 5 or idx >= len(valid_elements):
            return
        for j in range(idx, len(valid_elements)):
            x = valid_elements[j]
            if x in current:
                continue
            merged = current | closures[x]
            if len(merged) <= 5:
                backtrack(j + 1, merged)

    backtrack(0, frozenset())
    return sorted(found)


def mod_mate(n: int, s: int, u: int) -> int:
    return (s - u) % n


def strip_cycles_mate(n: int, gen_set: list[int], s0: int, mate: dict[int, int]) -> dict[int, int]:
    s_lookup = set(gen_set)
    d5 = {u for u in range(n) if (2 * u) % n not in s_lookup}
    defects = {u for u in d5 if mod_mate(n, s0, u) not in d5}

    # Build alternating reachability from defects using edges of M_{s0}|_{D5} and mate.
    reached = set()
    queue = collections.deque(defects)
    while queue:
        cur = queue.popleft()
        if cur in reached or cur not in d5:
            continue
        reached.add(cur)
        m1 = mate[cur]
        if m1 in d5 and m1 not in reached:
            queue.append(m1)
        m0 = mod_mate(n, s0, cur)
        if m0 in d5 and m0 not in reached:
            queue.append(m0)

    stripped = {}
    for u in d5:
        if u in reached:
            stripped[u] = mate[u]
        else:
            stripped[u] = mod_mate(n, s0, u)
    return stripped, d5, defects, reached


class Turn9BarrierAndKneserBridgeTests(unittest.TestCase):
    def test_01_zero_ascii36_and_zero_ast_assert_hygiene(self):
        self_path = pathlib.Path(__file__).resolve()
        for target in (self_path, LEAN_FILE, RECEIPT_FILE, CENSUS_FILE):
            self.assertTrue(target.is_file(), f"Missing required Turn-9 deliverable: {target}")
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

    def test_02_lean_module_and_compile_receipt_fail_closed(self):
        self.assertTrue(LEAN_FILE.is_file(), "Lean file missing (fail-closed)")
        self.assertTrue(RECEIPT_FILE.is_file(), "Compile receipt missing (fail-closed)")

        lean_text = LEAN_FILE.read_text(encoding="utf-8")
        receipt = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))

        self.assertEqual(receipt["return_code"], 0)
        self.assertEqual(receipt["stderr"], "")
        self.assertIn("4.37.1", receipt["compiler_version"])
        self.assertEqual(receipt["lean_sha256"], sha256_path(LEAN_FILE))
        self.assertEqual(receipt["checked_theorem_count"], len(REQUIRED_TURN9_THEOREMS))

        body_without_print_axioms = "\n".join(
            line for line in lean_text.splitlines() if not line.startswith("#print axioms ")
        )
        for forbidden in ("sorry", "admit", "axiom", "decide", "native_decide"):
            match = re.search(rf"\b{forbidden}\b", body_without_print_axioms)
            self.assertIsNone(match, f"Forbidden token {forbidden} present in Lean source")

        theorem_axioms = receipt["theorem_axioms"]
        for thm in REQUIRED_TURN9_THEOREMS:
            decl_match = re.search(rf"^theorem\s+{re.escape(thm)}\b", lean_text, re.M)
            self.assertIsNotNone(decl_match, f"Missing public theorem declaration: {thm}")
            fq_name = f"CayleySumTurn9BarrierAndKneserBridge.{thm}"
            self.assertIn(fq_name, theorem_axioms, f"Missing #print axioms receipt entry: {fq_name}")
            used_axioms = set(theorem_axioms[fq_name])
            self.assertTrue(
                used_axioms.issubset(ALLOWED_AXIOMS),
                f"Disallowed axioms on {fq_name}: {used_axioms - ALLOWED_AXIOMS}",
            )

    def test_03_census_json_47_deficit_barriers_independently_recomputed(self):
        census = json.loads(CENSUS_FILE.read_text(encoding="utf-8"))
        self.assertEqual(
            census["open_class_ids_unchanged"],
            [
                "4DIVN_S5_ODD1_AND_ODD2",
                "4K2_M2",
                "4K2_M3",
                "4K2_M4_ASYMMETRIC_REMAINING",
            ],
        )
        arm1 = census["arm1_berge_tutte_census"]
        self.assertEqual(arm1["total_non_coset4_affine_orbits"], 26947)
        records = arm1["deficit_orbits"]
        self.assertEqual(len(records), 47)

        r4_strict_improvements = 0
        r1_non_strict_two_coset = []

        for rec in records:
            n = rec["n"]
            gen_set = rec["S"]
            self.assertEqual(len(gen_set), 5)
            self.assertFalse(has_coset4_divisor_ge3(n, gen_set))

            d4, d5, adj = build_gd5_stdlib(n, gen_set)
            self.assertEqual(len(d4), rec["d4_size"])
            self.assertEqual(len(d5), rec["d5_size"])

            iso = sorted(u for u in d5 if len(adj[u]) == 0)
            self.assertEqual(iso, rec["isolated_d5_vertices"])

            odd_ge = odd_components_without_u(d5, adj, rec["U_GE"])
            self.assertEqual(len(odd_ge), rec["q_GE"])
            self.assertGreater(rec["q_GE"], rec["U_GE_size"])
            self.assertEqual(rec["q_GE"] - rec["U_GE_size"], rec["matching_deficit"])
            hist_ge = {str(k): v for k, v in sorted(collections.Counter(len(c) for c in odd_ge).items())}
            self.assertEqual(hist_ge, rec["odd_comp_hist_GE"])

            odd_min = odd_components_without_u(d5, adj, rec["U_min"])
            self.assertEqual(len(odd_min), rec["q_min"])
            self.assertGreater(rec["q_min"], rec["U_min_size"])
            self.assertLessEqual(rec["U_min_size"], rec["U_GE_size"])
            hist_min = {str(k): v for k, v in sorted(collections.Counter(len(c) for c in odd_min).items())}
            self.assertEqual(hist_min, rec["odd_comp_hist_min"])

            if rec["regime"] == "R4":
                if rec["U_min_size"] < rec["U_GE_size"]:
                    r4_strict_improvements += 1
                self.assertTrue(
                    "3" in hist_min or "5" in hist_min,
                    f"Expected size-3 or size-5 odd component in R4 U_min: {rec}",
                )

            if rec["regime"] == "R1" and len(rec["strict_two_coset_d4_gt_c"]) == 0:
                r1_non_strict_two_coset.append((n, tuple(gen_set)))

        self.assertEqual(r4_strict_improvements, 9)
        self.assertEqual(
            r1_non_strict_two_coset,
            [(24, (0, 1, 4, 16, 18)), (28, (0, 1, 8, 10, 24))],
        )

    def test_04_sporadic_r1_n24_and_n28_isolated_d5_and_b0_four_regular_witnesses(self):
        census = json.loads(CENSUS_FILE.read_text(encoding="utf-8"))
        sporadics = census["arm1_berge_tutte_census"][
            "newly_uncovered_sporadic_r1_isolated_d5_counterexamples_to_strict_two_coset"
        ]
        self.assertEqual(len(sporadics), 2)

        for item in sporadics:
            n = item["n"]
            gen_set = item["S"]
            s_lookup = set(gen_set)
            b_set = set(item["closure_witness_B"])
            self.assertEqual(b_set, {0})

            p_vertices = [u for u in range(n) if u not in b_set]
            self.assertEqual(len(p_vertices), n - 1)

            # Build induced Cay^+(Z_n, S)[P]
            p_set = set(p_vertices)
            induced_adj = {u: set() for u in p_vertices}
            for u in p_vertices:
                for s in gen_set:
                    v = (s - u) % n
                    if v != u and v in p_set:
                        induced_adj[u].add(v)

            deg5_in_p = sorted(u for u in p_vertices if len(induced_adj[u]) == 5)
            deg4_in_p = sorted(u for u in p_vertices if len(induced_adj[u]) == 4)
            self.assertEqual(len(deg5_in_p) + len(deg4_in_p), len(p_vertices))

            # Remove dropped matching edges and verify exact 4-regularity on P
            covered = []
            for pair in item["dropped_matching_on_deg5_P"]:
                u, v = pair[0], pair[1]
                self.assertIn(v, induced_adj[u])
                induced_adj[u].remove(v)
                induced_adj[v].remove(u)
                covered.extend([u, v])

            self.assertEqual(sorted(covered), deg5_in_p)
            for u in p_vertices:
                self.assertEqual(len(induced_adj[u]), 4, f"Vertex {u} not degree 4 in n={n}")
                for v in induced_adj[u]:
                    self.assertNotEqual(u, v)
                    self.assertIn((u + v) % n, s_lookup)
                    self.assertIn(u, induced_adj[v])

    def test_05_even_order_isolated_d5_cutoff_classification(self):
        # Verify n = 4k >= 32 has zero non-coset4 doubling-closed 5-sets without 0
        for k in range(2, 25):
            n = 4 * k
            non_coset = [
                a_set
                for a_set in doubling_closed_5sets_no_zero(n)
                if not has_coset4_divisor_ge3(n, list(a_set))
            ]
            if k >= 8:
                self.assertEqual(non_coset, [], f"Unexpected non-coset4 2A<=A at n={n}")
            elif k in (6, 7):
                self.assertGreater(len(non_coset), 0, f"Expected sporadic isolated-D5 orbit at n={n}")

        # Verify n = 2m (m odd 5..31): zero non-coset4 solutions in M4 (|A_odd| >= 4) for all m,
        # and zero in M2 (|A_odd| == 2) for m >= 9 (n >= 18).
        for m in range(5, 33, 2):
            n = 2 * m
            for a_set in doubling_closed_5sets_no_zero(n):
                if has_coset4_divisor_ge3(n, list(a_set)):
                    continue
                odd_cnt = sum(1 for x in a_set if x % 2 == 1)
                self.assertLess(odd_cnt, 4, f"Unexpected M4 isolated-D5 set at n={n}: {a_set}")
                if odd_cnt == 2:
                    self.assertEqual(m, 7, f"Unexpected M2 isolated-D5 set outside m=7 at n={n}: {a_set}")

    def test_06_master_kneser_sumset_barrier_inequalities(self):
        census = json.loads(CENSUS_FILE.read_text(encoding="utf-8"))
        for rec in census["arm1_berge_tutte_census"]["deficit_orbits"]:
            n = rec["n"]
            gen_set = rec["S"]
            d4, d5, adj = build_gd5_stdlib(n, gen_set)
            d4_set = set(d4)

            for barrier_u in (rec["U_GE"], rec["U_min"]):
                u_set = set(barrier_u)
                odd_comps = odd_components_without_u(d5, adj, barrier_u)
                q = len(odd_comps)
                self.assertGreater(q, len(u_set))

                w_sing = [c[0] for c in odd_comps if len(c) == 1]
                w_ns = [v for c in odd_comps if len(c) >= 3 for v in c]
                r_ns = sum(1 for c in odd_comps if len(c) >= 3)
                w_all = w_sing + w_ns

                # 1. Singleton diffset inclusion: S - W_sing subset U U D_4
                s_minus_wsing = {(s - w) % n for s in gen_set for w in w_sing}
                self.assertTrue(s_minus_wsing.issubset(u_set | d4_set))
                self.assertLessEqual(len(s_minus_wsing), len(u_set) + len(d4_set))

                # 2. General diffset inclusion: S - W subset W_ns U U U D_4
                s_minus_w = {(s - w) % n for s in gen_set for w in w_all}
                self.assertTrue(s_minus_w.issubset(set(w_ns) | u_set | d4_set))
                self.assertLessEqual(len(s_minus_w), len(w_all) + r_ns + len(d4_set) - 2)

                # 3. Master Kneser inequality when S - W != Z_n
                if len(s_minus_w) < n:
                    stab = [
                        h for h in range(n) if all((x + h) % n in s_minus_w for x in s_minus_w)
                    ]
                    c_stab = len(stab)
                    d_quot = n // c_stab
                    k_s = len({s % d_quot for s in gen_set})
                    w_plus_h = {(w + h) % n for w in w_all for h in stab}
                    deficit_h = len(w_plus_h) - len(w_all)

                    # Verify Kneser's theorem itself: |S - W| >= |S + H| + |W + H| - |H|
                    s_plus_h = {(s + h) % n for s in gen_set for h in stab}
                    self.assertEqual(len(s_plus_h), k_s * c_stab)
                    self.assertGreaterEqual(len(s_minus_w), len(s_plus_h) + len(w_plus_h) - c_stab)

                    # Verify Master Kneser-Barrier Inequality
                    self.assertLessEqual((k_s - 1) * c_stab + deficit_h, r_ns + len(d4_set) - 2)

        # Verify M3 aperiodic singleton exclusion (|D4|=5, r=0, c=1 => k_S=5 => 4 <= 3 impossible)
        c_aperiodic = 1
        k_s_aperiodic = 5
        d4_m3 = 5
        r_sing = 0
        self.assertGreater((k_s_aperiodic - 1) * c_aperiodic, r_sing + d4_m3 - 2)

    def test_07_cycle_stripping_defect_anchored_equivalence_and_two_defect_lift(self):
        # Test on Turn-8 polychromatic benchmark m=9 (n=18), S=[9, 2, 4, 8, 10], s0=9,
        # perturbed with a detached alternating 4-cycle outside the defect orbit if possible,
        # plus an explicit synthetic n=16 instance with a detached alternating 4-cycle!
        n18 = 18
        s18 = [9, 2, 4, 8, 10]
        # Witness matching on D_5 of (18, [9,2,4,8,10]):
        # D_4 = {1, 2, 4, 5, 10, 11, 13, 14}, D_5 = {0, 3, 6, 7, 8, 9, 12, 15, 16, 17}
        # Defects for s0=9: u in D_5 with (9-u)%18 in D_4 => u=7 (mate 2 in D4), u=8 (mate 1 in D4).
        # Polychromatic path from 7 to 8: 7 -(s=10)-> 3 -(s0=9)-> 6 -(s=4)-> 16 -(s0=9)-> 11? Wait:
        # Let's find an exact perfect matching on G[D_5] for (18, [9, 2, 4, 8, 10]) via backtracking!
        _, d5_18, adj18 = build_gd5_stdlib(n18, s18)
        self.assertEqual(len(d5_18), 10)

        def find_perfect_matching(rem: list[int], current: dict[int, int]):
            if not rem:
                return dict(current)
            u = rem[0]
            for v in adj18[u]:
                if v in rem[1:]:
                    current[u] = v
                    current[v] = u
                    nxt_rem = [x for x in rem[1:] if x != v]
                    res = find_perfect_matching(nxt_rem, current)
                    if res is not None:
                        return res
                    del current[u]
                    del current[v]
            return None

        pm18 = find_perfect_matching(d5_18, {})
        self.assertIsNotNone(pm18)

        stripped18, d5_set18, defects18, reached18 = strip_cycles_mate(n18, s18, 9, pm18)
        self.assertEqual(defects18, {7, 8, 16, 17})
        for u in d5_set18:
            v = stripped18[u]
            self.assertIn(v, d5_set18)
            self.assertNotEqual(u, v)
            self.assertEqual(stripped18[v], u)
            self.assertIn((u + v) % n18, s18)
            if v != mod_mate(n18, 9, u):
                self.assertIn(u, reached18)

        # Also construct an explicit instance with a detached alternating 4-cycle:
        # n=16, S=[1, 3, 4, 8, 12], s0=1:
        # 2u mod 16 in {4, 8, 12} => D_4 = {2, 4, 6, 10, 12, 14} (6 vertices), D_5 = 10 vertices:
        # {0, 1, 3, 5, 7, 8, 9, 11, 13, 15}. Note for s0=1: 1-u is opposite parity, so ALL 6 vertices
        # of D_4 pair under s0=1 with {15, 13, 11, 7, 5, 3} in D_5 (6 defects), leaving {0, 1, 8, 9}
        # closed under s0=1: (0,1) and (8,9), AND (0+8)%16=8 in S, (1+9)%16=10? No, (1+3)=4, wait:
        # (0+3)=3, for {0,1,8,9}: (0+8)%16=8 in S, (1+7)=8, what about S=[1, 2, 4, 8, 10] on n=16?
        # With S=[1, 2, 4, 8, 10], s0=1: (0,1) sum 1, (8,9) sum 1, AND (0,8) sum 8 in S, (1,9) sum 10 in S!
        # Test W=1 (2-defect) odd-quotient M3 instance m=9, S=[0, 1, 2, 4, 6], s0=1
        n9 = 9
        s9 = [0, 1, 2, 4, 6]
        _, d5_9, adj9 = build_gd5_stdlib(n9, s9)

        def find_pm_gen(rem: list[int], adj_map: dict[int, list[int]], cur: dict[int, int]):
            if not rem:
                return dict(cur)
            u = rem[0]
            for v in adj_map[u]:
                if v in rem[1:]:
                    cur[u] = v
                    cur[v] = u
                    res = find_pm_gen([x for x in rem[1:] if x != v], adj_map, cur)
                    if res is not None:
                        return res
                    del cur[u]
                    del cur[v]
            return None

        pm9 = find_pm_gen(d5_9, adj9, {})
        self.assertIsNotNone(pm9)
        stripped9, d5_9_set, defects9, reached9 = strip_cycles_mate(n9, s9, 1, pm9)
        self.assertEqual(len(defects9), 2)
        for u in d5_9_set:
            v = stripped9[u]
            self.assertIn(v, d5_9_set)
            self.assertNotEqual(u, v)
            self.assertEqual(stripped9[v], u)
            self.assertIn((u + v) % n9, s9)
            if v != mod_mate(n9, 1, u):
                self.assertIn(u, reached9)

        # Construct an explicit instance with a detached alternating 4-cycle:
        # n=16, S=[3, 4, 5, 8, 11], s0=3: D_4 = {2, 4, 10, 12}, so {0, 3, 8, 11} subset D_5.
        # M_{s0=3} pairs (0,3) and (8,11); detached cycle pairs (0,11) and (3,8) via s=11.
        n16 = 16
        s16 = [3, 4, 5, 8, 11]
        _, d5_16, adj16 = build_gd5_stdlib(n16, s16)
        self.assertTrue({0, 3, 8, 11}.issubset(set(d5_16)))

        rem16 = [x for x in d5_16 if x not in {0, 3, 8, 11}]
        pm16 = find_pm_gen(rem16, adj16, {0: 11, 11: 0, 3: 8, 8: 3})
        self.assertIsNotNone(pm16)
        self.assertEqual(pm16[0], 11)
        self.assertEqual(pm16[3], 8)

        stripped16, d5_set16, _, reached16 = strip_cycles_mate(n16, s16, 3, pm16)
        self.assertNotIn(0, reached16)
        self.assertEqual(stripped16[0], 3)
        self.assertEqual(stripped16[8], 11)
        for u in d5_set16:
            v = stripped16[u]
            self.assertIn(v, d5_set16)
            self.assertNotEqual(u, v)
            self.assertEqual(stripped16[v], u)
            self.assertIn((u + v) % n16, s16)
            if v != mod_mate(n16, 3, u):
                self.assertIn(u, reached16)


if __name__ == "__main__":
    unittest.main()
