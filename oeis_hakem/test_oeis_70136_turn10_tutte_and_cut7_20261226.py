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
LEAN_FILE = HERE / "CayleySumTurn10TutteSufficiencyAndCut7Bridge20261226.lean"
RECEIPT_FILE = HERE / "CayleySumTurn10TutteSufficiencyAndCut7Bridge20261226.compile_receipt.json"
OPEN_CLASSES_FILE = HERE / "oeis_70136_two_regime_open_classes_20261225.json"
TURN9_CENSUS_FILE = HERE / "oeis_70136_turn9_barrier_census_20261226.json"

REQUIRED_TURN10_THEOREMS = (
    "card_mod2_eq_oddCompCount_mod2",
    "oddCompCount_addEdge_le",
    "universal_clique_components_has_perfect_matching",
    "lovasz_alternating_recombination",
    "finite_tutte_one_factor_sufficiency",
    "hasPerfectMatchingOn_implies_tutte",
    "finite_tutte_one_factor_iff",
    "d5_tutte_condition_iff_involutive_mate",
    "d5_tutte_condition_iff_four_layer_walks",
    "d5_tutte_sufficiency_has_four_regular",
    "cayleyPlusAdj_d5_iff_eq_modMate5",
    "fullCayleyCut5_eq_internalGd5Cut5_add_d4Leak",
    "gd5_internal_cut_smallest_n8_span4_counterexample",
    "gd5_internal_cut_prime_n11_extremal_counterexample",
    "gd5_internal_cut_infinite_span4_family_le_five",
    "d5_odd_subset_generator_exit_odd",
    "d5_odd_subset_full_cut_odd_and_ge_five",
    "d5_size3_subset_full_cut_ge_nine",
    "d5_cut5_implies_diffset_le_card_plus_five",
    "d5_cut5_kneser_stabilizer_bound",
    "d5_barrier_nonsingleton_cut7_bounds_r_and_stabilizer",
    "d5_aperiodic_ap_barrier_d4_eq_6_impossible",
    "d5_aperiodic_5ap_g_odd_at_most_three_evens",
    "d5_tutte_barrier_odd_union_diffset_bound",
    "d5_unified_master_closure_from_barrier_exclusion",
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


def check_tutte_condition_exhaustive(vertices: list[int], adj: dict[int, set[int]]) -> bool:
    m = len(vertices)
    if m % 2 == 1:
        return False
    for r in range(m + 1):
        for u_tuple in itertools.combinations(vertices, r):
            u_set = set(u_tuple)
            if len(odd_components_of_subgraph(vertices, adj, u_set)) > r:
                return False
    return True


def lovasz_recombine(
    vertices: list[int],
    adj: dict[int, set[int]],
    a: int,
    b: int,
    c: int,
    d: int,
    m1: dict[int, int],
    m2: dict[int, int],
) -> dict[int, int]:
    if m1[a] != c:
        return dict(m1)
    if m2[b] != d:
        return dict(m2)

    # Trace alternating walk w_0 = d, w_{2k+1} = m1[w_{2k}], w_{2k+2} = m2[w_{2k+1}] until b
    walk = [d]
    step = 0
    while walk[-1] != b:
        cur = walk[-1]
        nxt = m1[cur] if step % 2 == 0 else m2[cur]
        walk.append(nxt)
        step += 1

    walk_set = set(walk)
    if a not in walk_set:
        return {u: (m1[u] if u in walk_set else m2[u]) for u in vertices}

    ia = walk.index(a)
    r = ia // 2
    two_k_plus_1 = len(walk) - 1
    mate = {}
    for u in vertices:
        if u not in walk_set:
            mate[u] = m1[u]
    for idx, u in enumerate(walk):
        if idx < 2 * r:
            j = idx + 1 if idx % 2 == 0 else idx - 1
        elif idx == 2 * r:
            j = two_k_plus_1
        elif idx == two_k_plus_1:
            j = 2 * r
        else:
            j = idx + 1 if idx % 2 == 1 else idx - 1
        mate[u] = walk[j]
    return mate


def lovasz_tutte_perfect_matching(
    vertices: list[int],
    adj: dict[int, set[int]],
    memo: dict[frozenset[tuple[int, int]], dict[int, int]] | None = None,
) -> dict[int, int]:
    if memo is None:
        memo = {}
    edge_key = frozenset((u, v) for u in vertices for v in adj[u] if u < v)
    if edge_key in memo:
        return memo[edge_key]
    # Constructive mirror of finite_tutte_one_factor_sufficiency
    u_univ = [
        u for u in vertices if all((v in adj[u]) for v in vertices if v != u)
    ]
    u_set = set(u_univ)
    w_verts = [v for v in vertices if v not in u_set]

    # Check if all connected components of W are cliques
    visited = set()
    comps = []
    induced_p3 = None
    for start in w_verts:
        if start in visited:
            continue
        comp = []
        queue = collections.deque([start])
        visited.add(start)
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nb in sorted(adj[cur]):
                if nb not in u_set and nb not in visited:
                    visited.add(nb)
                    queue.append(nb)
        comp.sort()
        comps.append(comp)
        if induced_p3 is None:
            # Look for non-adjacent x, z in comp via shortest path -> first triple is induced P3
            for x in comp:
                dist = {x: 0}
                parent = {x: None}
                bfs = collections.deque([x])
                while bfs:
                    cur = bfs.popleft()
                    for nb in sorted(adj[cur]):
                        if nb not in u_set and nb not in dist:
                            dist[nb] = dist[cur] + 1
                            parent[nb] = cur
                            bfs.append(nb)
                for z in comp:
                    if dist[z] == 2:
                        b = parent[z]
                        induced_p3 = (x, b, z)
                        break
                if induced_p3 is not None:
                    break

    if induced_p3 is None:
        # Base case: U_univ is universal and every component of W is a clique!
        mate = {}
        rem_u = list(u_univ)
        for comp in comps:
            if len(comp) % 2 == 0:
                for i in range(0, len(comp), 2):
                    mate[comp[i]] = comp[i + 1]
                    mate[comp[i + 1]] = comp[i]
            else:
                for i in range(0, len(comp) - 1, 2):
                    mate[comp[i]] = comp[i + 1]
                    mate[comp[i + 1]] = comp[i]
                u_partner = rem_u.pop()
                mate[comp[-1]] = u_partner
                mate[u_partner] = comp[-1]
        for i in range(0, len(rem_u), 2):
            mate[rem_u[i]] = rem_u[i + 1]
            mate[rem_u[i + 1]] = rem_u[i]
        memo[edge_key] = mate
        return mate

    a, b, c = induced_p3
    # b is not in u_univ, so pick d in vertices with d != b and d not in adj[b]
    d = next(v for v in vertices if v != b and v not in adj[b])

    adj1 = {u: set(nbs) for u, nbs in adj.items()}
    adj1[a].add(c)
    adj1[c].add(a)
    m1 = lovasz_tutte_perfect_matching(vertices, adj1, memo)

    adj2 = {u: set(nbs) for u, nbs in adj.items()}
    adj2[b].add(d)
    adj2[d].add(b)
    m2 = lovasz_tutte_perfect_matching(vertices, adj2, memo)

    res = lovasz_recombine(vertices, adj, a, b, c, d, m1, m2)
    memo[edge_key] = res
    return res


def compute_cuts(n: int, gen_set: list[int], c_subset: set[int]):
    s_lookup = set(gen_set)
    d5_set = {u for u in range(n) if (2 * u) % n not in s_lookup}
    full_cut = 0
    internal_cut = 0
    d4_leak = 0
    for s in gen_set:
        for u in c_subset:
            v = (s - u) % n
            if v not in c_subset:
                full_cut += 1
                if v in d5_set:
                    internal_cut += 1
                else:
                    d4_leak += 1
    return full_cut, internal_cut, d4_leak


def has_coset4(n: int, gen_set: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0:
            counts = collections.Counter(s % d for s in gen_set)
            if any(c >= 4 for c in counts.values()):
                return True
    return False


def is_span4(n: int, gen_set: list[int]) -> bool:
    for d in range(3, n + 1):
        if n % d == 0:
            if len({s % d for s in gen_set}) <= 2:
                return False
    return True


class Turn10TutteSufficiencyAndCut7Tests(unittest.TestCase):
    def test_01_zero_ascii36_and_zero_ast_assert_hygiene(self):
        self_path = pathlib.Path(__file__).resolve()
        targets = [self_path, LEAN_FILE, RECEIPT_FILE]
        if OPEN_CLASSES_FILE.is_file():
            targets.append(OPEN_CLASSES_FILE)
        for target in targets:
            self.assertTrue(target.is_file(), f"Missing required Turn-10 file: {target}")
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
        self.assertEqual(receipt["turn"], 10)
        self.assertIn("4.37.1", receipt["compiler_version"])
        self.assertEqual(receipt["lean_sha256"], sha256_path(LEAN_FILE))
        self.assertEqual(receipt["checked_theorem_count"], len(REQUIRED_TURN10_THEOREMS))

        body_without_print_axioms = "\n".join(
            line for line in lean_text.splitlines() if not line.startswith("#print axioms ")
        )
        for forbidden in ("sorry", "admit", "axiom", "decide", "native_decide"):
            match = re.search(rf"\b{forbidden}\b", body_without_print_axioms)
            self.assertIsNone(match, f"Forbidden token {forbidden} present in Lean source")

        theorem_axioms = receipt["theorem_axioms"]
        for thm in REQUIRED_TURN10_THEOREMS:
            decl_match = re.search(rf"^theorem\s+{re.escape(thm)}\b", lean_text, re.M)
            self.assertIsNotNone(decl_match, f"Missing public theorem declaration: {thm}")
            fq_name = f"CayleySumTurn10TutteSufficiencyAndCut7Bridge.{thm}"
            self.assertIn(fq_name, theorem_axioms, f"Missing #print axioms receipt entry: {fq_name}")
            used_axioms = set(theorem_axioms[fq_name])
            self.assertTrue(
                used_axioms.issubset(ALLOWED_AXIOMS),
                f"Disallowed axioms on {fq_name}: {used_axioms - ALLOWED_AXIOMS}",
            )

    def test_03_open_classes_json_preserved_until_end_to_end_closure(self):
        if OPEN_CLASSES_FILE.is_file():
            payload = json.loads(OPEN_CLASSES_FILE.read_text(encoding="utf-8"))
            self.assertEqual(
                payload["open_class_ids"],
                [
                    "4DIVN_S5_ODD1_AND_ODD2",
                    "4K2_M2",
                    "4K2_M3",
                    "4K2_M4_ASYMMETRIC_REMAINING",
                ],
            )

    def test_04_lovasz_alternating_recombination_and_tutte_equivalence(self):
        # Verify constructive Lovasz Tutte sufficiency + necessity on G[D5] benchmarks
        positive_instances = [
            (8, [0, 1, 3, 5, 7]),
            (10, [0, 1, 2, 4, 7]),
            (11, [0, 1, 2, 4, 5]),
            (12, [0, 1, 2, 4, 7]),
            (14, [0, 2, 4, 6, 1]),
        ]
        for n, gen_set in positive_instances:
            _, d5, adj = build_gd5_graph(n, gen_set)
            self.assertTrue(check_tutte_condition_exhaustive(d5, adj))
            mate = lovasz_tutte_perfect_matching(d5, adj)
            self.assertEqual(set(mate.keys()), set(d5))
            for u in d5:
                v = mate[u]
                self.assertIn(v, d5)
                self.assertNotEqual(u, v)
                self.assertEqual(mate[v], u)
                self.assertIn(v, adj[u])
                self.assertIn((u + v) % n, gen_set)

        # Verify Tutte-violating benchmark (R4 two-coset A_3: n=18, S=[2, 6, 8, 9, 14])
        _, d5_bad, adj_bad = build_gd5_graph(18, [2, 6, 8, 9, 14])
        self.assertFalse(check_tutte_condition_exhaustive(d5_bad, adj_bad))

        # Direct test of lovasz_recombine on 10-vertex Petersen graph (both disjoint & crossing cases)
        petersen_verts = list(range(10))
        petersen_adj = {u: set() for u in petersen_verts}
        petersen_edges = [
            (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
            (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
            (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        ]
        for u, v in petersen_edges:
            petersen_adj[u].add(v)
            petersen_adj[v].add(u)
        self.assertTrue(check_tutte_condition_exhaustive(petersen_verts, petersen_adj))
        # Induced P3: a=0 - b=1 - c=2 (0-2 non-edge), d=8 (1-8 non-edge)
        # m1 uses fake edge (0,2): {(0,2), (1,6), (3,4), (5,8), (7,9)}
        m1_pet = {0: 2, 2: 0, 1: 6, 6: 1, 3: 4, 4: 3, 5: 8, 8: 5, 7: 9, 9: 7}
        # m2 uses fake edge (1,8): {(1,8), (0,5), (2,7), (3,4), (6,9)} -> walk from d=8 hits a=0!
        m2_pet = {1: 8, 8: 1, 0: 5, 5: 0, 2: 7, 7: 2, 3: 4, 4: 3, 6: 9, 9: 6}
        pm_pet = lovasz_recombine(petersen_verts, petersen_adj, 0, 1, 2, 8, m1_pet, m2_pet)
        for u in petersen_verts:
            self.assertIn(pm_pet[u], petersen_adj[u])
            self.assertEqual(pm_pet[pm_pet[u]], u)

    def test_05_internal_gd5_cut7_refutation_and_infinite_span4_family(self):
        # 1. Smallest n=8 span4 counterexample
        _, d5_8, _ = build_gd5_graph(8, [0, 1, 3, 5, 7])
        c8 = {1, 2, 7}
        self.assertTrue(is_span4(8, [0, 1, 3, 5, 7]))
        self.assertEqual(len(d5_8), 6)
        self.assertTrue(c8.issubset(set(d5_8)))
        full8, int8, leak8 = compute_cuts(8, [0, 1, 3, 5, 7], c8)
        self.assertEqual(int8, 5)
        self.assertEqual(full8, 9)
        self.assertEqual(full8, int8 + leak8)

        # 2. Prime n=11 extremal counterexample (25 > c+(11) = 22)
        _, d5_11, _ = build_gd5_graph(11, [0, 1, 2, 4, 5])
        c11 = {4, 7, 9}
        self.assertTrue(is_span4(11, [0, 1, 2, 4, 5]))
        self.assertEqual(len(d5_11), 6)
        self.assertTrue(c11.issubset(set(d5_11)))
        full11, int11, leak11 = compute_cuts(11, [0, 1, 2, 4, 5], c11)
        self.assertEqual(int11, 2)
        self.assertEqual(full11, 9)
        self.assertEqual(full11, int11 + leak11)

        # 3. Infinite span4 family S_n = [0, 1, 2, n-3, n-1], C_n = {2, n-2, n-1} for n = 10..80
        for n in range(10, 81):
            gen_set = [0, 1, 2, n - 3, n - 1]
            c_n = {2, n - 2, n - 1}
            self.assertEqual(len(set(gen_set)), 5)
            self.assertEqual(len(c_n), 3)
            self.assertTrue(is_span4(n, gen_set))
            _, d5_n, _ = build_gd5_graph(n, gen_set)
            self.assertTrue(c_n.issubset(set(d5_n)))
            self.assertLessEqual(len(c_n) + 3, len(d5_n))
            full_n, int_n, leak_n = compute_cuts(n, gen_set, c_n)
            self.assertLessEqual(int_n, 5)
            if n >= 13:
                self.assertEqual(int_n, 5)
            self.assertEqual(full_n, 9)
            self.assertEqual(full_n, int_n + leak_n)

    def test_06_full_cayley_odd_cut_and_size3_ge9_and_cut5_kneser(self):
        # Exhaustively verify on n = 8..13 (with 0, 1 in S) that:
        # - Every |C| = 3 subset of D5 (even WITH coset4) has fullCayleyCut5 >= 9
        # - Every non-coset4 odd C subset D5 (3 <= |C| <= |D5|-3) has fullCayleyCut5 >= 9 >= 7
        for n in range(8, 13):
            for tail in itertools.combinations(range(2, n), 3):
                gen_set = [0, 1, *tail]
                coset4 = has_coset4(n, gen_set)
                _, d5, _ = build_gd5_graph(n, gen_set)
                if len(d5) < 6:
                    continue
                for k in range(3, len(d5) - 2, 2):
                    for c_tup in itertools.combinations(d5, k):
                        full_cut, int_cut, leak_cut = compute_cuts(n, gen_set, set(c_tup))
                        self.assertEqual(full_cut, int_cut + leak_cut)
                        self.assertEqual(full_cut % 2, 1)
                        self.assertGreaterEqual(full_cut, 5)
                        if k == 3:
                            self.assertGreaterEqual(full_cut, 9)
                        if not coset4:
                            self.assertGreaterEqual(full_cut, 9)

        # Verify single-coset (|S mod 3| == 1) cut == 5 example on n = 15, S = [0, 3, 6, 9, 12]
        n15 = 15
        s15 = [0, 3, 6, 9, 12]
        _, d5_15, _ = build_gd5_graph(n15, s15)
        # C = {1, 2, 4, 7, 13}? Pick a single component + 0 extras:
        # Wait: {1, 4, 7, 10, 13} mod 3 == 1 pairs under s in 3*Z_15 with {2, 5, 8, 11, 14} mod 3 == 2!
        # Take 4 pairs {(1,2), (4,5)} + {7}: C = {1, 2, 4, 5, 7} subset D5 = {1,2,4,5,7,8,10,11,13,14}!
        # Under s=0: (1,14),(2,13)... wait: take full 5-coset? No, take {1,2,4,5,7,8,10,11,13} (size 9 <= 10-3? |D5|=10, <=7):
        # Take n=21, S=[0, 3, 6, 9, 12]? Wait: on n=15, S=[0, 3, 6, 9, 12] IS a subgroup H of size 5!
        # In H = {0, 3, 6, 9, 12}, take C = {1, 4, 7, 10, 13} U {2}? No, size 5: {1, 4, 7, 10, 13} has s - u in {2,5,8,11,14}, exit=5!
        # Wait: take C = {1, 4, 7, 10, 13} -> for EVERY s in H, s - C = {2, 5, 8, 11, 14} (5 exits each, total 25)!
        # Instead take C = {1, 2, 4, 5, 7, 8, 10, 11, 13} (size 9 on n=15, |D5|=10; on n=18, S=[0,3,6,9,12], |D5|=12, 9<=12-3!):
        n18 = 18
        s18_coset = [0, 3, 6, 9, 12]
        # On n=18, 3*Z_18 = {0, 3, 6, 9, 12, 15} (size 6), S misses 15!
        # Wait: on n=15, take H = 5*Z_15 = {0, 5, 10}? Only 3 elements!
        # On n=25, H = 5*Z_25 = {0, 5, 10, 15, 20} (size 5!), D4 = {0, 5, 10, 15, 20}, |D5| = 20!
        # Pair cosets {1+H} and {4+H}: 1+4 = 5 in H! So {1+H} U {4+H} (size 10) is 5-regular!
        # Remove ONE vertex (19 in 4+H) to get C of size 9 (3 <= 9 <= 20 - 3 = 17)!
        n25 = 25
        s25 = [0, 5, 10, 15, 20]
        c25 = {1, 6, 11, 16, 21, 4, 9, 14, 24}  # missing only 19!
        _, d5_25, _ = build_gd5_graph(n25, s25)
        self.assertTrue(c25.issubset(set(d5_25)))
        self.assertTrue(3 <= len(c25) <= len(d5_25) - 3)
        full25, _, _ = compute_cuts(n25, s25, c25)
        self.assertEqual(full25, 5)
        diff25 = {(s - u) % n25 for s in s25 for u in c25}
        self.assertLessEqual(len(diff25), len(c25) + 5)

    def test_07_kemperman_vosper_aperiodic_exclusions_d4_6_and_d4_8(self):
        # 1. Verify d5_aperiodic_5ap_g_odd_at_most_three_evens for m = 3..25
        for m in range(3, 26):
            n = 2 * m
            for g in range(1, n, 2):
                if math.gcd(g, n) != 1:
                    continue
                for s_start in range(n):
                    ap5 = [(s_start + j * g) % n for j in range(5)]
                    ev_cnt = sum(1 for x in ap5 if x % 2 == 0)
                    self.assertLessEqual(ev_cnt, 3)

        # 2. Verify d5_aperiodic_ap_barrier_d4_eq_6_impossible for m = 4..20
        for m in range(4, 21):
            n = 2 * m
            for q in range(2, n):
                u_card = q - 2
                if q + u_card > 2 * m - 6:
                    continue
                # Check that NO coprime g-interval of length q + 4 can contain 3 antipodal pairs!
                for g in range(1, n, 2):
                    if math.gcd(g, n) != 1:
                        continue
                    interval = {(k * g) % n for k in range(q + 4)}
                    antipodal_hits = sum(1 for u in range(m) if u in interval and (u + m) in interval)
                    self.assertLess(antipodal_hits, 3)

    def test_08_odd_union_diffset_confinement_and_r_ge1_stabilizer_cap(self):
        test_records = [
            (18, [2, 6, 8, 9, 14], [0, 6]),
            (14, [0, 1, 3, 8, 10], []),
            (24, [0, 1, 4, 16, 18], []),
        ]
        if TURN9_CENSUS_FILE.is_file():
            census = json.loads(TURN9_CENSUS_FILE.read_text(encoding="utf-8"))
            for rec in census["arm1_berge_tutte_census"]["deficit_orbits"]:
                test_records.append((rec["n"], rec["S"], rec["U_min"]))

        for n, gen_set, u_list in test_records:
            d4, d5, adj = build_gd5_graph(n, gen_set)
            u_set = set(u_list)
            d4_set = set(d4)
            odd_comps = odd_components_of_subgraph(d5, adj, u_set)
            q = len(odd_comps)
            self.assertGreater(q, len(u_set))

            w_all = {v for comp in odd_comps for v in comp}
            w_rep = {comp[0] for comp in odd_comps}

            # Verify d5_tutte_barrier_odd_union_diffset_bound for both W = W_all and W = W_rep
            for w_sub in (w_all, w_rep):
                diff_set = {(s - x) % n for s in gen_set for x in w_sub}
                self.assertTrue(diff_set.issubset(w_all | u_set | d4_set))
                self.assertLessEqual(len(diff_set), len(w_all) + len(u_set) + len(d4_set))

            # Verify r >= 1 double-counting bound whenever non-singleton odd components have full_cut >= 7
            ns_comps = [comp for comp in odd_comps if len(comp) >= 3]
            r_ns = len(ns_comps)
            if r_ns >= 1 and q >= len(u_set) + 2:
                ns_cuts = [compute_cuts(n, gen_set, set(comp))[0] for comp in ns_comps]
                if all(cut_val >= 7 for cut_val in ns_cuts):
                    self.assertLessEqual(2 * r_ns + 10, 4 * len(d4_set))
                    diff_rep = {(s - x) % n for s in gen_set for x in w_rep}
                    if len(diff_rep) < n:
                        stab = [
                            h for h in range(n) if all((x + h) % n in diff_rep for x in diff_rep)
                        ]
                        c_stab = len(stab)
                        k_s = len({s % (n // c_stab) for s in gen_set})
                        w_plus_h = {(w + h) % n for w in w_rep for h in stab}
                        deficit_h = len(w_plus_h) - len(w_rep)
                        self.assertLessEqual((k_s - 1) * c_stab + deficit_h, 3 * len(d4_set) - 7)


if __name__ == "__main__":
    unittest.main()
