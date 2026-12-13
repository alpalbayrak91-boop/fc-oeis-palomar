import importlib.util
import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
VERIFIER_PATH = next(
    p
    for p in (
        REPO_ROOT / "oeis_hakem" / "carbon_coi0_verify_oeis_70136_bae92e_1_faruki985310.py",
        THIS_DIR / "carbon_coi0_verify_oeis_70136_bae92e_1_faruki985310.py",
    )
    if p.exists()
)
_SPEC = importlib.util.spec_from_file_location(
    "carbon_coi0_verify_oeis_70136_bae92e_1_faruki985310", VERIFIER_PATH
)
assert _SPEC is not None and _SPEC.loader is not None
verifier = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = verifier
_SPEC.loader.exec_module(verifier)


class TestCarbonOeis70136Bae92e1(unittest.TestCase):
    def test_edge_weight_matches_explicit_graph_edges(self) -> None:
        for n in range(5, 16):
            for s in range(n):
                explicit = sum(
                    1
                    for u in range(n)
                    for v in range(u + 1, n)
                    if (u + v) % n == s
                )
                self.assertEqual(verifier.generator_edge_weight(n, s), explicit)

    def test_bruteforce_equals_apriori_orbit_n5_to_11(self) -> None:
        for n in range(5, 12):
            bf_val, _ = verifier.compute_c_plus_bruteforce(n)
            ap_val, _, _ = verifier.compute_c_plus_apriori_orbit(n)
            self.assertEqual(bf_val, ap_val)
            self.assertEqual(ap_val, verifier.CANDIDATE_36_TERMS[n - 5])

    def test_exhaustive_apriori_n12_to_26_regimes(self) -> None:
        for n in range(12, 27):
            ap_val, wit, stats = verifier.compute_c_plus_apriori_orbit(n)
            self.assertEqual(ap_val, verifier.CANDIDATE_36_TERMS[n - 5])
            self.assertEqual(verifier.subset_edge_count(n, wit), ap_val)
            if n == 12 or (n >= 10 and n % 4 == 2):
                self.assertGreaterEqual(stats["nonempty_core_gaps"], 1)
            else:
                self.assertEqual(stats["nonempty_core_gaps"], 0)

    def test_universal_theorem1_four_odd_sums_induce_4regular(self) -> None:
        for m in (4, 5, 6, 7):
            n = 2 * m
            mask = (1 << 1) | (1 << 3) | (1 << 5) | (1 << 7)
            adj = verifier.build_cayley_plus_adj(n, mask)
            self.assertTrue(verifier.has_4regular_subgraph_exact(n, adj))

    def test_all_60_witnesses_n5_to_64_valid_and_4regular_free(self) -> None:
        rows = verifier.verify_all_60_witnesses()
        self.assertEqual(len(rows), 60)
        self.assertEqual([r["c_plus"] for r in rows[:36]], verifier.CANDIDATE_36_TERMS)
        self.assertEqual([r["c_plus"] for r in rows], verifier.EXTENDED_60_TERMS)
        for row in rows:
            n = int(row["n"])
            if n == 12 or (n >= 10 and n % 4 == 2):
                self.assertEqual(row["core4_size"], n)
            else:
                self.assertEqual(row["core4_size"], 0)

    def test_erdos_585_twin_cycle_coincides_n5_to_10(self) -> None:
        for n in range(5, 11):
            best_585 = 0
            for mask in range(1 << n):
                ec = sum(
                    verifier.generator_edge_weight(n, s)
                    for s in range(n)
                    if (mask >> s) & 1
                )
                if ec <= best_585:
                    continue
                adj = verifier.build_cayley_plus_adj(n, mask)
                if not verifier.has_twin_cycles_erdos_585(n, adj):
                    best_585 = ec
            self.assertEqual(best_585, verifier.CANDIDATE_36_TERMS[n - 5])

    def test_bfile_has_60_exact_rows_with_offset_5(self) -> None:
        bfile_candidates = [
            REPO_ROOT / "oeis_hakem" / "b_OEIS_70136_BAE92E_1_n5_64_carbon_faruki985310.txt",
            THIS_DIR / "b_OEIS_70136_BAE92E_1_n5_64_carbon_faruki985310.txt",
        ]
        bfile = next((p for p in bfile_candidates if p.exists()), None)
        self.assertIsNotNone(bfile)
        data_lines = [
            line.strip()
            for line in bfile.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        ]
        self.assertEqual(len(data_lines), 60)
        self.assertEqual(data_lines[0], "5 8")
        self.assertEqual(data_lines[35], "40 79")
        self.assertEqual(data_lines[59], "64 127")


if __name__ == "__main__":
    unittest.main()
