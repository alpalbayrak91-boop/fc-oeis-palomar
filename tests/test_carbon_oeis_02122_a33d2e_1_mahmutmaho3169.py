"""Unit tests for clean-room Carbon COI=0 OEIS-02122-A33D2E-1 referee & KONU-4 solver."""

from __future__ import annotations

from decimal import Decimal
from pathlib import Path
import unittest

from oeis_hakem.carbon_coi0_verify_oeis_02122_a33d2e_1_mahmutmaho3169 import (
    CLAIMED_OEIS_02122_N1_17,
    CPP_VERIFIED_N1_19,
    OEIS_A000014_N1_17,
    OEIS_A000055_N1_19,
    OEIS_A000081_N1_15,
    compute_ogf_sequences,
    enumerate_and_verify_brute_force,
    solve_asymptotic_growth_constant,
)


class TestCarbonOeis02122Verifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.seqs = compute_ogf_sequences(100)
        cls.bf = enumerate_and_verify_brute_force(max_free_n=13, max_rooted_n=11)

    def test_01_claimed_n1_to_17_exact_match(self) -> None:
        self.assertEqual(tuple(self.seqs["T"][1:18]), CLAIMED_OEIS_02122_N1_17)

    def test_02_cpp_verified_n1_to_19_exact_match(self) -> None:
        self.assertEqual(tuple(self.seqs["T"][1:20]), CPP_VERIFIED_N1_19)

    def test_03_brute_force_vs_ogf_all_four_sequences(self) -> None:
        self.assertEqual(self.bf["T"][1:14], self.seqs["T"][1:14])
        self.assertEqual(self.bf["A"][1:12], self.seqs["A"][1:12])
        self.assertEqual(self.bf["B"][1:12], self.seqs["B"][1:12])
        self.assertEqual(self.bf["T_rooted"][1:12], self.seqs["T_rooted"][1:12])

    def test_04_tree_enumeration_bijections_a000055_and_a000081(self) -> None:
        self.assertEqual(tuple(self.bf["free_total"][1:14]), OEIS_A000055_N1_19[:13])
        self.assertEqual(tuple(self.bf["rooted_total"][1:12]), OEIS_A000081_N1_15[:11])

    def test_05_series_reduced_trees_a000014_subset_theorem(self) -> None:
        self.assertEqual(tuple(self.bf["series_reduced"][1:14]), OEIS_A000014_N1_17[:13])
        for n in range(1, 18):
            self.assertGreaterEqual(self.seqs["T"][n], OEIS_A000014_N1_17[n - 1])
            self.assertLessEqual(self.seqs["T"][n], OEIS_A000055_N1_19[n - 1])

    def test_06_companion_sequences_n1_to_10(self) -> None:
        self.assertEqual(self.seqs["A"][1:11], [1, 0, 1, 1, 3, 4, 12, 19, 52, 95])
        self.assertEqual(self.seqs["B"][1:11], [0, 1, 0, 2, 1, 7, 6, 28, 34, 125])
        self.assertEqual(self.seqs["T_rooted"][1:11], [1, 1, 2, 2, 6, 8, 23, 37, 99, 181])

    def test_07_asymptotic_growth_constant_jacobian_vs_empirical(self) -> None:
        asym = solve_asymptotic_growth_constant(100)
        gamma = Decimal(asym["gamma"])
        rho = Decimal(asym["rho"])
        self.assertAlmostEqual(float(gamma * rho), 1.0, places=14)
        self.assertTrue(asym["gamma"].startswith("2.594280471120203678"))
        # Empirical n^(5/2)-corrected ratio at n=100 lies strictly below Otter's 2.955765 and near 2.594
        r100 = (Decimal(self.seqs["T"][100]) / Decimal(self.seqs["T"][99])) * (
            (Decimal(100) / Decimal(99)) ** Decimal("2.5")
        )
        self.assertLess(abs(float(r100 - gamma)), 1e-3)

    def test_08_on_disk_bfile_and_lean_formalization(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        bfile = repo_root / "oeis_hakem" / "b_OEIS_02122_A33D2E_1_n1_100_carbon_mahmutmaho3169.txt"
        lean_file = repo_root / "oeis_hakem" / "TreeLeaf2BootstrapPercolationCarbon.lean"
        self.assertTrue(bfile.is_file())
        self.assertTrue(lean_file.is_file())

        rows = [
            line.strip()
            for line in bfile.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("#")
        ]
        self.assertEqual(len(rows), 100)
        for idx, row in enumerate(rows, start=1):
            parts = row.split()
            self.assertEqual(int(parts[0]), idx)
            self.assertEqual(int(parts[1]), self.seqs["T"][idx])

        lean_src = lean_file.read_text(encoding="utf-8")
        for forbidden in ("sorry", "admit", "native_decide", "axiom "):
            # Ignore occurrences inside docstring comments by checking actual code lines
            code_lines = [
                ln.split("--")[0]
                for ln in lean_src.splitlines()
                if not ln.strip().startswith(("1.", "2.", "3.", "4.", "5.", "6.", "##", "/-!", "-/"))
            ]
            joined = "\n".join(code_lines)
            self.assertNotIn(forbidden, joined)
        self.assertIn("theorem tree_leaves_2percolate_of_no_degree_two", lean_src)


if __name__ == "__main__":
    unittest.main()
