"""Fast CI-friendly unit tests for clean-room Carbon COI=0 referee verifier OEIS-50151-050942-1."""
from __future__ import annotations

from typing import Dict, List
import unittest

from oeis_hakem.carbon_oeis_50151_050942_1_mahmutmaho3169 import (
    A000055_REF,
    CLAIMED_50151_N2_TO_12,
    EXPECTED_DIAG_N1_TO_18,
    engine1_prufer_row,
    engine2_extremal_diagonal_count,
    engine2_triangle_row,
    extremal_spiders_at_square_plus_one,
    verify_balanced_spider_lp_dual,
)


class TestCarbonOeis50151Verifier(unittest.TestCase):
    rows_1_to_13: Dict[int, List[int]] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.rows_1_to_13 = {n: engine2_triangle_row(n) for n in range(1, 14)}

    def test_engine1_vs_engine2_row_parity_n1_to_7(self) -> None:
        for n in range(1, 8):
            r1 = engine1_prufer_row(n)
            r2 = self.rows_1_to_13[n]
            self.assertEqual(r1, r2)
            self.assertEqual(sum(r2), A000055_REF[n])

    def test_claimed_n2_to_12_and_a1_omission(self) -> None:
        diag_1_to_13 = [self.rows_1_to_13[n][-1] for n in range(1, 14)]
        self.assertEqual(diag_1_to_13[0], 1)
        self.assertEqual(diag_1_to_13[1:12], CLAIMED_50151_N2_TO_12)
        self.assertEqual(diag_1_to_13, EXPECTED_DIAG_N1_TO_18[:13])

    def test_level2_theorem_and_n5_to_9_closed_form(self) -> None:
        for n in range(4, 14):
            row = self.rows_1_to_13[n]
            self.assertEqual(row[1], 2)
            if 5 <= n <= 9:
                self.assertEqual(row[-1], A000055_REF[n] - 2)

    def test_balanced_spider_lp_dual_deficit_m2_to_25(self) -> None:
        for m in range(2, 26):
            cert = verify_balanced_spider_lp_dual(m)
            self.assertEqual(cert["total_weight"], m * m)
            self.assertEqual(cert["capacity_sum"], m * m - 1)
            self.assertEqual(cert["deficit"], 1)

    def test_extremal_spiders_at_square_plus_one_m2_to_5(self) -> None:
        self.assertEqual(extremal_spiders_at_square_plus_one(2), [(4,)])
        self.assertEqual(extremal_spiders_at_square_plus_one(3), [(9,), (3, 3, 3)])
        self.assertEqual(extremal_spiders_at_square_plus_one(4), [(16,), (4, 4, 4, 4)])
        self.assertEqual(extremal_spiders_at_square_plus_one(5), [(25,), (5, 5, 5, 5, 5)])

    def test_fast_diagonal_matches_triangle_row(self) -> None:
        for n in (5, 10, 12, 13):
            self.assertEqual(engine2_extremal_diagonal_count(n), self.rows_1_to_13[n][-1])


if __name__ == "__main__":
    unittest.main()
