"""Unit tests for Carbon COI=0 referee verification of OEIS-51744-087055-1 (p=2..139) and OEIS-95053-A7FE90-5 (p=2..43)."""
from __future__ import annotations

import pathlib
import unittest

from oeis_hakem.carbon_coi0_verify_oeis_95053_minalpha139_faruki985310 import (
    EXTREMAL_DUAL_WITNESSES_107_TO_139,
    FMOD_14,
    MIN_ALPHA_34,
    PRIMES_34,
    canonical_orbits,
    check_zero_assert_and_ascii36,
    exact_min_alpha_dyn2sec,
    is_solution_free,
    parse_bfile,
)


class TestCarbonOeis95053MinAlpha139(unittest.TestCase):
    def test_01_burnside_closed_form_all_32_primes(self) -> None:
        total = 0
        for p in PRIMES_34[2:]:
            orbs = canonical_orbits(p)
            exp = (p - 1) * (p - 2) // 6
            self.assertEqual(len(orbs), exp)
            total += len(orbs)
        self.assertEqual(total, 31295)

    def test_02_cleanroom_dyn2sec_exact_prefix_p2_to_47(self) -> None:
        computed = [exact_min_alpha_dyn2sec(p) for p in PRIMES_34[:15]]
        self.assertEqual(computed, MIN_ALPHA_34[:15])

    def test_03_dual_extremal_witnesses_107_to_139(self) -> None:
        for p, k, (a, b), w1, w2 in EXTREMAL_DUAL_WITNESSES_107_TO_139:
            self.assertTrue(is_solution_free(p, a, b, w1, k))
            self.assertTrue(is_solution_free(p, a, b, w2, k))

    def test_04_bfiles_and_palomar_module_lean_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        bf1 = root / "oeis_hakem" / "b_OEIS_51744_087055_1_n1_34_carbon_faruki985310.txt"
        bf2 = root / "oeis_hakem" / "b_OEIS_95053_A7FE90_5_n1_14_carbon_faruki985310.txt"
        lean = root / "oeis_hakem" / "ModularRadoBurnsideAndFoxKleitman139Carbon.lean"
        ver = root / "oeis_hakem" / "carbon_coi0_verify_oeis_95053_minalpha139_faruki985310.py"
        this_test = pathlib.Path(__file__).resolve()

        for f in (bf1, bf2, lean, ver, this_test):
            self.assertTrue(f.is_file())
            sha = check_zero_assert_and_ascii36(f)
            self.assertEqual(len(sha), 64)

        self.assertTrue(lean.read_text(encoding="utf-8").startswith("module\n"))
        rows1 = parse_bfile(bf1)
        self.assertEqual(rows1, [(i + 1, v) for i, v in enumerate(MIN_ALPHA_34)])
        rows2 = parse_bfile(bf2)
        self.assertEqual(rows2, [(i + 1, v) for i, v in enumerate(FMOD_14)])


if __name__ == "__main__":
    unittest.main()
