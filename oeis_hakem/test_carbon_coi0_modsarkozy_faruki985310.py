#!/usr/bin/env python3
"""Unit tests for clean-room COI=0 Carbon referee verifier (OEIS-HAKEM-CARBON-MODSARKOZY-20261211)."""

from __future__ import annotations

import ast
import inspect
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import carbon_coi0_modsarkozy_verify_faruki985310 as verifier


class TestCarbonModSarkozyReferee(unittest.TestCase):
    def test_zero_assert_statements_in_verifier(self) -> None:
        """Ensure verifier remains active under python3 -O (zero ast.Assert nodes)."""
        src = inspect.getsource(verifier)
        tree = ast.parse(src)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

    def test_witness_checker_rejects_invalid_sets(self) -> None:
        # 1 - 0 = 1 = 1^3 mod 9 => invalid
        with self.assertRaises(ValueError):
            verifier.verify_witness_subset(3, 9, [0, 1])
        # 27 = 3^3 mod 81 => invalid in Z/81Z
        with self.assertRaises(ValueError):
            verifier.verify_witness_subset(3, 81, [0, 27])
        # 16 = 2^4 mod 32 => invalid in Z/32Z
        with self.assertRaises(ValueError):
            verifier.verify_witness_subset(4, 32, [0, 16])
        # Duplicate element => invalid
        with self.assertRaises(ValueError):
            verifier.verify_witness_subset(3, 7, [0, 0])

    def test_candidate_1_and_2_wild_prime_powers(self) -> None:
        c1 = verifier.verify_wild_3adic_cubic_family()
        c2 = verifier.verify_wild_2adic_quartic_family()
        self.assertEqual(c1, [1, 4, 12, 12, 48, 144, 144, 576, 1728, 1728])
        self.assertEqual(c2, [1, 2, 4, 8, 8, 16, 32, 64, 64, 128, 256, 512])
        for e in range(1, 30):
            if e >= 1:
                self.assertEqual(
                    verifier.alpha3_closed_form(e + 3),
                    12 * verifier.alpha3_closed_form(e),
                )
                self.assertEqual(
                    verifier.alpha4_closed_form(e + 4),
                    8 * verifier.alpha4_closed_form(e),
                )

    def test_candidates_3_and_4_and_m100_extension(self) -> None:
        rep = verifier.run_full_audit(100)
        self.assertEqual(rep["status"], "ALL_4_VERIFIED_EXACT")
        verdicts = rep["verdicts"]
        self.assertEqual(
            verdicts["OEIS-93625-4004B3-1"]["terms_sha256"],
            "e9abe01b2c6ac2dd8e8aa8b5ce9a1e196cb63d57ba3ea5482782ddfd90a2704a",
        )
        self.assertEqual(
            verdicts["OEIS-93625-4004B3-2"]["terms_sha256"],
            "e5b58cd6cecee9e148f0730b7fa8fb59d9fd184b8cadff4ada9236603c09f7b3",
        )
        self.assertEqual(
            verdicts["OEIS-93627-56F570-1"]["terms_sha256"],
            "c34e8aabc67c32f2d742b070688f4bc03773053ff9adf2b2ae065f9444e66751",
        )
        self.assertEqual(
            verdicts["OEIS-93627-56F570-2"]["terms_sha256"],
            "f1e2fb3d1322748584edf0d60be455c45b027d5bc8a4e3260a111c210f6517ca",
        )
        # Verify m=81 and m=64 match wild family e=4 and e=6
        a3 = rep["alpha3_full_1_to_m_ext"]
        a4 = rep["alpha4_full_1_to_m_ext"]
        self.assertEqual(a3[80], 12)
        self.assertEqual(a3[62], 13)
        self.assertEqual(a3[90], 14)
        self.assertEqual(a4[63], 16)
        self.assertEqual(a4[80], 27)


if __name__ == "__main__":
    unittest.main()
