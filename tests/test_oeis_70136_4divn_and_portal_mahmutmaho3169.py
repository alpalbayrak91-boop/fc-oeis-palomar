#!/usr/bin/env python3
"""Unittest suite for OEIS-70136-BAE92E-1 4 | n closure, dedup invariants, and %O 5,1 portal package."""
from __future__ import annotations

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MOD_PATH = REPO_ROOT / "oeis_hakem" / "carbon_oeis_70136_n100_4divn_and_portal_mahmutmaho3169.py"
LEAN_4DIVN_PATH = REPO_ROOT / "oeis_hakem" / "CayleySum4DivNUpperBoundCarbon.lean"
PORTAL_PATH = REPO_ROOT / "oeis_hakem" / "oeis_70136_bae92e_1_portal_submission_offset_5_1.txt"
CPP_PATH = REPO_ROOT / "oeis_hakem" / "carbon_oeis_70136_4divn_n100_census_mahmutmaho3169.cpp"


def load_verifier_module():
    spec = importlib.util.spec_from_file_location("oeis_70136_4divn_portal", MOD_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {MOD_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestOeis70136FourDivNAndPortal(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = load_verifier_module()

    def test_60_terms_and_duplicate_prefix_hashes(self) -> None:
        self.assertEqual(len(self.mod.TERMS_60), 60)
        self.assertEqual(
            self.mod.canonical_terms_sha256(self.mod.TERMS_60),
            "3590194363a5345b5258e1680c14188a5a7a5668b7df2720061d9364ee7ef4e2",
        )
        self.mod.verify_witnesses_n5_64()

    def test_infinite_survivor_families_f1_f4_and_e1_e3(self) -> None:
        self.mod.verify_infinite_survivor_families(25)

    def test_python_small_4divn_orbit_census_k3_to_k7(self) -> None:
        census = self.mod.verify_python_4divn_census_small(7)
        self.assertEqual(census[3], (43, 2))
        self.assertEqual(census[4], (76, 0))
        self.assertEqual(census[5], (195, 0))
        self.assertEqual(census[6], (473, 0))
        self.assertEqual(census[7], (542, 0))

    def test_portal_draft_and_bfile_contract(self) -> None:
        self.mod.verify_bfile_and_portal_draft(REPO_ROOT)

    def test_lean_4divn_source_hygiene_zero_sorry_zero_decide(self) -> None:
        self.assertTrue(LEAN_4DIVN_PATH.exists(), f"Missing {LEAN_4DIVN_PATH}")
        text = LEAN_4DIVN_PATH.read_text(encoding="utf-8")
        self.assertIn("\nmodule\n", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)
        # Verify decide does not appear as a tactic/term outside comments
        code_lines = [
            line.split("--")[0]
            for line in text.splitlines()
            if not line.strip().startswith(("--", "/-", "*", "-/"))
        ]
        joined_code = "\n".join(code_lines)
        self.assertNotIn("decide", joined_code)
        for thm in (
            "coset_four_same_residue_has_four_regular",
            "even_dilation_even_coset_lift",
            "even_dilation_odd_coset_shift_lift",
            "antipodal_even_pair_three_odds_has_four_regular",
            "F1_odd_k_ge_5_has_four_regular",
            "F2_odd_k_ge_5_has_four_regular",
            "F3_odd_k_ge_5_has_four_regular",
            "F4_odd_k_ge_5_has_four_regular",
            "E1_doubled_odd_q_ge_5_has_four_regular",
            "E2_doubled_odd_q_ge_5_has_four_regular",
            "E3_doubled_odd_q_ge_5_has_four_regular",
        ):
            self.assertIn(f"theorem {thm}", text)

    def test_zero_ascii36_across_new_files_and_python_dash_O(self) -> None:
        for path in (MOD_PATH, LEAN_4DIVN_PATH, PORTAL_PATH, CPP_PATH, Path(__file__)):
            self.assertTrue(path.exists(), f"Missing {path}")
            self.assertNotIn(chr(36), path.read_text(encoding="utf-8"), f"ASCII-36 found in {path}")
        proc = subprocess.run(
            [sys.executable, "-O", str(MOD_PATH)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
        self.assertIn('"status": "PASS"', proc.stdout)


if __name__ == "__main__":
    unittest.main()
