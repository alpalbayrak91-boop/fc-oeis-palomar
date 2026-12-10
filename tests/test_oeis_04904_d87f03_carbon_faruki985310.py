"""Unit tests for cleanroom Carbon blind referee verification of OEIS-04904-D87F03-1..4."""
from __future__ import annotations

import hashlib
import pathlib
import unittest

from oeis_hakem.carbon_coi0_verify_oeis_04904_d87f03_faruki985310 import (
    CLAIMED_A_CRITPAIRS_1_10,
    CLAIMED_A_EPI4NW_1_8,
    CLAIMED_A_ROOT2CONN_1_8,
    CLAIMED_P_CRITSEP_1_10,
    TestEpi4nwD87f03CarbonReferee,
    engine_b_pure_integer_dp,
    format_bfile,
)


class TestWorkspaceArtifactsD87f03(TestEpi4nwD87f03CarbonReferee):
    def test_07_bfile_and_lean_artifacts_on_disk(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        bfile_path = root / "oeis_hakem" / "b_OEIS_04904_D87F03_3_n1_25_carbon_faruki985310.txt"
        lean_path = root / "oeis_hakem" / "Epi4nwDiffusionBrokerUniversal.lean"
        verifier_path = root / "oeis_hakem" / "carbon_coi0_verify_oeis_04904_d87f03_faruki985310.py"

        self.assertTrue(bfile_path.is_file())
        self.assertTrue(lean_path.is_file())
        self.assertTrue(verifier_path.is_file())

        dp25 = engine_b_pure_integer_dp(25)
        expected_bfile = format_bfile(dp25["A_EPI4NW"][:25], 1)
        self.assertEqual(bfile_path.read_text(encoding="utf-8"), expected_bfile)

        for p in (bfile_path, lean_path, verifier_path):
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))

        self.assertEqual(dp25["A_EPI4NW"][:8], CLAIMED_A_EPI4NW_1_8)
        self.assertEqual(dp25["A_Root2Conn"][:8], CLAIMED_A_ROOT2CONN_1_8)
        self.assertEqual(dp25["P_CritSep"][:10], CLAIMED_P_CRITSEP_1_10)
        self.assertEqual(dp25["A_CritPairs"][:10], CLAIMED_A_CRITPAIRS_1_10)
        self.assertEqual(len(hashlib.sha256(verifier_path.read_bytes()).hexdigest()), 64)


if __name__ == "__main__":
    unittest.main()
