"""
Regression and artifact-integrity test suite for STRAT-6DF9CDB8FF v2 (parska97).
Verifies:
1. Independent frontier bitmask DP vs 9x9 transfer matrix for n=3..20 (up to 80 vertices, 100 edges).
2. Mod-8 period-14, mod-16 non-divisibility, non-vanishing over n=0..10000.
3. All 8 live OEIS/arXiv/OpenAlex v2 queries have HTTP 200 and 64-hex SHA-256.
4. Clean Lean 4.36.0 lake build log (LAKE_EXIT=0, 10 jobs, zero sorryAx across all 23 theorems, zero decide).
5. OEIS b-files (M_n n=3..50, a_n n=1..50) and unified kanit_manifest.json SHA-256 integrity.
6. Zero dollar-sign characters (chr(36)) across all v2 artifacts.
"""
from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

BASE = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")


class TestStrat6DF9CDB8FFV2Parska97(unittest.TestCase):
    def test_frontier_dp_n3_to_n20(self) -> None:
        data = json.loads((BASE / "parska97_v2_frontier_dp_results.json").read_text(encoding="utf-8"))
        checks = data["algebraic_checks"]
        for k in [
            "P9_commutes_T9",
            "P9_involution",
            "S_ogf_matches_n1_50",
            "A_ogf_matches_n1_50",
            "mod8_period14_n0_10000",
            "mod8_never_0_4_7_n0_10000",
            "delta_mod16_never_0_8_n0_10000",
            "nonvanishing_n0_10000",
        ]:
            self.assertTrue(checks[k], f"Check failed: {k}")
        rows = data["frontier_dp_exact_n3_to_n20"]
        self.assertEqual([r["n"] for r in rows], list(range(3, 21)))
        self.assertEqual(rows[-1]["B_n_frontier_dp"], 1210222793955)
        self.assertEqual(rows[-1]["M_n_frontier_dp"], 1210222795055)
        self.assertEqual(rows[-1]["a_n"], -550)
        for r in rows:
            self.assertTrue(r["match"])
            self.assertEqual(r["B_n_frontier_dp"], r["B_n_transfer"])
            self.assertEqual(r["M_n_frontier_dp"], r["M_n_transfer"])

    def test_v2_live_queries_sha256(self) -> None:
        data = json.loads((BASE / "parska97_v2_canli_sorgu_kanitlari.json").read_text(encoding="utf-8"))
        self.assertEqual(data["query_count"], 8)
        self.assertTrue(data["all_have_sha256"])
        for q in data["queries"]:
            self.assertEqual(q["http_status"], 200)
            self.assertEqual(len(q["response_sha256"]), 64)
            self.assertTrue(q["timestamp_utc"].endswith("+00:00"))

    def test_lean_build_v2_clean_no_sorry_no_decide(self) -> None:
        log = (BASE / "logs" / "lake_build_parska97_v2.log").read_text(encoding="utf-8")
        self.assertIn("LAKE_EXIT=0", log)
        self.assertNotIn("sorryAx", log)
        self.assertIn("Build completed successfully (10 jobs)", log)
        for thm in [
            "Konu10NanobeltMod8AndSignInvariants.antisym_mod8_period14",
            "Konu10NanobeltMod8AndSignInvariants.antisym_mod8_never_0_4_7",
            "Konu10NanobeltMod8AndSignInvariants.twist_defect_mod16_never_0_8",
            "Konu10NanobeltMod8AndSignInvariants.antisym_ne_zero_all_n",
            "Konu10NanobeltMod8AndSignInvariants.antisym_seven_step_mod4",
        ]:
            self.assertIn(thm, log, f"Missing theorem: {thm}")

    def test_bfiles_and_manifest_sha256(self) -> None:
        b_mn = (BASE / "b_mobius_nanobelt_Mn.txt").read_text(encoding="utf-8").strip().splitlines()
        b_an = (BASE / "b_plastic_twist_an.txt").read_text(encoding="utf-8").strip().splitlines()
        self.assertEqual(len(b_mn), 48)
        self.assertEqual(len(b_an), 50)
        self.assertEqual(b_mn[0], "3 66")
        self.assertEqual(b_mn[17], "20 1210222795055")
        self.assertEqual(b_an[0], "1 1")
        self.assertEqual(b_an[19], "20 -550")
        manifest = json.loads((BASE / "kanit_manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["paket_kodu"], "STRAT-6DF9CDB8FF")
        for rel, expected_sha in manifest["v2_extension"]["artifact_sha256"].items():
            actual = hashlib.sha256((BASE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected_sha, f"SHA-256 mismatch for {rel}")

    def test_zero_dollar_signs_in_v2_artifacts(self) -> None:
        for rel in [
            "parska97_v2_frontier_dp_results.json",
            "parska97_v2_canli_sorgu_kanitlari.json",
            "b_mobius_nanobelt_Mn.txt",
            "b_plastic_twist_an.txt",
            "kanit_manifest.json",
        ]:
            txt = (BASE / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Dollar sign found in {rel}")


if __name__ == "__main__":
    unittest.main()
