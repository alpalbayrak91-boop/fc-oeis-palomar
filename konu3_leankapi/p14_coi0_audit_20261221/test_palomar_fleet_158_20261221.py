#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for the Fleet-Wide Palomar v0.4 & Kourovka 20.52 Bundle Auditor."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from audit_palomar_fleet_158_20261221 import (
    BUNDLE_DIR,
    FC_DIR,
    audit_kourovka_bundle,
    find_template_sentinels,
)


class TestPalomarFleet158Audit(unittest.TestCase):
    def test_template_sentinel_detector(self) -> None:
        sample = {
            "a": "TEMPLATE: fill me",
            "b": ["ok", "  TEMPLATE"],
            "c": {"nested": "Not a TEMPLATE"},
        }
        hits = find_template_sentinels(sample)
        self.assertEqual(hits, ["$.a", "$.b[1]"])

    def test_kourovka_bundle_offline_checks(self) -> None:
        if not BUNDLE_DIR.exists():
            self.skipTest("kourovka2052_burnside_palomar_bundle not present")
        res = audit_kourovka_bundle(BUNDLE_DIR, check_live_urls=False)
        self.assertTrue(res["ok"], f"Bundle issues: {res['issues']}")
        self.assertEqual(res["sha256_rc"], 0)
        self.assertEqual(res["check_lean_sources_rc"], 0)
        text = (BUNDLE_DIR / "formalization.yaml").read_text(encoding="utf-8")
        self.assertIn("e8220070c3edde09d4c8f41a1235cbfd60ba6892", text)
        self.assertNotIn("3b372d14798747d5b5d7b949149393f11923604d", text)

    def test_p14_three_modules_integrity(self) -> None:
        if not FC_DIR.exists():
            self.skipTest("formal_conjectures directory not present")
        expected = {
            "smith_number_mcdaniel_palomar_module": "SmithNumber.mcdaniel_infinitely_many_smith_numbers",
            "kourovka_20_52_burnside_palomar_module": "Kourovka.«20.52».kourovka_20_52.variants.burnside",
            "erdos_131_elrss_palomar_module": "Erdos131.erdos_131.variants.elrss",
        }
        for mod_name, thm in expected.items():
            mdir = FC_DIR / mod_name
            self.assertTrue(mdir.exists(), f"missing {mod_name}")
            comp = json.loads((mdir / "comparator.json").read_text(encoding="utf-8"))
            self.assertIn(thm, comp["theorem_names"])
            rep = json.loads((mdir / "palomar_report.json").read_text(encoding="utf-8"))
            self.assertEqual(rep["judgement"], "accepted")
            self.assertIs(rep["sandboxed"], True)
            kr = rep["report"]["kernel_reports"]
            for k in ("Lean default", "nanoda", "con-ron"):
                self.assertEqual(kr[k]["judgement"], "success")

    def test_rejects_external_kernels_in_bundle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            (p / "formalization.yaml").write_text(
                "version: v0.4\nproject:\n  license: Apache-2.0\n  description: ok\n"
                "classification: {}\nautomation: {}\nreview: {}\n",
                encoding="utf-8",
            )
            (p / "comparator.json").write_text(
                json.dumps({"external_kernels": {"nanoda": ["/bad"]}}), encoding="utf-8"
            )
            (p / "SHA256SUMS.txt").write_text("", encoding="utf-8")
            (p / "scripts").mkdir()
            (p / "scripts/check-lean-sources.py").write_text("raise SystemExit(0)\n", encoding="utf-8")
            res = audit_kourovka_bundle(p, check_live_urls=False)
            self.assertFalse(res["ok"])
            self.assertTrue(any("external_kernels" in x for x in res["issues"]))


if __name__ == "__main__":
    unittest.main()
