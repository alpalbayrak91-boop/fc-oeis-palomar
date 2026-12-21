#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-3 FLEX-202612150336-2A4D51 COI=0 Peer Audit (python3 -O safe)."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from check_fc_palomar_eligibility_v2 import check_palomar_comparator_config
from verify_p14_coi0_peer_audit import (
    audit_kourovka_palomar_bundle,
    audit_local_palomar_module,
    verify_burnside_finite_groups,
    verify_erdos131_sequence,
    verify_smith_mcdaniel,
    verify_upstream_formal_proof_detector,
)


class TestP14Coi0PeerAudit(unittest.TestCase):
    def test_burnside_odd_groups_and_even_counterexamples(self) -> None:
        res = verify_burnside_finite_groups()
        self.assertEqual(res["odd_groups_verified"], 15)
        self.assertEqual(res["even_counterexamples_verified"], 4)
        non_ab = {g["group"]: g["classes"] for g in res["non_abelian_odd"]}
        self.assertEqual(non_ab, {"F_21": 5, "Heis_27": 11, "C9_semidirect_C3": 11})

    def test_erdos131_exact_a068063_and_elrss_bound(self) -> None:
        res = verify_erdos131_sequence(26)
        self.assertEqual(res["oeis_id"], "A068063")
        self.assertEqual(
            res["f_0_to_max_n"][:11],
            [0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4],
        )
        self.assertGreater(res["min_elrss_margin"], 0.99)

    def test_smith_numbers_and_mcdaniel_constructive_family(self) -> None:
        res = verify_smith_mcdaniel()
        self.assertEqual(res["smith_le_1000_count"], 49)
        self.assertEqual(res["smith_first_8"], [4, 22, 27, 58, 85, 94, 121, 166])
        self.assertEqual(res["smith_last_le_1000"], 985)
        self.assertEqual(len(res["mcdaniel_constructive_k1_6"]), 6)

    def test_upstream_formal_proof_duplicate_detector(self) -> None:
        res = verify_upstream_formal_proof_detector()
        self.assertIn("mcdaniel_infinitely_many_smith_numbers", res["blocked_duplicates"])
        self.assertIn("erdos_131.variants.elrss", res["blocked_duplicates"])
        self.assertIn("kourovka_20_52.variants.burnside", res["eligible_targets"])

    def test_palomar_comparator_rejects_external_kernels(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "comparator_bad.json"
            bad.write_text(
                '{"challenge_module":"Challenge","solution_module":"Solution",'
                '"theorem_names":["T"],"permitted_axioms":["propext"],'
                '"external_kernels":{"nanoda":["/home/alp/nanoda"]}}',
                encoding="utf-8",
            )
            r_bad = check_palomar_comparator_config(bad)
            self.assertFalse(r_bad["ok"])
            good = Path(tmp) / "comparator_good.json"
            good.write_text(
                '{"challenge_module":"Challenge","solution_module":"Solution",'
                '"theorem_names":["T"],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}',
                encoding="utf-8",
            )
            r_good = check_palomar_comparator_config(good)
            self.assertTrue(r_good["ok"])

    def test_disk_modules_and_bundle_when_in_workspace(self) -> None:
        ws = THIS_DIR.parents[1] if len(THIS_DIR.parents) >= 2 else None
        if ws is not None and (ws / "formal_conjectures" / "kourovka_20_52_burnside_palomar_module").is_dir():
            k_rep = audit_local_palomar_module(ws / "formal_conjectures" / "kourovka_20_52_burnside_palomar_module")
            self.assertEqual(k_rep["con_ron_declarations"], 52826)
            e_rep = audit_local_palomar_module(ws / "formal_conjectures" / "erdos_131_elrss_palomar_module")
            self.assertEqual(e_rep["con_ron_declarations"], 13795)
            if (ws / "formal_conjectures" / "smith_number_mcdaniel_palomar_module" / "SHA256SUMS.txt").is_file():
                s_rep = audit_local_palomar_module(ws / "formal_conjectures" / "smith_number_mcdaniel_palomar_module")
                self.assertEqual(s_rep["judgement"], "accepted")
        bundle = THIS_DIR / "kourovka2052_burnside_palomar_bundle"
        if bundle.is_dir():
            b_rep = audit_kourovka_palomar_bundle(bundle)
            self.assertTrue(b_rep["comparator_preflight_ok"])


if __name__ == "__main__":
    unittest.main()
