"""
Unit tests for tools/fc_vacuity_audit.py v1.4 (ProofGate INV-08A..E / INV-09A..B).
Paket: KOMUTAN-KURTAR-a2791e0a51 (kurtarma: KOMUTAN-KURTAR-cd486c9cab / SAAT-alpess758-202612101520)
"""

from pathlib import Path
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
_CANDIDATES = [_HERE.parent / "tools", _HERE / "tools", _HERE]
for _p in _CANDIDATES:
    if (_p / "fc_vacuity_audit.py").exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
        break

from fc_vacuity_audit import SCHEMA_VERSION, audit_lean_source, main, strip_lean_comments


class TestFcVacuityAuditV14(unittest.TestCase):
    def test_schema_version_v14(self):
        self.assertEqual(SCHEMA_VERSION, "proofgate-inv08-09-v1.4")

    def test_inv08a_ncard_without_finite(self):
        src = "theorem bad_ncard (s : Set ℕ) : s.ncard = 0 → s = ∅ := by sorry"
        recs = audit_lean_source(src, "bad.lean")
        rules = {r.rule_id for r in recs}
        self.assertIn("INV-08A", rules)
        self.assertIn("INV-09A", rules)

    def test_inv08a_ncard_with_finite_clean(self):
        src = "theorem good_ncard (s : Set ℕ) (hs : s.Finite) : s.ncard = 0 ↔ s = ∅ := Set.ncard_eq_zero hs"
        recs = audit_lean_source(src, "good.lean")
        rules = {r.rule_id for r in recs}
        self.assertNotIn("INV-08A", rules)
        self.assertNotIn("INV-09A", rules)

    def test_inv08b_nat_sub_unguarded_vs_guarded(self):
        bad = "theorem bad_sub (n : ℕ) : n - 1 + 1 = n := by omega"
        good = "theorem good_sub (n : ℕ) (h : 1 ≤ n) : n - 1 + 1 = n := by omega"
        good_ascii = "theorem good_sub_ascii (n : ℕ) (h : 1 <= n) : n - 1 + 1 = n := by omega"
        good_comp = (
            "theorem descartes {m : ℕ} (hodd : Odd m) (hap : σ 1 m = 2 * m - 1) "
            "(hcomp : (2 * m - 1).Composite) : IsDescartesNumber (m * (2 * m - 1)) := by sorry"
        )
        self.assertIn("INV-08B", {r.rule_id for r in audit_lean_source(bad, "bad.lean")})
        self.assertNotIn("INV-08B", {r.rule_id for r in audit_lean_source(good, "good.lean")})
        self.assertNotIn("INV-08B", {r.rule_id for r in audit_lean_source(good_ascii, "good_ascii.lean")})
        self.assertNotIn("INV-08B", {r.rule_id for r in audit_lean_source(good_comp, "descartes.lean")})

    def test_inv08b_v13_int_subtraction_with_nat_index_no_false_positive(self):
        src = (
            "theorem A_succ (n : Nat) : A (n + 1) = A n - (n + 1 : Int) * B n := by simp\n"
            "theorem x_succ_ratio_identity (n : Nat) : "
            "B (n + 1) * (A n - (n + 1 : Int) * B n) = (B n + (n + 1 : Int) * A n) * A (n + 1) := by rw [A_succ]\n"
        )
        recs = audit_lean_source(src, "signed_sub.lean")
        self.assertNotIn("INV-08B", {r.rule_id for r in recs})

    def test_inv08c_sinf_unguarded(self):
        bad = "theorem bad_inf (s : Set ℕ) : sInf s ∈ s := by sorry"
        good = "theorem good_inf (s : Set ℕ) (hs : s.Nonempty) : sInf s ∈ s := Nat.sInf_mem hs"
        self.assertIn("INV-08C", {r.rule_id for r in audit_lean_source(bad, "bad.lean")})
        self.assertNotIn("INV-08C", {r.rule_id for r in audit_lean_source(good, "good.lean")})

    def test_inv08d_contradictory_hypotheses(self):
        bad = "theorem vacuous (n : ℕ) (h1 : n = 0) (h2 : n > 0) : 2 = 3 := by omega"
        bad_rev = "theorem vacuous2 (n : ℕ) (h1 : 0 = n) (h2 : 0 < n) : 2 = 3 := by omega"
        bad_false = "theorem vacuous3 (h : False) : 2 = 3 := False.elim h"
        self.assertIn("INV-08D", {r.rule_id for r in audit_lean_source(bad, "vac.lean")})
        self.assertIn("INV-08D", {r.rule_id for r in audit_lean_source(bad_rev, "vac2.lean")})
        self.assertIn("INV-08D", {r.rule_id for r in audit_lean_source(bad_false, "vac3.lean")})

    def test_inv08d_v14_function_arg_and_field_projection_no_false_positive(self):
        # v1.3 CRITICAL false-positive regression on ChebyshevBias.lean & DensityHypothesis.lean:
        # `riemannZeta s = 0` and `0 < s.re` inside hypotheses or set comprehensions MUST NOT trigger INV-08D
        src = (
            "theorem zeta_zero_hyp (s : ℂ) (hz : riemannZeta s = 0) (hre : 0 < s.re) : s ≠ 1 := by sorry\n"
            "def zetaZeroSet (σ : ℝ) : Set ℂ := {s : ℂ | riemannZeta s = 0 ∧ σ ≤ s.re ∧ 0 < s.im}\n"
        )
        recs = audit_lean_source(src, "DensityHypothesis.lean")
        self.assertNotIn("INV-08D", {r.rule_id for r in recs})

    def test_inv08e_unguarded_div_vs_guarded(self):
        bad = "theorem bad_div (a b : ℚ) : (a / b) * b = a := by sorry"
        bad_compact = "theorem bad_compact (a b : ℚ) : (a/b) * b = a := by sorry"
        good_ne = "theorem good_div (a b : ℚ) (hb : b ≠ 0) : (a / b) * b = a := div_mul_cancel₀ a hb"
        good_pos = "theorem good_div_pos (a b : ℕ) (hb : 0 < b) : (a * b) / b = a := Nat.mul_div_cancel a hb"
        self.assertIn("INV-08E", {r.rule_id for r in audit_lean_source(bad, "bad_div.lean")})
        self.assertIn("INV-08E", {r.rule_id for r in audit_lean_source(bad_compact, "bad_compact.lean")})
        self.assertNotIn("INV-08E", {r.rule_id for r in audit_lean_source(good_ne, "good_div.lean")})
        self.assertNotIn("INV-08E", {r.rule_id for r in audit_lean_source(good_pos, "good_div_pos.lean")})

    def test_inv08e_v13_unrelated_guard_still_flags_x_succ(self):
        src = (
            "theorem x_succ (n : ℕ) (hn : 1 ≤ n) : "
            "x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by sorry"
        )
        recs = audit_lean_source(src, "TanArctanSum.lean")
        inv08e = [r for r in recs if r.rule_id == "INV-08E"]
        self.assertEqual(len(inv08e), 1)
        self.assertIn("1 - (n + 1) * x n", inv08e[0].evidence)

    def test_inv08e_v14_structural_nonzero_closure_no_false_positives(self):
        # v1.3 false-positives on 2 * Real.pi, 2 * √2, Real.exp x, 2 ^ n, (n + 1) for n : ℕ, 2 * (n : ℝ) for 1 ≤ n
        src = (
            "theorem safe_pi (T : ℝ) : T / (2 * Real.pi ^ 2) + T / (2 * √2) = T * (1 / (2 * Real.pi ^ 2) + 1 / (2 * √2)) := by ring\n"
            "theorem safe_exp (x : ℝ) : 1 / Real.exp x > 0 := by positivity\n"
            "theorem safe_nat_succ (n i : ℕ) : (1 : ℝ) / (n + 1) + 1 / (4 * i + 1) > 0 := by positivity\n"
            "theorem safe_pow_mul (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2 + 1 / 2 ^ n > 0 := by positivity\n"
            "theorem safe_apery (n : ℕ) : (1 : ℂ) / (((n : ℂ) + 1) ^ 3 * (Nat.centralBinom (n + 1) : ℂ)) ≠ 0 := by sorry\n"
        )
        recs = audit_lean_source(src, "structural_safe.lean")
        self.assertNotIn("INV-08E", {r.rule_id for r in recs})

    def test_let_binding_in_header_does_not_truncate_declaration_type(self):
        # v1.3 bug: `let m := ...` inside theorem header split header prematurely before unguarded `1 / k`
        src = (
            "theorem let_in_sig (n k : ℚ) :\n"
            "    let m := n + 1\n"
            "    m / k = (n + 1) / k := by\n"
            "  rfl\n"
        )
        recs = audit_lean_source(src, "let_sig.lean")
        self.assertIn("INV-08E", {r.rule_id for r in recs})

    def test_inv09a_native_decide_and_axiom(self):
        src = "axiom fake : False\ntheorem use_nd : 1 + 1 = 2 := by native_decide"
        recs = audit_lean_source(src, "ax.lean")
        inv09a = [r for r in recs if r.rule_id == "INV-09A"]
        self.assertEqual(len(inv09a), 2)

    def test_inv09b_finite_decide_flagged(self):
        src = "theorem finite_chk : (0 : Nat) - 1 + 1 ≠ 0 := by decide"
        recs = audit_lean_source(src, "dec.lean")
        self.assertIn("INV-09B", {r.rule_id for r in recs})
        self.assertNotIn("INV-09A", {r.rule_id for r in recs})

    def test_comments_and_strings_do_not_trigger_false_positives(self):
        src = (
            "/- sorry native_decide /- nested s.ncard -/ -/\n"
            "-- axiom bogus : False\n"
            'def linterMsg : String := "Bildirim sorry veya native_decide iceriyor"\n'
            "theorem clean_add (a b : ℕ) : a + b = b + a := Nat.add_comm a b\n"
        )
        cleaned = strip_lean_comments(src, mask_strings=True)
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("native_decide", cleaned)
        self.assertEqual(audit_lean_source(src, "clean.lean"), [])

    def test_cli_jsonl_and_fail_on_critical(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            lean_file = td_path / "sample.lean"
            out_file = td_path / "out" / "ledger.jsonl"
            lean_file.write_text(
                "theorem bad_one (s : Set ℕ) : s.ncard = 0 := by sorry\n",
                encoding="utf-8",
            )
            rc = main([str(lean_file), "--jsonl-out", str(out_file), "--fail-on-critical"])
            self.assertEqual(rc, 2)
            self.assertTrue(out_file.exists())
            lines = out_file.read_text(encoding="utf-8").strip().splitlines()
            self.assertEqual(len(lines), 2)


    def test_inv08e_v14_pnat_lambda_and_opened_exp_no_false_positive(self):
        src = (
            "theorem borwein_sine_series : "
            "Summable fun n : ℕ+ ↦ ((2 / 3 + 1 / 3 * Real.sin (n : ℝ)) ^ (n : ℕ)) / (n : ℝ) := by sorry\n"
            "theorem suffix_prefix (q n : ℕ) (hq : 0 < q) (hn : 0 < n) : "
            "(1 : ℝ) ≤ (q : ℝ) ^ (2 * n) / (exp 1 * n) := by sorry\n"
        )
        recs = audit_lean_source(src, "pnat_exp.lean")
        self.assertNotIn("INV-08E", {r.rule_id for r in recs})

    def test_inv08e_v14_fin_witness_and_transitive_nat_order_no_false_positive(self):
        src = (
            "theorem lonely_runner (n : ℕ) (r : Fin n) : (1 : ℝ) / n > 0 := by sorry\n"
            "theorem mahler_flp (p q : ℕ) (hq : 1 < q) (hpq : q < p) : (1 : ℝ) / p ≤ (p : ℝ) / q := by sorry\n"
        )
        recs = audit_lean_source(src, "fin_trans.lean")
        self.assertNotIn("INV-08E", {r.rule_id for r in recs})

    def test_self_test_theorems_parity_with_lean_ast_linter(self):
        linter_src = (
            "private theorem selfTest_unguarded_div (n : Nat) : 1 / n = 1 / n := rfl\n"
            "private theorem selfTest_ge_guard (n : Nat) (_h : n ≥ 1) : 1 / (2 * n) = 1 / (2 * n) := rfl\n"
            "private theorem selfTest_fin_guard (n : Nat) (_i : Fin n) : 1 / n = 1 / n := rfl\n"
            "private theorem selfTest_structural_succ (n i : Nat) : "
            "1 / ((n + 1) * (4 * i + 1)) = 1 / ((n + 1) * (4 * i + 1)) := rfl\n"
            "private theorem selfTest_unguarded_sub (n : Nat) : n - 1 = n - 1 := rfl\n"
        )
        recs = audit_lean_source(linter_src, "FormalConjectureLinter.lean")
        # Zero CRITICAL (no sorry/admit/native_decide/False)
        self.assertEqual([r for r in recs if r.severity == "CRITICAL"], [])
        by_decl = {(r.decl_name, r.rule_id) for r in recs}
        self.assertIn(("selfTest_unguarded_div", "INV-08E"), by_decl)
        self.assertIn(("selfTest_unguarded_sub", "INV-08B"), by_decl)
        self.assertNotIn(("selfTest_ge_guard", "INV-08E"), by_decl)
        self.assertNotIn(("selfTest_fin_guard", "INV-08E"), by_decl)
        self.assertNotIn(("selfTest_structural_succ", "INV-08E"), by_decl)


    def test_kural3_zero_chr36_hygiene(self):
        import fc_vacuity_audit as _mod
        self.assertEqual(Path(_mod.__file__).read_bytes().count(36), 0)
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
