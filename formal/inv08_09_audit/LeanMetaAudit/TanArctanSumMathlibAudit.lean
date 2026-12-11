import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# TanArctanSumMathlibAudit.lean

SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab -> KOMUTAN-KURTAR-a2791e0a51
Mathlib 4 bagimsiz derleme ve aksiyom dogrulamasi (-DwarningAsError=true, 0 sorryAx).

Upstream kaynak:
  google-deepmind/formal-conjectures FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean
  blob 208c270deee7e8fe27b13b4dbdac16043ba22236 (acik PR #9407/#8617 nedeniyle yeni PR acilmaz).

## Neyi kanitlar?
1. `x_succ_implies_A_ne_zero`: `hA : A n ≠ 0` hipotezi olmadan upstream `x_succ` ifadesi
   `A n ≠ 0` sonucunu zorunlu kilar (`A n = 0` durumunda `(n + 1 : ℚ)^2 = -1` celiskisi).
2. `x_succ_fixed`: `(hA : A n ≠ 0)` hipoteziyle `x_succ` tum `n : ℕ` icin (hatta `A (n + 1) = 0`
   olsa bile Lean'de `div_zero` nedeniyle) gecerlidir.

## Neyi kanitlamaz?
- `∀ n ≥ 1, A n ≠ 0` sonucunu (Cilleruelo 2008) kanitlamaz.
-/

open Finset

namespace Arxiv260705739MathlibAudit

def gaussProd (n : ℕ) : GaussianInt :=
  ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

def A (n : ℕ) : ℤ := (gaussProd n).re
def B (n : ℕ) : ℤ := (gaussProd n).im
noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

lemma gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = (⟨1, (n + 1 : ℤ)⟩ : GaussianInt) * gaussProd n := by
  rw [gaussProd, Finset.prod_Icc_succ_top (by omega), mul_comm, ← gaussProd]
  push_cast
  rfl

lemma A_succ (n : ℕ) : A (n + 1) = A n - (n + 1 : ℤ) * B n := by
  simp [A, B, gaussProd_succ]
  ring

lemma B_succ (n : ℕ) : B (n + 1) = B n + (n + 1 : ℤ) * A n := by
  simp [A, B, gaussProd_succ]

lemma A_sq_add_B_sq_pos (n : ℕ) : 0 < A n ^ 2 + B n ^ 2 := by
  induction n with
  | zero =>
    simp [A, B, gaussProd]
  | succ k ih =>
    rw [A_succ, B_succ]
    have h1 : (A k - (k + 1 : ℤ) * B k) ^ 2 + (B k + (k + 1 : ℤ) * A k) ^ 2 =
        (1 + (k + 1 : ℤ) ^ 2) * (A k ^ 2 + B k ^ 2) := by ring
    rw [h1]
    nlinarith

/-- Mevcut upstream `x_succ` ifadesi (`hA` olmadan) `A n ≠ 0` gerektirir. -/
theorem x_succ_implies_A_ne_zero (n : ℕ)
    (h : x (n + 1) = (x n + (n + 1 : ℚ)) / (1 - (n + 1 : ℚ) * x n)) :
    A n ≠ 0 := by
  intro hA0
  have hBne : B n ≠ 0 := by
    intro hB0
    have hpos := A_sq_add_B_sq_pos n
    rw [hA0, hB0] at hpos
    norm_num at hpos
  have hxn : x n = 0 := by simp [x, hA0]
  have hAn1 : A (n + 1) = -((n + 1 : ℤ) * B n) := by rw [A_succ, hA0]; ring
  have hBn1 : B (n + 1) = B n := by rw [B_succ, hA0]; ring
  have hBq : (B n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hBne
  have hn1q : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [hxn] at h
  simp only [zero_add, mul_zero, sub_zero, div_one] at h
  unfold x at h
  rw [hAn1, hBn1] at h
  push_cast at h
  have hden : -(((n : ℚ) + 1) * (B n : ℚ)) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero hn1q hBq)
  have hmul := (div_eq_iff hden).mp h
  have hsq : ((n : ℚ) + 1) ^ 2 = -1 := by
    apply mul_right_cancel₀ hBq
    linarith
  nlinarith

/-- Duzeltilmis `x_succ` teoremi (`hA : A n ≠ 0` hipotezi ile). -/
theorem x_succ_fixed (n : ℕ) (hA : A n ≠ 0) :
    x (n + 1) = (x n + (n + 1 : ℚ)) / (1 - (n + 1 : ℚ) * x n) := by
  unfold x
  rw [A_succ, B_succ]
  push_cast
  have hAq : (A n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  by_cases hden : (A n : ℚ) - ((n : ℚ) + 1) * (B n : ℚ) = 0
  · have hden2 : 1 - ((n : ℚ) + 1) * ((B n : ℚ) / (A n : ℚ)) = 0 := by
      field_simp [hAq]
      linarith
    rw [hden, hden2, div_zero, div_zero]
  · field_simp [hAq, hden]

#print axioms x_succ_implies_A_ne_zero
#print axioms x_succ_fixed

end Arxiv260705739MathlibAudit
