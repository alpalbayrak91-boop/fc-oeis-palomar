module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter Asymptotics

namespace Erdos809IsEquivalentBridge

/-- Direct bridge from Mathlib's `Asymptotics.IsEquivalent` (`~[atTop]`), matching the exact
asymptotic statement in `FormalConjectures/ErdosProblems/809.lean` (`erdos_809`), to the
quadratic lower bound of `erdos_809.variants.burr_erdos_graham_sos` with explicit `c = 1 / 16`. -/
theorem burr_erdos_graham_sos_of_isEquivalent
    (g : ℕ → ℕ)
    (heq : (fun n : ℕ => (g n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / 8)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (g n : ℝ) := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(g n : ℝ) - (n : ℝ) ^ 2 / 8‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ 2 / 8‖ :=
    heq.isLittleO.bound (by norm_num)
  filter_upwards [hbound] with n hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
  have h1 := (abs_le.mp hn).1
  linarith

/-- Sharp constant family directly from `Asymptotics.IsEquivalent`:
for every `c < 1 / 8`, `(fun n => (g n : ℝ)) ~[atTop] (fun n => (n : ℝ) ^ 2 / 8)`
implies `∀ᶠ n in atTop, c * (n : ℝ) ^ 2 ≤ (g n : ℝ)`. -/
theorem burr_erdos_graham_sos_sharp_of_isEquivalent
    (g : ℕ → ℕ)
    (heq : (fun n : ℕ => (g n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / 8))
    (c : ℝ) (hc : c < 1 / 8) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (g n : ℝ) := by
  have hε : 0 < 1 - 8 * c := by linarith
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(g n : ℝ) - (n : ℝ) ^ 2 / 8‖ ≤ (1 - 8 * c) * ‖(n : ℝ) ^ 2 / 8‖ :=
    heq.isLittleO.bound hε
  filter_upwards [hbound] with n hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
  have h1 := (abs_le.mp hn).1
  linarith

/-- Concrete instantiation for any family `f : ℕ → ℕ → ℕ` (such as
`fun k n => strongChromaticNum (cycleGraph (2 * k + 1)) n (n ^ 2 / 4 + 1)`):
`erdos_809` implies `erdos_809.variants.burr_erdos_graham_sos` directly. -/
theorem erdos_809_implies_burr_erdos_graham_sos
    (f : ℕ → ℕ → ℕ)
    (h809 : ∀ k, 3 ≤ k → (fun n : ℕ => (f k n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / 8))
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (f k n : ℝ) :=
  burr_erdos_graham_sos_of_isEquivalent (f k) (h809 k hk)

#print axioms burr_erdos_graham_sos_of_isEquivalent
#print axioms burr_erdos_graham_sos_sharp_of_isEquivalent
#print axioms erdos_809_implies_burr_erdos_graham_sos

end Erdos809IsEquivalentBridge
