module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter

namespace Erdos809Bridge

/-- Lightweight equivalence formulation matching `Asymptotics.IsEquivalent` for
`g n ~[atTop] n^2 / 8` and deriving `erdos_809.variants.burr_erdos_graham_sos`
with explicit constant `c = 1 / 16`. -/
theorem burr_erdos_graham_sos_of_isLittleO_bound
    (g : ℕ → ℕ)
    (heq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(g n : ℝ) - (n : ℝ) ^ 2 / 8| ≤ ε * ((n : ℝ) ^ 2 / 8)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (g n : ℝ) := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  have hhalf := heq (1 / 2) (by norm_num)
  filter_upwards [hhalf] with n hn
  have h1 := (abs_le.mp hn).1
  linarith

/-- Sharp family version: for any constant `c < 1 / 8`, `g n ~[atTop] n^2 / 8`
eventually exceeds `c * n^2`. -/
theorem burr_erdos_graham_sos_sharp_const
    (g : ℕ → ℕ)
    (heq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(g n : ℝ) - (n : ℝ) ^ 2 / 8| ≤ ε * ((n : ℝ) ^ 2 / 8))
    (c : ℝ) (hc : c < 1 / 8) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (g n : ℝ) := by
  have hε : 0 < 1 - 8 * c := by linarith
  have hbound := heq (1 - 8 * c) hε
  filter_upwards [hbound] with n hn
  have h1 := (abs_le.mp hn).1
  linarith

#print axioms burr_erdos_graham_sos_of_isLittleO_bound
#print axioms burr_erdos_graham_sos_sharp_const

end Erdos809Bridge
