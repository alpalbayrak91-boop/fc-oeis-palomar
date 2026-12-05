/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Alp Albayrak.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Solution: OEIS A189286 (`conjecture_2`, exact root limit 64)

Elementary squeeze-theorem proof that `a(n)^(1/n) -> 64` as `n -> infinity`
via exact binomial bounds `64^n / (12 * n^2) <= a(n) <= 8 * n * 64^n` for `n >= 1`.
-/

@[expose] public section

namespace OeisA189286

/-- The term `C(6k, 3k) * C(3k, k)` appearing in the convolution sum. -/
def tTerm (k : ℕ) : ℚ := ((6 * k).choose (3 * k) * (3 * k).choose k : ℕ)

/-- Normalized convolution sequence OEIS A189286. -/
def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), tTerm k * tTerm (n - k)) /
    (((2 * (n : ℚ)) - 1) * ((3 * n).choose n : ℚ))

private lemma choose_6k_3k_le (k : ℕ) : (6 * k).choose (3 * k) ≤ 64 ^ k := by
  have h1 : (6 * k).choose (3 * k) ≤ ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  have h2 : (2 : ℕ) ^ (6 * k) = 64 ^ k := by rw [pow_mul]; norm_num
  omega

private lemma pow_64_le_choose_6k_3k (k : ℕ) : 64 ^ k ≤ (6 * k + 1) * (6 * k).choose (3 * k) := by
  have h1 : (2 : ℕ) ^ (6 * k) = ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j :=
    (Nat.sum_range_choose (6 * k)).symm
  have h2 : ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j ≤
      ∑ _j ∈ Finset.range (6 * k + 1), (6 * k).choose (3 * k) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hmid : 6 * k / 2 = 3 * k := by omega
    simpa [hmid] using Nat.choose_le_middle j (6 * k)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  have h3 : (2 : ℕ) ^ (6 * k) = 64 ^ k := by rw [pow_mul]; norm_num
  omega

private lemma four_pow_mul_choose_3k_k_le (k : ℕ) : 4 ^ k * (3 * k).choose k ≤ 27 ^ k := by
  have hbin : (1 + 2 : ℕ) ^ (3 * k) =
      ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m :=
    add_pow 1 2 (3 * k)
  have h1 : 1 ^ k * 2 ^ (3 * k - k) * (3 * k).choose k ≤ (1 + 2 : ℕ) ^ (3 * k) := by
    rw [hbin]
    exact Finset.single_le_sum
      (f := fun m => 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h2 : 1 ^ k * 2 ^ (3 * k - k) = 4 ^ k := by
    rw [one_pow, one_mul, show 3 * k - k = 2 * k by omega, pow_mul]; norm_num
  have h3 : (1 + 2 : ℕ) ^ (3 * k) = 27 ^ k := by
    rw [show (1 + 2 : ℕ) = 3 by rfl, pow_mul]; norm_num
  rw [h2, h3] at h1
  exact h1

private lemma term_3k_le_peak (k m : ℕ) (hm : m ≤ 3 * k) :
    2 ^ (3 * k - m) * (3 * k).choose m ≤ 2 ^ (2 * k) * (3 * k).choose k := by
  have hstep_inc : ∀ j < k,
      2 ^ (3 * k - j) * (3 * k).choose j ≤ 2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1) := by
    intro j hj
    have hmul := Nat.choose_succ_right_eq (3 * k) j
    have hpow : 2 ^ (3 * k - j) = 2 * 2 ^ (3 * k - (j + 1)) := by
      rw [show 3 * k - j = (3 * k - (j + 1)) + 1 by omega, pow_succ']
    have hle : (2 ^ (3 * k - j) * (3 * k).choose j) * (j + 1) ≤
        (2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1)) * (j + 1) := by
      rw [hpow, mul_assoc (2 ^ (3 * k - (j + 1))), hmul]
      have : 2 * (j + 1) ≤ 3 * k - j := by omega
      calc 2 * 2 ^ (3 * k - (j + 1)) * (3 * k).choose j * (j + 1)
          = 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (2 * (j + 1))) := by ring
        _ ≤ 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (3 * k - j)) := by gcongr
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  have hstep_dec : ∀ j, k ≤ j → j < 3 * k →
      2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1) ≤ 2 ^ (3 * k - j) * (3 * k).choose j := by
    intro j hkj hj
    have hmul := Nat.choose_succ_right_eq (3 * k) j
    have hpow : 2 ^ (3 * k - j) = 2 * 2 ^ (3 * k - (j + 1)) := by
      rw [show 3 * k - j = (3 * k - (j + 1)) + 1 by omega, pow_succ']
    have hle : (2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1)) * (j + 1) ≤
        (2 ^ (3 * k - j) * (3 * k).choose j) * (j + 1) := by
      rw [hpow, mul_assoc (2 ^ (3 * k - (j + 1))), hmul]
      have : 3 * k - j ≤ 2 * (j + 1) := by omega
      calc 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (3 * k - j))
          ≤ 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (2 * (j + 1))) := by gcongr
        _ = 2 * 2 ^ (3 * k - (j + 1)) * (3 * k).choose j * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  by_cases hmk : m ≤ k
  · have : ∀ d, m + d ≤ k →
        2 ^ (3 * k - m) * (3 * k).choose m ≤ 2 ^ (3 * k - (m + d)) * (3 * k).choose (m + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep_inc (m + d) (by omega))
    simpa [Nat.add_sub_cancel' hmk, show 3 * k - k = 2 * k by omega] using this (k - m) (by omega)
  · have hkm : k ≤ m := by omega
    have : ∀ d, k + d ≤ 3 * k →
        2 ^ (3 * k - (k + d)) * (3 * k).choose (k + d) ≤ 2 ^ (3 * k - k) * (3 * k).choose k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hstep_dec (k + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_cancel' hkm, show 3 * k - k = 2 * k by omega] using this (m - k) (by omega)

private lemma pow_27_le_choose_3k_k (k : ℕ) :
    27 ^ k ≤ (3 * k + 1) * (4 ^ k * (3 * k).choose k) := by
  have hbin : (1 + 2 : ℕ) ^ (3 * k) =
      ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m :=
    add_pow 1 2 (3 * k)
  have hsum : ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m ≤
      ∑ _m ∈ Finset.range (3 * k + 1), (2 ^ (2 * k) * (3 * k).choose k) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [one_pow, one_mul]
    exact term_3k_le_peak k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have h2 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have h3 : (1 + 2 : ℕ) ^ (3 * k) = 27 ^ k := by
    rw [show (1 + 2 : ℕ) = 3 by rfl, pow_mul]; norm_num
  rw [h2] at hsum
  rw [h3] at hbin
  omega

private lemma tTerm_nat_le (k : ℕ) : (6 * k).choose (3 * k) * (3 * k).choose k ≤ 432 ^ k := by
  have h1 := choose_6k_3k_le k
  have h2 := four_pow_mul_choose_3k_k_le k
  have h3 : 4 ^ k * ((6 * k).choose (3 * k) * (3 * k).choose k) ≤ 4 ^ k * 432 ^ k := by
    calc 4 ^ k * ((6 * k).choose (3 * k) * (3 * k).choose k)
        = (6 * k).choose (3 * k) * (4 ^ k * (3 * k).choose k) := by ring
      _ ≤ 64 ^ k * 27 ^ k := Nat.mul_le_mul h1 h2
      _ = (64 * 27) ^ k := (Nat.mul_pow 64 27 k).symm
      _ = (4 * 432) ^ k := by norm_num
      _ = 4 ^ k * 432 ^ k := Nat.mul_pow 4 432 k
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

private lemma a_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤ (a n : ℝ) := by
  have hpos_den1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpos_ch : (0 : ℝ) < ((3 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 3 * n)
  have hsum : (tTerm n : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ) := by
    have h0 := Finset.single_le_sum
      (f := fun k => (tTerm k : ℝ) * (tTerm (n - k) : ℝ))
      (fun k _ => by
        have hk1 : (0 : ℝ) ≤ (tTerm k : ℝ) := by unfold tTerm; positivity
        have hk2 : (0 : ℝ) ≤ (tTerm (n - k) : ℝ) := by unfold tTerm; positivity
        exact mul_nonneg hk1 hk2)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    have ht0 : (tTerm 0 : ℝ) = 1 := by simp [tTerm]
    simpa [ht0] using h0
  have ha_eq : (a n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    unfold a
    push_cast
    rfl
  rw [ha_eq]
  have hstep1 : ((6 * n).choose (3 * n) : ℝ) / (2 * (n : ℝ) - 1) ≤
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    rw [div_le_div_iff₀ hpos_den1 (mul_pos hpos_den1 hpos_ch)]
    have ht_eq : (tTerm n : ℝ) = ((6 * n).choose (3 * n) : ℝ) * ((3 * n).choose n : ℝ) := by
      unfold tTerm; push_cast; rfl
    calc ((6 * n).choose (3 * n) : ℝ) * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ))
        = (tTerm n : ℝ) * (2 * (n : ℝ) - 1) := by rw [ht_eq]; ring
      _ ≤ (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) *
            (2 * (n : ℝ) - 1) := by gcongr
  have hch_lb : (64 : ℝ) ^ n ≤ (6 * (n : ℝ) + 1) * ((6 * n).choose (3 * n) : ℝ) := by
    exact_mod_cast pow_64_le_choose_6k_3k n
  have hpoly : (6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) ≤ 12 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hstep2 : (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤
      ((6 * n).choose (3 * n) : ℝ) / (2 * (n : ℝ) - 1) := by
    have hpos12 : (0 : ℝ) < 12 * (n : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos12 hpos_den1]
    have hmul1 : (64 : ℝ) ^ n * (2 * (n : ℝ) - 1) ≤
        ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := by
      calc (64 : ℝ) ^ n * (2 * (n : ℝ) - 1)
          ≤ ((6 * (n : ℝ) + 1) * ((6 * n).choose (3 * n) : ℝ)) * (2 * (n : ℝ) - 1) := by gcongr
        _ = ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := by ring
    calc (64 : ℝ) ^ n * (2 * (n : ℝ) - 1)
        ≤ ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := hmul1
      _ ≤ (12 * (n : ℝ) ^ 2) * ((6 * n).choose (3 * n) : ℝ) := by gcongr
      _ = ((6 * n).choose (3 * n) : ℝ) * (12 * (n : ℝ) ^ 2) := by ring
  exact hstep2.trans hstep1

private lemma a_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ (8 * (n : ℝ)) * (64 : ℝ) ^ n := by
  have hpos_den1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpos_ch : (0 : ℝ) < ((3 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 3 * n)
  have ha_eq : (a n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    unfold a; push_cast; rfl
  rw [ha_eq, div_le_iff₀ (mul_pos hpos_den1 hpos_ch)]
  have hsum : ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ) ≤
      ((n : ℝ) + 1) * (432 : ℝ) ^ n := by
    calc ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)
        ≤ ∑ _k ∈ Finset.range (n + 1), (432 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have ht1 : (tTerm k : ℝ) ≤ (432 : ℝ) ^ k := by
            unfold tTerm; exact_mod_cast tTerm_nat_le k
          have ht2 : (tTerm (n - k) : ℝ) ≤ (432 : ℝ) ^ (n - k) := by
            unfold tTerm; exact_mod_cast tTerm_nat_le (n - k)
          calc (tTerm k : ℝ) * (tTerm (n - k) : ℝ)
              ≤ (432 : ℝ) ^ k * (432 : ℝ) ^ (n - k) :=
                mul_le_mul ht1 ht2 (by unfold tTerm; positivity) (by positivity)
            _ = (432 : ℝ) ^ (k + (n - k)) := (pow_add 432 k (n - k)).symm
            _ = (432 : ℝ) ^ n := by rw [Nat.add_sub_cancel' hk_le]
      _ = ((n : ℝ) + 1) * (432 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h27 : (27 : ℝ) ^ n ≤ (3 * (n : ℝ) + 1) * ((4 : ℝ) ^ n * ((3 * n).choose n : ℝ)) := by
    exact_mod_cast pow_27_le_choose_3k_k n
  have hpoly : ((n : ℝ) + 1) * (3 * (n : ℝ) + 1) ≤ (8 * (n : ℝ)) * (2 * (n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hmul : ((n : ℝ) + 1) * (432 : ℝ) ^ n * (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n ≤
      (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) *
        (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by
    have h432 : (432 : ℝ) ^ n * (4 : ℝ) ^ n = (64 : ℝ) ^ n * (27 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc ((n : ℝ) + 1) * (432 : ℝ) ^ n * (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n
        = (((n : ℝ) + 1) * (3 * (n : ℝ) + 1)) * ((432 : ℝ) ^ n * (4 : ℝ) ^ n) := by ring
      _ = (((n : ℝ) + 1) * (3 * (n : ℝ) + 1)) * ((64 : ℝ) ^ n * (27 : ℝ) ^ n) := by rw [h432]
      _ ≤ ((8 * (n : ℝ)) * (2 * (n : ℝ) - 1)) * ((64 : ℝ) ^ n *
            ((3 * (n : ℝ) + 1) * ((4 : ℝ) ^ n * ((3 * n).choose n : ℝ)))) := by gcongr
      _ = (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) *
            (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by ring
  have hpos_fac : (0 : ℝ) < (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by positivity
  have hstep : ((n : ℝ) + 1) * (432 : ℝ) ^ n ≤
      (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    nlinarith [hmul, hpos_fac]
  exact hsum.trans hstep

private lemma tendsto_const_mul_pow_rpow_inv (C : ℝ) (hC : 0 < C) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ => (C * (n : ℝ) ^ d) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ => (Real.log C + (d : ℝ) * Real.log (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
    have h2 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun n : ℕ => (d : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h2.const_mul (d : ℝ)
    have h4 := h1.add h3
    simp only [add_zero] at h4
    refine h4.congr fun n => ?_
    ring
  have hexp : Filter.Tendsto
      (fun n : ℕ => Real.exp ((Real.log C + (d : ℝ) * Real.log (n : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
  ring

/--
Conjecture (i): `a(n)^(1/n)` tends to `64` as `n` tends to infinity.
- _Zhi-Wei Sun_, Apr 19 2011
-/
theorem conjecture_2 :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 64) := by
  have hlb : Filter.Tendsto (fun n : ℕ => (64 : ℝ) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 64) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := (64 : ℝ))).div
        (tendsto_const_mul_pow_rpow_inv 12 (by norm_num) 2) one_ne_zero
  have hub : Filter.Tendsto (fun n : ℕ => (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * (64 : ℝ))
      Filter.atTop (nhds 64) := by
    simpa using (tendsto_const_mul_pow_rpow_inv 8 (by norm_num) 1).mul_const (64 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h64 : ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn_ne, Real.rpow_one]
    calc (64 : ℝ) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ))
        = ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) := by rw [h64]
      _ = ((64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) :=
          (Real.div_rpow (by positivity) (by positivity) _).symm
      _ ≤ (a n : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (a_lower_bound n hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h64 : ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn_ne, Real.rpow_one]
    have ha_nn : (0 : ℝ) ≤ (a n : ℝ) :=
      (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2)).trans (a_lower_bound n hn)
    calc (a n : ℝ) ^ (1 / (n : ℝ))
        ≤ ((8 * (n : ℝ)) * (64 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow ha_nn (a_upper_bound n hn) (by positivity)
      _ = (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
          rw [pow_one, Real.mul_rpow (by positivity) (by positivity)]
      _ = (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * 64 := by rw [h64]


end OeisA189286
