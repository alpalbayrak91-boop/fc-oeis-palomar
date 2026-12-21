module

public import SmithNumberDefs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Positivity

@[expose] public section


/-
What this file proves:
- `SmithNumber.mcdaniel_infinitely_many_smith_numbers`: McDaniel's Theorem (1987),
  proving unconditionally that there are infinitely many base-10 Smith numbers.
- Universal symbolic proof for all k >= 1 via N_k = c_k * (10^(6k) - 1) * 10^(r_k),
  using the exact inequality 10^(digitSum 10 p) <= p^9 for every prime p.

What this file does NOT prove:
- Does not prove the open conjecture `SmithNumber.infinite_smith_brothers`
  (infinitely many consecutive Smith numbers).
- Does not prove results for bases b != 10.
-/

namespace SmithNumber

private lemma digitSum_ten_zero : digitSum 10 0 = 0 := by
  simp [digitSum]

private lemma digitSum_ten_eq (n : ℕ) : digitSum 10 n = n % 10 + digitSum 10 (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [digitSum]
  · simp only [digitSum, Nat.digits_def' (by decide : 1 < 10) hn, List.sum_cons]

private lemma digitSum_ten_add_mul_pow (a b m : ℕ) (ha : a < 10 ^ m) :
    digitSum 10 (a + b * 10 ^ m) = digitSum 10 a + digitSum 10 b := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [digitSum_ten_zero]
  | succ m ih =>
    have hpow : 10 ^ (m + 1) = 10 ^ m * 10 := by ring
    have hmod : (a + b * 10 ^ (m + 1)) % 10 = a % 10 := by
      rw [hpow, ← mul_assoc, Nat.add_mul_mod_self_right]
    have hdiv : (a + b * 10 ^ (m + 1)) / 10 = a / 10 + b * 10 ^ m := by
      rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 10)]
    have hadiv : a / 10 < 10 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [hpow] using ha
    rw [digitSum_ten_eq (a + b * 10 ^ (m + 1)), hmod, hdiv, ih (a / 10) hadiv,
        digitSum_ten_eq a]
    omega

private lemma digitSum_ten_mul_pow (n r : ℕ) :
    digitSum 10 (n * 10 ^ r) = digitSum 10 n := by
  simpa [digitSum_ten_zero] using digitSum_ten_add_mul_pow 0 n r (by positivity)

private lemma digitSum_ten_le_nine_mul (m k : ℕ) (hm : m < 10 ^ k) :
    digitSum 10 m ≤ 9 * k := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [digitSum_ten_zero]
  | succ k ih =>
    have hdiv : m / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [pow_succ] using hm
    have h1 := ih (m / 10) hdiv
    have h2 := Nat.mod_lt m (by decide : 0 < 10)
    rw [digitSum_ten_eq m]
    omega

private lemma eq_pow_sub_one_of_digitSum_ten_eq (m k : ℕ) (hm : m < 10 ^ k)
    (hs : digitSum 10 m = 9 * k) : m = 10 ^ k - 1 := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    rfl
  | succ k ih =>
    have hdiv : m / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [pow_succ] using hm
    have hle := digitSum_ten_le_nine_mul (m / 10) k hdiv
    have hmodlt := Nat.mod_lt m (by decide : 0 < 10)
    rw [digitSum_ten_eq m] at hs
    have hmod9 : m % 10 = 9 := by omega
    have hsdiv : digitSum 10 (m / 10) = 9 * k := by omega
    have hq := ih (m / 10) hdiv hsdiv
    have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have hm_decomp : m = 10 * (m / 10) + m % 10 := (Nat.div_add_mod m 10).symm
    rw [hm_decomp, hq, hmod9]
    omega

private lemma digitSum_ten_pow_sub_one (m : ℕ) : digitSum 10 (10 ^ m - 1) = 9 * m := by
  induction m with
  | zero => simp [digitSum_ten_zero]
  | succ m ih =>
    have hpos : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
    have heq : 10 ^ (m + 1) - 1 = 9 + (10 ^ m - 1) * 10 ^ 1 := by
      rw [pow_one, pow_succ]
      omega
    rw [heq, digitSum_ten_add_mul_pow 9 (10 ^ m - 1) 1 (by decide), ih]
    have hd9 : digitSum 10 9 = 9 := by decide
    omega

private lemma digitSum_ten_mul_pow_sub_one_small (c m : ℕ) (hc1 : 1 ≤ c) (hc9 : c ≤ 9)
    (hm : 1 ≤ m) : digitSum 10 (c * (10 ^ m - 1)) = 9 * m := by
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
  have hc_le : c ≤ 10 ^ m := by
    calc c ≤ 9 := hc9
      _ ≤ 10 ^ 1 := by decide
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpowm1 : 1 ≤ 10 ^ (m - 1) := Nat.one_le_pow (m - 1) 10 (by decide)
  have hm_eq : 10 ^ m = 10 * 10 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hdecomp : c * (10 ^ m - 1) = (10 ^ m - c) + (c - 1) * 10 ^ m := by
    zify [hpow, hc1, hc_le]
    ring
  have hlt : 10 ^ m - c < 10 ^ m := by omega
  have hsub : 10 ^ m - c = (10 - c) + (10 ^ (m - 1) - 1) * 10 ^ 1 := by
    rw [pow_one, hm_eq]
    omega
  rw [hdecomp, digitSum_ten_add_mul_pow _ _ m hlt, hsub,
      digitSum_ten_add_mul_pow _ _ 1 (by omega), digitSum_ten_pow_sub_one]
  have hdc1 : digitSum 10 (c - 1) = c - 1 := by
    have : c - 1 < 10 := by omega
    rw [digitSum_ten_eq (c - 1), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, digitSum_ten_zero]
    omega
  have hd10c : digitSum 10 (10 - c) = 10 - c := by
    have : 10 - c < 10 := by omega
    rw [digitSum_ten_eq (10 - c), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, digitSum_ten_zero]
    omega
  rw [hdc1, hd10c]
  omega

private lemma digitSum_ten_15_mul_pow_sub_one (m : ℕ) (hm : 2 ≤ m) :
    digitSum 10 (15 * (10 ^ m - 1)) = 9 * m := by
  have hpow : 15 ≤ 10 ^ m := by
    calc 15 ≤ 10 ^ 2 := by decide
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpow1 : 1 ≤ 10 ^ m := by omega
  have hpow2 : 10 ^ m = 100 * 10 ^ (m - 2) := by
    have : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [this, pow_add, show (10 ^ 2 : ℕ) = 100 by decide, mul_comm]
  have hpowm2 : 1 ≤ 10 ^ (m - 2) := Nat.one_le_pow (m - 2) 10 (by decide)
  have hdecomp : 15 * (10 ^ m - 1) = (10 ^ m - 15) + 14 * 10 ^ m := by
    zify [hpow, hpow1]
    ring
  have hlt : 10 ^ m - 15 < 10 ^ m := by omega
  have hsub : 10 ^ m - 15 = 85 + (10 ^ (m - 2) - 1) * 10 ^ 2 := by
    rw [show (10 ^ 2 : ℕ) = 100 by decide, hpow2]
    omega
  rw [hdecomp, digitSum_ten_add_mul_pow _ _ m hlt, hsub,
      digitSum_ten_add_mul_pow 85 _ 2 (by decide), digitSum_ten_pow_sub_one]
  have hd85 : digitSum 10 85 = 13 := by decide
  have hd14 : digitSum 10 14 = 5 := by decide
  rw [hd85, hd14]
  omega

private lemma primeFactorsDigitSum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeFactorsDigitSum 10 (a * b) = primeFactorsDigitSum 10 a + primeFactorsDigitSum 10 b := by
  unfold primeFactorsDigitSum
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [(hperm.map (digitSum 10)).sum_eq, List.map_append, List.sum_append]

private lemma primeFactorsDigitSum_eq_of_list {n : ℕ} (l : List ℕ)
    (hprod : l.prod = n) (hprime : ∀ p ∈ l, p.Prime) :
    primeFactorsDigitSum 10 n = (l.map (digitSum 10)).sum := by
  unfold primeFactorsDigitSum
  have hperm : List.Perm l n.primeFactorsList := Nat.primeFactorsList_unique hprod hprime
  exact ((hperm.symm).map (digitSum 10)).sum_eq

private lemma primeFactorsDigitSum_10 : primeFactorsDigitSum 10 10 = 7 := by
  rw [primeFactorsDigitSum_eq_of_list [2, 5] (by decide) (by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)]
  decide

private lemma primeFactorsDigitSum_ten_pow (r : ℕ) :
    primeFactorsDigitSum 10 (10 ^ r) = 7 * r := by
  induction r with
  | zero => simp [primeFactorsDigitSum]
  | succ r ih =>
    rw [pow_succ, primeFactorsDigitSum_mul (pow_ne_zero r (by decide)) (by decide), ih,
        primeFactorsDigitSum_10]
    omega

private lemma nine_dvd_ten_pow_sub_one (n : ℕ) : 9 ∣ 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨t, ht⟩
    have hpos : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    refine ⟨10 * t + 1, ?_⟩
    have h1 : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ']
    omega

private lemma sub_one_dvd_pow_sub_one (a k : ℕ) (ha : 1 ≤ a) : a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    have hpos : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    refine ⟨a * t + 1, ?_⟩
    have h1 : a ^ (k + 1) = a * a ^ k := by rw [pow_succ']
    have h2 : a * (a ^ k - 1) = a * a ^ k - a := by simpa using Nat.mul_sub_left_distrib a (a ^ k) 1
    have h3 : a ≤ a * a ^ k := Nat.le_mul_of_pos_right a hpos
    have h4 : a * a ^ k - 1 = a * (a ^ k - 1) + (a - 1) := by omega
    rw [h1, h4, ht]
    ring

private lemma list_map_prod_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private lemma ten_pow_length_digits_sub_one_le : ∀ m : ℕ, 0 < m →
    10 ^ ((Nat.digits 10 m).length - 1) ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [Nat.digits_def' (by decide : 1 < 10) hm, List.length_cons, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (m / 10) with hq0 | hqpos
    · rw [hq0]; simp; omega
    · have hlt : m / 10 < m := Nat.div_lt_self hm (by decide)
      have hrec := ih (m / 10) hlt hqpos
      have hlen_pos : 1 ≤ (Nat.digits 10 (m / 10)).length := by
        rw [Nat.digits_def' (by decide : 1 < 10) hqpos, List.length_cons]
        omega
      have hpow : 10 ^ (Nat.digits 10 (m / 10)).length =
          10 * 10 ^ ((Nat.digits 10 (m / 10)).length - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hlen_pos, pow_succ']
      rw [hpow]
      have hmul : 10 * (m / 10) ≤ m := Nat.mul_div_le m 10
      omega

private lemma pow_digitSum_le_pow_nine (m : ℕ) (hm2 : 2 ≤ m)
    (hne : ∀ d : ℕ, m ≠ 10 ^ d - 1) : 10 ^ (digitSum 10 m) ≤ m ^ 9 := by
  have hm_pos : 0 < m := by omega
  let d := (Nat.digits 10 m).length
  have hd_pos : 1 ≤ d := by
    dsimp [d]
    rw [Nat.digits_def' (by decide : 1 < 10) hm_pos, List.length_cons]
    omega
  have hlt : m < 10 ^ d := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hge : 10 ^ (d - 1) ≤ m := ten_pow_length_digits_sub_one_le m hm_pos
  by_cases hle : digitSum 10 m ≤ 9 * (d - 1)
  · calc 10 ^ digitSum 10 m ≤ 10 ^ (9 * (d - 1)) := Nat.pow_le_pow_right (by decide) hle
      _ = (10 ^ (d - 1)) ^ 9 := by rw [← pow_mul, mul_comm]
      _ ≤ m ^ 9 := Nat.pow_le_pow_left hge 9
  · have hgt : 9 * (d - 1) < digitSum 10 m := by omega
    have hupper : digitSum 10 m ≤ 9 * d := digitSum_ten_le_nine_mul m d hlt
    have hneq_top : digitSum 10 m ≠ 9 * d := fun heq => hne d (eq_pow_sub_one_of_digitSum_ten_eq m d hlt heq)
    let s := digitSum 10 m - 9 * (d - 1)
    have hs1 : 1 ≤ s := by omega
    have hs8 : s ≤ 8 := by omega
    have hsum_eq : digitSum 10 m = 9 * (d - 1) + s := by omega
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · have hm_lt10 : m < 10 := by simpa [← hd1] using hlt
      have hm_ne9 : m ≠ 9 := by simpa using hne 1
      have hm_le8 : m ≤ 8 := by omega
      interval_cases m <;> decide
    · by_cases hs2 : 2 ≤ s
      · have hm_ge_s : s * 10 ^ (d - 1) ≤ m := by
          by_contra hlt_s
          push Not at hlt_s
          have hq_lt : m / 10 ^ (d - 1) < s :=
            Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt_s)
          have hq_le : digitSum 10 (m / 10 ^ (d - 1)) ≤ s - 1 := by
            have hq_lt10 : m / 10 ^ (d - 1) < 10 := by omega
            have hq_ds : digitSum 10 (m / 10 ^ (d - 1)) = m / 10 ^ (d - 1) := by
              rw [digitSum_ten_eq, Nat.div_eq_of_lt hq_lt10, Nat.mod_eq_of_lt hq_lt10,
                  digitSum_ten_zero]
              omega
            omega
          have hr_le : digitSum 10 (m % 10 ^ (d - 1)) ≤ 9 * (d - 1) :=
            digitSum_ten_le_nine_mul _ _ (Nat.mod_lt m (by positivity))
          have hdecomp : m = m % 10 ^ (d - 1) + (m / 10 ^ (d - 1)) * 10 ^ (d - 1) := by
            rw [add_comm, mul_comm, Nat.div_add_mod]
          have hds : digitSum 10 m = digitSum 10 (m % 10 ^ (d - 1)) +
              digitSum 10 (m / 10 ^ (d - 1)) := by
            conv_lhs => rw [hdecomp]
            exact digitSum_ten_add_mul_pow _ _ (d - 1) (Nat.mod_lt m (by positivity))
          omega
        have hs_pow : 10 ^ s ≤ s ^ 9 := by interval_cases s <;> decide
        calc 10 ^ digitSum 10 m = 10 ^ (9 * (d - 1) + s) := by rw [hsum_eq]
          _ = 10 ^ s * (10 ^ (d - 1)) ^ 9 := by
            rw [pow_add, mul_comm (10 ^ (9 * (d - 1))), mul_comm 9 (d - 1), pow_mul]
          _ ≤ s ^ 9 * (10 ^ (d - 1)) ^ 9 := Nat.mul_le_mul_right _ hs_pow
          _ = (s * 10 ^ (d - 1)) ^ 9 := by rw [← mul_pow]
          _ ≤ m ^ 9 := Nat.pow_le_pow_left hm_ge_s 9
      · have hs_eq1 : s = 1 := by omega
        have hm_ge_19 : 19 * 10 ^ (d - 2) ≤ m := by
          by_contra hlt_19
          push Not at hlt_19
          have hq_lt : m / 10 ^ (d - 2) < 19 :=
            Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt_19)
          have hq_le : digitSum 10 (m / 10 ^ (d - 2)) ≤ 9 := by
            have : m / 10 ^ (d - 2) ≤ 18 := by omega
            interval_cases (m / 10 ^ (d - 2)) <;> decide
          have hr_le : digitSum 10 (m % 10 ^ (d - 2)) ≤ 9 * (d - 2) :=
            digitSum_ten_le_nine_mul _ _ (Nat.mod_lt m (by positivity))
          have hdecomp : m = m % 10 ^ (d - 2) + (m / 10 ^ (d - 2)) * 10 ^ (d - 2) := by
            rw [add_comm, mul_comm, Nat.div_add_mod]
          have hds : digitSum 10 m = digitSum 10 (m % 10 ^ (d - 2)) +
              digitSum 10 (m / 10 ^ (d - 2)) := by
            conv_lhs => rw [hdecomp]
            exact digitSum_ten_add_mul_pow _ _ (d - 2) (Nat.mod_lt m (by positivity))
          omega
        have hpow_d : 10 ^ (9 * (d - 1) + 1) = 10 ^ 10 * (10 ^ (d - 2)) ^ 9 := by
          have hexp : 9 * (d - 1) + 1 = 10 + (d - 2) * 9 := by omega
          rw [hexp, pow_add, pow_mul]
        have h19 : 10 ^ 10 ≤ 19 ^ 9 := by decide
        calc 10 ^ digitSum 10 m = 10 ^ (9 * (d - 1) + 1) := by rw [hsum_eq, hs_eq1]
          _ = 10 ^ 10 * (10 ^ (d - 2)) ^ 9 := hpow_d
          _ ≤ 19 ^ 9 * (10 ^ (d - 2)) ^ 9 := Nat.mul_le_mul_right _ h19
          _ = (19 * 10 ^ (d - 2)) ^ 9 := by rw [← mul_pow]
          _ ≤ m ^ 9 := Nat.pow_le_pow_left hm_ge_19 9

private lemma pow_primeFactorsDigitSum_le_pow_nine (n : ℕ) (hn : 0 < n) :
    10 ^ (primeFactorsDigitSum 10 n) ≤ n ^ 9 := by
  have hprod : (n.primeFactorsList.map (fun p => 10 ^ digitSum 10 p)).prod ≤
      (n.primeFactorsList.map (fun p => p ^ 9)).prod := by
    apply list_map_prod_le
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    apply pow_digitSum_le_pow_nine p hp_prime.two_le
    intro d hd
    rcases d with _ | _ | d
    · simp at hd; exact hp_prime.ne_zero hd
    · norm_num at hd; subst hd; exact absurd hp_prime (by decide)
    · have hdvd : 9 ∣ 10 ^ (d + 2) - 1 := nine_dvd_ten_pow_sub_one (d + 2)
      have hgt9 : 9 < 10 ^ (d + 2) - 1 := by
        have : 10 ^ 2 ≤ 10 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [← hd] at hdvd hgt9
      have h3 : 3 ∣ p := dvd_trans (by decide : 3 ∣ 9) hdvd
      rcases hp_prime.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hlhs : 10 ^ (primeFactorsDigitSum 10 n) =
      (n.primeFactorsList.map (fun p => 10 ^ digitSum 10 p)).prod := by
    unfold primeFactorsDigitSum
    induction n.primeFactorsList with
    | nil => simp
    | cons a l ih => simp [List.map_cons, List.sum_cons, List.prod_cons, pow_add, ih]
  have hrhs : (n.primeFactorsList.map (fun p => p ^ 9)).prod = n ^ 9 := by
    have hnp := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    conv_rhs => rw [← hnp]
    clear hprod hlhs
    induction n.primeFactorsList with
    | nil => simp
    | cons a l ih => simp [List.map_cons, List.prod_cons, mul_pow, ih]
  rw [hlhs, ← hrhs]
  exact hprod

private lemma primeFactorsDigitSum_999999 : primeFactorsDigitSum 10 (10 ^ 6 - 1) = 32 := by
  rw [primeFactorsDigitSum_eq_of_list [3, 3, 3, 7, 11, 13, 37] (by decide) (by
    intro p hp; simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  decide

private lemma gap_ge_22 (k : ℕ) (hk : 1 ≤ k) :
    primeFactorsDigitSum 10 (10 ^ (6 * k) - 1) + 22 ≤ 54 * k := by
  have hdvd : 10 ^ 6 - 1 ∣ 10 ^ (6 * k) - 1 := by
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one (10 ^ 6) k (by decide)
  rcases hdvd with ⟨M, hM⟩
  have hpos_lhs : 0 < 10 ^ (6 * k) - 1 := by
    have : 10 ^ 6 ≤ 10 ^ (6 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hM_pos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · simp at hM; omega
    · exact h
  have hsplit := primeFactorsDigitSum_mul (by decide : 10 ^ 6 - 1 ≠ 0) (by omega : M ≠ 0)
  rw [← hM] at hsplit
  have hbase : primeFactorsDigitSum 10 (10 ^ 6 - 1) = 32 := primeFactorsDigitSum_999999
  have hM_bound := pow_primeFactorsDigitSum_le_pow_nine M hM_pos
  have h10_53 : 10 ^ 53 < (10 ^ 6 - 1) ^ 9 := by decide
  have hlt : 10 ^ (primeFactorsDigitSum 10 (10 ^ (6 * k) - 1) + 21) < 10 ^ (54 * k) := by
    calc 10 ^ (primeFactorsDigitSum 10 (10 ^ (6 * k) - 1) + 21)
        = 10 ^ 53 * 10 ^ (primeFactorsDigitSum 10 M) := by
          rw [hsplit, hbase]; ring
      _ ≤ 10 ^ 53 * M ^ 9 := Nat.mul_le_mul_left _ hM_bound
      _ < (10 ^ 6 - 1) ^ 9 * M ^ 9 := Nat.mul_lt_mul_of_pos_right h10_53 (by positivity)
      _ = (10 ^ (6 * k) - 1) ^ 9 := by rw [← mul_pow, ← hM]
      _ < (10 ^ (6 * k)) ^ 9 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = 10 ^ (54 * k) := by rw [← pow_mul]; ring
  have hlt_exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
  omega

private lemma pfds_1 : primeFactorsDigitSum 10 1 = 0 := by
  rw [primeFactorsDigitSum_eq_of_list [] (by decide) (by simp)]; decide
private lemma pfds_2 : primeFactorsDigitSum 10 2 = 2 := by
  rw [primeFactorsDigitSum_eq_of_list [2] (by decide) (by intro p hp; simp at hp; subst hp; decide)]; decide
private lemma pfds_3 : primeFactorsDigitSum 10 3 = 3 := by
  rw [primeFactorsDigitSum_eq_of_list [3] (by decide) (by intro p hp; simp at hp; subst hp; decide)]; decide
private lemma pfds_4 : primeFactorsDigitSum 10 4 = 4 := by
  rw [primeFactorsDigitSum_eq_of_list [2, 2] (by decide) (by intro p hp; simp at hp; subst hp; decide)]; decide
private lemma pfds_5 : primeFactorsDigitSum 10 5 = 5 := by
  rw [primeFactorsDigitSum_eq_of_list [5] (by decide) (by intro p hp; simp at hp; subst hp; decide)]; decide
private lemma pfds_8 : primeFactorsDigitSum 10 8 = 6 := by
  rw [primeFactorsDigitSum_eq_of_list [2, 2, 2] (by decide) (by intro p hp; simp at hp; subst hp; decide)]; decide
private lemma pfds_15 : primeFactorsDigitSum 10 15 = 8 := by
  rw [primeFactorsDigitSum_eq_of_list [3, 5] (by decide) (by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)]; decide

private lemma exists_smith_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, 10 ^ (6 * k) - 1 ≤ N ∧ IsSmithNumber 10 N := by
  let D := 54 * k - primeFactorsDigitSum 10 (10 ^ (6 * k) - 1)
  have hD : 22 ≤ D := by
    have := gap_ge_22 k hk
    omega
  have hmod : ∃ c : ℕ, c ∈ ([1, 2, 3, 4, 5, 8, 15] : List ℕ) ∧
      primeFactorsDigitSum 10 c ≤ 8 ∧
      primeFactorsDigitSum 10 c % 7 = D % 7 := by
    have hrem := Nat.mod_lt D (by decide : 0 < 7)
    interval_cases h : D % 7
    · exact ⟨1, by simp, by rw [pfds_1]; decide, by rw [pfds_1]⟩
    · exact ⟨15, by simp, by rw [pfds_15], by rw [pfds_15]⟩
    · exact ⟨2, by simp, by rw [pfds_2]; decide, by rw [pfds_2]⟩
    · exact ⟨3, by simp, by rw [pfds_3]; decide, by rw [pfds_3]⟩
    · exact ⟨4, by simp, by rw [pfds_4]; decide, by rw [pfds_4]⟩
    · exact ⟨5, by simp, by rw [pfds_5]; decide, by rw [pfds_5]⟩
    · exact ⟨8, by simp, by rw [pfds_8]; decide, by rw [pfds_8]⟩
  rcases hmod with ⟨c, hc_mem, hsp_c, hmod_c⟩
  have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 8 ∨ c = 15 := by
    simpa using hc_mem
  have hc_pos : 0 < c := by
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let r := (D - primeFactorsDigitSum 10 c) / 7
  have hr_eq : 7 * r = D - primeFactorsDigitSum 10 c := by
    dsimp [r]
    apply Nat.mul_div_cancel'
    omega
  let N := c * (10 ^ (6 * k) - 1) * 10 ^ r
  refine ⟨N, ?_, by decide, ?_, ?_⟩
  · have h1 : 1 ≤ c * 10 ^ r := Nat.mul_pos hc_pos (by positivity)
    calc 10 ^ (6 * k) - 1 = (10 ^ (6 * k) - 1) * 1 := (mul_one _).symm
      _ ≤ (10 ^ (6 * k) - 1) * (c * 10 ^ r) := Nat.mul_le_mul_left _ h1
      _ = N := by dsimp [N]; ring
  · constructor
    · have hpow : 10 ^ 6 ≤ 10 ^ (6 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 1 < 10 ^ (6 * k) - 1 := by omega
      have h2 : 1 ≤ c * 10 ^ r := Nat.mul_pos hc_pos (by positivity)
      calc 1 < 10 ^ (6 * k) - 1 := h1
        _ ≤ (10 ^ (6 * k) - 1) * (c * 10 ^ r) := Nat.le_mul_of_pos_right _ h2
        _ = N := by dsimp [N]; ring
    · intro hprime
      have hdvd3 : 3 ∣ 10 ^ (6 * k) - 1 :=
        dvd_trans (by decide : 3 ∣ 9) (nine_dvd_ten_pow_sub_one (6 * k))
      have h3N : 3 ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd3 _) _
      rcases hprime.eq_one_or_self_of_dvd 3 h3N with h | h
      · omega
      · have hpow : 10 ^ 6 ≤ 10 ^ (6 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : 1 ≤ c * 10 ^ r := Nat.mul_pos hc_pos (by positivity)
        have hge : 10 ^ 6 - 1 ≤ N := by
          calc 10 ^ 6 - 1 ≤ 10 ^ (6 * k) - 1 := by omega
            _ ≤ (10 ^ (6 * k) - 1) * (c * 10 ^ r) := Nat.le_mul_of_pos_right _ h1
            _ = N := by dsimp [N]; ring
        omega
  · have hds : digitSum 10 N = 54 * k := by
      dsimp [N]
      rw [digitSum_ten_mul_pow]
      rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [digitSum_ten_mul_pow_sub_one_small 1 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_mul_pow_sub_one_small 2 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_mul_pow_sub_one_small 3 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_mul_pow_sub_one_small 4 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_mul_pow_sub_one_small 5 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_mul_pow_sub_one_small 8 (6 * k) (by decide) (by decide) (by omega)]; ring
      · rw [digitSum_ten_15_mul_pow_sub_one (6 * k) (by omega)]; ring
    have hpow_pos : 10 ^ (6 * k) - 1 ≠ 0 := by
      have : 10 ^ 6 ≤ 10 ^ (6 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpf : primeFactorsDigitSum 10 N =
        primeFactorsDigitSum 10 c + primeFactorsDigitSum 10 (10 ^ (6 * k) - 1) + 7 * r := by
      dsimp [N]
      rw [primeFactorsDigitSum_mul (Nat.mul_ne_zero (by omega) hpow_pos) (pow_ne_zero r (by decide)),
          primeFactorsDigitSum_mul (by omega) hpow_pos, primeFactorsDigitSum_ten_pow]
    rw [hds, hpf, hr_eq]
    have h54 : primeFactorsDigitSum 10 (10 ^ (6 * k) - 1) ≤ 54 * k := by
      have := gap_ge_22 k hk
      omega
    omega

/--
**McDaniel's Theorem (1987)**: Infinitely many base-`10` Smith numbers exist.
-/
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨N, hN_ge, hN_smith⟩ := exists_smith_ge (a + 1) (by omega)
  refine ⟨N, hN_smith, ?_⟩
  have hlt : a + 1 < 10 ^ (6 * (a + 1)) := by
    calc a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
      _ ≤ 10 ^ (a + 1) := Nat.pow_le_pow_left (by decide) (a + 1)
      _ ≤ 10 ^ (6 * (a + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end SmithNumber
