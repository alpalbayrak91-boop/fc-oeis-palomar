/- 
# Erdos Problem #912 — Erdos-Selfridge Two-Sided Order Bound (1982)

Target upstream statement (`google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/912.lean`, blob `23beef719ecfc3f6aea77738511b565e9c05382e`):
  `Erdos912.erdos_912.variants.selfridge :`
  `  (fun n => (h n : ℝ)) =Θ[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ))`

NE KANITLANDI (WHAT IS PROVED):
- The complete unconditional two-sided asymptotic order bound
  `h(n) =Θ[atTop] (n / Real.log n) ^ (1 / 2 : ℝ)` for `h n = (n !).factorization.frange.card`
  (Erdos-Selfridge 1982, [Er82c]), using only Mathlib's elementary Chebyshev bounds,
  Mathlib's `BoundingSieve` / Selberg quadratic-form diagonalization, and elementary
  multiplicative/Cauchy-Schwarz inequalities, with 0 `sorry` and standard axioms only.

NE KANITLANMADI (WHAT IS NOT PROVED):
- The open asymptotic conjecture `erdos_912` (`∃ c > 0, h(n) ~ c * (n / log n)^(1/2)`) and
  Tao's heuristic constant `erdos_912.variants.tao` (`c = sqrt(2 * pi)`) are NOT proved here.

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
-/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Nat Asymptotics ArithmeticFunction ArithmeticFunction.Moebius
open Filter Finset

namespace Erdos912

/-- If `n! = ∏_i p_i^{k_i}` is the factorization into distinct primes, then `h(n)` is the
number of distinct exponents `k_i`. -/
noncomputable def h (n : ℕ) : ℕ := (n !).factorization.frange.card

/-! ### Section 1: Legendre exponent bounds and upper bound on `h n` -/

private lemma factorization_factorial_eq_multiplicity {p n : ℕ} (hp : p.Prime) :
    (n !).factorization p = multiplicity p (n !) := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.factorization_def (n !) hp

private lemma factorization_factorial_eq_div {p n : ℕ} (hp : p.Prime) (hsq : n < p * p) :
    (n !).factorization p = n / p := by
  by_cases hn : n = 0
  · subst hn; simp
  · have : Fact p.Prime := ⟨hp⟩
    rw [factorization_factorial_eq_multiplicity hp]
    have hlt : n < p ^ 2 := by simpa [sq] using hsq
    have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow hn hlt
    rw [multiplicity_factorial hlog]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]

private lemma sub_one_mul_factorization_factorial_le {p n : ℕ} (hp : p.Prime) :
    (p - 1) * (n !).factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have : Fact p.Prime := ⟨hp⟩
    rw [factorization_factorial_eq_multiplicity hp]
    exact le_of_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn)

private lemma h_le_primeCounting_add_div (n x : ℕ) (hx : 2 ≤ x) :
    h n ≤ Nat.primeCounting x + n / x := by
  unfold h
  have hfrange : (n !).factorization.frange = (n !).factorization.support.image (n !).factorization := by
    ext k
    simp only [Finsupp.mem_frange, Finset.mem_image, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨hk, p, rfl⟩; exact ⟨p, hk, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, p, rfl⟩
  rw [hfrange]
  set S := (n !).factorization.support
  have hsplit : S = S.filter (· ≤ x) ∪ S.filter (fun p => x < p) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hpx : p ≤ x
      · exact Or.inl ⟨hp, hpx⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  rw [hsplit, Finset.image_union]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · calc ((S.filter (· ≤ x)).image (n !).factorization).card
        ≤ (S.filter (· ≤ x)).card := Finset.card_image_le
      _ ≤ (Nat.primesLE x).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, S, Finsupp.mem_support_iff] at hp
          exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hp.1)⟩
      _ = Nat.primeCounting x := Nat.primesLE_card_eq_primeCounting x
  · calc ((S.filter (fun p => x < p)).image (n !).factorization).card
        ≤ (Finset.Icc 1 (n / x)).card := by
          apply Finset.card_le_card
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          simp only [Finset.mem_filter, S, Finsupp.mem_support_iff] at hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hp.1)
          have hpos : 1 ≤ (n !).factorization p := Nat.pos_of_ne_zero hp.1
          have hmul : x * (n !).factorization p ≤ n := by
            calc x * (n !).factorization p ≤ (p - 1) * (n !).factorization p := by
                  exact Nat.mul_le_mul_right _ (by omega)
              _ ≤ n := sub_one_mul_factorization_factorial_le hp_prime
          have hle : (n !).factorization p ≤ n / x := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            linarith
          exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
      _ = n / x := by simp

/-! ### Section 2: Upper bound `h n =O[atTop] (n / log n)^(1/2)` -/

private lemma h_isBigO :
    (fun n => (h n : ℝ)) =O[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨10000, fun n hn => ?_⟩⟩
  have hnR : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_ge : (4 : ℝ) ≤ Real.log n := by
    have h1 : Real.exp 4 ≤ (n : ℝ) := by
      have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg := Real.add_one_le_exp (- (1 / 2 : ℝ))
        rw [Real.exp_neg] at hneg
        have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        rw [le_inv_comm₀ (by norm_num) hpos] at hneg
        linarith
      have he : Real.exp 1 ≤ 4 := by
        have : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]
      calc (Real.exp 1) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (4 : ℕ) := by gcongr
        _ ≤ (n : ℝ) := by norm_num; linarith
    exact (Real.le_log_iff_exp_le hn_pos).mpr h1
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  set L : ℝ := Real.sqrt (n / Real.log n)
  have hL_eq : (n / Real.log n) ^ (1 / 2 : ℝ) = L := by
    rw [← Real.sqrt_eq_rpow]
  rw [hL_eq, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set y : ℝ := Real.sqrt (n * Real.log n)
  have hy_ge : (200 : ℝ) ≤ y := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  set x : ℕ := ⌊y⌋₊
  have hx_ge : 2 ≤ x := Nat.le_floor (by norm_num; linarith)
  have hx_le_y : (x : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_x1 : y < (x : ℝ) + 1 := Nat.lt_floor_add_one y
  have hx_ge_half : y / 2 ≤ (x : ℝ) := by linarith
  have hx_ge_sqrt_n : Real.sqrt n ≤ (x : ℝ) := by
    have h1 : 2 * Real.sqrt n ≤ y := by
      have h4 : (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [h4]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlogx_ge : Real.log n / 2 ≤ Real.log x := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.log x := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hx_ge_sqrt_n
    rw [Real.log_sqrt hn_pos.le] at h1
    exact h1
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) hx_gt1
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrtx : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  rw [hlog_sqrtx] at hpi
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]; nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hterm1 : Real.log 4 * (x : ℝ) / (Real.log x / 2) ≤ 8 * L := by
    have hdiv_le : (x : ℝ) / (Real.log x / 2) ≤ y / (Real.log n / 4) :=
      div_le_div₀ (by positivity) hx_le_y (by positivity) (by linarith)
    have hy_div : y / Real.log n = L := by
      rw [show y = Real.sqrt n * Real.sqrt (Real.log n) from Real.sqrt_mul hn_pos.le _,
          show L = Real.sqrt n / Real.sqrt (Real.log n) from Real.sqrt_div hn_pos.le _]
      have hs : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [hs]
      exact Real.sq_sqrt hlog_pos.le
    calc Real.log 4 * (x : ℝ) / (Real.log x / 2)
        = Real.log 4 * ((x : ℝ) / (Real.log x / 2)) := by ring
      _ ≤ 2 * (y / (Real.log n / 4)) := by gcongr
      _ = 8 * (y / Real.log n) := by ring
      _ = 8 * L := by rw [hy_div]
  have hterm2 : Real.sqrt (x : ℝ) ≤ 2 * L := by
    have hlog_le_cube : (Real.log n) ^ 3 ≤ 16 * n := by
      have h4 : Real.log n ≤ 4 * (Real.sqrt (Real.sqrt n)) := by
        have ha : Real.log (Real.sqrt (Real.sqrt n)) ≤ Real.sqrt (Real.sqrt n) := by
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))]
        have hb : Real.log n = 4 * Real.log (Real.sqrt (Real.sqrt n)) := by
          rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn_pos.le]; ring
        linarith
      have hs4_sq : (Real.sqrt (Real.sqrt n)) ^ 4 = n := by
        have : (Real.sqrt (Real.sqrt n)) ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
        calc (Real.sqrt (Real.sqrt n)) ^ 4 = ((Real.sqrt (Real.sqrt n)) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt n) ^ 2 := by rw [this]
          _ = n := Real.sq_sqrt hn_pos.le
      have hge4 : 4 ≤ Real.sqrt (Real.sqrt n) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
        rw [show (4 : ℝ) ^ 2 = 16 by norm_num, Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      have h64 : 64 * (Real.sqrt (Real.sqrt n)) ^ 3 ≤ 16 * n := by
        calc 64 * (Real.sqrt (Real.sqrt n)) ^ 3
            = 16 * (4 * (Real.sqrt (Real.sqrt n)) ^ 3) := by ring
          _ ≤ 16 * (Real.sqrt (Real.sqrt n) * (Real.sqrt (Real.sqrt n)) ^ 3) := by gcongr
          _ = 16 * (Real.sqrt (Real.sqrt n)) ^ 4 := by ring
          _ = 16 * n := by rw [hs4_sq]
      calc (Real.log n) ^ 3 ≤ (4 * Real.sqrt (Real.sqrt n)) ^ 3 := by gcongr
        _ = 64 * (Real.sqrt (Real.sqrt n)) ^ 3 := by ring
        _ ≤ 16 * n := h64
    have hsq_le : (x : ℝ) ≤ 4 * (n / Real.log n) := by
      have h1 : y ^ 2 ≤ (4 * (n / Real.log n)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have hlog2 : (0 : ℝ) < (Real.log n) ^ 2 := by positivity
        rw [show (4 * ((n : ℝ) / Real.log n)) ^ 2 = (16 * (n : ℝ) ^ 2) / (Real.log n) ^ 2 by ring]
        rw [le_div_iff₀ hlog2]
        nlinarith
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hr0 : 0 ≤ 4 * ((n : ℝ) / Real.log n) := by positivity
      have h2 : y ≤ 4 * ((n : ℝ) / Real.log n) := by nlinarith
      linarith
    calc Real.sqrt (x : ℝ) ≤ Real.sqrt (4 * ((n : ℝ) / Real.log n)) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * L := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hterm3 : ((n / x : ℕ) : ℝ) ≤ 2 * L := by
    have h1 : ((n / x : ℕ) : ℝ) ≤ (n : ℝ) / (x : ℝ) := Nat.cast_div_le
    have h2 : (n : ℝ) / (x : ℝ) ≤ (n : ℝ) / (y / 2) := by gcongr
    have h3 : (n : ℝ) / (y / 2) = 2 * L := by
      rw [show y = Real.sqrt n * Real.sqrt (Real.log n) from Real.sqrt_mul hn_pos.le _,
          show L = Real.sqrt n / Real.sqrt (Real.log n) from Real.sqrt_div hn_pos.le _]
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsl : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [hsn, hsl]
      exact (Real.sq_sqrt hn_pos.le).symm
    linarith
  have hmain : (h n : ℝ) ≤ (Nat.primeCounting x : ℝ) + ((n / x : ℕ) : ℝ) := by
    exact_mod_cast h_le_primeCounting_add_div n x hx_ge
  linarith

/-! ### Section 3: General Selberg upper bound theorem on `BoundingSieve` -/

private lemma sum_moebius_divisors_eq_ite (k : ℕ) (hk : k ≠ 0) :
    ∑ d ∈ k.divisors, (μ d : ℝ) = if k = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have h1 : ((μ : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      (1 : ArithmeticFunction ℤ) k := congrArg (fun f => f k) h
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : ∑ d ∈ k.divisors, (μ d : ℤ) = if k = 1 then 1 else 0 := by
    rw [← h1, Nat.sum_divisorsAntidiagonal (fun x y => μ x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    apply Finset.sum_congr rfl
    intro d hd
    have hkd : k / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hk (Nat.dvd_of_mem_divisors hd), Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hkd]
  have h3 : ((∑ d ∈ k.divisors, (μ d : ℤ) : ℤ) : ℝ) = ((if k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  convert h3 using 1

private theorem selberg_upper_bound (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    let D : Finset ℕ := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z)
    let G := ∑ l ∈ D, s.selbergTerms l
    0 < G ∧ s.siftedSum ≤ s.totalMass / G + ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
  intro D G
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors, one_dvd, true_and, Nat.cast_one]
    exact ⟨hP0, hz⟩
  have hG_pos : 0 < G := by
    refine Finset.sum_pos' (fun l hl => ?_) ⟨1, h1D, ?_⟩
    · exact le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1))
    · exact s.selbergTerms_pos (one_dvd _)
  refine ⟨hG_pos, ?_⟩
  let w : ℕ → ℝ := fun d =>
    if d ∈ D then
      (s.nu d)⁻¹ * (∑ m ∈ D, if d ∣ m then (μ (m / d) : ℝ) * (μ m : ℝ) * s.selbergTerms m else 0) / G
    else 0
  have hw1 : w 1 = 1 := by
    simp only [w, h1D, ↓reduceIte, s.nu_mult.map_one, inv_one, one_mul, Nat.div_one, one_dvd]
    have hsum : ∑ m ∈ D, (μ m : ℝ) * (μ m : ℝ) * s.selbergTerms m = G := by
      apply Finset.sum_congr rfl
      intro m hm
      have hsq : Squarefree m := s.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp hm).1
      have hmu : (μ m : ℝ) * (μ m : ℝ) = 1 := by
        have : (μ m) ^ 2 = 1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        have hR : ((μ m : ℝ) ^ 2) = 1 := by exact_mod_cast this
        linarith [sq (μ m : ℝ)]
      rw [hmu, one_mul]
    rw [hsum, div_self hG_pos.ne']
  have hdiag : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        if l ∈ D then (μ l : ℝ) * s.selbergTerms l / G else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    have h1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        ∑ d ∈ D, if l ∣ d then
          (∑ m ∈ D, if d ∣ m then (μ (m / d) : ℝ) * (μ m : ℝ) * s.selbergTerms m else 0) / G else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not s.prodPrimes.divisors (fun d : ℕ => (d : ℝ) ≤ z)]
      have hzero : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
          (if l ∣ d then s.nu d * w d else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hdnot : d ∉ D := by simp [D, (Finset.mem_filter.mp hd).2]
        simp [w, hdnot]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro d hd
      have hdD : d ∈ D := hd
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
      have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
      split_ifs <;> simp [w, hdD, ← mul_div_assoc, mul_inv_cancel_left₀ hnu0]
    rw [h1]
    have h2 : (∑ d ∈ D, if l ∣ d then
          (∑ m ∈ D, if d ∣ m then (μ (m / d) : ℝ) * (μ m : ℝ) * s.selbergTerms m else 0) / G else 0) =
        ∑ m ∈ D, ((μ m : ℝ) * s.selbergTerms m / G) *
          (∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ (m / d) : ℝ) else 0) := by
      simp_rw [Finset.sum_div]
      rw [show (∑ d ∈ D, if l ∣ d then ∑ m ∈ D, (if d ∣ m then (μ (m / d) : ℝ) * (μ m : ℝ) * s.selbergTerms m else 0) / G else 0) =
          ∑ d ∈ D, ∑ m ∈ D, if l ∣ d ∧ d ∣ m then (μ (m / d) : ℝ) * ((μ m : ℝ) * s.selbergTerms m / G) else 0 by
        apply Finset.sum_congr rfl; intro d _
        split_ifs with hld
        · apply Finset.sum_congr rfl; intro m _; by_cases hdm : d ∣ m <;> simp [hld, hdm]; ring
        · symm; apply Finset.sum_eq_zero; intro m _; simp [hld]]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      split_ifs <;> ring
    rw [h2]
    have hinner : ∀ m ∈ D, (∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ (m / d) : ℝ) else 0) =
        if m = l then 1 else 0 := by
      intro m hm
      have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
      have hmz : (m : ℝ) ≤ z := (Finset.mem_filter.mp hm).2
      by_cases hlm : l ∣ m
      · rcases hlm with ⟨q, rfl⟩
        have hq0 : q ≠ 0 := right_ne_zero_of_mul hm0
        have hl0 : l ≠ 0 := left_ne_zero_of_mul hm0
        have hbij : (∑ d ∈ D, if l ∣ d ∧ d ∣ l * q then (μ (l * q / d) : ℝ) else 0) =
            ∑ k ∈ q.divisors, (μ k : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => l * q / d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter] at hd
            rw [Nat.mem_divisors]
            refine ⟨?_, hq0⟩
            rcases hd.2.1 with ⟨c, rfl⟩
            have hc_dvd : c ∣ q := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl0)).mp hd.2.2
            rw [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hl0)]
            exact Nat.div_dvd_of_dvd hc_dvd
          · intro d1 hd1 d2 hd2 heq
            simp only [Finset.mem_filter] at hd1 hd2
            have h1 := Nat.div_mul_cancel hd1.2.2
            have h2 := Nat.div_mul_cancel hd2.2.2
            have hq_pos : 0 < l * q / d1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd1.2.2) (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 hd1.2.2))
            exact mul_left_cancel₀ hq_pos.ne' (h1.trans (heq ▸ h2).symm)
          · intro k hk
            rw [Nat.mem_divisors] at hk
            refine ⟨l * (q / k), ?_, ?_⟩
            · simp only [Finset.mem_filter, D, Nat.mem_divisors]
              have hd_dvd : l * (q / k) ∣ l * q := Nat.mul_dvd_mul_left l (Nat.div_dvd_of_dvd hk.1)
              refine ⟨⟨⟨hd_dvd.trans hmP, hP0⟩, ?_⟩, dvd_mul_right _ _, hd_dvd⟩
              have hle : l * (q / k) ≤ l * q := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd
              exact le_trans (by exact_mod_cast hle) hmz
            · rw [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hl0), Nat.div_div_self hk.1 hq0]
          · intro d _; rfl
        rw [hbij, sum_moebius_divisors_eq_ite q hq0]
        have hiff : q = 1 ↔ l * q = l := by
          constructor
          · intro hq; simp [hq]
          · intro heq; exact mul_left_cancel₀ hl0 (heq.trans (mul_one l).symm)
        simp [hiff]
      · have hne : m ≠ l := fun heq => hlm (heq ▸ dvd_refl l)
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero; intro d _
        split_ifs with hcond
        · exact absurd (dvd_trans hcond.1 hcond.2) hlm
        · rfl
    calc ∑ m ∈ D, ((μ m : ℝ) * s.selbergTerms m / G) * (∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ (m / d) : ℝ) else 0)
        = ∑ m ∈ D, if m = l then (μ m : ℝ) * s.selbergTerms m / G else 0 := by
          apply Finset.sum_congr rfl; intro m hm; rw [hinner m hm]; split_ifs <;> ring
      _ = if l ∈ D then (μ l : ℝ) * s.selbergTerms l / G else 0 := by
          rw [Finset.sum_ite_eq']
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = G⁻¹ := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have h1 : (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2) =
        ∑ l ∈ D, s.selbergTerms l / G ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not s.prodPrimes.divisors (fun l : ℕ => (l : ℝ) ≤ z)]
      have hzero : ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => ¬ (l : ℝ) ≤ z),
          (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro l hl
        have hl1 := (Finset.mem_filter.mp hl).1
        have hlnot : l ∉ D := by simp only [D, Finset.mem_filter]; exact fun h => (Finset.mem_filter.mp hl).2 h.2
        rw [hdiag l hl1]; simp [hlnot]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro l hl
      have hl1 := (Finset.mem_filter.mp hl).1
      rw [hdiag l hl1, ite_eq_left_iff.mpr (fun h => (h hl).elim)]
      have hsq : Squarefree l := s.squarefree_of_mem_divisors_prodPrimes hl1
      have hmu : (μ l : ℝ) ^ 2 = 1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      have hgt0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl1)).ne'
      field_simp [hgt0, hG_pos.ne']
      rw [hmu]
    rw [h1, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hG_pos.ne', one_div]
  have hw_abs : ∀ d, |w d| ≤ 1 := by
    intro d
    by_cases hdD : d ∈ D
    · have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
      have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      have hd0 : d ≠ 0 := hd_sq.ne_zero
      let Dr := (s.prodPrimes / d).divisors.filter (fun r => ((d * r : ℕ) : ℝ) ≤ z)
      have hsum_eq : (∑ m ∈ D, if d ∣ m then (μ (m / d) : ℝ) * (μ m : ℝ) * s.selbergTerms m else 0) =
          (μ d : ℝ) * s.selbergTerms d * ∑ r ∈ Dr, s.selbergTerms r := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, D, Nat.mem_divisors] at hm
          simp only [Dr, Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rcases hm.2 with ⟨r, rfl⟩; rcases hm.1.1.1 with ⟨c, hc⟩
            rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), hc, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
            exact dvd_mul_right _ _
          · exact Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hdP⟩
          · rw [Nat.mul_div_cancel' hm.2]; exact hm.1.2
        · intro m1 hm1 m2 hm2 heq
          simp only [Finset.mem_filter] at hm1 hm2
          rw [← Nat.mul_div_cancel' hm1.2, ← Nat.mul_div_cancel' hm2.2, heq]
        · intro r hr
          simp only [Dr, Finset.mem_filter, Nat.mem_divisors] at hr
          refine ⟨d * r, ?_, Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hd0)⟩
          simp only [Finset.mem_filter, D, Nat.mem_divisors]
          have hdrP : d * r ∣ s.prodPrimes := by
            have := Nat.mul_dvd_mul_left d hr.1.1
            rwa [Nat.mul_div_cancel' hdP] at this
          exact ⟨⟨⟨hdrP, hP0⟩, hr.2⟩, dvd_mul_right d r⟩
        · intro m hm
          simp only [Finset.mem_filter, D, Nat.mem_divisors] at hm
          have hsq_m : Squarefree m := s.squarefree_of_dvd_prodPrimes hm.1.1.1
          have hcop : d.Coprime (m / d) := by
            have : Squarefree (d * (m / d)) := by rwa [Nat.mul_div_cancel' hm.2]
            exact (Nat.squarefree_mul_iff.mp this).1
          have hsq_r : Squarefree (m / d) := hsq_m.squarefree_of_dvd (Nat.div_dvd_of_dvd hm.2)
          have hmu_mul : μ m = μ d * μ (m / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hm.2]
            exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
          have hmu_sq : (μ (m / d) : ℝ) * (μ (m / d) : ℝ) = 1 := by
            have : (μ (m / d)) ^ 2 = 1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_r
            have hR : ((μ (m / d) : ℝ) ^ 2) = 1 := by exact_mod_cast this
            linarith [sq (μ (m / d) : ℝ)]
          have hst_mul : s.selbergTerms m = s.selbergTerms d * s.selbergTerms (m / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hm.2]
            exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
          rw [hmu_mul, hst_mul]
          push_cast
          calc (μ (m / d) : ℝ) * ((μ d : ℝ) * (μ (m / d) : ℝ)) * (s.selbergTerms d * s.selbergTerms (m / d))
              = ((μ (m / d) : ℝ) * (μ (m / d) : ℝ)) * ((μ d : ℝ) * s.selbergTerms d * s.selbergTerms (m / d)) := by ring
            _ = (μ d : ℝ) * s.selbergTerms d * s.selbergTerms (m / d) := by rw [hmu_sq, one_mul]
      have hprod_le_G : (s.selbergTerms d * (s.nu d)⁻¹) * (∑ r ∈ Dr, s.selbergTerms r) ≤ G := by
        rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
        rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hmul_eq : ∀ kr ∈ d.divisors ×ˢ Dr, s.selbergTerms kr.1 * s.selbergTerms kr.2 = s.selbergTerms (kr.1 * kr.2) := by
          intro kr hkr
          rw [Finset.mem_product] at hkr
          have hk_dvd : kr.1 ∣ d := Nat.dvd_of_mem_divisors hkr.1
          have hr_dvd : kr.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hkr.2).1
          have hcop_dr : d.Coprime (s.prodPrimes / d) := by
            have : Squarefree (d * (s.prodPrimes / d)) := by rw [Nat.mul_div_cancel' hdP]; exact s.prodPrimes_squarefree
            exact (Nat.squarefree_mul_iff.mp this).1
          have hcop : kr.1.Coprime kr.2 := (hcop_dr.coprime_dvd_left hk_dvd).coprime_dvd_right hr_dvd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        rw [Finset.sum_congr rfl hmul_eq]
        have hsub_D : (d.divisors ×ˢ Dr).image (fun kr : ℕ × ℕ => kr.1 * kr.2) ⊆ D := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨kr, hkr, rfl⟩
          rw [Finset.mem_product] at hkr
          have hk_dvd : kr.1 ∣ d := Nat.dvd_of_mem_divisors hkr.1
          have hr_dvd : kr.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hkr.2).1
          have hrz : ((d * kr.2 : ℕ) : ℝ) ≤ z := (Finset.mem_filter.mp hkr.2).2
          have hkrP : kr.1 * kr.2 ∣ s.prodPrimes := by
            have := Nat.mul_dvd_mul hk_dvd hr_dvd
            rwa [Nat.mul_div_cancel' hdP] at this
          have hle : kr.1 * kr.2 ≤ d * kr.2 := Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hk_dvd)
          simp only [D, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hkrP, hP0⟩, le_trans (by exact_mod_cast hle) hrz⟩
        have hinj : Set.InjOn (fun kr : ℕ × ℕ => kr.1 * kr.2) ((d.divisors ×ˢ Dr : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro a ha b hb heq
          rw [Finset.mem_coe, Finset.mem_product] at ha hb
          have hcop_dr : d.Coprime (s.prodPrimes / d) := by
            have : Squarefree (d * (s.prodPrimes / d)) := by rw [Nat.mul_div_cancel' hdP]; exact s.prodPrimes_squarefree
            exact (Nat.squarefree_mul_iff.mp this).1
          have ha1 : a.1 ∣ d := Nat.dvd_of_mem_divisors ha.1
          have hb1 : b.1 ∣ d := Nat.dvd_of_mem_divisors hb.1
          have ha2 : d.Coprime a.2 := hcop_dr.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha.2).1)
          have hb2 : d.Coprime b.2 := hcop_dr.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb.2).1)
          dsimp only at heq
          have hgcd_a : (a.1 * a.2).gcd d = a.1 := by
            rw [ha2.symm.gcd_mul_right_cancel a.1, Nat.gcd_eq_left ha1]
          have hgcd_b : (b.1 * b.2).gcd d = b.1 := by
            rw [hb2.symm.gcd_mul_right_cancel b.1, Nat.gcd_eq_left hb1]
          have h1 : a.1 = b.1 := by rw [← hgcd_a, heq, hgcd_b]
          have ha10 : a.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd0 ha1
          have h2 : a.2 = b.2 := mul_left_cancel₀ ha10 (by rw [heq, h1])
          exact Prod.ext h1 h2
        calc ∑ kr ∈ d.divisors ×ˢ Dr, s.selbergTerms (kr.1 * kr.2)
            = ∑ m ∈ (d.divisors ×ˢ Dr).image (fun kr : ℕ × ℕ => kr.1 * kr.2), s.selbergTerms m := (Finset.sum_image hinj).symm
          _ ≤ G := Finset.sum_le_sum_of_subset_of_nonneg hsub_D (fun m hm _ => le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)))
      simp only [w, hdD, ↓reduceIte, hsum_eq]
      have hrew : (s.nu d)⁻¹ * ((μ d : ℝ) * s.selbergTerms d * ∑ r ∈ Dr, s.selbergTerms r) / G =
          (μ d : ℝ) * ((s.selbergTerms d * (s.nu d)⁻¹) * ∑ r ∈ Dr, s.selbergTerms r) / G := by ring
      rw [hrew, abs_div, abs_mul, abs_of_pos hG_pos]
      have hmu_abs : |(μ d : ℝ)| = 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd_sq
      rw [hmu_abs, one_mul]
      have hnn : 0 ≤ (s.selbergTerms d * (s.nu d)⁻¹) * ∑ r ∈ Dr, s.selbergTerms r := by
        refine mul_nonneg (mul_nonneg (le_of_lt (s.selbergTerms_pos hdP)) (inv_nonneg.mpr (le_of_lt (s.nu_pos_of_dvd_prodPrimes hdP)))) ?_
        exact Finset.sum_nonneg (fun r hr => le_of_lt (s.selbergTerms_pos (dvd_trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1) (Nat.div_dvd_of_dvd hdP))))
      rw [abs_of_nonneg hnn, div_le_one hG_pos]
      exact hprod_le_G
    · simp [w, hdD]
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
    rw [BoundingSieve.errSum]
    have hstep1 : ∀ d ∈ s.prodPrimes.divisors,
        |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 := by
      intro d _
      have habs : |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
        rw [BoundingSieve.lambdaSquared]
        calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0|
            ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| := by
                gcongr with d1; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 ∧ d1 ∈ D ∧ d2 ∈ D then (1 : ℝ) else 0 := by
                gcongr with d1 _ d2 _
                by_cases h1 : d = d1.lcm d2
                · by_cases h2 : d1 ∈ D ∧ d2 ∈ D
                  · simp only [h1, h2, and_self, ↓reduceIte, abs_mul]
                    calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
                      _ = 1 := one_mul 1
                  · have hzero : w d1 * w d2 = 0 := by
                      rw [not_and_or] at h2
                      rcases h2 with h2 | h2 <;> simp [w, h2]
                    simp [h1, h2, hzero]
                · simp [h1]
          _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                have hsub : ∀ f : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ f a b) →
                    (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d1 ∈ D ∧ d2 ∈ D then f d1 d2 else 0) ≤
                    ∑ d1 ∈ D, ∑ d2 ∈ D, f d1 d2 := by
                  intro f hf
                  calc (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d1 ∈ D ∧ d2 ∈ D then f d1 d2 else 0)
                      = ∑ d1 ∈ d.divisors, (if d1 ∈ D then ∑ d2 ∈ d.divisors, (if d2 ∈ D then f d1 d2 else 0) else 0) := by
                        apply Finset.sum_congr rfl; intro d1 _
                        split_ifs with h1
                        · apply Finset.sum_congr rfl; intro d2 _; simp [h1]
                        · apply Finset.sum_eq_zero; intro d2 _; simp [h1]
                    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, f d1 d2 := by
                        simp_rw [← Finset.sum_filter]
                        calc ∑ d1 ∈ d.divisors.filter (fun x => x ∈ D), ∑ d2 ∈ d.divisors.filter (fun x => x ∈ D), f d1 d2
                            ≤ ∑ d1 ∈ d.divisors.filter (fun x => x ∈ D), ∑ d2 ∈ D, f d1 d2 := by
                              apply Finset.sum_le_sum; intro d1 _
                              exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) (fun _ _ _ => hf _ _)
                          _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, f d1 d2 :=
                              Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hf _ _))
                simpa only [← ite_and, and_comm] using hsub (fun d1 d2 => if d = d1.lcm d2 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)
      calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
          ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0) * |s.rem d| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 := by
            simp_rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d1 _; apply Finset.sum_congr rfl; intro d2 _; split_ifs <;> ring
    calc ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 :=
          Finset.sum_le_sum hstep1
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors, if d = d1.lcm d2 then |s.rem d| else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d1 _; rw [Finset.sum_comm]
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
          apply Finset.sum_congr rfl; intro d1 hd1; apply Finset.sum_congr rfl; intro d2 hd2
          have hlcm : d1.lcm d2 ∈ s.prodPrimes.divisors := Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1), hP0⟩
          rw [Finset.sum_ite_eq' s.prodPrimes.divisors (d1.lcm d2) (fun d => |s.rem d|)]; simp [hlcm]
  have hbound := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  rw [hmain, ← div_eq_mul_inv] at hbound
  linarith



/-! ### Section 4: Shifted primes upper bound via Selberg sieve -/

private def rootCount (h d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r => d ∣ r * (r + 2 * h))).card

private lemma rootCount_le (h d : ℕ) : rootCount h d ≤ d := by
  simpa [rootCount] using Finset.card_filter_le (Finset.range d) (fun r => d ∣ r * (r + 2 * h))

private lemma rootCount_prime {h p : ℕ} (hp : p.Prime) :
    rootCount h p = if p ∣ 2 * h then 1 else 2 := by
  unfold rootCount
  split_ifs with hdiv
  · have hset : (Finset.range p).filter (fun r => p ∣ r * (r + 2 * h)) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hdvd⟩
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact Nat.eq_zero_of_dvd_of_lt h1 hr
        · have h1 : p ∣ r := (Nat.dvd_add_left hdiv).mp h2
          exact Nat.eq_zero_of_dvd_of_lt h1 hr
      · rintro rfl
        exact ⟨hp.pos, by simp⟩
    rw [hset, Finset.card_singleton]
  · set r0 : ℕ := p - (2 * h) % p
    have hmod_pos : 0 < (2 * h) % p := Nat.pos_of_ne_zero (fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm))
    have hmod_lt : (2 * h) % p < p := Nat.mod_lt _ hp.pos
    have hr0_pos : 0 < r0 := Nat.sub_pos_of_lt hmod_lt
    have hr0_lt : r0 < p := Nat.sub_lt hp.pos hmod_pos
    have hr0_dvd : p ∣ r0 + 2 * h := by
      have h1 : r0 + 2 * h = p * (1 + (2 * h) / p) := by
        have hdivmod := Nat.div_add_mod (2 * h) p
        have hr0_def : r0 = p - (2 * h) % p := rfl
        rw [mul_add, mul_one]; omega
      exact ⟨1 + (2 * h) / p, h1⟩
    have hset : (Finset.range p).filter (fun r => p ∣ r * (r + 2 * h)) = {0, r0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hdvd⟩
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · left; exact Nat.eq_zero_of_dvd_of_lt h1 hr
        · right
          have hmod0 : (r + 2 * h) % p = 0 := Nat.mod_eq_zero_of_dvd h2
          have hmod1 : (r + (2 * h) % p) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod0]
          have hdvd1 : p ∣ r + (2 * h) % p := Nat.dvd_of_mod_eq_zero hmod1
          rcases hdvd1 with ⟨k, hk⟩
          have hk1 : k = 1 := by nlinarith
          subst hk1
          have hr0_def : r0 = p - (2 * h) % p := rfl
          omega
      · rintro (rfl | rfl)
        · exact ⟨hp.pos, by simp⟩
        · exact ⟨hr0_lt, dvd_mul_of_dvd_right hr0_dvd r0⟩
    rw [hset, Finset.card_pair hr0_pos.ne]

private lemma rootCount_mul_of_coprime {h a b : ℕ} (hab : a.Coprime b) :
    rootCount h (a * b) = rootCount h a * rootCount h b := by
  by_cases ha : a = 0
  · subst ha; simp [rootCount]
  by_cases hb : b = 0
  · subst hb; simp [rootCount]
  have hap : 0 < a := Nat.pos_of_ne_zero ha
  have hbp : 0 < b := Nat.pos_of_ne_zero hb
  unfold rootCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    have hmod_a : r * (r + 2 * h) ≡ (r % a) * (r % a + 2 * h) [MOD a] :=
      (Nat.mod_modEq r a).symm.mul ((Nat.mod_modEq r a).symm.add_right (2 * h))
    have hmod_b : r * (r + 2 * h) ≡ (r % b) * (r % b + 2 * h) [MOD b] :=
      (Nat.mod_modEq r b).symm.mul ((Nat.mod_modEq r b).symm.add_right (2 * h))
    refine ⟨⟨Nat.mod_lt r hap, ?_⟩, ⟨Nat.mod_lt r hbp, ?_⟩⟩
    · exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_a, Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right a b) hr.2)])
    · exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_b, Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left b a) hr.2)])
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have h1 : r1 ≡ r2 [MOD a] := congrArg Prod.fst heq
    have h2 : r1 ≡ r2 [MOD b] := congrArg Prod.snd heq
    have h12 : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at h12
    exact h12
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    set crt := Nat.chineseRemainder hab p.1 p.2
    set r := crt.val % (a * b)
    refine ⟨r, ?_, ?_⟩
    · have hra : r ≡ p.1 [MOD a] := by
        have h1 : r ≡ crt.val [MOD a] := (Nat.mod_modEq crt.val (a * b)).of_mul_right b
        exact h1.trans crt.property.1
      have hrb : r ≡ p.2 [MOD b] := by
        have h1 : r ≡ crt.val [MOD b] := (Nat.mod_modEq crt.val (a * b)).of_mul_left a
        exact h1.trans crt.property.2
      have hdvd_a : a ∣ r * (r + 2 * h) := by
        have hm : r * (r + 2 * h) ≡ p.1 * (p.1 + 2 * h) [MOD a] := hra.mul (hra.add_right (2 * h))
        exact Nat.dvd_of_mod_eq_zero (by rw [hm, Nat.mod_eq_zero_of_dvd hp.1.2])
      have hdvd_b : b ∣ r * (r + 2 * h) := by
        have hm : r * (r + 2 * h) ≡ p.2 * (p.2 + 2 * h) [MOD b] := hrb.mul (hrb.add_right (2 * h))
        exact Nat.dvd_of_mod_eq_zero (by rw [hm, Nat.mod_eq_zero_of_dvd hp.2.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hap hbp)),
        hab.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_b⟩
    · have hra : r ≡ p.1 [MOD a] := ((Nat.mod_modEq crt.val (a * b)).of_mul_right b).trans crt.property.1
      have hrb : r ≡ p.2 [MOD b] := ((Nat.mod_modEq crt.val (a * b)).of_mul_left a).trans crt.property.2
      exact Prod.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1.1] at hra; exact hra)
        (by rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2.1] at hrb; exact hrb)

private lemma rootCount_eq_prod_primeFactors {h d : ℕ} (hd : Squarefree d) :
    rootCount h d = ∏ p ∈ d.primeFactors, if p ∣ 2 * h then 1 else 2 := by
  induction hn : d.primeFactors.card generalizing d with
  | zero =>
    have hd0 : d ≠ 0 := hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
      have hpos : 0 < d.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hd1; simp [rootCount]
  | succ k ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    set d' := d / p
    have hd_eq : d = p * d' := (Nat.mul_div_cancel' hpd).symm
    have hsq_mul : Squarefree (p * d') := hd_eq ▸ hd
    have hcop : p.Coprime d' := (Nat.squarefree_mul_iff.mp hsq_mul).1
    have hd'_sq : Squarefree d' := (Nat.squarefree_mul_iff.mp hsq_mul).2.2
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not : p ∉ d'.primeFactors := by
      intro hm
      have hpd' : p ∣ d' := Nat.dvd_of_mem_primeFactors hm
      exact (hp.coprime_iff_not_dvd.mp hcop) hpd'
    have hk : d'.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hn; omega
    rw [hd_eq, rootCount_mul_of_coprime hcop, rootCount_prime hp, ih hd'_sq hk,
      ← hd_eq, hpf_eq, Finset.prod_insert hp_not]

private lemma count_block_eq_rootCount (h a d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (a + 1) (a + d)).filter (fun m => d ∣ m * (m + 2 * h))).card = rootCount h d := by
  unfold rootCount
  refine Finset.card_bij (fun m _ => m % d) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hmod : m * (m + 2 * h) ≡ (m % d) * (m % d + 2 * h) [MOD d] :=
      (Nat.mod_modEq m d).symm.mul ((Nat.mod_modEq m d).symm.add_right (2 * h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hd),
      Nat.dvd_of_mod_eq_zero (by rw [← hmod, Nat.mod_eq_zero_of_dvd hm.2])⟩
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
    have h1 := Nat.div_add_mod m1 d
    have h2 := Nat.div_add_mod m2 d
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : d ∣ (m2 - m1) := ⟨m2 / d - m1 / d, by rw [Nat.mul_sub]; omega⟩
      have hle : d ≤ m2 - m1 := Nat.le_of_dvd (by omega) hsub
      omega
    · have hsub : d ∣ (m1 - m2) := ⟨m1 / d - m2 / d, by rw [Nat.mul_sub]; omega⟩
      have hle : d ≤ m1 - m2 := Nat.le_of_dvd (by omega) hsub
      omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    set k := (a + d - r) / d
    set m := k * d + r
    have hm_le : m ≤ a + d := by
      have h1 : k * d ≤ a + d - r := Nat.div_mul_le_self (a + d - r) d
      omega
    have hm_ge : a + 1 ≤ m := by
      have h1 : a + d - r < (k + 1) * d := by
        have := Nat.lt_mul_div_succ (a + d - r) hd
        rw [mul_comm] at this; exact this
      have hm_def : m = k * d + r := rfl
      rw [add_mul, one_mul] at h1; omega
    have hm_mod : m % d = r := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.1]
    have hm_dvd : d ∣ m * (m + 2 * h) := by
      have hmod : m * (m + 2 * h) ≡ r * (r + 2 * h) [MOD d] := by
        have hm1 : m ≡ r [MOD d] := by rw [Nat.ModEq, hm_mod, Nat.mod_eq_of_lt hr.1]
        exact hm1.mul (hm1.add_right (2 * h))
      exact Nat.dvd_of_mod_eq_zero (by rw [hmod, Nat.mod_eq_zero_of_dvd hr.2])
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, hm_dvd⟩, hm_mod⟩

private lemma count_mul_eq_mul_rootCount (h q d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 (q * d)).filter (fun m => d ∣ m * (m + 2 * h))).card = q * rootCount h d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hunion : Finset.Icc 1 ((q + 1) * d) = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) (q * d + d) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; rw [add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) (q * d + d)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, count_block_eq_rootCount h (q * d) d hd]
    ring

private lemma count_interval_abs_rem_le (h X d : ℕ) (hd : 0 < d) :
    |(((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).card : ℝ) -
        (X : ℝ) * ((rootCount h d : ℝ) / (d : ℝ))| ≤ (rootCount h d : ℝ) := by
  set C := ((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).card
  set q := X / d
  have hq1 : q * d ≤ X := Nat.div_mul_le_self X d
  have hq2 : X ≤ (q + 1) * d := by have := Nat.lt_mul_div_succ X hd; rw [mul_comm] at this; exact this.le
  have hlo_nat : q * rootCount h d ≤ C := by
    rw [← count_mul_eq_mul_rootCount h q d hd]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq1))
  have hhi_nat : C ≤ (q + 1) * rootCount h d := by
    rw [← count_mul_eq_mul_rootCount h (q + 1) d hd]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq2))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlo : (q : ℝ) * (rootCount h d : ℝ) ≤ (C : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (C : ℝ) ≤ ((q : ℝ) + 1) * (rootCount h d : ℝ) := by exact_mod_cast hhi_nat
  have hXlo : (q : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hq1
  have hXhi : (X : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hq2
  have hMlo : (q : ℝ) * (rootCount h d : ℝ) ≤ (X : ℝ) * ((rootCount h d : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hd_pos]
    have hr0 : (0 : ℝ) ≤ (rootCount h d : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hMhi : (X : ℝ) * ((rootCount h d : ℝ) / (d : ℝ)) ≤ ((q : ℝ) + 1) * (rootCount h d : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hd_pos]
    have hr0 : (0 : ℝ) ≤ (rootCount h d : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [abs_le]; constructor <;> linarith

private noncomputable def shiftedNu (h : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (∏ p ∈ d.primeFactors, if p ∣ 2 * h then (1 : ℝ) else 2) / (d : ℝ)
  map_zero' := rfl

private lemma shiftedNu_isMultiplicative (h : ℕ) : (shiftedNu h).IsMultiplicative := by
  constructor
  · simp [shiftedNu]
  · intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [shiftedNu]
    by_cases hb : b = 0
    · subst hb; simp [shiftedNu]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [shiftedNu, ArithmeticFunction.coe_mk, ha, hb, hab0, ↓reduceIte]
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors, Nat.cast_mul, mul_div_mul_comm]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

private noncomputable def shiftedSieve (X h Z : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 X).image (fun m => m * (m + 2 * h))
  prodPrimes := ((Finset.Icc 1 Z).filter Nat.Prime).prod id
  prodPrimes_squarefree := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpf : (((Finset.Icc 1 Z).filter Nat.Prime).prod id).factorization p ≤ 1 := by
      have hne : ∀ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, id q ≠ 0 :=
        fun q hq => (Finset.mem_filter.mp hq).2.ne_zero
      rw [Nat.factorization_prod hne, finsupp_finset_sum_apply]
      calc ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (id q).factorization p
          ≤ ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, if q = p then 1 else 0 := by
            apply Finset.sum_le_sum; intro q hq
            have hqp : q.Prime := (Finset.mem_filter.mp hq).2
            by_cases hqp_eq : q = p
            · subst hqp_eq; simp [hp.factorization_self]
            · simp [hqp_eq, hqp.factorization, Ne.symm hqp_eq]
        _ ≤ 1 := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
    have hprod0 : ((Finset.Icc 1 Z).filter Nat.Prime).prod id ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (Finset.mem_filter.mp hq).2.ne_zero)
    have h2 : 2 ≤ (((Finset.Icc 1 Z).filter Nat.Prime).prod id).factorization p := by
      have hsq : p ^ 2 ∣ ((Finset.Icc 1 Z).filter Nat.Prime).prod id := by simpa [sq] using hpp
      exact (hp.pow_dvd_iff_le_factorization hprod0).mp hsq
    omega
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (X : ℝ)
  nu := shiftedNu h
  nu_mult := shiftedNu_isMultiplicative h
  nu_pos_of_prime := by
    intro p hp _
    simp only [shiftedNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte, hp.primeFactors, Finset.prod_singleton]
    apply div_pos
    · split_ifs <;> norm_num
    · exact Nat.cast_pos.mpr hp.pos
  nu_lt_one_of_prime := by
    intro p hp _
    simp only [shiftedNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte, hp.primeFactors, Finset.prod_singleton]
    rw [div_lt_one (Nat.cast_pos.mpr hp.pos)]
    by_cases h2 : p = 2
    · subst h2
      have hdiv2 : 2 ∣ 2 * h := dvd_mul_right 2 h
      simp [hdiv2]
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      split_ifs <;> linarith

private lemma sum_lcm_eq_prod_two_add_inv {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, (if a.lcm b = d then (1 : ℝ) / (a.gcd b : ℝ) else 0) =
      ∏ p ∈ d.primeFactors, (2 + 1 / (p : ℝ)) := by
  induction hn : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpos : 0 < d.primeFactors.card := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne_zero⟩⟩
      omega
    subst hd1; simp
  | succ k ih =>
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    set d' := d / p
    have hd_eq : d = p * d' := (Nat.mul_div_cancel' hpd).symm
    have hcop : p.Coprime d' := (Nat.squarefree_mul_iff.mp (hd_eq ▸ hd)).1
    have hd'_sq : Squarefree d' := (Nat.squarefree_mul_iff.mp (hd_eq ▸ hd)).2.2
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not : p ∉ d'.primeFactors := by
      intro hm; exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
    have hk : d'.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hn; omega
    have hdiv_eq : d.divisors = d'.divisors ∪ d'.divisors.image (fun x => p * x) := by
      ext x
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxd, hd0⟩
        rw [hd_eq] at hxd
        by_cases hpx : p ∣ x
        · right
          rcases hpx with ⟨y, rfl⟩
          exact ⟨y, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hxd, hd'_sq.ne_zero⟩, rfl⟩
        · left
          have hcx : p.Coprime x := hp.coprime_iff_not_dvd.mpr hpx
          exact ⟨hcx.symm.dvd_of_dvd_mul_left hxd, hd'_sq.ne_zero⟩
      · rintro (⟨hxd', _⟩ | ⟨y, ⟨hyd', _⟩, rfl⟩)
        · exact ⟨hd_eq ▸ dvd_mul_of_dvd_right hxd' p, hd.ne_zero⟩
        · exact ⟨hd_eq ▸ mul_dvd_mul_left p hyd', hd.ne_zero⟩
    have hdisj : Disjoint d'.divisors (d'.divisors.image (fun x => p * x)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      have hpd' : p ∣ d' := dvd_trans (dvd_mul_right p y) (Nat.dvd_of_mem_divisors hx1)
      exact (hp.coprime_iff_not_dvd.mp hcop) hpd'
    have hinj : Set.InjOn (fun x => p * x) d'.divisors := fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
    have hcop_div : ∀ x ∈ d'.divisors, p.Coprime x := fun x hx => hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hx)
    have hlcm_00 : ∀ a ∈ d'.divisors, ∀ b ∈ d'.divisors, a.lcm b ≠ p * d' := by
      intro a ha b hb heq
      have hdvd : a.lcm b ∣ d' := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
      rw [heq] at hdvd
      exact (hp.coprime_iff_not_dvd.mp hcop) (dvd_trans (dvd_mul_right p d') hdvd)
    have hlcm_10 : ∀ a ∈ d'.divisors, ∀ b ∈ d'.divisors, (p * a).lcm b = p * (a.lcm b) := by
      intro a ha b hb
      have hca : p.Coprime a := hcop_div a ha
      have hcb : p.Coprime b := hcop_div b hb
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (mul_dvd_mul_left p (Nat.dvd_lcm_left a b)) (dvd_mul_of_dvd_right (Nat.dvd_lcm_right a b) p)
      · exact ((hca.mul_right hcb).coprime_dvd_right (Nat.lcm_dvd_mul a b)).mul_dvd_of_dvd_of_dvd (dvd_trans (dvd_mul_right p a) (Nat.dvd_lcm_left (p * a) b))
          (Nat.lcm_dvd (dvd_trans (dvd_mul_left a p) (Nat.dvd_lcm_left (p * a) b)) (Nat.dvd_lcm_right (p * a) b))
    have hlcm_01 : ∀ a ∈ d'.divisors, ∀ b ∈ d'.divisors, a.lcm (p * b) = p * (a.lcm b) := by
      intro a ha b hb; rw [Nat.lcm_comm, hlcm_10 b hb a ha, Nat.lcm_comm]
    have hlcm_11 : ∀ a ∈ d'.divisors, ∀ b ∈ d'.divisors, (p * a).lcm (p * b) = p * (a.lcm b) := by
      intro a _ b _; exact Nat.lcm_mul_left p a b
    have hsum_split : ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, (if a.lcm b = d then (1 : ℝ) / (a.gcd b : ℝ) else 0) =
        (2 + 1 / (p : ℝ)) * ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm b = d' then (1 : ℝ) / (a.gcd b : ℝ) else 0) := by
      rw [hdiv_eq]
      simp_rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_add_distrib]
      have h00 : ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm b = d then (1 : ℝ) / (a.gcd b : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb
        have hne : a.lcm b ≠ d := by rw [hd_eq]; exact hlcm_00 a ha b hb
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      have h10 : ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if (p * a).lcm b = d then (1 : ℝ) / ((p * a).gcd b : ℝ) else 0) =
          ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm b = d' then (1 : ℝ) / (a.gcd b : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
        have hg : (p * a).gcd b = a.gcd b := by rw [mul_comm, (hcop_div b hb).gcd_mul_right_cancel a]
        simp only [hlcm_10 a ha b hb, hd_eq, mul_right_inj' hp.ne_zero, hg]
      have h01 : ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm (p * b) = d then (1 : ℝ) / (a.gcd (p * b) : ℝ) else 0) =
          ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm b = d' then (1 : ℝ) / (a.gcd b : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
        have hg : a.gcd (p * b) = a.gcd b := by rw [Nat.gcd_comm, mul_comm, (hcop_div a ha).gcd_mul_right_cancel b, Nat.gcd_comm]
        simp only [hlcm_01 a ha b hb, hd_eq, mul_right_inj' hp.ne_zero, hg]
      have h11 : ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if (p * a).lcm (p * b) = d then (1 : ℝ) / ((p * a).gcd (p * b) : ℝ) else 0) =
          (1 / (p : ℝ)) * ∑ a ∈ d'.divisors, ∑ b ∈ d'.divisors, (if a.lcm b = d' then (1 : ℝ) / (a.gcd b : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b hb
        simp only [hlcm_11 a ha b hb, hd_eq, mul_right_inj' hp.ne_zero, Nat.gcd_mul_left, Nat.cast_mul]
        split_ifs <;> ring
      rw [h00, h01, h10, h11]; ring
    rw [hsum_split, ih hd'_sq hk, hpf_eq, Finset.prod_insert hp_not]

private lemma log_le_harmonic (Y : ℕ) (hY : 1 ≤ Y) :
    Real.log (Y : ℝ) ≤ ∑ n ∈ Finset.Icc 1 Y, (1 / (n : ℝ)) := by
  have htele : ∑ k ∈ Finset.Icc 1 Y, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) = Real.log ((Y : ℝ) + 1) := by
    induction Y with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        rw [Finset.sum_Icc_succ_top (by omega), ih hm1]
        simp only [Nat.cast_add, Nat.cast_one]; ring
  have hstep : ∀ k ∈ Finset.Icc 1 Y, Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    rw [← Real.log_div (by linarith) hkpos.ne']
    have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hkpos)
    have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hkpos.ne']; ring
    linarith
  have hle1 : Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hY) (by linarith)
  calc Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) + 1) := hle1
    _ = ∑ k ∈ Finset.Icc 1 Y, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := htele.symm
    _ ≤ ∑ k ∈ Finset.Icc 1 Y, (1 / (k : ℝ)) := Finset.sum_le_sum hstep

private lemma sum_inv_sq_le_two (Y : ℕ) :
    ∑ s ∈ Finset.Icc 1 Y, (1 / (s : ℝ) ^ 2) ≤ 2 := by
  induction Y with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have htele : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Finset.Icc 1 n, (1 / (s : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ihk =>
          by_cases hk : k = 0
          · subst hk; norm_num
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
            rw [Finset.sum_Icc_succ_top (by omega)]
            have hprev := ihk hk1
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
            have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
              rw [div_sub_div _ _ hkpos.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            push_cast; linarith
      have h1 := htele (m + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact (hp.not_dvd_one h).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma shifted_sifted_card_le (h X Z : ℕ) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + 2 * h).Prime)).card : ℝ) ≤
      (Z : ℝ) + (shiftedSieve X h Z).siftedSum := by
  set s := shiftedSieve X h Z
  set S_all := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + 2 * h).Prime)
  set S_le := S_all.filter (fun p => p ≤ Z)
  set S_gt := S_all.filter (fun p => Z < p)
  have hsplit : S_all.card = S_le.card + S_gt.card := by
    have := Finset.card_filter_add_card_filter_not (s := S_all) (p := fun p => p ≤ Z)
    simpa [S_le, S_gt, not_le] using this.symm
  have hle_Z : S_le.card ≤ Z := by
    calc S_le.card ≤ (Finset.Icc 1 Z).card := by
          apply Finset.card_le_card; intro p hp
          simp only [S_le, S_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.1.1.1, hp.2⟩
      _ = Z := by simp
  have hgt_sift : (S_gt.card : ℝ) ≤ s.siftedSum := by
    have hsub : S_gt.image (fun m => m * (m + 2 * h)) ⊆
        s.support.filter (fun n => s.prodPrimes.Coprime n) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      simp only [S_gt, S_all, Finset.mem_filter, Finset.mem_Icc] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr hp.1.1, rfl⟩, ?_⟩
      rw [Nat.coprime_comm]
      show (p * (p + 2 * h)).Coprime (((Finset.Icc 1 Z).filter Nat.Prime).prod id)
      apply Nat.Coprime.prod_right; intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hqle : q ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have hcp1 : p.Coprime q := (hp.1.2.1.coprime_iff_not_dvd).mpr (fun hd => by
        have := Nat.le_of_dvd hqp.pos hd; omega)
      have hcp2 : (p + 2 * h).Coprime q := (hp.1.2.2.coprime_iff_not_dvd).mpr (fun hd => by
        have := Nat.le_of_dvd hqp.pos hd; omega)
      exact hcp1.mul_left hcp2
    have hinj : Set.InjOn (fun m => m * (m + 2 * h)) (S_gt : Set ℕ) := by
      intro a _ b _ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hcard_eq : (S_gt.card : ℝ) = ∑ _ ∈ S_gt.image (fun m => m * (m + 2 * h)), (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_image_of_injOn hinj, nsmul_eq_mul, mul_one]
    have hsift_eq : s.siftedSum = ∑ _ ∈ s.support.filter (fun n => s.prodPrimes.Coprime n), (1 : ℝ) := by
      unfold BoundingSieve.siftedSum
      rw [← Finset.sum_filter]
      rfl
    rw [hcard_eq, hsift_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
  have hsplit' : (S_all.card : ℝ) = (S_le.card : ℝ) + (S_gt.card : ℝ) := by exact_mod_cast hsplit
  have hle_Z' : (S_le.card : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hle_Z
  linarith

private lemma shifted_err_sum_le (h X Z : ℕ) :
    ∑ d1 ∈ (shiftedSieve X h Z).prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ)),
      ∑ d2 ∈ (shiftedSieve X h Z).prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ)),
        |(shiftedSieve X h Z).rem (d1.lcm d2)| ≤ (Z : ℝ) ^ 4 := by
  set s := shiftedSieve X h Z
  set D := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ))
  have hD_card : (D.card : ℝ) ≤ (Z : ℝ) := by
    have hsub : D ⊆ Finset.Icc 1 Z := by
      intro d hd
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
      have hdle : d ≤ Z := by exact_mod_cast hd.2
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hdle⟩
    have hc : D.card ≤ Z := by simpa using Finset.card_le_card hsub
    exact_mod_cast hc
  have hrem_le : ∀ d1 ∈ D, ∀ d2 ∈ D, |s.rem (d1.lcm d2)| ≤ (Z : ℝ) ^ 2 := by
    intro d1 hd1 d2 hd2
    set d := d1.lcm d2
    have hdP : d ∣ s.prodPrimes := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1)
    have hd_sq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hdP
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hmult_sum : s.multSum d = (((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).card : ℝ) := by
      unfold BoundingSieve.multSum
      have hinj : Set.InjOn (fun m => m * (m + 2 * h)) (Finset.Icc 1 X : Set ℕ) := by
        intro a _ b _ heq; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have himg : s.support.filter (fun n => d ∣ n) =
          ((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).image (fun m => m * (m + 2 * h)) := by
        ext n; simp only [s, shiftedSieve, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨m, hm, rfl⟩, hdvd⟩; exact ⟨m, ⟨hm, hdvd⟩, rfl⟩
        · rintro ⟨m, ⟨hm, hdvd⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hdvd⟩
      rw [← Finset.sum_filter, himg]
      change ∑ _ ∈ ((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).image (fun m => m * (m + 2 * h)), (1 : ℝ) = _
      rw [Finset.sum_const, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), nsmul_eq_mul, mul_one]
    have hnu_eq : s.nu d = (rootCount h d : ℝ) / (d : ℝ) := by
      simp only [s, shiftedSieve, shiftedNu, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
      congr 1
      rw [rootCount_eq_prod_primeFactors hd_sq, Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p _; split_ifs <;> norm_num
    have hrem_eq : s.rem d = (((Finset.Icc 1 X).filter (fun m => d ∣ m * (m + 2 * h))).card : ℝ) -
        (X : ℝ) * ((rootCount h d : ℝ) / (d : ℝ)) := by
      unfold BoundingSieve.rem; rw [hmult_sum, hnu_eq]
      have htm : s.totalMass = (X : ℝ) := rfl
      rw [htm]; ring
    rw [hrem_eq]
    have h1 := count_interval_abs_rem_le h X d hd_pos
    have h2 : (rootCount h d : ℝ) ≤ (d : ℝ) := by exact_mod_cast rootCount_le h d
    have h3 : (d : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by
      have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1))
      have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1))
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d1 d2)
    have hd1_le : (d1 : ℝ) ≤ (Z : ℝ) := (Finset.mem_filter.mp hd1).2
    have hd2_le : (d2 : ℝ) ≤ (Z : ℝ) := (Finset.mem_filter.mp hd2).2
    have h4 : (d1 : ℝ) * (d2 : ℝ) ≤ (Z : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d1, Nat.cast_nonneg (α := ℝ) d2]
    linarith
  calc ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (Z : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun d1 hd1 => Finset.sum_le_sum (fun d2 hd2 => hrem_le d1 hd1 d2 hd2))
    _ = ((D.card : ℝ) * (D.card : ℝ)) * (Z : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((Z : ℝ) * (Z : ℝ)) * (Z : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hD_card hD_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = (Z : ℝ) ^ 4 := by ring

private lemma shifted_SA_sq_le_G {h X Z : ℕ} (_hZ : 4 ≤ Z) :
    (∑ a ∈ (Finset.Icc 1 (Nat.sqrt Z)).filter (fun a => Squarefree a ∧ a.Coprime (2 * h)), (1 / (a : ℝ))) ^ 2 ≤
      ∑ l ∈ (shiftedSieve X h Z).prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ)),
        (shiftedSieve X h Z).selbergTerms l := by
  set s := shiftedSieve X h Z
  set D := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ))
  set Y := Nat.sqrt Z
  set A := (Finset.Icc 1 Y).filter (fun a => Squarefree a ∧ a.Coprime (2 * h))
  have hYsq : Y * Y ≤ Z := Nat.sqrt_le Z
  have hmaps : ∀ ab ∈ A ×ˢ A, ab.1.lcm ab.2 ∈ D.filter (fun d => d.Coprime (2 * h)) := by
    intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    set d := ab.1.lcm ab.2
    have ha0 : ab.1 ≠ 0 := ha'.2.1.ne_zero
    have hb0 : ab.2 ≠ 0 := hb'.2.1.ne_zero
    have hd0 : d ≠ 0 := Nat.lcm_ne_zero ha0 hb0
    have hd_sq : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hpp
      have hp2 : p ^ 2 ∣ d := by simpa [sq] using hpp
      have hfac : 2 ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd0).mp hp2
      rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hfac
      rcases le_max_iff.mp hfac with h1 | h2
      · have := (hp.pow_dvd_iff_le_factorization ha0).mpr h1
        exact hp.not_isUnit (ha'.2.1 p (by simpa [sq] using this))
      · have := (hp.pow_dvd_iff_le_factorization hb0).mpr h2
        exact hp.not_isUnit (hb'.2.1 p (by simpa [sq] using this))
    have hd_le_Z : d ≤ Z := by
      have h1 : d ≤ ab.1 * ab.2 := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0)) (Nat.lcm_dvd_mul ab.1 ab.2)
      have h2 : ab.1 * ab.2 ≤ Y * Y := Nat.mul_le_mul (Finset.mem_Icc.mp ha'.1).2 (Finset.mem_Icc.mp hb'.1).2
      omega
    have hd_dvd_P : d ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      have hsub_pf : d.primeFactors ⊆ (Finset.Icc 1 Z).filter Nat.Prime := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ Z := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp)) hd_le_Z
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hple⟩, hpp⟩
      exact Finset.prod_dvd_prod_of_subset _ _ id hsub_pf
    have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
    have hd_D : d ∈ D := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_P, hP0⟩, by exact_mod_cast hd_le_Z⟩
    have hd_cop : d.Coprime (2 * h) := (ha'.2.2.mul_left hb'.2.2).coprime_dvd_left (Nat.lcm_dvd_mul ab.1 ab.2)
    exact Finset.mem_filter.mpr ⟨hd_D, hd_cop⟩
  have hsq_eq : (∑ a ∈ A, (1 / (a : ℝ))) ^ 2 = ∑ ab ∈ A ×ˢ A, (1 / ((ab.1 * ab.2 : ℕ) : ℝ)) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [Nat.cast_mul]; ring
  rw [hsq_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ d ∈ D.filter (fun d => d.Coprime (2 * h)),
        ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1.lcm ab.2 = d), (1 / ((ab.1 * ab.2 : ℕ) : ℝ))
      ≤ ∑ d ∈ D.filter (fun d => d.Coprime (2 * h)), s.selbergTerms d := by
        apply Finset.sum_le_sum; intro d hd
        have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
        have hd_cop : d.Coprime (2 * h) := (Finset.mem_filter.mp hd).2
        have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
        have hd_sq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hdP
        have hd0 : d ≠ 0 := hd_sq.ne_zero
        have hfib : ∑ ab ∈ (A ×ˢ A).filter (fun ab => ab.1.lcm ab.2 = d), (1 / ((ab.1 * ab.2 : ℕ) : ℝ)) ≤
            (1 / (d : ℝ)) * (∏ p ∈ d.primeFactors, (2 + 1 / (p : ℝ))) := by
          rw [← sum_lcm_eq_prod_two_add_inv hd_sq, Finset.mul_sum]
          have hrew : ∑ a ∈ d.divisors, (1 / (d : ℝ)) * ∑ b ∈ d.divisors, (if a.lcm b = d then (1 : ℝ) / (a.gcd b : ℝ) else 0) =
              ∑ ab ∈ (d.divisors ×ˢ d.divisors).filter (fun ab => ab.1.lcm ab.2 = d), (1 / ((ab.1 * ab.2 : ℕ) : ℝ)) := by
            rw [Finset.sum_filter, Finset.sum_product]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            split_ifs with hlcm
            · have hmul : a * b = d * a.gcd b := by rw [← hlcm, Nat.lcm_mul_gcd, mul_comm]
              rw [hmul, Nat.cast_mul]; ring
            · ring
          rw [hrew]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ab hab
            simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hab ⊢
            exact ⟨⟨⟨hab.2 ▸ Nat.dvd_lcm_left ab.1 ab.2, hd0⟩, ⟨hab.2 ▸ Nat.dvd_lcm_right ab.1 ab.2, hd0⟩⟩, hab.2⟩
          · intro _ _ _; positivity
        have hterm : (1 / (d : ℝ)) * (∏ p ∈ d.primeFactors, (2 + 1 / (p : ℝ))) ≤ s.selbergTerms d := by
          rw [BoundingSieve.selbergTerms_apply]
          have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
          have hnu_d : s.nu d = (∏ p ∈ d.primeFactors, (2 : ℝ)) / (d : ℝ) := by
            simp only [s, shiftedSieve, shiftedNu, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
            congr 1; apply Finset.prod_congr rfl; intro p hp
            have hndvd : ¬ p ∣ 2 * h := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp (hd_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
            simp [hndvd]
          rw [hnu_d, one_div_mul_eq_div, div_mul_eq_mul_div, ← Finset.prod_mul_distrib,
            hprod_d, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
          apply prod_le_prod_real d.primeFactors _ _ (fun _ _ => by positivity)
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hndvd : ¬ p ∣ 2 * h := hpp.coprime_iff_not_dvd.mp (hd_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            have hne2 : p ≠ 2 := fun h2 => hndvd (h2 ▸ dvd_mul_right 2 h)
            have := hpp.two_le; exact_mod_cast (by omega : 3 ≤ p)
          have hnup : s.nu p = 2 / (p : ℝ) := by
            simp only [s, shiftedSieve, shiftedNu, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
              hpp.primeFactors, Finset.prod_singleton, hndvd, ↓reduceIte]
          rw [hnup]
          have h1 : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by field_simp
          rw [h1, inv_div]
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          rw [div_le_div_iff₀ hp0 hp0]
          have h2 : (2 + 1 / (p : ℝ)) * (p : ℝ) = 2 * (p : ℝ) + 1 := by field_simp
          have h3 : 2 * ((p : ℝ) / ((p : ℝ) - 2)) * (p : ℝ) = 2 * (p : ℝ) ^ 2 / ((p : ℝ) - 2) := by ring
          rw [h2, h3, le_div_iff₀ hp2]
          nlinarith
        exact le_trans hfib hterm
    _ ≤ ∑ l ∈ D, s.selbergTerms l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l hl _ => le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)))

private lemma shifted_smooth_sum_le {h Y : ℕ} (hh : 1 ≤ h) :
    ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h), (1 / (m : ℝ)) ≤
      ∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  set Smooth := (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h)
  set S := (2 * h).primeFactors
  set E := Finset.range (Y + 1)
  have hprod_sum : ∏ p ∈ S, (∑ e ∈ E, (1 / (p : ℝ)) ^ e) =
      ∑ f ∈ Fintype.piFinset (fun _ : S => E), ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (f p) := by
    rw [← Finset.prod_attach S (fun p => ∑ e ∈ E, (1 / (p : ℝ)) ^ e), ← Finset.univ_eq_attach, Finset.prod_univ_sum]
  have hle_prod : ∑ m ∈ Smooth, (1 / (m : ℝ)) ≤ ∏ p ∈ S, (∑ e ∈ E, (1 / (p : ℝ)) ^ e) := by
    rw [hprod_sum]
    set phi : ℕ → ((p : S) → ℕ) := fun m p => m.factorization p.1
    have hmaps : ∀ m ∈ Smooth, phi m ∈ Fintype.piFinset (fun _ : S => E) := by
      intro m hm
      rw [Fintype.mem_piFinset]; intro ⟨p, hp⟩
      simp only [phi, E, Finset.mem_range]
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmle : m ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hpow : p ^ m.factorization p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)
      have hlt : m.factorization p < 2 ^ m.factorization p := Nat.lt_two_pow_self
      have h2p : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hpp.two_le _
      omega
    have hinj : Set.InjOn phi (Smooth : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      have hm10 : m1 ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
      have hm20 : m2 ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
      apply Nat.eq_of_factorization_eq hm10 hm20; intro p
      by_cases hp : p ∈ S
      · exact congrFun heq ⟨p, hp⟩
      · have h1 : m1.factorization p = 0 := by
          by_contra hne
          have hpm : p ∈ m1.primeFactors := Nat.support_factorization m1 ▸ Finsupp.mem_support_iff.mpr hne
          have hdiv := (Finset.mem_filter.mp hm1).2 p hpm
          exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm, hdiv, by omega⟩)
        have h2 : m2.factorization p = 0 := by
          by_contra hne
          have hpm : p ∈ m2.primeFactors := Nat.support_factorization m2 ▸ Finsupp.mem_support_iff.mpr hne
          have hdiv := (Finset.mem_filter.mp hm2).2 p hpm
          exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm, hdiv, by omega⟩)
        rw [h1, h2]
    have hval : ∀ m ∈ Smooth, (1 / (m : ℝ)) = ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (phi m p) := by
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm_sub : m.primeFactors ⊆ S := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, (Finset.mem_filter.mp hm).2 p hp, by omega⟩
      have hm_prod : m = ∏ p ∈ S, p ^ m.factorization p := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0, Finsupp.prod]
        rw [Nat.support_factorization]
        exact Finset.prod_subset hm_sub (fun p _ hnp => by
          have : m.factorization p = 0 := by
            by_contra hne; exact hnp (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
          simp [this])
      have hm_prod' : (m : ℝ) = ∏ p : S, ((p : ℕ) : ℝ) ^ (phi m p) := by
        calc (m : ℝ) = ((∏ p ∈ S, p ^ m.factorization p : ℕ) : ℝ) := by conv_lhs => rw [hm_prod]
          _ = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by simp [Nat.cast_prod]
          _ = ∏ p ∈ S.attach, ((p : ℕ) : ℝ) ^ (phi m p) := (Finset.prod_attach S (fun p => (p : ℝ) ^ m.factorization p)).symm
          _ = ∏ p : S, ((p : ℕ) : ℝ) ^ (phi m p) := by rw [Finset.univ_eq_attach]
      rw [hm_prod', one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [one_div, inv_pow]
    calc ∑ m ∈ Smooth, (1 / (m : ℝ)) = ∑ m ∈ Smooth, ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (phi m p) :=
          Finset.sum_congr rfl hval
      _ = ∑ f ∈ Smooth.image phi, ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (f p) :=
          (Finset.sum_image (f := fun f => ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (f p)) hinj).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : S => E), ∏ p : S, (1 / ((p : ℕ) : ℝ)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  refine le_trans hle_prod (prod_le_prod_real S _ _ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) ?_)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hr_lt : (1 / (p : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr_ne : (1 / (p : ℝ)) ≠ 1 := hr_lt.ne
  rw [geom_sum_eq hr_ne]
  have hden : (1 / (p : ℝ)) - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by field_simp; ring
  rw [hden, div_neg, neg_le_iff_add_nonneg]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : ((1 / (p : ℝ)) ^ (Y + 1) - 1) / (((p : ℝ) - 1) / (p : ℝ)) =
      ((1 / (p : ℝ)) ^ (Y + 1)) * ((p : ℝ) / ((p : ℝ) - 1)) - (p : ℝ) / ((p : ℝ) - 1) := by field_simp
  have h2 : 0 ≤ ((1 / (p : ℝ)) ^ (Y + 1)) * ((p : ℝ) / ((p : ℝ) - 1)) := by positivity
  linarith

private def harmonicDecomp (h n : ℕ) : (ℕ × ℕ) × ℕ :=
  let m := ∏ p ∈ (2 * h).primeFactors, p ^ n.factorization p
  let n' := n / m
  let a := ∏ p ∈ n'.primeFactors, if Odd (n'.factorization p) then p else 1
  let t := ∏ p ∈ n'.primeFactors, p ^ (n'.factorization p / 2)
  ((a, t), m)

private lemma harmonicDecomp_eq {h n : ℕ} (hn0 : n ≠ 0) :
    (harmonicDecomp h n).1.1 * (harmonicDecomp h n).1.2 ^ 2 * (harmonicDecomp h n).2 = n := by
  dsimp only [harmonicDecomp]
  set m := ∏ p ∈ (2 * h).primeFactors, p ^ n.factorization p
  have hm_dvd : m ∣ n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.support_factorization]
    have hsub : ((2 * h).primeFactors ∩ n.primeFactors) ⊆ n.primeFactors := Finset.inter_subset_right
    have hm_eq : m = ∏ p ∈ (2 * h).primeFactors ∩ n.primeFactors, p ^ n.factorization p := by
      symm; apply Finset.prod_subset Finset.inter_subset_left; intro p hp hnp
      have h0 : n.factorization p = 0 := by
        by_contra hne; exact hnp (Finset.mem_inter.mpr ⟨hp, Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne⟩)
      simp [h0]
    rw [hm_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p) hsub
  set n' := n / m
  have hn'0 : n' ≠ 0 := fun h0 => by
    have hmul : m * n' = n := Nat.mul_div_cancel' hm_dvd
    rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
  have hat : (∏ p ∈ n'.primeFactors, if Odd (n'.factorization p) then p else 1) *
      (∏ p ∈ n'.primeFactors, p ^ (n'.factorization p / 2)) ^ 2 = n' := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcongr : ∏ p ∈ n'.primeFactors, (if Odd (n'.factorization p) then p else 1) * (p ^ (n'.factorization p / 2)) ^ 2 =
        ∏ p ∈ n'.primeFactors, p ^ n'.factorization p := by
      apply Finset.prod_congr rfl; intro p _
      rw [← pow_mul]
      by_cases hodd : Odd (n'.factorization p)
      · rw [ite_eq_left_iff.mpr (fun h => (h hodd).elim), ← pow_succ']
        congr 1; rcases hodd with ⟨k, hk⟩; omega
      · rw [ite_eq_right_iff.mpr (fun h => (hodd h).elim), one_mul]
        congr 1; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega
    rw [hcongr, ← Nat.support_factorization n', ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hn'0]
  rw [hat, Nat.div_mul_cancel hm_dvd]

private lemma harmonicDecomp_mem {h Y n : ℕ} (hh : 1 ≤ h) (hn : n ∈ Finset.Icc 1 Y) :
    harmonicDecomp h n ∈
      (((Finset.Icc 1 Y).filter (fun a => Squarefree a ∧ a.Coprime (2 * h))) ×ˢ Finset.Icc 1 Y) ×ˢ
        ((Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h)) := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnY : n ≤ Y := (Finset.mem_Icc.mp hn).2
  have hn0 : n ≠ 0 := by omega
  have heq := harmonicDecomp_eq (h := h) hn0
  dsimp only [harmonicDecomp] at heq ⊢
  set m := ∏ p ∈ (2 * h).primeFactors, p ^ n.factorization p
  set n' := n / m
  set a := ∏ p ∈ n'.primeFactors, if Odd (n'.factorization p) then p else 1
  set t := ∏ p ∈ n'.primeFactors, p ^ (n'.factorization p / 2)
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => by
    split_ifs; exact (Nat.prime_of_mem_primeFactors hp).ne_zero; exact one_ne_zero))
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have ha_le : a ≤ Y := by
    have : a ≤ a * (t ^ 2 * m) := Nat.le_mul_of_pos_right a (Nat.mul_pos (pow_pos ht_pos 2) hm_pos)
    rw [← mul_assoc, heq] at this; omega
  have ht_le : t ≤ Y := by
    have h1 : t ≤ t ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right t ht_pos
    have h2 : t ^ 2 ≤ a * t ^ 2 := Nat.le_mul_of_pos_left _ ha_pos
    have h3 : a * t ^ 2 ≤ a * t ^ 2 * m := Nat.le_mul_of_pos_right _ hm_pos
    omega
  have hm_le : m ≤ Y := by
    have : m ≤ a * t ^ 2 * m := Nat.le_mul_of_pos_left m (Nat.mul_pos ha_pos (pow_pos ht_pos 2))
    omega
  have hm_smooth : m ∈ (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, fun p hp => ?_⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod hpp hpd
    have hqp' : p ∣ q := hpp.dvd_of_dvd_pow hqp
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpeq : p = q := (hqq.eq_one_or_self_of_dvd p hqp').resolve_left hpp.ne_one
    exact hpeq ▸ Nat.dvd_of_mem_primeFactors hq
  have hn'_cop : n'.Coprime (2 * h) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpn' : p ∣ n' := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2h : p ∣ 2 * h := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpm : p ^ n.factorization p ∣ m :=
      Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) (Nat.mem_primeFactors.mpr ⟨hp, hp2h, by omega⟩)
    have hpow_dvd : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      have h1 : m ∣ n := by rw [← heq]; exact dvd_mul_left m _
      have h2 : m * n' = n := Nat.mul_div_cancel' h1
      conv_rhs => rw [← h2]
      exact mul_dvd_mul hpm hpn'
    have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpow_dvd
    omega
  have ha_dvd_n' : a ∣ n' := by
    have : a * t ^ 2 * m = n' * m := by rw [heq, Nat.div_mul_cancel (by rw [← heq]; exact dvd_mul_left m _)]
    have : a * t ^ 2 = n' := Nat.eq_of_mul_eq_mul_right hm_pos this
    exact ⟨t ^ 2, this.symm⟩
  have ha_sq : Squarefree a := by
    have hsub : a ∣ ∏ p ∈ n'.primeFactors, p := by
      apply Finset.prod_dvd_prod_of_dvd; intro p _; split_ifs; exact dvd_refl p; exact one_dvd p
    have hrad_sq : Squarefree (∏ p ∈ n'.primeFactors, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hpp
      have hprod0 : ∏ q ∈ n'.primeFactors, q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)
      have h2 : 2 ≤ (∏ q ∈ n'.primeFactors, q).factorization p :=
        (hp.pow_dvd_iff_le_factorization hprod0).mp (by simpa [sq] using hpp)
      have hle1 : (∏ q ∈ n'.primeFactors, q).factorization p ≤ 1 := by
        rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero), finsupp_finset_sum_apply]
        calc ∑ q ∈ n'.primeFactors, q.factorization p
            ≤ ∑ q ∈ n'.primeFactors, if q = p then 1 else 0 := by
              apply Finset.sum_le_sum; intro q hq
              have hqp := Nat.prime_of_mem_primeFactors hq
              by_cases hqp_eq : q = p
              · subst hqp_eq; simp [hp.factorization_self]
              · simp [hqp_eq, hqp.factorization, Ne.symm hqp_eq]
          _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
      omega
    exact hrad_sq.squarefree_of_dvd hsub
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
    ⟨ha_sq, hn'_cop.coprime_dvd_left ha_dvd_n'⟩⟩, Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩⟩, hm_smooth⟩

private lemma shifted_harmonic_decomp_le {h Y : ℕ} (hh : 1 ≤ h) :
    ∑ n ∈ Finset.Icc 1 Y, (1 / (n : ℝ)) ≤
      (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Squarefree a ∧ a.Coprime (2 * h)), (1 / (a : ℝ))) *
      (∑ t ∈ Finset.Icc 1 Y, (1 / (t : ℝ) ^ 2)) *
      (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h), (1 / (m : ℝ))) := by
  let g : (ℕ × ℕ) × ℕ → ℝ := fun x => 1 / ((x.1.1 * x.1.2 ^ 2 * x.2 : ℕ) : ℝ)
  have hprod_eq (A Smooth : Finset ℕ) :
      (∑ a ∈ A, (1 / (a : ℝ))) * (∑ t ∈ Finset.Icc 1 Y, (1 / (t : ℝ) ^ 2)) * (∑ m ∈ Smooth, (1 / (m : ℝ))) =
      ∑ x ∈ (A ×ˢ Finset.Icc 1 Y) ×ˢ Smooth, g x := by
    rw [Finset.sum_product, Finset.sum_product]
    calc (∑ a ∈ A, (1 / (a : ℝ))) * (∑ t ∈ Finset.Icc 1 Y, (1 / (t : ℝ) ^ 2)) * (∑ m ∈ Smooth, (1 / (m : ℝ)))
        = (∑ a ∈ A, ∑ t ∈ Finset.Icc 1 Y, (1 / (a : ℝ)) * (1 / (t : ℝ) ^ 2)) * (∑ m ∈ Smooth, (1 / (m : ℝ))) := by
            congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
      _ = ∑ a ∈ A, ∑ t ∈ Finset.Icc 1 Y, ∑ m ∈ Smooth, (1 / (a : ℝ)) * (1 / (t : ℝ) ^ 2) * (1 / (m : ℝ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.mul_sum]
      _ = ∑ a ∈ A, ∑ t ∈ Finset.Icc 1 Y, ∑ m ∈ Smooth, g ((a, t), m) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => ?_
            dsimp only [g]; push_cast; ring
  rw [hprod_eq]
  have hinj : Set.InjOn (harmonicDecomp h) (Finset.Icc 1 Y : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 := harmonicDecomp_eq (h := h) (Nat.ne_of_gt (Finset.mem_Icc.mp hn1).1)
    have h2 := harmonicDecomp_eq (h := h) (Nat.ne_of_gt (Finset.mem_Icc.mp hn2).1)
    rw [heq] at h1; exact h1.symm.trans h2
  have hsum_img : ∑ x ∈ (Finset.Icc 1 Y).image (harmonicDecomp h), g x = ∑ n ∈ Finset.Icc 1 Y, g (harmonicDecomp h n) :=
    Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
  have hle_gen (T : Finset ((ℕ × ℕ) × ℕ))
      (hmem : ∀ n ∈ Finset.Icc 1 Y, harmonicDecomp h n ∈ T) :
      ∑ n ∈ Finset.Icc 1 Y, (1 / (n : ℝ)) ≤ ∑ x ∈ T, g x := by
    calc ∑ n ∈ Finset.Icc 1 Y, (1 / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 Y, g (harmonicDecomp h n) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only [g]; rw [harmonicDecomp_eq (h := h) (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
      _ = ∑ x ∈ (Finset.Icc 1 Y).image (harmonicDecomp h), g x := hsum_img.symm
      _ ≤ ∑ x ∈ T, g x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem) (fun x _ _ => by dsimp only [g]; positivity)
  exact hle_gen _ (fun n hn => by
    have hm := harmonicDecomp_mem hh hn
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact hm)

private lemma shifted_primes_bound {h X Z : ℕ} (hh : 1 ≤ h) (hZ : 4 ≤ Z) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + 2 * h).Prime)).card : ℝ) ≤
      (Z : ℝ) + 4 * (X : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2 *
        (∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 + (Z : ℝ) ^ 4 := by
  set s := shiftedSieve X h Z
  set D := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (Z : ℝ))
  set G := ∑ l ∈ D, s.selbergTerms l
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z)
  obtain ⟨hG_pos, hsift_le⟩ := selberg_upper_bound s (z := (Z : ℝ)) hZ1
  have hcard_le := shifted_sifted_card_le h X Z
  have herr_le := shifted_err_sum_le h X Z
  set Y := Nat.sqrt Z
  have hY2 : 2 ≤ Y := Nat.le_sqrt.mpr (by omega)
  have hY1 : 1 ≤ Y := by omega
  set SA := ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Squarefree a ∧ a.Coprime (2 * h)), (1 / (a : ℝ))
  have hSA_nonneg : 0 ≤ SA := Finset.sum_nonneg (fun _ _ => by positivity)
  have hSA_sq_le_G : SA ^ 2 ≤ G := shifted_SA_sq_le_G hZ
  have hSmooth_le := shifted_smooth_sum_le (Y := Y) hh
  have hHarm_le := shifted_harmonic_decomp_le (Y := Y) hh
  set P := ∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_pos (by linarith) (by linarith))
  have hlog_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlog_le : Real.log (Y : ℝ) ≤ 2 * P * SA := by
    have h1 := log_le_harmonic Y hY1
    have h2 := sum_inv_sq_le_two Y
    have hsm_nonneg : 0 ≤ ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h), (1 / (m : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc Real.log (Y : ℝ) ≤ SA * (∑ t ∈ Finset.Icc 1 Y, (1 / (t : ℝ) ^ 2)) *
          (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ 2 * h), (1 / (m : ℝ))) := le_trans h1 hHarm_le
      _ ≤ SA * 2 * P := mul_le_mul (mul_le_mul_of_nonneg_left h2 hSA_nonneg) hSmooth_le hsm_nonneg (by positivity)
      _ = 2 * P * SA := by ring
  have hG_ge : (Real.log (Y : ℝ)) ^ 2 / (4 * P ^ 2) ≤ G := by
    have h1 : (Real.log (Y : ℝ)) ^ 2 ≤ (2 * P * SA) ^ 2 := by nlinarith
    have h2 : (Real.log (Y : ℝ)) ^ 2 / (4 * P ^ 2) ≤ SA ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact le_trans h2 hSA_sq_le_G
  have hmain_le : (X : ℝ) / G ≤ 4 * (X : ℝ) / (Real.log (Y : ℝ)) ^ 2 * P ^ 2 := by
    have h1 : (X : ℝ) / G ≤ (X : ℝ) / ((Real.log (Y : ℝ)) ^ 2 / (4 * P ^ 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hG_ge
    have h2 : (X : ℝ) / ((Real.log (Y : ℝ)) ^ 2 / (4 * P ^ 2)) = 4 * (X : ℝ) / (Real.log (Y : ℝ)) ^ 2 * P ^ 2 := by
      field_simp [hlog_pos.ne', hP_pos.ne']
    linarith
  have htm : s.totalMass = (X : ℝ) := rfl
  rw [htm] at hsift_le
  linarith

/-! ### Section 5: Average of squared Euler product over shifts -/

private lemma euler_sq_le_one_add_six_div {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 1 + 6 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_pow, div_le_iff₀ (pow_pos hp1 2)]
  have hmul : (1 + 6 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 = ((p : ℝ) + 6) * ((p : ℝ) - 1) ^ 2 / (p : ℝ) := by
    field_simp
  rw [hmul, le_div_iff₀ hp0]
  by_cases h2 : p = 2
  · subst h2; norm_num
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
    nlinarith

private lemma six_pow_omega_le {d : ℕ} (hd : 1 ≤ d) :
    (6 : ℝ) ^ d.primeFactors.card ≤ (6 : ℝ) ^ 36 * Real.sqrt (d : ℝ) := by
  set S_small := d.primeFactors.filter (fun p => p < 36)
  set S_big := d.primeFactors.filter (fun p => 36 ≤ p)
  have hcard : d.primeFactors.card = S_small.card + S_big.card := by
    have := Finset.card_filter_add_card_filter_not (s := d.primeFactors) (p := fun p => p < 36)
    simpa [S_small, S_big, not_lt] using this.symm
  have hsmall_le : S_small.card ≤ 36 := by
    calc S_small.card ≤ (Finset.range 36).card := Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = 36 := Finset.card_range 36
  have hbig_le : (6 : ℝ) ^ S_big.card ≤ Real.sqrt (d : ℝ) := by
    have h1 : (6 : ℝ) ^ S_big.card = ∏ _p ∈ S_big, (6 : ℝ) := by rw [Finset.prod_const]
    rw [h1]
    have h2 : ∏ _p ∈ S_big, (6 : ℝ) ≤ ∏ p ∈ S_big, Real.sqrt (p : ℝ) := by
      apply prod_le_prod_real S_big _ _ (fun _ _ => by norm_num)
      intro p hp
      have hp36 : (36 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have : (6 : ℝ) = Real.sqrt 36 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt hp36
    have h3 : ∏ p ∈ S_big, Real.sqrt (p : ℝ) = Real.sqrt (∏ p ∈ S_big, (p : ℝ)) := by
      induction S_big using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, Real.sqrt_mul (Nat.cast_nonneg a)]
    have h4 : (∏ p ∈ S_big, p) ∣ d := by
      have hrad : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) hrad
    have h5 : (∏ p ∈ S_big, (p : ℝ)) ≤ (d : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) h4
    exact le_trans h2 (h3 ▸ Real.sqrt_le_sqrt h5)
  rw [hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall_le) hbig_le (by positivity) (by positivity)

private lemma sum_inv_mul_sqrt_le_three (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤ 3 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have htele : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ Finset.Icc 1 n, (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤ 3 - 2 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hprev := ih hk1
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
          have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
          have hle_sq : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
          have hstep : 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ≤
              2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k : ℝ) + 1) := by
            rw [div_sub_div _ _ hsk.ne' hsk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
              have : Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
                rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hkpos.le]; ring
              linarith
            have hprod_le : Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) ≤
                2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
              have hsq1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
              nlinarith
            have hmul_diff : (2 * Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) * 2) * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
              linear_combination 2 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) * hdiff
            have hpos_sum : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
            nlinarith
          push_cast; linarith
    have h1 := htele M (Nat.pos_of_ne_zero hM)
    have h2 : (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by positivity
    linarith

private lemma sum_euler_sq_le (Δ : ℕ) :
    ∑ h ∈ Finset.Icc 1 Δ, (∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 ≤
      (6 : ℝ) ^ 37 * (Δ : ℝ) := by
  have hterm : ∀ h ∈ Finset.Icc 1 Δ,
      (∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 ≤
        ∑ d ∈ (Finset.Icc 1 (2 * Δ)).filter (fun d => d ∣ 2 * h), (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhΔ : h ≤ Δ := (Finset.mem_Icc.mp hh).2
    rw [← Finset.prod_pow]
    have h1 : ∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤
        ∏ p ∈ (2 * h).primeFactors, (6 / (p : ℝ) + 1) := by
      apply prod_le_prod_real (2 * h).primeFactors _ _ (fun _ _ => by positivity)
      intro p hp
      have := euler_sq_le_one_add_six_div (Nat.prime_of_mem_primeFactors hp)
      linarith
    rw [Finset.prod_add] at h1
    refine le_trans h1 ?_
    simp only [Finset.prod_const_one, mul_one]
    let phi : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
    have hmaps : ∀ s ∈ (2 * h).primeFactors.powerset, phi s ∈ (Finset.Icc 1 (2 * Δ)).filter (fun d => d ∣ 2 * h) := by
      intro s hs
      have hsub : s ⊆ (2 * h).primeFactors := Finset.mem_powerset.mp hs
      have hdvd : phi s ∣ 2 * h := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd (2 * h))
      have hpos : 1 ≤ phi s := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp =>
        (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero))
      have hle : phi s ≤ 2 * Δ := le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hdvd⟩
    have hpf : ∀ s ∈ (2 * h).primeFactors.powerset, (phi s).primeFactors = s := by
      intro s hs
      have hsub : s ⊆ (2 * h).primeFactors := Finset.mem_powerset.mp hs
      ext p
      simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod hpp hpd
        have hqq := Nat.prime_of_mem_primeFactors (hsub hq)
        have hpeq : p = q := (hqq.eq_one_or_self_of_dvd p hqp).resolve_left hpp.ne_one
        exact hpeq ▸ hq
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors (hsub hp)
        refine ⟨hpp, Finset.dvd_prod_of_mem id hp, ?_⟩
        exact Finset.prod_ne_zero_iff.mpr (fun q hq => (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero)
    have hinj : Set.InjOn phi ((2 * h).primeFactors.powerset : Set (Finset ℕ)) := by
      intro s1 hs1 s2 hs2 heq
      rw [← hpf s1 hs1, ← hpf s2 hs2, heq]
    have hval : ∀ s ∈ (2 * h).primeFactors.powerset, ∏ p ∈ s, (6 / (p : ℝ)) = (6 : ℝ) ^ (phi s).primeFactors.card / (phi s : ℝ) := by
      intro s hs
      rw [hpf s hs, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    calc ∑ s ∈ (2 * h).primeFactors.powerset, ∏ p ∈ s, (6 / (p : ℝ))
        = ∑ s ∈ (2 * h).primeFactors.powerset, (6 : ℝ) ^ (phi s).primeFactors.card / (phi s : ℝ) := Finset.sum_congr rfl hval
      _ = ∑ d ∈ (2 * h).primeFactors.powerset.image phi, (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) := (Finset.sum_image (f := fun d : ℕ => (6 : ℝ) ^ d.primeFactors.card / (d : ℝ)) hinj).symm
      _ ≤ ∑ d ∈ (Finset.Icc 1 (2 * Δ)).filter (fun d => d ∣ 2 * h), (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  calc ∑ h ∈ Finset.Icc 1 Δ, (∏ p ∈ (2 * h).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 Δ, ∑ d ∈ (Finset.Icc 1 (2 * Δ)).filter (fun d => d ∣ 2 * h), (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Finset.Icc 1 (2 * Δ), (((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).card : ℝ) * ((6 : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 * Δ), ((2 * (Δ : ℝ)) / (d : ℝ)) * ((6 : ℝ) ^ 36 * Real.sqrt (d : ℝ) / (d : ℝ)) := by
        apply Finset.sum_le_sum; intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hcnt : ((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).card ≤ (2 * Δ) / d := by
          have hinj : Set.InjOn (fun h => 2 * h / d) (((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)) : Set ℕ) := by
            intro h1 hh1 h2 hh2 heq
            have hd1' : d ∣ 2 * h1 := (Finset.mem_filter.mp hh1).2
            have hd2' : d ∣ 2 * h2 := (Finset.mem_filter.mp hh2).2
            have hmul : 2 * h1 = 2 * h2 := by
              dsimp only at heq
              rw [← Nat.div_mul_cancel hd1', ← Nat.div_mul_cancel hd2', heq]
            omega
          have hsub : ((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).image (fun h => 2 * h / d) ⊆ Finset.Icc 1 ((2 * Δ) / d) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
            have hh' := Finset.mem_filter.mp hh
            have hhI := Finset.mem_Icc.mp hh'.1
            have hk1 : 1 ≤ 2 * h / d := Nat.div_pos (Nat.le_of_dvd (by omega) hh'.2) (by omega)
            have hk2 : 2 * h / d ≤ (2 * Δ) / d := Nat.div_le_div_right (by omega)
            exact Finset.mem_Icc.mpr ⟨hk1, hk2⟩
          calc ((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).card
              = (((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).image (fun h => 2 * h / d)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 ((2 * Δ) / d)).card := Finset.card_le_card hsub
            _ = (2 * Δ) / d := by simp
        have hcnt' : (((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).card : ℝ) ≤ (2 * (Δ : ℝ)) / (d : ℝ) := by
          have h1 : (((Finset.Icc 1 Δ).filter (fun h => d ∣ 2 * h)).card : ℝ) ≤ (((2 * Δ) / d : ℕ) : ℝ) := by exact_mod_cast hcnt
          have h2 : (((2 * Δ) / d : ℕ) : ℝ) ≤ (2 * (Δ : ℝ)) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]
            exact_mod_cast Nat.div_mul_le_self (2 * Δ) d
          linarith
        have h6 := div_le_div_of_nonneg_right (six_pow_omega_le hd1) (Nat.cast_nonneg (α := ℝ) d)
        exact mul_le_mul hcnt' h6 (by positivity) (by positivity)
    _ = 2 * (Δ : ℝ) * (6 : ℝ) ^ 36 * ∑ d ∈ Finset.Icc 1 (2 * Δ), (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hdpos.le
        have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
        field_simp [hdpos.ne', hsd_ne]
        rw [hsd]
    _ ≤ 2 * (Δ : ℝ) * (6 : ℝ) ^ 36 * 3 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three (2 * Δ)) (by positivity)
    _ = (6 : ℝ) ^ 37 * (Δ : ℝ) := by ring

/-! ### Section 6: Lower bound on `h n` and the Erdos-Selfridge theorem -/

private lemma log_two_gt_six_tenths : (6 / 10 : ℝ) < Real.log 2 := by
  have h1 : Real.log (3 / 4 : ℝ) < (3 / 4 : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have h2 : Real.log (8 / 9 : ℝ) < (8 / 9 : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have hprod : (1 / 2 : ℝ) = (3 / 4 : ℝ) * (3 / 4 : ℝ) * (8 / 9 : ℝ) := by norm_num
  have hlog_half : Real.log (1 / 2 : ℝ) = 2 * Real.log (3 / 4 : ℝ) + Real.log (8 / 9 : ℝ) := by
    rw [hprod, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hneg : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  have h2 : Real.log 2 < (2 : ℝ) - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  push_cast; linarith

private lemma primeCounting_eq_card_Icc (m : ℕ) :
    Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩

private lemma log_pow4_le_rpow_inv20 {n : ℕ} (hlog : 250000 ≤ Real.log (n : ℝ)) :
    Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 20 : ℝ) ∧ (10 : ℝ) ^ 10 ≤ (n : ℝ) ∧ Real.exp 250000 ≤ (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (n : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_exp : Real.exp 250000 ≤ (n : ℝ) := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hn_pos] at this
  have hlog_le_pow : Real.log (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    set t := Real.log (n : ℝ) / 20
    have ht : (12500 : ℝ) ≤ t := by dsimp only [t]; linarith
    have ht0 : 0 ≤ t := by linarith
    have hexp6 : t ^ 6 / 720 ≤ Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg ht0 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      have h0 : (0 : ℝ) ≤ 1 + t / 1 + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by positivity
      norm_num at hsum ⊢; linarith
    have hpow_eq : Real.exp t = (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [t]; ring
    have hcomp : (20 * t) ^ 4 ≤ t ^ 6 / 720 := by
      have ht2 : (20 : ℝ) ^ 4 * 720 ≤ t ^ 2 := by nlinarith
      have ht4 : 0 ≤ t ^ 4 := by positivity
      nlinarith
    have hlog_eq : Real.log (n : ℝ) = 20 * t := by dsimp only [t]; ring
    rw [hlog_eq, ← hpow_eq]; linarith
  have hn_huge : (10 : ℝ) ^ 10 ≤ (n : ℝ) := by
    have hexp3 : (250000 : ℝ) ^ 3 / 6 ≤ Real.exp 250000 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 250000) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum ⊢; linarith
    norm_num at hexp3; linarith
  exact ⟨hlog_le_pow, hn_huge, hn_ge_exp⟩

set_option maxHeartbeats 400000 in
private lemma primes_interval_card_ge {n : ℕ} (hlog : 250000 ≤ Real.log (n : ℝ)) :
    let x : ℕ := ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    let A := (Finset.Icc (x / 100 + 1) x).filter Nat.Prime
    (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ (A.card : ℝ) := by
  intro x A
  obtain ⟨hlog_le_pow, hn_huge, _⟩ := log_pow4_le_rpow_inv20 hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos; linarith
  set L : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hL_eq : L = Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by rw [Real.sqrt_eq_rpow]
  set x_real : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hx_real_ge : 100 * Real.sqrt (n : ℝ) ≤ x_real := by
    dsimp only [x_real]; rw [Real.sqrt_mul hn_pos.le]
    have hsq : (100 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hx_real_le_n : x_real ≤ (n : ℝ) := by
    dsimp only [x_real]; rw [Real.sqrt_le_left hn_pos.le]; nlinarith
  have hx_ge : x_real - 1 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one x_real]
  have hx_le : (x : ℝ) ≤ x_real := Nat.floor_le (Real.sqrt_nonneg _)
  have hx_ge_half : x_real / 2 ≤ (x : ℝ) := by
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hx_gt_sqrt : 50 * Real.sqrt (n : ℝ) ≤ (x : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    linarith
  have hlogx_le : Real.log (x : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hx_pos (le_trans hx_le hx_real_le_n)
  have hlogx_ge : Real.log (n : ℝ) / 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) ≤ (x : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) h1
    rw [Real.log_sqrt hn_pos.le] at h2; exact h2
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  set x0 : ℕ := x / 100
  have hA_card_eq : A.card = Nat.primeCounting x - Nat.primeCounting x0 := by
    rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc]
    have hsub : (Finset.Icc 1 x0).filter Nat.Prime ⊆ (Finset.Icc 1 x).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.div_le_self x 100))
    have hsdiff : ((Finset.Icc 1 x).filter Nat.Prime) \ ((Finset.Icc 1 x0).filter Nat.Prime) = A := by
      ext p; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]; constructor
      · rintro ⟨⟨⟨_, hpx⟩, hp⟩, hnot⟩
        refine ⟨⟨?_, hpx⟩, hp⟩
        by_contra hle; exact hnot ⟨⟨hp.one_le, by omega⟩, hp⟩
      · rintro ⟨⟨hpx0, hpx⟩, hp⟩
        exact ⟨⟨⟨by omega, hpx⟩, hp⟩, fun h => by omega⟩
    rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hpi_x := Chebyshev.pi_ge x
  have hx_big : (10 : ℝ) ^ 5 ≤ (x : ℝ) := by
    have hsn : (10 : ℝ) ^ 5 ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
    linarith
  have hpi_x_lo : (1 / 2 : ℝ) * (x : ℝ) / Real.log (x : ℝ) - 1 ≤ (Nat.primeCounting x : ℝ) := by
    have hlog_add1 : Real.log ((x : ℝ) + 1) ≤ Real.log (x : ℝ) + 1 := by
      have h1 : (x : ℝ) + 1 ≤ (x : ℝ) * Real.exp 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2; exact h2
    have hnum : (1 / 2 : ℝ) * (x : ℝ) - Real.log (x : ℝ) ≤ (x : ℝ) * Real.log 2 - Real.log ((x : ℝ) + 1) := by
      have h01 : (0.1 : ℝ) * (x : ℝ) ≤ (x : ℝ) * (Real.log 2 - 1 / 2) := by
        have := log_two_gt_six_tenths; nlinarith
      have hlog_small : Real.log (x : ℝ) + 1 ≤ (0.1 : ℝ) * (x : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x : ℝ) / 20)
        rw [Real.log_div hx_pos.ne' (by norm_num)] at this
        have h20 : Real.log 20 ≤ 20 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)]
        linarith
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hlogx_pos.le
    have hrew : ((1 / 2 : ℝ) * (x : ℝ) - Real.log (x : ℝ)) / Real.log (x : ℝ) =
        (1 / 2 : ℝ) * (x : ℝ) / Real.log (x : ℝ) - 1 := by field_simp [hlogx_pos.ne']
    rw [hrew] at hdiv
    exact le_trans hdiv hpi_x
  have hx0_gt : (1 : ℝ) < (x0 : ℝ) := by
    have : 100000 ≤ x := by exact_mod_cast (by linarith : (100000 : ℝ) ≤ (x : ℝ))
    exact_mod_cast (by omega : 1 < x0)
  have hx0_le : (x0 : ℝ) ≤ (x : ℝ) / 100 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self x 100
  have hx0_ge : (x : ℝ) / 200 ≤ (x0 : ℝ) := by
    have h1 : (x : ℝ) / 100 - 1 ≤ (x0 : ℝ) := by
      have : x < 100 * (x0 + 1) := Nat.lt_mul_div_succ x (by norm_num : 0 < 100)
      have h' : (x : ℝ) < 100 * ((x0 : ℝ) + 1) := by exact_mod_cast this
      linarith
    linarith
  have hlog_le_pow4 : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 4 := by
    have h2 : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpi_x0_hi : (Nat.primeCounting x0 : ℝ) ≤ (1 / 10 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by
    have hpi0 := Chebyshev.pi_le_log4_mul_div hx0_gt
    rw [Nat.floor_natCast] at hpi0
    have hlog_sq_x0 : Real.log (x : ℝ) / 4 ≤ Real.log (Real.sqrt (x0 : ℝ)) := by
      rw [Real.log_sqrt (by linarith)]
      have h1 : Real.log ((x : ℝ) / 200) ≤ Real.log (x0 : ℝ) := Real.log_le_log (by linarith) hx0_ge
      rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
      have h200 : Real.log 200 ≤ 200 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)]
      linarith
    have hterm1 : Real.log 4 * (x0 : ℝ) / Real.log (Real.sqrt (x0 : ℝ)) ≤ (8 / 100 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by
      have hnum : Real.log 4 * (x0 : ℝ) ≤ 2 * ((x : ℝ) / 100) := by
        have h4 := log_four_lt_two
        have h4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
      have hden : (0 : ℝ) < Real.log (x : ℝ) / 4 := by linarith
      calc Real.log 4 * (x0 : ℝ) / Real.log (Real.sqrt (x0 : ℝ))
          ≤ (2 * ((x : ℝ) / 100)) / (Real.log (x : ℝ) / 4) :=
            div_le_div₀ (by positivity) hnum hden hlog_sq_x0
        _ = (8 / 100 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by ring
    have hterm2 : Real.sqrt (x0 : ℝ) ≤ (2 / 100 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by
      rw [le_div_iff₀ hlogx_pos]
      have hsq1 : Real.sqrt (x0 : ℝ) ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hsq2 : Real.log (x : ℝ) ≤ (2 / 100 : ℝ) * Real.sqrt (x : ℝ) := by
        have h1 : Real.log (x : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
        have h5 : Real.sqrt (Real.sqrt (n : ℝ)) ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (n : ℝ)])
        have h6 : (n : ℝ) ^ (1 / 20 : ℝ) * 100 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
          have hpow : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = Real.sqrt (Real.sqrt (n : ℝ)) := by
            rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
          have h100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
            have h10 : (100 : ℝ) ^ 5 ≤ (n : ℝ) := by linarith
            calc (100 : ℝ) = ((100 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
          nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 20 : ℝ)]
        linarith
      have hmul := Real.mul_self_sqrt hx_pos.le
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    have hadd : (8 / 100 : ℝ) * (x : ℝ) / Real.log (x : ℝ) + (2 / 100 : ℝ) * (x : ℝ) / Real.log (x : ℝ) =
        (1 / 10 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by ring
    linarith
  have hsub_le : Nat.primeCounting x0 ≤ Nat.primeCounting x := Nat.monotone_primeCounting (Nat.div_le_self x 100)
  rw [hA_card_eq, Nat.cast_sub hsub_le]
  have hx_ge_910 : (9 / 10 : ℝ) * x_real ≤ (x : ℝ) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hratio : (9 / 10 : ℝ) * L ≤ (x : ℝ) / Real.log (x : ℝ) := by
    have h1 : x_real / Real.log (n : ℝ) = L := by
      dsimp only [x_real]; rw [hL_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
      have hsq := Real.mul_self_sqrt hlog_pos.le
      have hne := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [hlog_pos.ne', hne]; linarith
    calc (9 / 10 : ℝ) * L = ((9 / 10 : ℝ) * x_real) / Real.log (n : ℝ) := by rw [← h1]; ring
      _ ≤ (x : ℝ) / Real.log (x : ℝ) := div_le_div₀ (by positivity) hx_ge_910 hlogx_pos hlogx_le
  have h1_le : (1 : ℝ) ≤ (1 / 10 : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hL_ge : (100 : ℝ) ≤ L := by
      rw [hL_eq, Real.le_sqrt (by norm_num) (div_nonneg hn_pos.le hlog_pos.le), le_div_iff₀ hlog_pos]
      have h10000 : (10000 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) := by
        have : (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
        linarith
      have hmul : (n : ℝ) ^ (19 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 20 : ℝ)]
    linarith
  have hrew2 : (1 / 2 : ℝ) * (x : ℝ) / Real.log (x : ℝ) - (1 / 10 : ℝ) * (x : ℝ) / Real.log (x : ℝ) =
      (4 / 10 : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
  linarith

private lemma collision_sum_le_shifted {n : ℕ} (hlog : 250000 ≤ Real.log (n : ℝ)) :
    let x : ℕ := ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    let A := (Finset.Icc (x / 100 + 1) x).filter Nat.Prime
    let K := A.image (fun p => n / p)
    let Δ : ℕ := ⌊Real.log (n : ℝ)⌋₊ + 1
    K.card ≤ h n ∧
    ((A.card : ℝ) ^ 2 ≤ (h n : ℝ) * ((A.card : ℝ) + 2 * ∑ shift ∈ Finset.Icc 1 Δ,
      (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ))) := by
  intro x A K Δ
  obtain ⟨_, hn_huge, _⟩ := log_pow4_le_rpow_inv20 hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos; linarith
  set L : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hL_eq : L = Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by rw [Real.sqrt_eq_rpow]
  set x_real : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hx_real_le_n : x_real ≤ (n : ℝ) := by
    dsimp only [x_real]; rw [Real.sqrt_le_left hn_pos.le]; nlinarith
  have hx_ge : x_real - 1 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one x_real]
  have hx_le : (x : ℝ) ≤ x_real := Nat.floor_le (Real.sqrt_nonneg _)
  have hx140 : 140 * Real.sqrt (n : ℝ) ≤ (x : ℝ) := by
    have hsq : (141 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith
    have hxr : 141 * Real.sqrt (n : ℝ) ≤ x_real := by
      dsimp only [x_real]; rw [Real.sqrt_mul hn_pos.le]; nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    linarith
  set x0 : ℕ := x / 100
  have hK_le_h : K.card ≤ h n := by
    unfold h
    apply Finset.card_le_card
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hp'.1
    have hp_gt : Real.sqrt (n : ℝ) < (p : ℝ) := by
      have h1 : (x0 : ℝ) < (p : ℝ) := by exact_mod_cast hpI.1
      have hx0_ge' : (x : ℝ) / 100 - 1 ≤ (x0 : ℝ) := by
        have : x < 100 * (x0 + 1) := Nat.lt_mul_div_succ x (by norm_num : 0 < 100)
        have h' : (x : ℝ) < 100 * ((x0 : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hsn : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      linarith
    have hsq : n < p * p := by
      have : (n : ℝ) < (p : ℝ) * (p : ℝ) := by
        have := Real.mul_self_sqrt hn_pos.le
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      exact_mod_cast this
    have hpn : p ≤ n := by
      have : (p : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hpI.2) (le_trans hx_le hx_real_le_n)
      exact_mod_cast this
    have hdiv_pos : 0 < n / p := Nat.div_pos hpn hp'.2.pos
    have hfac : (n !).factorization p = n / p := factorization_factorial_eq_div hp'.2 hsq
    rw [← hfac]
    exact Finsupp.mem_frange.mpr ⟨(Nat.ne_of_gt (hfac ▸ hdiv_pos)), p, rfl⟩
  set c : ℕ → ℕ := fun k => (A.filter (fun p => n / p = k)).card
  have hsum_c : ∑ k ∈ K, (c k : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ k ∈ K, c k = A.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun p => n / p) (s := A) (t := K) (fun p hp => Finset.mem_image_of_mem _ hp)
      exact this.symm
    exact_mod_cast hnat
  have hCS : (A.card : ℝ) ^ 2 ≤ (h n : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 := by
    have h1 : (∑ k ∈ K, (c k : ℝ)) ^ 2 ≤ (K.card : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ)) (fun k => (c k : ℝ))
      simpa using this
    rw [hsum_c] at h1
    have h2 : (K.card : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hK_le_h
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsum_c_sq : ∑ k ∈ K, (c k : ℝ) ^ 2 ≤
      (A.card : ℝ) + 2 * ∑ shift ∈ Finset.Icc 1 Δ,
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ) := by
    have hnat_eq : ∑ k ∈ K, c k ^ 2 = ((A ×ˢ A).filter (fun pq => n / pq.1 = n / pq.2)).card := by
      have h1 : ∀ k ∈ K, c k ^ 2 = ((A.filter (fun p => n / p = k)) ×ˢ (A.filter (fun p => n / p = k))).card := by
        intro k _; rw [Finset.card_product, sq]
      rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion (by
        intro k1 _ k2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro pq h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2))]
      congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, K, Finset.mem_image]
      constructor
      · rintro ⟨k, _, ⟨hpA, hpk⟩, ⟨hqA, hqk⟩⟩; exact ⟨⟨hpA, hqA⟩, hpk.trans hqk.symm⟩
      · rintro ⟨⟨hpA, hqA⟩, heq⟩; exact ⟨n / pq.1, ⟨pq.1, hpA, rfl⟩, ⟨hpA, rfl⟩, ⟨hqA, heq.symm⟩⟩
    set P_lt := (A ×ˢ A).filter (fun pq => pq.1 < pq.2 ∧ n / pq.1 = n / pq.2)
    have hsplit_pairs : ((A ×ˢ A).filter (fun pq => n / pq.1 = n / pq.2)).card = A.card + 2 * P_lt.card := by
      set P_eq := (A ×ˢ A).filter (fun pq => pq.1 = pq.2 ∧ n / pq.1 = n / pq.2)
      set P_gt := (A ×ˢ A).filter (fun pq => pq.2 < pq.1 ∧ n / pq.1 = n / pq.2)
      have hunion : (A ×ˢ A).filter (fun pq => n / pq.1 = n / pq.2) = P_eq ∪ (P_lt ∪ P_gt) := by
        ext pq; simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hmem, heq⟩
          rcases lt_trichotomy pq.1 pq.2 with h | h | h
          · exact Or.inr (Or.inl ⟨hmem, h, heq⟩)
          · exact Or.inl ⟨hmem, h, heq⟩
          · exact Or.inr (Or.inr ⟨hmem, h, heq⟩)
        · rintro (⟨hmem, _, heq⟩ | ⟨hmem, _, heq⟩ | ⟨hmem, _, heq⟩) <;> exact ⟨hmem, heq⟩
      have hd1 : Disjoint P_lt P_gt := by
        rw [Finset.disjoint_left]; intro pq h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      have hd2 : Disjoint P_eq (P_lt ∪ P_gt) := by
        rw [Finset.disjoint_left]; intro pq h1 h2
        have he := (Finset.mem_filter.mp h1).2.1
        rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2.1 <;> omega
      have hcard_eq : P_eq.card = A.card := by
        refine Finset.card_bij (fun pq _ => pq.1) (fun pq hpq => (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1) ?_ ?_
        · intro pq1 h1 pq2 h2 heq
          exact Prod.ext heq ((Finset.mem_filter.mp h1).2.1.symm.trans (heq.trans (Finset.mem_filter.mp h2).2.1))
        · intro p hp; exact ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl, rfl⟩, rfl⟩
      have hcard_gt : P_gt.card = P_lt.card := by
        refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
        · intro pq hpq; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hpq ⊢
          exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.1, hpq.2.2.symm⟩
        · intro pq hpq; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hpq ⊢
          exact ⟨(pq.2, pq.1), ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.1, hpq.2.2.symm⟩, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_eq, hcard_gt]; ring
    have hx0_10 : 10 ≤ x0 := by
      have hsn : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      have : 1000 ≤ x := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ (x : ℝ))
      omega
    have hPlt_le : P_lt.card ≤ ∑ shift ∈ Finset.Icc 1 Δ,
        ((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun pq => ⟨(pq.2 - pq.1) / 2, pq.1⟩) ?_ ?_
      · intro pq hpq
        rw [Finset.mem_coe] at hpq
        simp only [P_lt, Finset.mem_filter, Finset.mem_product, A, Finset.mem_Icc] at hpq
        rcases hpq with ⟨⟨⟨⟨hp1, hpx⟩, hpp⟩, ⟨⟨hq1, hqx⟩, hqp⟩⟩, hlt, hdiv⟩
        have hp_odd : Odd pq.1 := hpp.odd_of_ne_two (by omega)
        have hq_odd : Odd pq.2 := hqp.odd_of_ne_two (by omega)
        have heven : 2 ∣ (pq.2 - pq.1) := by
          rcases hp_odd with ⟨a, ha⟩; rcases hq_odd with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        set shift := (pq.2 - pq.1) / 2
        have hshift_eq : pq.1 + 2 * shift = pq.2 := by
          have := Nat.mul_div_cancel' heven; omega
        have hshift_pos : 1 ≤ shift := by omega
        have hshift_le : shift ≤ Δ := by
          set k := n / pq.1
          have hk_mul : k * pq.2 ≤ n := by rw [hdiv]; exact Nat.div_mul_le_self n pq.2
          have hk_lt : n < (k + 1) * pq.1 := by
            have h := Nat.lt_mul_div_succ n hpp.pos
            dsimp only [k]
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            exact h
          have hdiff_lt : k * (pq.2 - pq.1) < pq.1 := by
            have : k * pq.1 + k * (pq.2 - pq.1) = k * pq.2 := by rw [← Nat.mul_add, Nat.add_sub_of_le hlt.le]
            have hk_lt' : n < k * pq.1 + pq.1 := by simpa [Nat.add_mul] using hk_lt
            omega
          have hk_ge : (1 / 2 : ℝ) * L ≤ (k : ℝ) := by
            have hk1 : (n : ℝ) / (x : ℝ) - 1 ≤ (k : ℝ) := by
              have : (n : ℝ) / (pq.1 : ℝ) - 1 ≤ (k : ℝ) := by
                have h1 : (n : ℝ) < ((k : ℝ) + 1) * (pq.1 : ℝ) := by exact_mod_cast hk_lt
                rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hpp.pos)]; linarith
              have h2 : (n : ℝ) / (x : ℝ) ≤ (n : ℝ) / (pq.1 : ℝ) :=
                div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hpx)
              linarith
            have h3 : L ≤ (n : ℝ) / (x : ℝ) := by
              have hxr : (n : ℝ) / x_real = L := by
                dsimp only [x_real]; rw [hL_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
                have hsn := Real.mul_self_sqrt hn_pos.le
                have hne1 := (Real.sqrt_pos.mpr hn_pos).ne'
                have hne2 := (Real.sqrt_pos.mpr hlog_pos).ne'
                field_simp [hne1, hne2]; linarith
              rw [← hxr]
              exact div_le_div_of_nonneg_left hn_pos.le hx_pos hx_le
            have hL_ge2 : (2 : ℝ) ≤ L := by
              rw [hL_eq, Real.le_sqrt (by norm_num) (div_nonneg hn_pos.le hlog_pos.le), le_div_iff₀ hlog_pos]
              have : Real.log (n : ℝ) < (n : ℝ) / 4 := by
                have h16 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 16)
                rw [Real.log_div hn_pos.ne' (by norm_num)] at h16
                have hlog16 : Real.log 16 = 2 * Real.log 4 := by
                  rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
                have h4 := log_four_lt_two
                linarith
              linarith
            linarith
          have hdiff_real : (2 * shift : ℝ) ≤ 2 * Real.log (n : ℝ) := by
            have h1 : (k : ℝ) * (2 * shift : ℝ) < (pq.1 : ℝ) := by
              have : 2 * shift = pq.2 - pq.1 := by omega
              have : (k : ℝ) * ((pq.2 - pq.1 : ℕ) : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hdiff_lt
              have hcast : ((pq.2 - pq.1 : ℕ) : ℝ) = 2 * (shift : ℝ) := by exact_mod_cast (by omega : pq.2 - pq.1 = 2 * shift)
              rwa [hcast] at this
            have h2 : (pq.1 : ℝ) ≤ x_real := le_trans (by exact_mod_cast hpx) hx_le
            have h3 : x_real = L * Real.log (n : ℝ) := by
              dsimp only [x_real]; rw [hL_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
              have hsq := Real.mul_self_sqrt hlog_pos.le
              have hne := (Real.sqrt_pos.mpr hlog_pos).ne'
              field_simp [hne]; linarith
            nlinarith
          have hshift_r : (shift : ℝ) ≤ Real.log (n : ℝ) := by linarith
          have : shift ≤ ⌊Real.log (n : ℝ)⌋₊ := Nat.le_floor hshift_r
          omega
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨hshift_pos, hshift_le⟩, ⟨hpp.one_le, hpx⟩, hpp, by rwa [show pq.1 + 2 * ((pq.2 - pq.1) / 2) = pq.2 from hshift_eq]⟩
      · intro pq1 h1 pq2 h2 heq
        have hp1 : pq1.1 = pq2.1 := by simpa using congrArg Sigma.snd heq
        have hs1 : (pq1.2 - pq1.1) / 2 = (pq2.2 - pq2.1) / 2 := congrArg Sigma.fst heq
        rw [Finset.mem_coe] at h1 h2
        simp only [P_lt, Finset.mem_filter, Finset.mem_product, A, Finset.mem_Icc] at h1 h2
        have ho11 : Odd pq1.1 := h1.1.1.2.odd_of_ne_two (by omega)
        have ho12 : Odd pq1.2 := h1.1.2.2.odd_of_ne_two (by omega)
        have ho21 : Odd pq2.1 := h2.1.1.2.odd_of_ne_two (by omega)
        have ho22 : Odd pq2.2 := h2.1.2.2.odd_of_ne_two (by omega)
        have hev1 : 2 ∣ (pq1.2 - pq1.1) := by rcases ho11 with ⟨a, ha⟩; rcases ho12 with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        have hev2 : 2 ∣ (pq2.2 - pq2.1) := by rcases ho21 with ⟨a, ha⟩; rcases ho22 with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        have hq_eq : pq1.2 = pq2.2 := by
          have e1 := Nat.mul_div_cancel' hev1
          have e2 := Nat.mul_div_cancel' hev2
          omega
        exact Prod.ext hp1 hq_eq
    simp only [← Nat.cast_pow, ← Nat.cast_sum]; rw [hnat_eq, hsplit_pairs]
    push_cast
    have hPlt' : (P_lt.card : ℝ) ≤ ∑ shift ∈ Finset.Icc 1 Δ,
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ) := by exact_mod_cast hPlt_le
    linarith
  exact ⟨hK_le_h, le_trans hCS (mul_le_mul_of_nonneg_left hsum_c_sq (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 400000 in
private lemma shifted_sum_le_const_L {n : ℕ} (hlog : 250000 ≤ Real.log (n : ℝ)) :
    let x : ℕ := ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    let Δ : ℕ := ⌊Real.log (n : ℝ)⌋₊ + 1
    ∑ shift ∈ Finset.Icc 1 Δ,
      (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ) ≤
      (8 * 24 ^ 2 * (6 : ℝ) ^ 37 + 1) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
  intro x Δ
  obtain ⟨hlog_le_pow, hn_huge, hn_ge_exp⟩ := log_pow4_le_rpow_inv20 hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hL_eq : L = Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by rw [Real.sqrt_eq_rpow]
  set x_real : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hx_real_ge : 100 * Real.sqrt (n : ℝ) ≤ x_real := by
    dsimp only [x_real]; rw [Real.sqrt_mul hn_pos.le]
    have hsq : (100 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hx_ge : x_real - 1 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one x_real]
  have hx_le : (x : ℝ) ≤ x_real := Nat.floor_le (Real.sqrt_nonneg _)
  have hx_gt_sqrt : 50 * Real.sqrt (n : ℝ) ≤ (x : ℝ) := by
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    linarith
  have hlogx_ge : Real.log (n : ℝ) / 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) ≤ (x : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) h1
    rw [Real.log_sqrt hn_pos.le] at h2; exact h2
  set Z : ℕ := ⌊(x : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hZ_ge4 : 4 ≤ Z := by
    have h1 : (4 : ℝ) ^ 5 ≤ (x : ℝ) := by
      have hsn : (10000 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      linarith
    have h2 : (4 : ℝ) ≤ (x : ℝ) ^ (1 / 5 : ℝ) := by
      calc (4 : ℝ) = ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (x : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    exact Nat.le_floor h2
  have hZ_le : (Z : ℝ) ≤ (x : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hlogY_ge : Real.log (n : ℝ) / 24 ≤ Real.log (Nat.sqrt Z : ℝ) := by
    have hx_pow_ge : (x : ℝ) ^ (1 / 12 : ℝ) ≤ (Nat.sqrt Z : ℝ) := by
      have h3 : ((x : ℝ) ^ (1 / 12 : ℝ) + 1) ^ 2 ≤ (Z : ℝ) := by
        have hsn_ge : Real.exp 10000 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Real.exp_pos _).le hn_pos.le, sq, ← Real.exp_add]
          have hle2 : Real.exp (10000 + 10000) ≤ Real.exp 250000 := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hexp10 : (10000 : ℝ) ^ 5 / 120 ≤ Real.exp 10000 := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000) 6
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
          norm_num at hsum ⊢; linarith
        have hx12 : (4 : ℝ) ≤ (x : ℝ) ^ (1 / 12 : ℝ) := by
          have h412 : (4 : ℝ) ^ 12 ≤ (x : ℝ) := by norm_num at hexp10; linarith
          calc (4 : ℝ) = ((4 : ℝ) ^ 12) ^ (1 / 12 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (x : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) h412 (by norm_num)
        have hsq_le : ((x : ℝ) ^ (1 / 12 : ℝ) + 1) ^ 2 ≤ 2 * (x : ℝ) ^ (1 / 6 : ℝ) := by
          have hsq : ((x : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (x : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
          nlinarith
        have h2x16 : 2 * (x : ℝ) ^ (1 / 6 : ℝ) ≤ (Z : ℝ) := by
          have h4_30 : (3 : ℝ) ≤ (x : ℝ) ^ (1 / 30 : ℝ) := by
            have h330 : (3 : ℝ) ^ 30 ≤ (x : ℝ) := by norm_num at hexp10; linarith
            calc (3 : ℝ) = ((3 : ℝ) ^ 30) ^ (1 / 30 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (x : ℝ) ^ (1 / 30 : ℝ) := Real.rpow_le_rpow (by positivity) h330 (by norm_num)
          have hmul : (x : ℝ) ^ (1 / 6 : ℝ) * (x : ℝ) ^ (1 / 30 : ℝ) = (x : ℝ) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          have hZ_lo : (x : ℝ) ^ (1 / 5 : ℝ) - 1 ≤ (Z : ℝ) := by linarith [Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 5 : ℝ))]
          have hx16 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          nlinarith
        linarith
      have hlt : (Z : ℝ) < ((Nat.sqrt Z : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt Z
        have h' : (Z : ℝ) < ((Nat.sqrt Z : ℝ) + 1) * ((Nat.sqrt Z : ℝ) + 1) := by exact_mod_cast this
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt Z), Real.rpow_pos_of_pos hx_pos (1 / 12 : ℝ)]
    have h4 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos (1 / 12 : ℝ)) hx_pow_ge
    rw [Real.log_rpow hx_pos] at h4
    linarith
  have h1 : ∑ shift ∈ Finset.Icc 1 Δ,
      (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ) ≤
      ∑ shift ∈ Finset.Icc 1 Δ,
        ((Z : ℝ) + 4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2 *
          (∏ p ∈ (2 * shift).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 + (Z : ℝ) ^ 4) := by
    apply Finset.sum_le_sum; intro shift hshift
    exact shifted_primes_bound (Finset.mem_Icc.mp hshift).1 hZ_ge4
  have hsplit_sum : ∑ shift ∈ Finset.Icc 1 Δ,
      ((Z : ℝ) + 4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2 *
        (∏ p ∈ (2 * shift).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 + (Z : ℝ) ^ 4) =
      (Δ : ℝ) * ((Z : ℝ) + (Z : ℝ) ^ 4) +
        (4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2) *
          ∑ shift ∈ Finset.Icc 1 Δ, (∏ p ∈ (2 * shift).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hΔ_le : (Δ : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le hlog_pos.le
    push_cast [Δ]; linarith
  have hmain_part : (4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2) *
      ∑ shift ∈ Finset.Icc 1 Δ, (∏ p ∈ (2 * shift).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2 ≤
      (8 * 24 ^ 2 * (6 : ℝ) ^ 37) * L := by
    have heul := sum_euler_sq_le Δ
    have hlogY_sq : (Real.log (n : ℝ) / 24) ^ 2 ≤ (Real.log (Nat.sqrt Z : ℝ)) ^ 2 := by
      have : 0 < Real.log (n : ℝ) / 24 := by linarith
      nlinarith
    have hcoef : 4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2 ≤
        4 * 24 ^ 2 * x_real / (Real.log (n : ℝ)) ^ 2 := by
      calc 4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2
          ≤ 4 * x_real / (Real.log (n : ℝ) / 24) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hlogY_sq
        _ = 4 * 24 ^ 2 * x_real / (Real.log (n : ℝ)) ^ 2 := by ring
    have hxr_L : x_real / Real.log (n : ℝ) = L := by
      dsimp only [x_real]; rw [hL_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
      have hsq := Real.mul_self_sqrt hlog_pos.le
      have hne := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [hlog_pos.ne', hne]; linarith
    calc (4 * (x : ℝ) / (Real.log (Nat.sqrt Z : ℝ)) ^ 2) *
          ∑ shift ∈ Finset.Icc 1 Δ, (∏ p ∈ (2 * shift).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2
        ≤ (4 * 24 ^ 2 * x_real / (Real.log (n : ℝ)) ^ 2) * ((6 : ℝ) ^ 37 * (2 * Real.log (n : ℝ))) :=
          mul_le_mul hcoef (by nlinarith [heul, pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) 37]) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      _ = (8 * 24 ^ 2 * (6 : ℝ) ^ 37) * (x_real / Real.log (n : ℝ)) := by field_simp [hlog_pos.ne']; ring
      _ = (8 * 24 ^ 2 * (6 : ℝ) ^ 37) * L := by rw [hxr_L]
  have herr_part : (Δ : ℝ) * ((Z : ℝ) + (Z : ℝ) ^ 4) ≤ L := by
    have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z)
    have hZ4 : (Z : ℝ) + (Z : ℝ) ^ 4 ≤ 2 * x_real ^ (4 / 5 : ℝ) := by
      have h1 : (Z : ℝ) ≤ (Z : ℝ) ^ 4 := by
        have hZ2 : (Z : ℝ) ≤ (Z : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h2 : (Z : ℝ) ^ 4 ≤ ((x : ℝ) ^ (1 / 5 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) hZ_le 4
      have h3 : ((x : ℝ) ^ (1 / 5 : ℝ)) ^ 4 = (x : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have h4 : (x : ℝ) ^ (4 / 5 : ℝ) ≤ x_real ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow hx_pos.le hx_le (by norm_num)
      linarith
    have hxr_pow : x_real ^ (4 / 5 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) := by
      dsimp only [x_real]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hlog_pos.le),
        Real.mul_rpow hn_pos.le hlog_pos.le]
      norm_num
    have hlog_pow : 4 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤
        (n : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) ≤ Real.log (n : ℝ) := by
        calc (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log (n : ℝ) := Real.rpow_one _
      have h2 : (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
        calc (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log (n : ℝ) := Real.rpow_one _
      have h3 : 4 * Real.log (n : ℝ) ^ 3 ≤ Real.log (n : ℝ) ^ 4 := by
        have : 0 ≤ Real.log (n : ℝ) ^ 3 := by positivity
        nlinarith
      have h4 : (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
      have h5 : 4 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤
          4 * Real.log (n : ℝ) ^ 3 := by
        have hnn2 : 0 ≤ Real.log (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
        have hmul12 : Real.log (n : ℝ) ^ (2 / 5 : ℝ) * Real.log (n : ℝ) ^ (1 / 2 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by
          have := mul_le_mul h1 h2 hnn2 hlog_pos.le; linarith
        nlinarith
      linarith
    have hL_mul : L * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [L]
      rw [Real.div_rpow hn_pos.le hlog_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlog_pos _).ne']
    have hprod_n : (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hfinal_err : (Δ : ℝ) * ((Z : ℝ) + (Z : ℝ) ^ 4) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤
        L * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [hL_mul, ← hprod_n]
      calc (Δ : ℝ) * ((Z : ℝ) + (Z : ℝ) ^ 4) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (2 * Real.log (n : ℝ)) * (2 * x_real ^ (4 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
            have hnn : 0 ≤ (Z : ℝ) + (Z : ℝ) ^ 4 := by positivity
            have hnn2 : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul hΔ_le hZ4 hnn (by positivity)) hnn2
        _ = (n : ℝ) ^ (2 / 5 : ℝ) * (4 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (2 / 5 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [hxr_pow]; ring
        _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    exact le_of_mul_le_mul_right hfinal_err (Real.rpow_pos_of_pos hlog_pos _)
  linarith

private lemma primes_interval_card_le {n : ℕ} (hlog : 250000 ≤ Real.log (n : ℝ)) :
    let x : ℕ := ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    let A := (Finset.Icc (x / 100 + 1) x).filter Nat.Prime
    (A.card : ℝ) ≤ 20 * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
  intro x A
  obtain ⟨hlog_le_pow, hn_huge, _⟩ := log_pow4_le_rpow_inv20 hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hL_eq : L = Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by rw [Real.sqrt_eq_rpow]
  set x_real : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hx_real_ge : 100 * Real.sqrt (n : ℝ) ≤ x_real := by
    dsimp only [x_real]; rw [Real.sqrt_mul hn_pos.le]
    have hsq : (100 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hx_ge : x_real - 1 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one x_real]
  have hx_le : (x : ℝ) ≤ x_real := Nat.floor_le (Real.sqrt_nonneg _)
  have hx_gt_sqrt : 50 * Real.sqrt (n : ℝ) ≤ (x : ℝ) := by
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    linarith
  have hlogx_ge : Real.log (n : ℝ) / 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) ≤ (x : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) h1
    rw [Real.log_sqrt hn_pos.le] at h2; exact h2
  have hsub : A.card ≤ Nat.primeCounting x := by
    rw [primeCounting_eq_card_Icc]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_left (by omega)))
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_gt1.le
    linarith
  have hpi := Chebyshev.pi_le_log4_mul_div hx_gt1
  rw [Nat.floor_natCast] at hpi
  have hxr_L : x_real / Real.log (n : ℝ) = L := by
    dsimp only [x_real]; rw [hL_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
    have hsq := Real.mul_self_sqrt hlog_pos.le
    have hne := (Real.sqrt_pos.mpr hlog_pos).ne'
    field_simp [hlog_pos.ne', hne]; linarith
  have h1 : Real.log 4 * (x : ℝ) / Real.log (Real.sqrt (x : ℝ)) ≤ 8 * L := by
    rw [Real.log_sqrt hx_pos.le]
    have h4 := log_four_lt_two
    have h4p : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc Real.log 4 * (x : ℝ) / (Real.log (x : ℝ) / 2)
        ≤ (2 * x_real) / (Real.log (n : ℝ) / 4) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
      _ = 8 * (x_real / Real.log (n : ℝ)) := by ring
      _ = 8 * L := by rw [hxr_L]
  have h2 : Real.sqrt (x : ℝ) ≤ 12 * L := by
    have hsq : Real.sqrt (x : ℝ) ≤ Real.sqrt x_real := Real.sqrt_le_sqrt hx_le
    have h3 : Real.sqrt x_real ≤ L := by
      rw [hL_eq, Real.sqrt_le_sqrt_iff (div_nonneg hn_pos.le hlog_pos.le), le_div_iff₀ hlog_pos]
      have hlog3 : Real.log (n : ℝ) ^ 3 ≤ (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ^ 3 ≤ Real.log (n : ℝ) ^ 4 := by
          have : 0 ≤ Real.log (n : ℝ) ^ 3 := by positivity
          nlinarith
        have h2 : (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        linarith
      have hsq_eq : (x_real * Real.log (n : ℝ)) ^ 2 = (n : ℝ) * Real.log (n : ℝ) ^ 3 := by
        dsimp only [x_real]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_pos.le)]; ring
      nlinarith [mul_nonneg (Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))) hlog_pos.le]
    linarith
  have hsub' : (A.card : ℝ) ≤ (Nat.primeCounting x : ℝ) := by exact_mod_cast hsub
  linarith

private lemma h_isBigO_rev :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) =O[atTop] (fun n : ℕ => (h n : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop, (250000 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (250000 : ℝ))
    simpa using h1
  set C_final : ℝ := 16 * (20 + 2 * (8 * 24 ^ 2 * (6 : ℝ) ^ 37 + 1))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_final, hev.mono fun n hlog => ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨_, hn_huge, _⟩ := log_pow4_le_rpow_inv20 hlog; linarith
  set L : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos hn_pos hlog_pos) _
  have hAge := primes_interval_card_ge hlog
  have hAle := primes_interval_card_le hlog
  have hColl := (collision_sum_le_shifted hlog).2
  have hShift := shifted_sum_le_const_L hlog
  have hfinal : (1 / 16 : ℝ) * L ^ 2 ≤ (h n : ℝ) * ((20 + 2 * (8 * 24 ^ 2 * (6 : ℝ) ^ 37 + 1)) * L) := by
    have h1 : (1 / 16 : ℝ) * L ^ 2 ≤ (((Finset.Icc (⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ / 100 + 1) ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊).filter Nat.Prime).card : ℝ) ^ 2 := by nlinarith
    have h2 : (h n : ℝ) * ((((Finset.Icc (⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ / 100 + 1) ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊).filter Nat.Prime).card : ℝ) + 2 * ∑ shift ∈ Finset.Icc 1 (⌊Real.log (n : ℝ)⌋₊ + 1), (((Finset.Icc 1 ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊).filter (fun p => p.Prime ∧ (p + 2 * shift).Prime)).card : ℝ)) ≤ (h n : ℝ) * ((20 + 2 * (8 * 24 ^ 2 * (6 : ℝ) ^ 37 + 1)) * L) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith
    linarith
  rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg (h n))]
  have hdiv : (1 / 16 : ℝ) * L ≤ (h n : ℝ) * (20 + 2 * (8 * 24 ^ 2 * (6 : ℝ) ^ 37 + 1)) := by nlinarith
  dsimp only [C_final]; linarith

/--
Erdos and Selfridge proved that `h(n) ≍ (n / log n)^(1/2)`.
-/
theorem erdos_912.variants.selfridge :
    (fun n => (h n : ℝ)) =Θ[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ)) :=
  ⟨h_isBigO, h_isBigO_rev⟩

end Erdos912

