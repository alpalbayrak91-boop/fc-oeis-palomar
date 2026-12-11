import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# ThabitNumberAudit.lean

SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab -> KOMUTAN-KURTAR-a2791e0a51
Mathlib 4 bagimsiz derleme ve aksiyom dogrulamasi (-DwarningAsError=true, 0 sorryAx).

Upstream kaynak:
  google-deepmind/formal-conjectures FormalConjectures/Wikipedia/ThabitNumber.lean
  blob 1198e495f764eee4a3b5970b700047c8e7360a00 (acik PR #8248 nedeniyle yeni PR acilmaz).

## Neyi kanitlar?
- `thabit_amicable_rule`: Tum `n ≥ 2` icin Thabit ibn Qurra dost sayilar teoremi.

## Neyi kanitlamaz?
- `infinitely_many_thabit_primes` ve `exists_thabit_amicable_exponent_gt_seven`
  acik problemlerini kanitlamaz.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace ThabitNumberAudit

def thabitNumber (n : ℕ) : ℕ := 3 * 2 ^ n - 1

def IsAmicable (m n : ℕ) : Prop :=
  m ≠ n ∧ (∑ d ∈ m.properDivisors, d) = n ∧ (∑ d ∈ n.properDivisors, d) = m

lemma sigma_one_eq_sum_divisors (k : ℕ) : σ 1 k = ∑ d ∈ k.divisors, d := by
  simp [sigma_apply]

lemma sigma_one_two_pow (n : ℕ) : σ 1 (2 ^ n) = 2 ^ (n + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom : (∑ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i) + 1 = 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  omega

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at h
  omega

theorem thabit_amicable_rule {n : ℕ} (hn : 2 ≤ n)
    (hp : (thabitNumber (n - 1)).Prime)
    (hq : (thabitNumber n).Prime)
    (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    IsAmicable (2 ^ n * thabitNumber (n - 1) * thabitNumber n)
      (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) := by
  set p := thabitNumber (n - 1)
  set q := thabitNumber n
  set r := 9 * 2 ^ (2 * n - 1) - 1
  set M := 2 ^ n * p * q
  set N := 2 ^ n * r
  have h2n1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
  have _h2n_double : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ _ (by omega)
  have hp_add : p + 1 = 3 * 2 ^ (n - 1) := by
    dsimp [p, thabitNumber]; omega
  have hq_add : q + 1 = 3 * 2 ^ n := by
    dsimp [q, thabitNumber]; omega
  have hr_add : r + 1 = 9 * 2 ^ (2 * n - 1) := by
    dsimp [r]; omega
  have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpow_prod : 2 ^ (n - 1) * 2 ^ n = 2 ^ (2 * n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hodd_p : Odd p := by
    refine ⟨3 * 2 ^ (n - 2) - 1, ?_⟩
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hodd_q : Odd q := by
    refine ⟨3 * 2 ^ (n - 1) - 1, ?_⟩
    omega
  have hodd_r : Odd r := by
    refine ⟨9 * 2 ^ (2 * n - 2) - 1, ?_⟩
    have h2 : 2 ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
      conv_lhs => rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (2 * n - 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hcop_2p : Nat.Coprime (2 ^ n) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_p.not_two_dvd_nat).pow_left n
  have hcop_2q : Nat.Coprime (2 ^ n) q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_q.not_two_dvd_nat).pow_left n
  have hcop_2r : Nat.Coprime (2 ^ n) r :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_r.not_two_dvd_nat).pow_left n
  have hp_lt_q : p < q := by omega
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hp_lt_q)
  have hcop_2p_q : Nat.Coprime (2 ^ n * p) q := hcop_2q.mul_left hcop_pq
  have h_pq_r : p * q + r = (2 ^ (n + 1) - 1) * (9 * 2 ^ (n - 1)) := by
    obtain ⟨u, hu⟩ : ∃ u : ℕ, 2 ^ (n - 1) = u + 1 := ⟨2 ^ (n - 1) - 1, by omega⟩
    have hp_u : p = 3 * u + 2 := by omega
    have hq_u : q = 6 * u + 5 := by omega
    have hr_u : r = 18 * u * u + 36 * u + 17 := by
      have hr1 : r + 1 = (18 * u * u + 36 * u + 17) + 1 := by
        rw [hr_add, ← hpow_prod, hpow_split, hu]; ring
      exact Nat.add_right_cancel hr1
    have h2n1_u : 2 ^ (n + 1) - 1 = 4 * u + 3 := by
      have h2 : 2 ^ (n + 1) = (4 * u + 3) + 1 := by
        rw [pow_succ', hpow_split, hu]; ring
      rw [h2]; omega
    rw [hp_u, hq_u, hr_u, h2n1_u, hu]
    ring
  have h_MN_sum : M + N = (2 ^ (n + 1) - 1) * (9 * 2 ^ (2 * n - 1)) := by
    dsimp [M, N]
    calc
      2 ^ n * p * q + 2 ^ n * r = 2 ^ n * (p * q + r) := by ring
      _ = 2 ^ n * ((2 ^ (n + 1) - 1) * (9 * 2 ^ (n - 1))) := by rw [h_pq_r]
      _ = (2 ^ (n + 1) - 1) * (9 * (2 ^ (n - 1) * 2 ^ n)) := by ring
      _ = (2 ^ (n + 1) - 1) * (9 * 2 ^ (2 * n - 1)) := by rw [hpow_prod]
  have hsigM : σ 1 M = M + N := by
    dsimp [M]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_2p_q,
        isMultiplicative_sigma.map_mul_of_coprime hcop_2p,
        sigma_one_two_pow, sigma_one_prime hp, sigma_one_prime hq,
        hp_add, hq_add, h_MN_sum]
    linear_combination (2 ^ (n + 1) - 1) * 9 * hpow_prod
  have hsigN : σ 1 N = M + N := by
    dsimp [N]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_2r,
        sigma_one_two_pow, sigma_one_prime hr, hr_add, h_MN_sum]
  have hM_lt_N : M < N := by
    dsimp [M, N]
    have h1 : (p + 1) * (q + 1) = r + 1 := by
      rw [hp_add, hq_add, hr_add]; linear_combination 9 * hpow_prod
    have hpq_lt_r : p * q < r := by nlinarith [h1, hp_add, hq_add]
    nlinarith [h2n, hpq_lt_r]
  refine ⟨ne_of_lt hM_lt_N, ?_, ?_⟩
  · have hsum := @Nat.sum_divisors_eq_sum_properDivisors_add_self M
    rw [← sigma_one_eq_sum_divisors, hsigM] at hsum
    omega
  · have hsum := @Nat.sum_divisors_eq_sum_properDivisors_add_self N
    rw [← sigma_one_eq_sum_divisors, hsigN] at hsum
    omega

#print axioms thabit_amicable_rule

end ThabitNumberAudit
