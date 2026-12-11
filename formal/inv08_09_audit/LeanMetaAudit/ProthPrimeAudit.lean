import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# ProthPrimeAudit.lean

SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab -> KOMUTAN-KURTAR-a2791e0a51
Mathlib 4 bagimsiz derleme ve aksiyom dogrulamasi (-DwarningAsError=true, 0 sorryAx).

Upstream kaynak:
  google-deepmind/formal-conjectures FormalConjectures/Wikipedia/ProthPrime.lean
  blob 25d1404d77122899d050e2845a1f14a9491b4fcd (acik PR #8249 nedeniyle yeni PR acilmaz).

## Neyi kanitlar?
- `proth_primality_criterion`: Tum Proth sayilari `N = k * 2^n + 1` (`k` tek, `1 ≤ n`, `k < 2^n`)
  icin Proth asallik teoremi.

## Neyi kanitlamaz?
- `infinitely_many_proth_primes` ve `infinitely_many_proth_primes_multiplier_three`
  acik problemlerini kanitlamaz.
-/

namespace ProthPrimeAudit

def IsProthNumber (N : ℕ) : Prop :=
  ∃ k n : ℕ, Odd k ∧ 1 ≤ n ∧ k < 2 ^ n ∧ N = k * 2 ^ n + 1

theorem proth_primality_criterion (N : ℕ) (hN : IsProthNumber N) :
    N.Prime ↔ ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  rcases hN with ⟨k, n, hk_odd, hn_pos, hk_lt, rfl⟩
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
    simpa using this
  have hk_pos : 1 ≤ k := hk_odd.pos
  have hN_ge3 : 3 ≤ k * 2 ^ n + 1 := by nlinarith
  have hN_odd : Odd (k * 2 ^ n + 1) := by
    refine ⟨k * 2 ^ (n - 1), ?_⟩
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [h2]; ring
  have hhalf : (k * 2 ^ n + 1 - 1) / 2 = k * 2 ^ (n - 1) := by
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [Nat.add_sub_cancel, h2]
    have : k * (2 * 2 ^ (n - 1)) = 2 * (k * 2 ^ (n - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  constructor
  · intro hprime
    have : Fact (k * 2 ^ n + 1).Prime := ⟨hprime⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (k * 2 ^ n + 1))ˣ)
    have hord : orderOf g = k * 2 ^ n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hprime]
      omega
    refine ⟨(g : ZMod (k * 2 ^ n + 1)), ?_⟩
    rw [hhalf]
    have hsq : ((g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1))) ^ 2 = 1 := by
      rw [← pow_mul]
      have hmul : k * 2 ^ (n - 1) * 2 = k * 2 ^ n := by
        have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [h2]; ring
      have hg1 : g ^ (k * 2 ^ n) = 1 := by
        have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
        rwa [hord] at hpow
      calc
        (g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1) * 2)
            = (g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ n) := by rw [hmul]
        _ = ↑(g ^ (k * 2 ^ n)) := (Units.val_pow_eq_pow_val g (k * 2 ^ n)).symm
        _ = ↑(1 : (ZMod (k * 2 ^ n + 1))ˣ) := by rw [hg1]
        _ = 1 := Units.val_one
    have hne1 : (g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1)) ≠ 1 := by
      intro heq
      have hgueq : g ^ (k * 2 ^ (n - 1)) = 1 := by
        ext; simpa using heq
      have hdvd := orderOf_dvd_of_pow_eq_one hgueq
      rw [hord] at hdvd
      have hpos : 0 < k * 2 ^ (n - 1) := by positivity
      have hle := Nat.le_of_dvd hpos hdvd
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [h2] at hle
      nlinarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  · set M := k * 2 ^ n + 1
    rintro ⟨a, ha⟩
    rw [hhalf] at ha
    have hM_ne1 : M ≠ 1 := by omega
    set p := M.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hM_ne1
    have hp_dvd : p ∣ M := Nat.minFac_dvd M
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      exact hN_odd.not_two_dvd_nat hp_dvd
    let b : ZMod p := ZMod.castHom hp_dvd (ZMod p) a
    have hb_half : b ^ (k * 2 ^ (n - 1)) = -1 := by
      change (ZMod.castHom hp_dvd (ZMod p) a) ^ (k * 2 ^ (n - 1)) = -1
      rw [← map_pow, ha, map_neg, map_one]
    have hb_full : b ^ (k * 2 ^ n) = 1 := by
      have h2 : k * 2 ^ n = k * 2 ^ (n - 1) * 2 := by
        have : 2 ^ n = 2 ^ (n - 1) * 2 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [this]; ring
      rw [h2, pow_mul, hb_half]; norm_num
    have hb_ne1 : b ^ (k * 2 ^ (n - 1)) ≠ 1 := by
      rw [hb_half]
      intro hneg
      have h2zero : (2 : ZMod p) = 0 := by
        have : (-1 : ZMod p) - 1 = 0 := by rw [hneg, sub_self]
        linear_combination -this
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
      have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) h2dvd
      have hpge2 : 2 ≤ p := hp_prime.two_le
      omega
    have hord_dvd : orderOf b ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hb_full
    have hord_not_dvd : ¬ orderOf b ∣ k * 2 ^ (n - 1) := by
      intro hdvd
      exact hb_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    have h2n_dvd_ord : 2 ^ n ∣ orderOf b := by
      obtain ⟨d1, d2, hd1k, hd2pow, hd_eq⟩ := Nat.dvd_mul.mp hord_dvd
      obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2pow
      have hi_eq : i = n := by
        by_contra hne
        have hi_lt : i ≤ n - 1 := by omega
        have hdvd_prev : d1 * 2 ^ i ∣ k * 2 ^ (n - 1) :=
          Nat.mul_dvd_mul hd1k (Nat.pow_dvd_pow 2 hi_lt)
        rw [hd_eq] at hdvd_prev
        exact hord_not_dvd hdvd_prev
      rw [hi_eq] at hd_eq
      rw [← hd_eq]
      exact dvd_mul_left (2 ^ n) d1
    have hb_ne0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hb_full
      exact zero_ne_one hb_full
    have hord_dvd_pm1 : orderOf b ∣ p - 1 := by
      apply orderOf_dvd_of_pow_eq_one
      exact ZMod.pow_card_sub_one_eq_one hb_ne0
    have h2n_dvd_pm1 : 2 ^ n ∣ p - 1 := dvd_trans h2n_dvd_ord hord_dvd_pm1
    have hp_ge : 2 ^ n + 1 ≤ p := by
      have hpm1_pos : 0 < p - 1 := by
        have := hp_prime.two_le; omega
      have hle := Nat.le_of_dvd hpm1_pos h2n_dvd_pm1
      omega
    have hM_lt_p2 : M < p * p := by
      dsimp [M]
      nlinarith
    by_contra hnotprime
    have hsq_le : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnotprime
    nlinarith

#print axioms proth_primality_criterion

end ProthPrimeAudit
