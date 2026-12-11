/-
  Konu10NanobeltMod8AndSignInvariants.lean
  Pure-Init Lean 4 universal formalization (NO Mathlib, NO sorry, NO decide, NO native_decide).
  Proves universally for all n : Nat:
  1. `antisym_mod8_period14`: a(n + 14) % 8 = a(n) % 8
  2. `antisym_mod8_never_0_4_7`: a(n) % 8 != 0 /\ a(n) % 8 != 4 /\ a(n) % 8 != 7
  3. `twist_defect_mod16_never_0_8`: (2 * a(n)) % 16 != 0 /\ (2 * a(n)) % 16 != 8
  4. `antisym_ne_zero_all_n`: a(n) != 0
  5. `antisym_seven_step_mod4`: a(n + 7) % 4 = a(n) % 4
-/

namespace Konu10NanobeltMod8AndSignInvariants

def a : Nat → Int
  | 0 => 3
  | 1 => 1
  | 2 => -3
  | n + 3 => a (n + 2) - 2 * a (n + 1) + a n

private theorem a_step (n : Nat) :
    a (n + 3) = a (n + 2) - 2 * a (n + 1) + a n := rfl

private theorem a_mod8_triple_period14 :
    ∀ n : Nat,
      a (n + 14) % 8 = a n % 8 ∧
      a (n + 15) % 8 = a (n + 1) % 8 ∧
      a (n + 16) % 8 = a (n + 2) % 8 := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    have hL : a (k + 17) = a (k + 16) - 2 * a (k + 15) + a (k + 14) := a_step (k + 14)
    have hR : a (k + 3) = a (k + 2) - 2 * a (k + 1) + a k := a_step k
    rw [hL, hR]
    omega

theorem antisym_mod8_period14 (n : Nat) :
    a (n + 14) % 8 = a n % 8 :=
  (a_mod8_triple_period14 n).1

private theorem a_mod8_mul14 (q r : Nat) :
    a (14 * q + r) % 8 = a r % 8 := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hadd : 14 * (k + 1) + r = (14 * k + r) + 14 := by omega
    rw [hadd, antisym_mod8_period14, ih]

private theorem a_mod8_reduce (n : Nat) :
    a n % 8 = a (n % 14) % 8 := by
  have hdiv : 14 * (n / 14) + n % 14 = n := Nat.div_add_mod n 14
  conv => lhs; rw [← hdiv]
  exact a_mod8_mul14 (n / 14) (n % 14)

private theorem residue_not_0_4_7 : ∀ r : Nat, r < 14 → a r % 8 ≠ 0 ∧ a r % 8 ≠ 4 ∧ a r % 8 ≠ 7
  | 0, _ => by have h : a 0 % 8 = 3 := rfl; rw [h]; omega
  | 1, _ => by have h : a 1 % 8 = 1 := rfl; rw [h]; omega
  | 2, _ => by have h : a 2 % 8 = 5 := rfl; rw [h]; omega
  | 3, _ => by have h : a 3 % 8 = 6 := rfl; rw [h]; omega
  | 4, _ => by have h : a 4 % 8 = 5 := rfl; rw [h]; omega
  | 5, _ => by have h : a 5 % 8 = 6 := rfl; rw [h]; omega
  | 6, _ => by have h : a 6 % 8 = 2 := rfl; rw [h]; omega
  | 7, _ => by have h : a 7 % 8 = 3 := rfl; rw [h]; omega
  | 8, _ => by have h : a 8 % 8 = 5 := rfl; rw [h]; omega
  | 9, _ => by have h : a 9 % 8 = 1 := rfl; rw [h]; omega
  | 10, _ => by have h : a 10 % 8 = 2 := rfl; rw [h]; omega
  | 11, _ => by have h : a 11 % 8 = 5 := rfl; rw [h]; omega
  | 12, _ => by have h : a 12 % 8 = 2 := rfl; rw [h]; omega
  | 13, _ => by have h : a 13 % 8 = 2 := rfl; rw [h]; omega
  | _ + 14, h => by omega

theorem antisym_mod8_never_0_4_7 (n : Nat) :
    a n % 8 ≠ 0 ∧ a n % 8 ≠ 4 ∧ a n % 8 ≠ 7 := by
  rw [a_mod8_reduce n]
  exact residue_not_0_4_7 (n % 14) (Nat.mod_lt n (by omega))

theorem twist_defect_mod16_never_0_8 (n : Nat) :
    (2 * a n) % 16 ≠ 0 ∧ (2 * a n) % 16 ≠ 8 := by
  have ⟨h0, h4, _⟩ := antisym_mod8_never_0_4_7 n
  omega

theorem antisym_ne_zero_all_n (n : Nat) : a n ≠ 0 := by
  have ⟨h0, _, _⟩ := antisym_mod8_never_0_4_7 n
  omega

theorem antisym_seven_step_mod4 (n : Nat) :
    a (n + 7) % 4 = a n % 4 := by
  have h1 : ∀ k : Nat, a (k + 7) % 4 = a k % 4 ∧ a (k + 8) % 4 = a (k + 1) % 4 ∧ a (k + 9) % 4 = a (k + 2) % 4 := by
    intro k
    induction k with
    | zero => refine ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      rcases ih with ⟨p0, p1, p2⟩
      refine ⟨p1, p2, ?_⟩
      have hL : a (m + 10) = a (m + 9) - 2 * a (m + 8) + a (m + 7) := a_step (m + 7)
      have hR : a (m + 3) = a (m + 2) - 2 * a (m + 1) + a m := a_step m
      rw [hL, hR]
      omega
  exact (h1 n).1

#print axioms antisym_mod8_period14
#print axioms antisym_mod8_never_0_4_7
#print axioms twist_defect_mod16_never_0_8
#print axioms antisym_ne_zero_all_n
#print axioms antisym_seven_step_mod4

end Konu10NanobeltMod8AndSignInvariants
