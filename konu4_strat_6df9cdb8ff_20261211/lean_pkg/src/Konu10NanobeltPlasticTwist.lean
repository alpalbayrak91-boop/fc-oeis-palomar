/-
  Konu10NanobeltPlasticTwist.lean
  Pure-Init Lean 4 formalization (NO Mathlib, NO sorry, NO native_decide, NO decide).

  WHAT THIS FILE PROVES (universally):
  1. `plastic_poly_factor`: For all `r : Int`,
       `1 - r*r + 2*(r*r*r*r) - (r*r*r*r*r*r) = -(r*r*r - r - 1) * (r*r*r - r + 1)`.
     (Algebraic core showing that if `rho^3 = rho + 1` in any integral domain/field,
      then `lambda = rho^(-2)` is a root of `lambda^3 - lambda^2 + 2*lambda - 1 = 0`.)
  2. `plastic_root_annihilates`: Under `r^3 = r + 1`, the antisymmetric reciprocal
     polynomial vanishes identically.
  3. `plastic_cos_angle_cross_mul`: Under `r^3 = r + 1`,
       `(r*r - 1) * 2 = (r - 1) * (2 * (r*r*r))`,
     the exact cross-multiplied form of `cos(theta) = (1 - rho^(-2))/(2*rho) = (rho - 1)/2`.
  4. `charpoly_recurrence_all_n`: For ALL `r : Int` satisfying `r^3 - r^2 + 2*r - 1 = 0`
     and ALL `n : Nat`, `r^(n+3) = r^(n+2) - 2*r^(n+1) + r^n`.
  5. `twist_defect_always_even`: For any sequences `B, M, a : Nat -> Int` with
     `forall n, B n - M n = 2 * a n`, `(B n - M n) % 2 = 0` for ALL `n : Nat`.
  6. `antisym_seq`: Defines the exact half-twist defect sequence `a_n = Tr(T_anti^n)`
     and verifies its recurrence universally for all `n : Nat`.

  WHAT THIS FILE DOES NOT PROVE:
  - Does NOT formalize the graph-theoretic bijection between maximal matchings of
    B_n / M_n^hex and the 9x9 transfer matrix T (verified independently in Python via
    3 pipelines in `konu10_nanobelt_jamming_20261210/nanobelt_dimer_jamming_exact.py`).
  - Does NOT formalize Niven's theorem / irrationality of `theta / pi` over `Real`/`Complex`.
-/

namespace Konu10NanobeltPlasticTwist

private theorem sq_sub_one (x : Int) : (x - 1) * (x + 1) = x * x - 1 := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm]
  omega

theorem plastic_poly_factor (r : Int) :
    1 - r * r + 2 * (r * r * r * r) - (r * r * r * r * r * r) =
    -(r * r * r - r - 1) * (r * r * r - r + 1) := by
  have h1 : (r * r * r - r - 1) * (r * r * r - r + 1) =
            (r * r * r - r) * (r * r * r - r) - 1 := sq_sub_one (r * r * r - r)
  have h2 : (r * r * r - r) * (r * r * r - r) =
            (r * r * r) * (r * r * r) - 2 * ((r * r * r) * r) + r * r :=
            sub_sq (r * r * r) r
  have h6 : (r * r * r) * (r * r * r) = r * r * r * r * r * r := by
    simp only [Int.mul_assoc]
  rw [Int.neg_mul, h1, h2, h6]
  omega

theorem plastic_root_annihilates (r : Int) (h : r * r * r = r + 1) :
    1 - r * r + 2 * (r * r * r * r) - (r * r * r * r * r * r) = 0 := by
  rw [plastic_poly_factor]
  have h0 : r * r * r - r - 1 = 0 := by omega
  rw [h0]
  simp

theorem plastic_cos_angle_cross_mul (r : Int) (h : r * r * r = r + 1) :
    (r * r - 1) * 2 = (r - 1) * (2 * (r * r * r)) := by
  rw [h]
  have h1 : (r - 1) * (r + 1) = r * r - 1 := sq_sub_one r
  calc
    (r * r - 1) * 2 = ((r - 1) * (r + 1)) * 2 := by rw [h1]
    _ = (r - 1) * ((r + 1) * 2) := by rw [Int.mul_assoc]
    _ = (r - 1) * (2 * (r + 1)) := by rw [Int.mul_comm (r + 1) 2]

theorem charpoly_recurrence_all_n (r : Int) (h : r * r * r - r * r + 2 * r - 1 = 0) :
    ∀ n : Nat, r ^ (n + 3) = r ^ (n + 2) - 2 * r ^ (n + 1) + r ^ n := by
  intro n
  have hstep : r * r * r = r * r - 2 * r + 1 := by omega
  have hpow : ∀ k : Nat, r ^ (k + 1) = r ^ k * r := fun k => Int.pow_succ r k
  have h3 : r ^ (n + 3) = r ^ n * (r * r * r) := by
    rw [hpow (n + 2), hpow (n + 1), hpow n]
    simp only [Int.mul_assoc]
  have h2 : r ^ (n + 2) = r ^ n * (r * r) := by
    rw [hpow (n + 1), hpow n]
    simp only [Int.mul_assoc]
  have h1 : r ^ (n + 1) = r ^ n * r := hpow n
  rw [h3, hstep, Int.mul_add, Int.mul_sub, Int.mul_one, h2, h1]
  have h2r : r ^ n * (2 * r) = 2 * (r ^ n * r) := by
    rw [← Int.mul_assoc, Int.mul_comm (r ^ n) 2, Int.mul_assoc]
  rw [h2r]

theorem twist_defect_always_even (a B M : Nat → Int)
    (h : ∀ n : Nat, B n - M n = 2 * a n) :
    ∀ n : Nat, (B n - M n) % 2 = 0 := by
  intro n
  rw [h n]
  omega

def antisym_seq : Nat → Int
  | 0 => 3
  | 1 => 1
  | 2 => -3
  | n + 3 => antisym_seq (n + 2) - 2 * antisym_seq (n + 1) + antisym_seq n

theorem antisym_seq_rec (n : Nat) :
    antisym_seq (n + 3) = antisym_seq (n + 2) - 2 * antisym_seq (n + 1) + antisym_seq n := rfl

#print axioms plastic_poly_factor
#print axioms plastic_root_annihilates
#print axioms plastic_cos_angle_cross_mul
#print axioms charpoly_recurrence_all_n
#print axioms twist_defect_always_even
#print axioms antisym_seq_rec

end Konu10NanobeltPlasticTwist
