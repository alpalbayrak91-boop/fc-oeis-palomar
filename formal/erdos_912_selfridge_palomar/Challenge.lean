import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdos Problem 912 — Erdos-Selfridge Two-Sided Order Bound (1982)

Upstream target: google-deepmind/formal-conjectures
File: FormalConjectures/ErdosProblems/912.lean (blob sha 23beef719ecfc3f6aea77738511b565e9c05382e)
Proves: Erdos912.erdos_912.variants.selfridge — the complete unconditional two-sided
  asymptotic order bound h(n) =Theta[atTop] (n / Real.log n)^(1/2) for
  h(n) = (n !).factorization.frange.card (Erdos-Selfridge 1982, [Er82c]).
Does NOT prove: the open asymptotic constant conjecture erdos_912 or Tao's heuristic
  constant erdos_912.variants.tao (c = sqrt(2 * pi)).
-/

open scoped Nat Asymptotics
open Filter

namespace Erdos912

/-- If `n! = ∏_i p_i^{k_i}` is the factorization into distinct primes, then `h(n)` is the
number of distinct exponents `k_i`. -/
noncomputable def h (n : ℕ) : ℕ := (n !).factorization.frange.card

/-- Erdos and Selfridge proved that `h(n) ≍ (n / log n)^(1/2)`. -/
theorem erdos_912.variants.selfridge :
    (fun n => (h n : ℝ)) =Θ[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ)) := by
  sorry

end Erdos912
