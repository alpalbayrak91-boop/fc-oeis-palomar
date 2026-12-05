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

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Challenge: OEIS A211420 (`(8n)! n! / ((4n)! (3n)! (2n)!)`, 6 divisibility theorems)

Verbatim definitions and statements from `FormalConjectures/OEIS/211420.lean`
(`google-deepmind/formal-conjectures` commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`),
importing `Mathlib` directly.
-/

@[expose] public section

namespace OeisA211420

def a (n : ℕ) : ℕ :=
  (8 * n).factorial * n.factorial / ((4 * n).factorial * (3 * n).factorial * (2 * n).factorial)

def oddDescendingProduct (n r : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (r + 1), ((8 * n : ℤ) - (2 * i + 1 : ℤ))

theorem conjecture_1 (n : ℕ) : (n + 1) ∣ 35 * a n := by
  sorry

theorem conjecture_2 (n : ℕ) : (2 * n + 1) ∣ 3 * a n := by
  sorry

theorem conjecture_3 (n : ℕ) : (3 * n + 1) ∣ 5 * a n := by
  sorry

theorem conjecture_4 (k r : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hr : 1 ≤ r) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, (k * n + 1).ascFactorial r ∣ C * a n := by
  sorry

theorem conjecture_5 (n : ℕ) :
    ((8 * n : ℤ) - 1) ∣ (a n : ℤ) := by
  sorry

theorem conjecture_6 (r : ℕ) :
    ∃ K : ℤ, 0 < K ∧ ∀ n : ℕ, oddDescendingProduct n r ∣ (a n : ℤ) * K := by
  sorry

end OeisA211420
