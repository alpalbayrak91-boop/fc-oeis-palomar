/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Challenge: OEIS A261680 (`conjecture`, sum of four binary palindromes)

Verbatim definitions and target statement from `FormalConjectures/OEIS/261680.lean`
(`google-deepmind/formal-conjectures` blob `bb62a851667e87cea0d288363166dd4931ef14bf`).
-/

@[expose] public section

namespace OeisA261680

/-- Whether `k` is a binary palindrome (OEIS A006995). -/
def isBinaryPalindrome (k : ℕ) : Bool :=
  (Nat.digits 2 k).reverse == Nat.digits 2 k

/-- The number of ordered quadruples `(u, v, w, x)` of binary palindromes with `u + v + w + x = n`. -/
def a (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n + 1),
    ∑ v ∈ Finset.range (n - u + 1),
      ∑ w ∈ Finset.range (n - (u + v) + 1),
        let x := n - (u + v + w)
        if isBinaryPalindrome u &&
           isBinaryPalindrome v &&
           isBinaryPalindrome w &&
           isBinaryPalindrome x
        then 1 else 0

theorem conjecture (n : ℕ) : 0 < a n := by
  sorry

end OeisA261680
