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
# Challenge: OEIS A189286 (`conjecture_2`, exact root limit 64)

Verbatim statement and definitions from `FormalConjectures/OEIS/189286.lean`
(`google-deepmind/formal-conjectures` commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`),
importing `Mathlib` directly.
The `sorry` marks the target statement to be proved.
-/

@[expose] public section

namespace OeisA189286

/-- The term `C(6k, 3k) * C(3k, k)` appearing in the sum. -/
def tTerm (k : ℕ) : ℚ := ((6 * k).choose (3 * k) * (3 * k).choose k : ℕ)

/-- The sequence `a(n)` given by `(sum_{k=0}^n tTerm(k) * tTerm(n-k)) / ((2n - 1) * C(3n, n))`. -/
def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), tTerm k * tTerm (n - k)) /
    (((2 * (n : ℚ)) - 1) * ((3 * n).choose n : ℚ))

/-- Conjecture (i) (Zhi-Wei Sun, Apr 19 2011): `a(n)^(1/n)` tends to `64` as `n` tends to infinity. -/
theorem conjecture_2 :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 64) := by
  sorry

end OeisA189286
