module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section


/-
Definitions reproduced verbatim from google-deepmind/formal-conjectures:
- Nat.Composite from FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean
- SmithNumber.digitSum, primeFactorsDigitSum, IsSmithNumber from
  FormalConjectures/Wikipedia/SmithNumber.lean
-/

/-- A natural number is composite if it is greater than 1 and not prime. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace SmithNumber

/-- Base-b digit sum of n. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Total base-b digit sum across the prime factors of n counted with multiplicity. -/
def primeFactorsDigitSum (b n : ℕ) : ℕ :=
  (n.primeFactorsList.map (digitSum b)).sum

/-- Predicate asserting that n is composite and its base-b digit sum (b \ge 2) matches
`primeFactorsDigitSum b n`. -/
def IsSmithNumber (b n : ℕ) : Prop :=
  2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n

end SmithNumber
