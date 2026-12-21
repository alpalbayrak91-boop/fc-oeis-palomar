module

public import SmithNumberDefs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section


/-
Challenge file for Palomar v0.4 Comparator.
Target statement verbatim from google-deepmind/formal-conjectures:
FormalConjectures/Wikipedia/SmithNumber.lean
-/

namespace SmithNumber

/--
**McDaniel's Theorem (1987)**: Infinitely many base-`10` Smith numbers exist.
-/
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  sorry

end SmithNumber
