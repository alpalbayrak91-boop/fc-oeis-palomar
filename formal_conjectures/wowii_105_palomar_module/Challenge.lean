module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt

/-!
# Written on the Wall II - Conjecture 105 (Palomar Challenge Statement)

Exact upstream statement from `google-deepmind/formal-conjectures`:
`FormalConjectures/WrittenOnTheWallII/GraphConjecture105.lean` (`sha=f095147bd536`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

structure IsNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture105

open SimpleGraph

open scoped Classical in
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture105
