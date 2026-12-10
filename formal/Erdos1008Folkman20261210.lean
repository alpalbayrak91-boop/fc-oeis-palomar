/-
Target: google-deepmind/formal-conjectures
File:   FormalConjectures/ErdosProblems/1008.lean
Commit: 17acd0f (blob SHA 704a076fc68396aae3d91af01c4dfd9ebc029bbc)
Theorem: Erdos1008.erdos_1008.variants.folkman

What this file proves:
  Proves verbatim `Erdos1008.erdos_1008.variants.folkman` (Folkman's counterexample):
  for every `n : Nat`, `K_{n, n^2}` has `n^3` edges, and every subgraph
  `H <= completeBipartiteGraph (Fin n) (Fin (n ^ 2))` with
  `n ^ 2 + n.choose 2 < H.edgeSet.ncard` satisfies `cycleGraph 4 ⊑ H`.
  Uses pure elementary double-counting on pairs of left neighbors (`d <= 1 + C(d, 2)`)
  and explicit construction of a `SimpleGraph.Copy (cycleGraph 4) H`.

What this file does NOT prove:
  Does NOT re-prove `erdos_1008`, `erdos_1008.variants.three_quarters`, or
  `erdos_1008.variants.lower_bound` (already linked in upstream main).
-/
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SimpleGraph

namespace Erdos1008

private def bipEdge (n m : ℕ) (p : Fin n × Fin m) : Sym2 (Fin n ⊕ Fin m) :=
  s(Sum.inl p.1, Sum.inr p.2)

private lemma bipEdge_injective (n m : ℕ) : Function.Injective (bipEdge n m) := by
  intro p q h
  simp only [bipEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · cases h1

private lemma range_bipEdge (n m : ℕ) :
    Set.range (bipEdge n m) = (completeBipartiteGraph (Fin n) (Fin m)).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨⟨u, v⟩, h⟩
      rw [← h]
      simp [bipEdge, completeBipartiteGraph]
    · intro h
      cases a with
      | inl u =>
        cases b with
        | inl u' => simp [completeBipartiteGraph] at h
        | inr v => exact ⟨(u, v), rfl⟩
      | inr v =>
        cases b with
        | inl u => exact ⟨(u, v), Sym2.eq_swap⟩
        | inr v' => simp [completeBipartiteGraph] at h

private lemma ncard_edgeSet_completeBipartite (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3 := by
  rw [← range_bipEdge n (n ^ 2), Set.ncard_range_of_injective (bipEdge_injective n (n ^ 2))]
  simp [Nat.card_eq_fintype_card]
  ring

private lemma nat_le_one_add_choose_two (d : ℕ) : d ≤ 1 + d.choose 2 := by
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      have h : 2 * (m + 1) ≤ (m + 1 + 1) * (m + 1) := by nlinarith
      omega

private lemma cycle4_copy_of_k22 {n : ℕ}
    {H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))}
    {u₁ u₂ : Fin n} {v₁ v₂ : Fin (n ^ 2)}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h11 : H.Adj (Sum.inl u₁) (Sum.inr v₁))
    (h12 : H.Adj (Sum.inl u₁) (Sum.inr v₂))
    (h21 : H.Adj (Sum.inl u₂) (Sum.inr v₁))
    (h22 : H.Adj (Sum.inl u₂) (Sum.inr v₂)) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → Fin n ⊕ Fin (n ^ 2) :=
    fun i => match i with
      | ⟨0, _⟩ => Sum.inl u₁
      | ⟨1, _⟩ => Sum.inr v₁
      | ⟨2, _⟩ => Sum.inl u₂
      | ⟨3, _⟩ => Sum.inr v₂
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij hu
    · exact absurd hij hv
    · exact absurd hij.symm hu
    · exact absurd hij.symm hv
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [f] <;> first
    | exact h11 | exact h12 | exact h21 | exact h22
    | exact h11.symm | exact h12.symm | exact h21.symm | exact h22.symm
    | exact absurd hij (by decide)

/--
Folkman's counterexample $K_{n,n^2}$, which has $n^3$ edges, and yet every subgraph with
$>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  classical
  refine ⟨ncard_edgeSet_completeBipartite n, ?_⟩
  intro H hH hcard
  by_contra hnoC4
  let N : Fin (n ^ 2) → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun u => H.Adj (Sum.inl u) (Sum.inr v))
  let P : Fin (n ^ 2) → Finset (Finset (Fin n)) :=
    fun v => (N v).powersetCard 2
  have hedge_eq : H.edgeSet = bipEdge n (n ^ 2) '' {p : Fin n × Fin (n ^ 2) | H.Adj (Sum.inl p.1) (Sum.inr p.2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro he
        have hK : (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).Adj a b := hH he
        cases a with
        | inl u =>
          cases b with
          | inl u' => simp [completeBipartiteGraph] at hK
          | inr v => exact ⟨(u, v), he, rfl⟩
        | inr v =>
          cases b with
          | inl u => exact ⟨(u, v), he.symm, Sym2.eq_swap⟩
          | inr v' => simp [completeBipartiteGraph] at hK
      · rintro ⟨⟨u, v⟩, huv, h⟩
        rw [← h]
        exact huv
  have hncard_eq : H.edgeSet.ncard = ∑ v : Fin (n ^ 2), (N v).card := by
    rw [hedge_eq, Set.ncard_image_of_injective _ (bipEdge_injective n (n ^ 2))]
    have hset : {p : Fin n × Fin (n ^ 2) | H.Adj (Sum.inl p.1) (Sum.inr p.2)} =
        ((Finset.univ.filter (fun p : Fin n × Fin (n ^ 2) => H.Adj (Sum.inl p.1) (Sum.inr p.2)) : Finset _) : Set _) := by
      ext p; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [N, Finset.card_filter]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n ^ 2))) P := by
    intro v₁ _ v₂ _ hne
    change Disjoint (P v₁) (P v₂)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [P, Finset.mem_powersetCard] at hs1 hs2
    rcases Finset.card_eq_two.mp hs1.2 with ⟨u₁, u₂, hu, rfl⟩
    have hu1_v1 : H.Adj (Sum.inl u₁) (Sum.inr v₁) := by
      have := hs1.1 (by simp : u₁ ∈ ({u₁, u₂} : Finset (Fin n)))
      simpa [N] using this
    have hu2_v1 : H.Adj (Sum.inl u₂) (Sum.inr v₁) := by
      have := hs1.1 (by simp : u₂ ∈ ({u₁, u₂} : Finset (Fin n)))
      simpa [N] using this
    have hu1_v2 : H.Adj (Sum.inl u₁) (Sum.inr v₂) := by
      have := hs2.1 (by simp : u₁ ∈ ({u₁, u₂} : Finset (Fin n)))
      simpa [N] using this
    have hu2_v2 : H.Adj (Sum.inl u₂) (Sum.inr v₂) := by
      have := hs2.1 (by simp : u₂ ∈ ({u₁, u₂} : Finset (Fin n)))
      simpa [N] using this
    exact hnoC4 (cycle4_copy_of_k22 hu hne hu1_v1 hu1_v2 hu2_v1 hu2_v2)
  have hsum_choose : ∑ v : Fin (n ^ 2), (N v).card.choose 2 ≤ n.choose 2 := by
    have h1 : ∑ v : Fin (n ^ 2), (N v).card.choose 2 = (Finset.univ.biUnion P).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [P, Finset.card_powersetCard]
    rw [h1]
    have hsub : Finset.univ.biUnion P ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨v, _, hsv⟩
      simp only [P, Finset.mem_powersetCard] at hsv ⊢
      exact ⟨Finset.subset_univ _, hsv.2⟩
    calc
      (Finset.univ.biUnion P).card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
        Finset.card_le_card hsub
      _ = n.choose 2 := by simp [Finset.card_powersetCard]
  have hbound : H.edgeSet.ncard ≤ n ^ 2 + n.choose 2 := by
    rw [hncard_eq]
    calc
      ∑ v : Fin (n ^ 2), (N v).card
        ≤ ∑ v : Fin (n ^ 2), (1 + (N v).card.choose 2) :=
          Finset.sum_le_sum (fun v _ => nat_le_one_add_choose_two (N v).card)
      _ = n ^ 2 + ∑ v : Fin (n ^ 2), (N v).card.choose 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ n ^ 2 + n.choose 2 := Nat.add_le_add_left hsum_choose _
  omega

end Erdos1008

#print axioms Erdos1008.erdos_1008.variants.folkman
