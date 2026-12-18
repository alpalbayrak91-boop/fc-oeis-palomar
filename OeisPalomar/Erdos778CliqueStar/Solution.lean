module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unified Formal Proof of 9 Solved Variants of Erdos Problem #778 (Clique & Star Games)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Upstream target: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/778.lean`
References:
- A. Malekshahian and S. Spiro, "On a Clique-Building Game of Erdos",
  Journal of Graph Theory 113(2), 208-221 (2026), DOI 10.1002/jgt.70061, arXiv:2410.18304v2.
- S. Cambie and M. Provoost, "On edge-colouring-games by Erdos, and Bensmail and Mc Inerney",
  arXiv:2505.03497v2 (Oct 2025), Proposition 9 and Conjecture 7.

## Scope & Hygiene
- Zero `sorry`, zero `decide`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- Proves all 5 upstream Clique & Star solved variants (`clique_succ`, `clique_add_three`,
  `clique_density`, `star_succ`, `star_density`) plus 4 new computer-free theorems:
  `clique_add_three_all` (unconditional Cambie-Provoost Prop. 9 for all `n : Nat`),
  `clique_le_six_iff` (`AliceWinsClique n <-> n = 2` for `n <= 6`),
  `star_four_five_six` (`not AliceWinsStar 4 and not AliceWinsStar 5 and not AliceWinsStar 6`),
  and `star_le_six_iff` (`AliceWinsStar n <-> n = 2 or n = 3` for `n <= 6`).
-/

@[expose] public section

open Filter

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos778

abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

open scoped Classical in
def AliceWinsStar (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).maxDegree < (graphOf red).maxDegree

end Erdos778

end

namespace Erdos778

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.tacticAnalysis.introMerge false

namespace CliqueProof

open scoped Classical

lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

lemma s2_ne {α : Type*} {a b c d : α} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := by
  intro h; rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

lemma not_map_eq_of_mem {n m : ℕ} {ι : Fin n ↪ Fin m} {v : Fin m}
    (hv : ∀ a, ι a ≠ v) {e : Sym2 (Fin n)} {x : Sym2 (Fin m)} (hx : v ∈ x) :
    e.map ι ≠ x := by
  intro hEq
  have hv_in : v ∈ e.map ι := hEq ▸ hx
  rw [Sym2.mem_map] at hv_in
  obtain ⟨a, _, ha⟩ := hv_in
  exact hv a ha

lemma swap_sym2_invol {α : Type*} [DecidableEq α] (v1 v2 : α) (e : Sym2 α) :
    (e.map (Equiv.swap v1 v2)).map (Equiv.swap v1 v2) = e := by
  induction e using Sym2.ind with | _ a b => simp

lemma mem_boardEdges_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ boardEdges n ↔ ¬ e.IsDiag := by
  simp [boardEdges]

lemma map_mem_boardEdges {n m : ℕ} (ι : Fin n ↪ Fin m) {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n) : e.map ι ∈ boardEdges m := by
  rw [mem_boardEdges_iff] at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [sym2_map_mk, Sym2.mk_isDiag_iff]
    rw [Sym2.mk_isDiag_iff] at he
    exact fun h => he (ι.injective h)

def restrictEdges {n m : ℕ} (ι : Fin n ↪ Fin m) (s : Finset (Sym2 (Fin m))) :
    Finset (Sym2 (Fin n)) :=
  (boardEdges n).filter fun e => e.map ι ∈ s

lemma mem_restrictEdges {n m : ℕ} {ι : Fin n ↪ Fin m} {s : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin n)} :
    e ∈ restrictEdges ι s ↔ e ∈ boardEdges n ∧ e.map ι ∈ s := by
  simp [restrictEdges]

lemma restrictEdges_empty {n m : ℕ} (ι : Fin n ↪ Fin m) :
    restrictEdges ι ∅ = ∅ := by
  ext e; simp [restrictEdges]

lemma restrictEdges_insert_map {n m : ℕ} (ι : Fin n ↪ Fin m)
    {s : Finset (Sym2 (Fin m))} {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    restrictEdges ι (insert (e.map ι) s) = insert e (restrictEdges ι s) := by
  ext x; simp only [mem_restrictEdges, Finset.mem_insert]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact Or.inl (Sym2.map.injective ι.injective h)
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨hx, Or.inr h⟩

lemma restrictEdges_insert_not_map {n m : ℕ} (ι : Fin n ↪ Fin m)
    {s : Finset (Sym2 (Fin m))} {x : Sym2 (Fin m)}
    (hx : ∀ e ∈ boardEdges n, e.map ι ≠ x) :
    restrictEdges ι (insert x s) = restrictEdges ι s := by
  ext e; simp only [mem_restrictEdges, Finset.mem_insert]
  constructor
  · rintro ⟨he, h | h⟩
    · exact (hx e he h).elim
    · exact ⟨he, h⟩
  · rintro ⟨he, h⟩; exact ⟨he, Or.inr h⟩

lemma exists_singleton_move {n : ℕ} {free S : Finset (Sym2 (Fin n))}
    (hS_sub : S ⊆ free) (hS_card : S.card = min 1 free.card) (hfree : free ≠ ∅) :
    ∃ e ∈ free, S = {e} := by
  have hpos : 0 < free.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hfree)
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact ⟨e, hS_sub (Finset.mem_singleton_self e), rfl⟩

lemma singleton_card_eq_min {n : ℕ} {free : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ free) :
    ({e} : Finset (Sym2 (Fin n))).card = min 1 free.card := by
  have hpos : 0 < free.card := Finset.card_pos.mpr ⟨e, he⟩
  simp only [Finset.card_singleton]; omega

lemma sdiff_insert_card_eq {α : Type*} [DecidableEq α] {U A : Finset α} {x : α}
    (hx : x ∈ U \ A) :
    (U \ insert x A).card + 1 = (U \ A).card := by
  have hEq : U \ A = insert x (U \ insert x A) := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · intro ⟨hyU, hyA⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyU, fun h => h.elim hyx hyA⟩
    · rintro (rfl | ⟨hyU, hy⟩)
      · exact Finset.mem_sdiff.mp hx
      · exact ⟨hyU, fun h => hy (Or.inr h)⟩
  have hnot : x ∉ U \ insert x A := by simp
  rw [hEq, Finset.card_insert_of_notMem hnot]

lemma firstWins_base_of_empty {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {turn : Bool} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) = ∅) (hW : FirstWins n 1 1 win fuel turn r b) :
    win r b := by
  cases fuel with
  | zero => exact hW
  | succ f => simp only [FirstWins, hfree, ↓reduceIte] at hW; exact hW

lemma firstWins_of_empty_turn {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {t1 t2 : Bool} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) = ∅) (hW : FirstWins n 1 1 win fuel t1 r b) :
    FirstWins n 1 1 win fuel t2 r b := by
  have hw := firstWins_base_of_empty hfree hW
  cases fuel with
  | zero => exact hw
  | succ f => simp only [FirstWins, hfree, ↓reduceIte]; exact hw

lemma firstWins_true_step {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) ≠ ∅)
    (hfuel : (boardEdges n \ (r ∪ b)).card ≤ fuel)
    (hW : FirstWins n 1 1 win fuel true r b) :
    ∃ e ∈ boardEdges n \ (r ∪ b),
      (boardEdges n \ (insert e r ∪ b)).card ≤ fuel - 1 ∧
      FirstWins n 1 1 win (fuel - 1) false (insert e r) b := by
  have hpos : 0 < (boardEdges n \ (r ∪ b)).card :=
    Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hfree)
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [FirstWins, hfree, ↓reduceIte] at hW
    obtain ⟨S, hS_sub, hS_card, hW'⟩ := hW
    obtain ⟨e, he, rfl⟩ := exists_singleton_move hS_sub hS_card hfree
    have hr_eq : r ∪ {e} = insert e r := by ext x; simp
    rw [hr_eq] at hW'
    have hcard : (boardEdges n \ (insert e r ∪ b)).card + 1 = (boardEdges n \ (r ∪ b)).card := by
      rw [Finset.insert_union]; exact sdiff_insert_card_eq he
    exact ⟨e, he, by omega, hW'⟩

lemma firstWins_false_step {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {r b : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n \ (r ∪ b))
    (hfuel : (boardEdges n \ (r ∪ b)).card ≤ fuel)
    (hW : FirstWins n 1 1 win fuel false r b) :
    (boardEdges n \ (r ∪ insert e b)).card ≤ fuel - 1 ∧
    FirstWins n 1 1 win (fuel - 1) true r (insert e b) := by
  have hfree : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he⟩
  have hpos : 0 < (boardEdges n \ (r ∪ b)).card := Finset.card_pos.mpr ⟨e, he⟩
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [FirstWins, hfree, ↓reduceIte] at hW
    have hW' := hW {e} (Finset.singleton_subset_iff.mpr he) (singleton_card_eq_min he)
    have hb_eq : b ∪ {e} = insert e b := by ext x; simp
    rw [hb_eq] at hW'
    have hcard : (boardEdges n \ (r ∪ insert e b)).card + 1 = (boardEdges n \ (r ∪ b)).card := by
      rw [Finset.union_insert]; exact sdiff_insert_card_eq he
    exact ⟨by omega, hW'⟩

lemma boardEdges_ne_empty {n : ℕ} (hn : 2 ≤ n) : boardEdges n ≠ ∅ :=
  Finset.ne_empty_iff_nonempty.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by
    rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

lemma exists_vertex_outside_finset {m : ℕ} (S : Finset (Fin m)) (h : S.card < m) :
    ∃ v : Fin m, v ∉ S := by
  have hpos : 0 < (Finset.univ \ S).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_sdiff.mp hv).2⟩

/-! ### Core Strategy-Stealing + Outside-Pairing Induction -/

lemma strategy_steal_pairing {n m : ℕ}
    (ι : Fin n ↪ Fin m)
    (winM : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop)
    (winN : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (outPairs : Finset (Sym2 (Fin m)))
    (pair : Sym2 (Fin m) → Sym2 (Fin m))
    (hout_sub : outPairs ⊆ boardEdges m)
    (hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs)
    (hpair_mem : ∀ x ∈ outPairs, pair x ∈ outPairs)
    (hpair_inv : ∀ x ∈ outPairs, pair (pair x) = x)
    (hpair_ne : ∀ x ∈ outPairs, pair x ≠ x) :
    ∀ k : ℕ,
      ∀ (fuelM fuelN : ℕ)
        (R B : Finset (Sym2 (Fin m)))
        (r b : Finset (Sym2 (Fin n))),
        (boardEdges m \ (R ∪ B)).card = k →
        k ≤ fuelM →
        (boardEdges n \ (r ∪ b)).card ≤ fuelN →
        R ⊆ boardEdges m → B ⊆ boardEdges m → Disjoint R B →
        r ⊆ boardEdges n → b ⊆ boardEdges n → Disjoint r b →
        r ⊆ restrictEdges ι B →
        restrictEdges ι R ⊆ b →
        (boardEdges n \ (r ∪ b) ≠ ∅ → restrictEdges ι B ⊆ r) →
        (∀ x ∈ outPairs, x ∈ R → pair x ∈ B) →
        FirstWins m 1 1 winM fuelM true R B →
        FirstWins n 1 1 winN fuelN false r b →
        ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
          R ⊆ Rf ∧ B ⊆ Bf ∧ r ⊆ rf ∧
          Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
          Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
          rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧
          Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
          rf ⊆ restrictEdges ι Bf ∧
          restrictEdges ι Rf ⊆ bf ∧
          (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧
          winM Rf Bf ∧ winN rf bf := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuelM fuelN R B r b hk hfuelM hfuelN hR hB hdisjRB hr hb hdisjrb
      hr_sub hR_sub hB_sub hpair_inv_RB hWM hWN
    have hfreeN_of_empty : ∀ (R1 B1 : Finset (Sym2 (Fin m))) (r1 b1 : Finset (Sym2 (Fin n))),
        boardEdges m \ (R1 ∪ B1) = ∅ →
        restrictEdges ι R1 ⊆ b1 →
        (boardEdges n \ (r1 ∪ b1) ≠ ∅ → restrictEdges ι B1 ⊆ r1) →
        boardEdges n \ (r1 ∪ b1) = ∅ := by
      intro R1 B1 r1 b1 hEm hR1b1 hB1r1
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have he_board : e ∈ boardEdges n := (Finset.mem_sdiff.mp he).1
      have he_not : e ∉ r1 ∪ b1 := (Finset.mem_sdiff.mp he).2
      have hm_in : e.map ι ∈ R1 ∪ B1 := by
        by_contra hnot
        have : e.map ι ∈ boardEdges m \ (R1 ∪ B1) :=
          Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι he_board, hnot⟩
        rw [hEm] at this; exact Finset.notMem_empty _ this
      rcases Finset.mem_union.mp hm_in with hR1 | hB1
      · exact he_not (Finset.mem_union_right _ (hR1b1 (mem_restrictEdges.mpr ⟨he_board, hR1⟩)))
      · exact he_not (Finset.mem_union_left _ (hB1r1 hne (mem_restrictEdges.mpr ⟨he_board, hB1⟩)))
    by_cases hfreeM : boardEdges m \ (R ∪ B) = ∅
    · have hfreeN : boardEdges n \ (r ∪ b) = ∅ := hfreeN_of_empty R B r b hfreeM hR_sub hB_sub
      exact ⟨R, B, r, b, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, hR, hB, hdisjRB,
        Finset.sdiff_eq_empty_iff_subset.mp hfreeM, hr, hb, hdisjrb,
        Finset.sdiff_eq_empty_iff_subset.mp hfreeN, hr_sub, hR_sub, hpair_inv_RB,
        firstWins_base_of_empty hfreeM hWM, firstWins_base_of_empty hfreeN hWN⟩
    · obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM (hk.symm ▸ hfuelM) hWM
      have heA_board : eA ∈ boardEdges m := (Finset.mem_sdiff.mp heA).1
      have heA_notRB : eA ∉ R ∪ B := (Finset.mem_sdiff.mp heA).2
      have heA_notR : eA ∉ R := fun h => heA_notRB (Finset.mem_union_left _ h)
      have heA_notB : eA ∉ B := fun h => heA_notRB (Finset.mem_union_right _ h)
      set R' := insert eA R
      have hR'_board : R' ⊆ boardEdges m := Finset.insert_subset heA_board hR
      have hdisjR'B : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨heA_notB, hdisjRB⟩
      have hk1 : (boardEdges m \ (R' ∪ B)).card + 1 = k := by
        rw [← hk, Finset.insert_union]; exact sdiff_insert_card_eq heA
      have hstep_B : ∀ (eB : Sym2 (Fin m)) (r' b' : Finset (Sym2 (Fin n))) (fuelN' : ℕ),
          eB ∈ boardEdges m \ (R' ∪ B) →
          (boardEdges n \ (r' ∪ b')).card ≤ fuelN' →
          r ⊆ r' →
          r' ⊆ boardEdges n → b' ⊆ boardEdges n → Disjoint r' b' →
          r' ⊆ restrictEdges ι (insert eB B) →
          restrictEdges ι R' ⊆ b' →
          (boardEdges n \ (r' ∪ b') ≠ ∅ → restrictEdges ι (insert eB B) ⊆ r') →
          (∀ x ∈ outPairs, x ∈ R' → pair x ∈ insert eB B) →
          FirstWins n 1 1 winN fuelN' false r' b' →
          ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
            R ⊆ Rf ∧ B ⊆ Bf ∧ r ⊆ rf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
            Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
            rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧ Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
            rf ⊆ restrictEdges ι Bf ∧ restrictEdges ι Rf ⊆ bf ∧
            (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf ∧ winN rf bf := by
        intro eB r' b' fuelN' heB hfuelN' hrr' hr' hb' hdisjr'b' hr'_sub hR'_sub hB'_sub hpair' hWN'
        obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step heB hfuelM1 hWM1
        have heB_board : eB ∈ boardEdges m := (Finset.mem_sdiff.mp heB).1
        have heB_notR'B : eB ∉ R' ∪ B := (Finset.mem_sdiff.mp heB).2
        have hB'_board : insert eB B ⊆ boardEdges m := Finset.insert_subset heB_board hB
        have hdisjR'B' : Disjoint R' (insert eB B) :=
          Finset.disjoint_insert_right.mpr ⟨fun h => heB_notR'B (Finset.mem_union_left _ h), hdisjR'B⟩
        have hk2 : (boardEdges m \ (R' ∪ insert eB B)).card < k := by
          have := sdiff_insert_card_eq heB; rw [Finset.union_insert]; omega
        obtain ⟨Rf, Bf, rf, bf, hR'Rf, hB'Bf, hr'rf, hRf_b, hBf_b, hdisjRfBf, hcovM,
          hrf_b, hbf_b, hdisjrfbf, hcovN, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
          ih _ hk2 (fuelM - 1 - 1) fuelN' R' (insert eB B) r' b' rfl hfuelM2 hfuelN'
            hR'_board hB'_board hdisjR'B' hr' hb' hdisjr'b' hr'_sub hR'_sub hB'_sub
            hpair' hWM2 hWN'
        exact ⟨Rf, Bf, rf, bf, (Finset.subset_insert _ _).trans hR'Rf,
          (Finset.subset_insert _ _).trans hB'Bf, hrr'.trans hr'rf, hRf_b, hBf_b, hdisjRfBf, hcovM,
          hrf_b, hbf_b, hdisjrfbf, hcovN, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩
      have hfree_move :
          (∀ x ∈ outPairs, x ∈ R' → pair x ∈ B) →
          restrictEdges ι R' ⊆ b →
          ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
            R ⊆ Rf ∧ B ⊆ Bf ∧ r ⊆ rf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
            Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
            rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧ Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
            rf ⊆ restrictEdges ι Bf ∧ restrictEdges ι Rf ⊆ bf ∧
            (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf ∧ winN rf bf := by
        intro hpairR' hR'_sub_b
        by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
        · have hfreeN : boardEdges n \ (r ∪ b) = ∅ :=
            hfreeN_of_empty R' B r b hfreeM1 hR'_sub_b hB_sub
          exact ⟨R', B, r, b, Finset.subset_insert _ _, Finset.Subset.refl _, Finset.Subset.refl _,
            hR'_board, hB, hdisjR'B, Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hr, hb, hdisjrb,
            Finset.sdiff_eq_empty_iff_subset.mp hfreeN, hr_sub, hR'_sub_b, hpairR',
            firstWins_base_of_empty hfreeM1 hWM1, firstWins_base_of_empty hfreeN hWN⟩
        · by_cases hfreeN : boardEdges n \ (r ∪ b) = ∅
          · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
            exact hstep_B eB r b fuelN heB hfuelN (Finset.Subset.refl _) hr hb hdisjrb
              (hr_sub.trans (fun e he => by
                rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
              hR'_sub_b (fun hne => (hne hfreeN).elim)
              (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN
          · obtain ⟨eSim, heSim⟩ := Finset.ne_empty_iff_nonempty.mp hfreeN
            have heSim_b : eSim ∈ boardEdges n := (Finset.mem_sdiff.mp heSim).1
            have heSim_not : eSim ∉ r ∪ b := (Finset.mem_sdiff.mp heSim).2
            have heSim_not_r : eSim ∉ r := fun h => heSim_not (Finset.mem_union_left _ h)
            obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step heSim hfuelN hWN
            have hb1 : insert eSim b ⊆ boardEdges n := Finset.insert_subset heSim_b hb
            have hdisjrb1 : Disjoint r (insert eSim b) :=
              Finset.disjoint_insert_right.mpr ⟨heSim_not_r, hdisjrb⟩
            by_cases hfreeN1 : boardEdges n \ (r ∪ insert eSim b) = ∅
            · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
              exact hstep_B eB r (insert eSim b) (fuelN - 1) heB hfuelN1 (Finset.Subset.refl _) hr hb1 hdisjrb1
                (hr_sub.trans (fun e he => by
                  rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
                (hR'_sub_b.trans (Finset.subset_insert _ _))
                (fun hne => (hne hfreeN1).elim)
                (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))
                (firstWins_of_empty_turn hfreeN1 hWN1)
            · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
              have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
              have heRep_not : eRep ∉ r ∪ insert eSim b := (Finset.mem_sdiff.mp heRep).2
              have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
              have heRep_not_b1 : eRep ∉ insert eSim b := fun h => heRep_not (Finset.mem_union_right _ h)
              have heRep_freeM : eRep.map ι ∈ boardEdges m \ (R' ∪ B) := by
                refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
                intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
                · exact heRep_not_b1 (Finset.mem_insert_of_mem (hR'_sub_b (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩)))
                · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
              exact hstep_B (eRep.map ι) (insert eRep r) (insert eSim b) (fuelN - 1 - 1)
                heRep_freeM hfuelN2 (Finset.subset_insert _ _) (Finset.insert_subset heRep_b hr) hb1
                (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
                (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
                (hR'_sub_b.trans (Finset.subset_insert _ _))
                (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
                (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN2
      by_cases heA_out : eA ∈ outPairs
      · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
          rw [restrictEdges_insert_not_map ι (fun e he hEq => hout_disj e he (hEq ▸ heA_out))]
          exact hR_sub
        have hpeA_out : pair eA ∈ outPairs := hpair_mem eA heA_out
        by_cases hpeA_B : pair eA ∈ B
        · exact hfree_move (fun x hx hxR' => by
            rcases Finset.mem_insert.mp hxR' with rfl | hxR
            · exact hpeA_B
            · exact hpair_inv_RB x hx hxR) hR'_sub_b
        · have hpeA_notR : pair eA ∉ R := fun h => heA_notB (hpair_inv eA heA_out ▸ hpair_inv_RB _ hpeA_out h)
          have hpeA_freeM : pair eA ∈ boardEdges m \ (R' ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨hout_sub hpeA_out, ?_⟩
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨hpair_ne eA heA_out, hpeA_notR⟩, hpeA_B⟩
          exact hstep_B (pair eA) r b fuelN hpeA_freeM hfuelN (Finset.Subset.refl _) hr hb hdisjrb
            (hr_sub.trans (fun e he => by
              rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
            hR'_sub_b
            (fun hne => by
              rw [restrictEdges_insert_not_map ι (fun e he hEq => hout_disj e he (hEq ▸ hpeA_out))]
              exact hB_sub hne)
            (fun x hx hxR' => by
              rcases Finset.mem_insert.mp hxR' with rfl | hxR
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hpair_inv_RB x hx hxR)) hWN
      · have hpairR' : ∀ x ∈ outPairs, x ∈ R' → pair x ∈ B := by
          intro x hx hxR'
          rcases Finset.mem_insert.mp hxR' with rfl | hxR
          · exact (heA_out hx).elim
          · exact hpair_inv_RB x hx hxR
        by_cases heA_img : ∃ e ∈ boardEdges n, e.map ι = eA
        · obtain ⟨e, he_b, he_eq⟩ := heA_img
          by_cases he_in_rb : e ∈ r ∪ b
          · rcases Finset.mem_union.mp he_in_rb with he_r | he_b_mem
            · exact (heA_notB (he_eq ▸ (mem_restrictEdges.mp (hr_sub he_r)).2)).elim
            · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
                rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
                exact Finset.insert_subset he_b_mem hR_sub
              exact hfree_move hpairR' hR'_sub_b
          · have he_freeN : e ∈ boardEdges n \ (r ∪ b) := Finset.mem_sdiff.mpr ⟨he_b, he_in_rb⟩
            have hfreeN : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he_freeN⟩
            have he_not_r : e ∉ r := fun h => he_in_rb (Finset.mem_union_left _ h)
            obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step he_freeN hfuelN hWN
            have hb1 : insert e b ⊆ boardEdges n := Finset.insert_subset he_b hb
            have hdisjrb1 : Disjoint r (insert e b) := Finset.disjoint_insert_right.mpr ⟨he_not_r, hdisjrb⟩
            have hR'_sub_b1 : restrictEdges ι R' ⊆ insert e b := by
              rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
              exact Finset.insert_subset_insert _ hR_sub
            by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
            · have hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅ :=
                hfreeN_of_empty R' B r (insert e b) hfreeM1 hR'_sub_b1 (fun _ => hB_sub hfreeN)
              exact ⟨R', B, r, insert e b, Finset.subset_insert _ _, Finset.Subset.refl _, Finset.Subset.refl _,
                hR'_board, hB, hdisjR'B, Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hr, hb1, hdisjrb1,
                Finset.sdiff_eq_empty_iff_subset.mp hfreeN1, hr_sub, hR'_sub_b1, hpairR',
                firstWins_base_of_empty hfreeM1 hWM1, firstWins_base_of_empty hfreeN1 hWN1⟩
            · by_cases hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅
              · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
                exact hstep_B eB r (insert e b) (fuelN - 1) heB hfuelN1 (Finset.Subset.refl _) hr hb1 hdisjrb1
                  (hr_sub.trans (fun x hx => by
                    rw [mem_restrictEdges] at hx ⊢; exact ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩))
                  hR'_sub_b1 (fun hne => (hne hfreeN1).elim)
                  (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))
                  (firstWins_of_empty_turn hfreeN1 hWN1)
              · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
                have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
                have heRep_not : eRep ∉ r ∪ insert e b := (Finset.mem_sdiff.mp heRep).2
                have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
                have heRep_not_b1 : eRep ∉ insert e b := fun h => heRep_not (Finset.mem_union_right _ h)
                have heRep_freeM : eRep.map ι ∈ boardEdges m \ (R' ∪ B) := by
                  refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
                  intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
                  · exact heRep_not_b1 (hR'_sub_b1 (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩))
                  · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
                exact hstep_B (eRep.map ι) (insert eRep r) (insert e b) (fuelN - 1 - 1)
                  heRep_freeM hfuelN2 (Finset.subset_insert _ _) (Finset.insert_subset heRep_b hr) hb1
                  (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
                  (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
                  hR'_sub_b1
                  (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
                  (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN2
        · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
            rw [restrictEdges_insert_not_map ι (fun e he hEq => heA_img ⟨e, he, hEq⟩)]
            exact hR_sub
          exact hfree_move hpairR' hR'_sub_b

/-! ### Clique Number & Elementary Ramsey R(3, 4) <= 10 Lemmas -/

lemma card_le_cliqueNum {m : ℕ} {G : SimpleGraph (Fin m)} {C : Finset (Fin m)}
    (hC : G.IsClique (C : Set (Fin m))) : C.card ≤ G.cliqueNum := by
  have hbdd : BddAbove {k : ℕ | ∃ s : Finset (Fin m), G.IsNClique k s} := by
    refine ⟨m, ?_⟩
    rintro k ⟨s, hs⟩
    rw [← hs.2]
    simpa using Finset.card_le_univ s
  exact le_csSup hbdd ⟨C, G.isNClique_iff.mpr ⟨hC, rfl⟩⟩

lemma two_le_cliqueNum_of_mem {m : ℕ} {B : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin m)} (heB : e ∈ B) (he : e ∈ boardEdges m) :
    2 ≤ (graphOf B).cliqueNum := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he; exact he
    let C : Finset (Fin m) := {u, v}
    have hcard : C.card = 2 := Finset.card_pair huv
    have hcl : (graphOf B).IsClique (C : Set (Fin m)) := by
      intro a ha b hb hab
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rw [graphOf, SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hab⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · simpa using heB
      · rw [Sym2.eq_swap]; simpa using heB
      · exact False.elim (hab rfl)
    rw [← hcard]
    exact card_le_cliqueNum hcl

lemma cliqueNum_le_of_restrict_subset {n m : ℕ} (ι : Fin n ↪ Fin m)
    {rf : Finset (Sym2 (Fin n))} {Bf : Finset (Sym2 (Fin m))}
    (hsub : rf ⊆ restrictEdges ι Bf) :
    (graphOf rf).cliqueNum ≤ (graphOf Bf).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  let C' : Finset (Fin m) := C.map ι
  have hcard : C'.card = C.card := Finset.card_map ι
  have hcl' : (graphOf Bf).IsClique (C' : Set (Fin m)) := by
    intro a ha b hb hab
    simp only [C', Finset.coe_map, Set.mem_image] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg ι h)
    have hadj : (graphOf rf).Adj x y := hC.1 hx hy hxy
    rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
    have hmem : s(x, y) ∈ restrictEdges ι Bf := hsub hadj.1
    exact ⟨(mem_restrictEdges.mp hmem).2, hab⟩
  rw [← hC.2, ← hcard]
  exact card_le_cliqueNum hcl'

lemma isClique_preimage_of_restrict {n m : ℕ} (ι : Fin n ↪ Fin m)
    {Rf : Finset (Sym2 (Fin m))} {bf : Finset (Sym2 (Fin n))}
    (hsub : restrictEdges ι Rf ⊆ bf) {C : Finset (Fin m)}
    (hC : (graphOf Rf).IsClique (C : Set (Fin m))) :
    (graphOf bf).IsClique ((Finset.univ.filter fun a : Fin n => ι a ∈ C) : Set (Fin n)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_filter] at ha hb
  have hab' : ι a ≠ ι b := fun h => hab (ι.injective h)
  have hadj : (graphOf Rf).Adj (ι a) (ι b) := hC ha.2 hb.2 hab'
  rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
  refine ⟨hsub (mem_restrictEdges.mpr ⟨?_, hadj.1⟩), hab⟩
  rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab

lemma exists_clique3_of_six {n : ℕ} {rf bf : Finset (Sym2 (Fin n))}
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf)
    (S : Finset (Fin n)) (hS : 6 ≤ S.card) :
    (∃ C : Finset (Fin n), C ⊆ S ∧ C.card = 3 ∧ (graphOf rf).IsClique (C : Set (Fin n))) ∨
    (∃ C : Finset (Fin n), C ⊆ S ∧ C.card = 3 ∧ (graphOf bf).IsClique (C : Set (Fin n))) := by
  obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  set T := S.erase v
  have hT_card : 5 ≤ T.card := by
    have hTeq : T.card = S.card - 1 := Finset.card_erase_of_mem hvS; omega
  set Sr := T.filter fun u => s(v, u) ∈ rf
  set Sb := T.filter fun u => s(v, u) ∈ bf
  have hdisjS : Disjoint Sr Sb := by
    rw [Finset.disjoint_left]; intro u hur hub
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hur).2 (Finset.mem_filter.mp hub).2
  have hunionS : Sr ∪ Sb = T := by
    ext u; simp only [Sr, Sb, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      have hmem : s(v, u) ∈ boardEdges n := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hvu
      rcases Finset.mem_union.mp (hcov hmem) with h1 | h2
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h2⟩
  have hsum : Sr.card + Sb.card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisjS, hunionS]
  have h3 : 3 ≤ Sr.card ∨ 3 ≤ Sb.card := by omega
  rcases h3 with hSr | hSb
  · by_cases hex : ∃ a ∈ Sr, ∃ b ∈ Sr, a ≠ b ∧ s(a, b) ∈ rf
    · obtain ⟨a, ha, b, hb, hab, habr⟩ := hex
      left
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have hav : a ≠ v := (Finset.mem_erase.mp haT).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hbT).1
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hvS
        · exact Finset.erase_subset v S haT
        · exact Finset.erase_subset v S hbT
      · rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hxy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp ha).2
        · exact (hxy rfl).elim
        · exact habr
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact habr
        · exact (hxy rfl).elim
    · right
      obtain ⟨C, hCSr, hCcard⟩ := Finset.exists_subset_card_eq hSr
      refine ⟨C, hCSr.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hCcard, ?_⟩
      intro a ha b hb hab
      rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hab⟩
      have hmem : s(a, b) ∈ boardEdges n := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab
      rcases Finset.mem_union.mp (hcov hmem) with h1 | h2
      · exact (hex ⟨a, hCSr ha, b, hCSr hb, hab, h1⟩).elim
      · exact h2
  · by_cases hex : ∃ a ∈ Sb, ∃ b ∈ Sb, a ≠ b ∧ s(a, b) ∈ bf
    · obtain ⟨a, ha, b, hb, hab, habb⟩ := hex
      right
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have hav : a ≠ v := (Finset.mem_erase.mp haT).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hbT).1
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hvS
        · exact Finset.erase_subset v S haT
        · exact Finset.erase_subset v S hbT
      · rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hxy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp ha).2
        · exact (hxy rfl).elim
        · exact habb
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact habb
        · exact (hxy rfl).elim
    · left
      obtain ⟨C, hCSb, hCcard⟩ := Finset.exists_subset_card_eq hSb
      refine ⟨C, hCSb.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)), hCcard, ?_⟩
      intro a ha b hb hab
      rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hab⟩
      have hmem : s(a, b) ∈ boardEdges n := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab
      rcases Finset.mem_union.mp (hcov hmem) with h1 | h2
      · exact h1
      · exact (hex ⟨a, hCSb ha, b, hCSb hb, hab, h2⟩).elim

lemma four_le_cliqueNum_of_lt {n : ℕ} (hn : 10 ≤ n)
    {rf bf : Finset (Sym2 (Fin n))}
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf)
    (hlt : (graphOf bf).cliqueNum < (graphOf rf).cliqueNum) :
    4 ≤ (graphOf rf).cliqueNum := by
  by_contra hlt4; push Not at hlt4
  have hbf2 : (graphOf bf).cliqueNum ≤ 2 := by omega
  let v : Fin n := ⟨0, by omega⟩
  set T : Finset (Fin n) := Finset.univ.erase v
  have hT_card : 9 ≤ T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  set Sr := T.filter fun u => s(v, u) ∈ rf
  set Sb := T.filter fun u => s(v, u) ∈ bf
  have hdisjS : Disjoint Sr Sb := by
    rw [Finset.disjoint_left]; intro u hur hub
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hur).2 (Finset.mem_filter.mp hub).2
  have hunionS : Sr ∪ Sb = T := by
    ext u; simp only [Sr, Sb, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      have hmem : s(v, u) ∈ boardEdges n := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hvu
      rcases Finset.mem_union.mp (hcov hmem) with h1 | h2
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h2⟩
  have hsum : Sr.card + Sb.card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisjS, hunionS]
  have hsplit : 6 ≤ Sr.card ∨ 4 ≤ Sb.card := by omega
  rcases hsplit with hSr | hSb
  · rcases exists_clique3_of_six hdisj hcov Sr hSr with ⟨C, hCSr, hCcard, hCcl⟩ | ⟨C, _, hCcard, hCcl⟩
    · have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (Finset.mem_filter.mp (hCSr hvC)).1).1 rfl
      have h4cl : (graphOf rf).IsClique ((insert v C : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · rw [graphOf, SimpleGraph.fromEdgeSet_adj]; exact ⟨(Finset.mem_filter.mp (hCSr hy)).2, hxy⟩
        · rw [graphOf, SimpleGraph.fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ (Finset.mem_filter.mp (hCSr hx)).2, hxy⟩
        · exact hCcl hx hy hxy
      have hle := card_le_cliqueNum h4cl
      rw [Finset.card_insert_of_notMem hv_not, hCcard] at hle; omega
    · have hle := card_le_cliqueNum hCcl; rw [hCcard] at hle; omega
  · by_cases hex : ∃ a ∈ Sb, ∃ b ∈ Sb, a ≠ b ∧ s(a, b) ∈ bf
    · obtain ⟨a, ha, b, hb, hab, habb⟩ := hex
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have hav : a ≠ v := (Finset.mem_erase.mp haT).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hbT).1
      have h3cl : (graphOf bf).IsClique (({v, a, b} : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hxy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp ha).2
        · exact (hxy rfl).elim
        · exact habb
        · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hb).2
        · rw [Sym2.eq_swap]; exact habb
        · exact (hxy rfl).elim
      have hle := card_le_cliqueNum h3cl
      rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab] at hle; omega
    · have h4cl : (graphOf rf).IsClique (Sb : Set (Fin n)) := by
        intro a ha b hb hab
        rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hab⟩
        have hmem : s(a, b) ∈ boardEdges n := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab
        rcases Finset.mem_union.mp (hcov hmem) with h1 | h2
        · exact h1
        · exact (hex ⟨a, ha, b, hb, hab, h2⟩).elim
      have hle := card_le_cliqueNum h4cl; omega

/-! ### Embeddings Avoiding 2 or 3 Vertices -/

lemma exists_emb_avoiding_two {n : ℕ} {v1 v2 : Fin (n + 2)} (hv12 : v1 ≠ v2) :
    ∃ ι : Fin n ↪ Fin (n + 2),
      (∀ a, ι a ≠ v1) ∧ (∀ a, ι a ≠ v2) ∧ (∀ u, u ≠ v1 → u ≠ v2 → ∃ a, ι a = u) := by
  obtain ⟨v2', hv2'⟩ := Fin.exists_succAbove_eq hv12.symm
  refine ⟨v2'.succAboveEmb.trans v1.succAboveEmb, ?_, ?_, ?_⟩
  · intro a; exact v1.succAbove_ne _
  · intro a h; rw [← hv2'] at h; exact v2'.succAbove_ne a (v1.succAbove_right_injective h)
  · intro u hu1 hu2
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu1
    have hu'2 : u' ≠ v2' := fun h => hu2 (by rw [← hv2', h])
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hu'2
    exact ⟨a, rfl⟩

lemma exists_emb_avoiding_three {n : ℕ} {v1 v2 v3 : Fin (n + 3)}
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    ∃ ι : Fin n ↪ Fin (n + 3),
      (∀ a, ι a ≠ v1) ∧ (∀ a, ι a ≠ v2) ∧ (∀ a, ι a ≠ v3) ∧
      (∀ u, u ≠ v1 → u ≠ v2 → u ≠ v3 → ∃ a, ι a = u) := by
  obtain ⟨v2', hv2'⟩ := Fin.exists_succAbove_eq h12.symm
  obtain ⟨v3', hv3'⟩ := Fin.exists_succAbove_eq h13.symm
  have h23' : v2' ≠ v3' := fun h => h23 (by rw [← hv2', ← hv3', h])
  obtain ⟨ι0, hι2, hι3, hsurj⟩ := exists_emb_avoiding_two h23'
  refine ⟨ι0.trans v1.succAboveEmb, ?_, ?_, ?_, ?_⟩
  · intro a; exact v1.succAbove_ne _
  · intro a h; rw [← hv2'] at h; exact hι2 a (v1.succAbove_right_injective h)
  · intro a h; rw [← hv3'] at h; exact hι3 a (v1.succAbove_right_injective h)
  · intro u hu1 hu2 hu3
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu1
    have hu'2 : u' ≠ v2' := fun h => hu2 (by rw [← hv2', h])
    have hu'3 : u' ≠ v3' := fun h => hu3 (by rw [← hv3', h])
    obtain ⟨a, ha⟩ := hsurj u' hu'2 hu'3
    exact ⟨a, by simp [ha]⟩

/-! ### Part 1: `erdos_778.variants.clique_succ` (Propositions 5 & 6 of [MaSp24]) -/

lemma not_aliceWinsClique_succ_one {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) := by
  intro h1; unfold AliceWinsClique BiasedFirstWins at h h1
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty hn
  have hfreeM0 : boardEdges (n + 1) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 1) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 1)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
  have he1_b : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
  obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 h1
  have heA_b : eA ∈ boardEdges (n + 1) := (Finset.mem_sdiff.mp heA).1
  induction eA using Sym2.ind with
  | _ u0 v0 =>
    set ι : Fin n ↪ Fin (n + 1) := v0.succAboveEmb
    have hι_v0 : ∀ a, ι a ≠ v0 := fun a => v0.succAbove_ne a
    have he1M_free : e1.map ι ∈ boardEdges (n + 1) \ ({s(u0, v0)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨map_mem_boardEdges ι he1_b, not_map_eq_of_mem hι_v0 (Sym2.mem_mk_right u0 v0)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step he1M_free hfuelM1 hWM1
    have hR0_empty : restrictEdges ι ({s(u0, v0)} : Finset (Sym2 (Fin (n + 1)))) = ∅ := by
      change restrictEdges ι (insert s(u0, v0) ∅) = ∅
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v0 (Sym2.mem_mk_right u0 v0)),
        restrictEdges_empty]
    have hB0_eq : restrictEdges ι ({e1.map ι} : Finset (Sym2 (Fin (n + 1)))) = {e1} := by
      change restrictEdges ι (insert (e1.map ι) ∅) = {e1}
      rw [restrictEdges_insert_map ι he1_b, restrictEdges_empty]; rfl
    obtain ⟨Rf, Bf, rf, bf, _, _, _, _, _, _, _, _, _, _, _, hrf_sub, hRf_sub, _, hwM, hwN⟩ :=
      strategy_steal_pairing ι _ _ ∅ id (Finset.empty_subset _) (fun _ _ h => Finset.notMem_empty _ h)
        (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (boardEdges (n + 1) \ ({s(u0, v0)} ∪ {e1.map ι})).card _ _
        {s(u0, v0)} {e1.map ι} {e1} ∅ rfl hfuelM2 hfuelN1
        (Finset.singleton_subset_iff.mpr heA_b)
        (Finset.singleton_subset_iff.mpr (map_mem_boardEdges ι he1_b))
        (Finset.disjoint_singleton.mpr (Ne.symm (not_map_eq_of_mem hι_v0 (Sym2.mem_mk_right u0 v0))))
        (Finset.singleton_subset_iff.mpr he1_b) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (by rw [hB0_eq]) (by rw [hR0_empty]) (fun _ => by rw [hB0_eq])
        (fun _ h => (Finset.notMem_empty _ h).elim) hWM2 hWN1
    have hle1 : (graphOf rf).cliqueNum ≤ (graphOf Bf).cliqueNum :=
      cliqueNum_le_of_restrict_subset ι hrf_sub
    obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
    rw [SimpleGraph.isNClique_iff] at hC
    let C0 : Finset (Fin n) := Finset.univ.filter fun a => ι a ∈ C
    have hcl0 : (graphOf bf).IsClique (C0 : Set (Fin n)) := isClique_preimage_of_restrict ι hRf_sub hC.1
    have hsub : C ⊆ insert v0 (C0.map ι) := by
      intro w hw
      by_cases hwv : w = v0
      · rw [hwv]; exact Finset.mem_insert_self v0 _
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hwv
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    have hcard : C.card ≤ C0.card + 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
    have hle2 : (graphOf Rf).cliqueNum ≤ (graphOf bf).cliqueNum + 1 := by
      rw [← hC.2]; exact hcard.trans (Nat.add_le_add_right (card_le_cliqueNum hcl0) 1)
    omega

lemma not_aliceWinsClique_succ_two {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 2) := by
  intro h2; unfold AliceWinsClique BiasedFirstWins at h h2
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty hn
  have hfreeM0 : boardEdges (n + 2) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 2) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 2)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
  have he1_b : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
  obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 h2
  have heA_b : eA ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp heA).1
  induction eA using Sym2.ind with
  | _ x0 y0 =>
    have hxy0 : x0 ≠ y0 := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heA_b; exact heA_b
    obtain ⟨ι, hιx, hιy, hsurj⟩ := exists_emb_avoiding_two (n := n) hxy0
    have he1M_free : e1.map ι ∈ boardEdges (n + 2) \ ({s(x0, y0)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨map_mem_boardEdges ι he1_b, not_map_eq_of_mem hιx (Sym2.mem_mk_left x0 y0)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step he1M_free hfuelM1 hWM1
    set outPairs : Finset (Sym2 (Fin (n + 2))) :=
      (Finset.univ.image fun a : Fin n => s(x0, ι a)) ∪
      (Finset.univ.image fun a : Fin n => s(y0, ι a))
    let pair : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := fun e => e.map (Equiv.swap x0 y0)
    have hout_sub : outPairs ⊆ boardEdges (n + 2) := fun e he => by
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h <;>
        rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
      · exact (hιx a).symm
      · exact (hιy a).symm
    have hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs := fun e _ he => by
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
      · exact not_map_eq_of_mem hιx (Sym2.mem_mk_left x0 (ι a)) hEq.symm
      · exact not_map_eq_of_mem hιy (Sym2.mem_mk_left y0 (ι a)) hEq.symm
    have hpair_mem : ∀ e ∈ outPairs, pair e ∈ outPairs := fun e he => by
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
        dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hιx a) (hιy a)]
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
        dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hιx a) (hιy a)]
    have hpair_inv : ∀ e ∈ outPairs, pair (pair e) = e := fun e _ => swap_sym2_invol x0 y0 e
    have hpair_ne : ∀ e ∈ outPairs, pair e ≠ e := fun e he => by
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      · dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hιx a) (hιy a)]
        exact s2_ne (Or.inl hxy0.symm) (Or.inl (hιy a).symm)
      · dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hιx a) (hιy a)]
        exact s2_ne (Or.inl hxy0) (Or.inl (hιx a).symm)
    have hR0_not_out : s(x0, y0) ∉ outPairs := fun h => by
      rcases Finset.mem_union.mp h with h | h <;> obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
      · exact s2_ne (Or.inr (hιy a)) (Or.inl hxy0) hEq
      · exact s2_ne (Or.inl hxy0.symm) (Or.inr (hιx a)) hEq
    have hR0_empty : restrictEdges ι ({s(x0, y0)} : Finset (Sym2 (Fin (n + 2)))) = ∅ := by
      change restrictEdges ι (insert s(x0, y0) ∅) = ∅
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x0 y0)),
        restrictEdges_empty]
    have hB0_eq : restrictEdges ι ({e1.map ι} : Finset (Sym2 (Fin (n + 2)))) = {e1} := by
      change restrictEdges ι (insert (e1.map ι) ∅) = {e1}
      rw [restrictEdges_insert_map ι he1_b, restrictEdges_empty]; rfl
    obtain ⟨Rf, Bf, rf, bf, _, _, hrf_init, _, _, hdisjRfBf, _, _, _, _, _, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
      strategy_steal_pairing ι _ _ outPairs pair hout_sub hout_disj hpair_mem hpair_inv hpair_ne
        (boardEdges (n + 2) \ ({s(x0, y0)} ∪ {e1.map ι})).card _ _
        {s(x0, y0)} {e1.map ι} {e1} ∅ rfl hfuelM2 hfuelN1
        (Finset.singleton_subset_iff.mpr heA_b)
        (Finset.singleton_subset_iff.mpr (map_mem_boardEdges ι he1_b))
        (Finset.disjoint_singleton.mpr (Ne.symm (not_map_eq_of_mem hιx (Sym2.mem_mk_left x0 y0))))
        (Finset.singleton_subset_iff.mpr he1_b) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (by rw [hB0_eq]) (by rw [hR0_empty]) (fun _ => by rw [hB0_eq])
        (fun z hz hzR => (hR0_not_out (Finset.mem_singleton.mp hzR ▸ hz)).elim) hWM2 hWN1
    have h2_le_rf : 2 ≤ (graphOf rf).cliqueNum :=
      two_le_cliqueNum_of_mem (hrf_init (Finset.mem_singleton_self e1)) he1_b
    have hrf_le_Bf : (graphOf rf).cliqueNum ≤ (graphOf Bf).cliqueNum :=
      cliqueNum_le_of_restrict_subset ι hrf_sub
    obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
    rw [SimpleGraph.isNClique_iff] at hC
    let C0 : Finset (Fin n) := Finset.univ.filter fun a => ι a ∈ C
    have hcl0 : (graphOf bf).IsClique (C0 : Set (Fin n)) := isClique_preimage_of_restrict ι hRf_sub hC.1
    have hRf_le : (graphOf Rf).cliqueNum ≤ max 2 ((graphOf bf).cliqueNum + 1) := by
      rw [← hC.2]
      by_cases hxyC : x0 ∈ C ∧ y0 ∈ C
      · have hsub : C ⊆ ({x0, y0} : Finset (Fin (n + 2))) := by
          intro w hw
          by_cases hwx : w = x0
          · rw [hwx]; simp
          · by_cases hwy : w = y0
            · rw [hwy]; simp
            · exfalso
              obtain ⟨a, rfl⟩ := hsurj w hwx hwy
              have hxR : s(x0, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 hxyC.1 hw (hιx a).symm)).1
              have hyR : s(y0, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 hxyC.2 hw (hιy a).symm)).1
              have hout : s(x0, ι a) ∈ outPairs :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
              have hp := hpair_f s(x0, ι a) hout hxR
              dsimp only [pair] at hp
              rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hιx a) (hιy a)] at hp
              exact Finset.disjoint_left.mp hdisjRfBf hyR hp
        exact ((Finset.card_le_card hsub).trans Finset.card_le_two).trans (le_max_left _ _)
      · rcases not_and_or.mp hxyC with hnx | hny
        · have hsub : C ⊆ insert y0 (C0.map ι) := by
            intro w hw
            by_cases hwy : w = y0
            · rw [hwy]; exact Finset.mem_insert_self y0 _
            · have hwx : w ≠ x0 := fun h => hnx (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwx hwy
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
          have hcard : C.card ≤ C0.card + 1 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
          exact (hcard.trans (Nat.add_le_add_right (card_le_cliqueNum hcl0) 1)).trans (le_max_right _ _)
        · have hsub : C ⊆ insert x0 (C0.map ι) := by
            intro w hw
            by_cases hwx : w = x0
            · rw [hwx]; exact Finset.mem_insert_self x0 _
            · have hwy : w ≠ y0 := fun h => hny (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwx hwy
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
          have hcard : C.card ≤ C0.card + 1 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
          exact (hcard.trans (Nat.add_le_add_right (card_le_cliqueNum hcl0) 1)).trans (le_max_right _ _)
    omega

/-! ### Part 2: `erdos_778.variants.clique_add_three` (Proposition 7 & Remark 8 of [MaSp24]) -/

lemma card_filter_hit_one_edge {n m : ℕ} {v1 v2 : Fin m} (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin m) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2) (c : Sym2 (Fin m)) :
    (Finset.univ.filter fun a : Fin n => s(v1, ι a) = c ∨ s(v2, ι a) = c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a1 h1 a2 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have hEq := h1.trans h2.symm; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact ι.injective h
    · exact (hι1 a2 h.symm).elim
  · have hEq := h1.trans h2.symm; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact (hv12 h).elim
    · exact (hι1 a2 h.symm).elim
  · have hEq := h1.trans h2.symm; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact (hv12.symm h).elim
    · exact (hι2 a2 h.symm).elim
  · have hEq := h1.trans h2.symm; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact ι.injective h
    · exact (hι2 a2 h.symm).elim

lemma card_filter_hit_two_edges {n m : ℕ} {v1 v2 : Fin m} (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin m) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2) (c1 c2 : Sym2 (Fin m)) :
    (Finset.univ.filter fun a : Fin n =>
      s(v1, ι a) = c1 ∨ s(v2, ι a) = c1 ∨ s(v1, ι a) = c2 ∨ s(v2, ι a) = c2).card ≤ 2 := by
  set S1 := Finset.univ.filter fun a : Fin n => s(v1, ι a) = c1 ∨ s(v2, ι a) = c1
  set S2 := Finset.univ.filter fun a : Fin n => s(v1, ι a) = c2 ∨ s(v2, ι a) = c2
  have hEq : (Finset.univ.filter fun a : Fin n =>
      s(v1, ι a) = c1 ∨ s(v2, ι a) = c1 ∨ s(v1, ι a) = c2 ∨ s(v2, ι a) = c2) = S1 ∪ S2 := by
    ext a; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hEq]
  have h1 : S1.card ≤ 1 := card_filter_hit_one_edge hv12 ι hι1 hι2 c1
  have h2 : S2.card ≤ 1 := card_filter_hit_one_edge hv12 ι hι1 hι2 c2
  have hu := Finset.card_union_le S1 S2
  omega

lemma clique_add_three_finish {n : ℕ} (hn : 10 ≤ n)
    {u v1 v2 : Fin (n + 3)} (huv1 : u ≠ v1) (huv2 : u ≠ v2) (_hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin (n + 3))
    (_hιu : ∀ a, ι a ≠ u) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2)
    (hsurj : ∀ w : Fin (n + 3), w ≠ u → w ≠ v1 → w ≠ v2 → ∃ a, ι a = w)
    {Rf Bf : Finset (Sym2 (Fin (n + 3)))} {rf bf : Finset (Sym2 (Fin n))}
    (hdisjRfBf : Disjoint Rf Bf)
    (hdisjrfbf : Disjoint rf bf) (hcovN : boardEdges n ⊆ rf ∪ bf)
    (hrf_sub : rf ⊆ restrictEdges ι Bf) (hRf_sub : restrictEdges ι Rf ⊆ bf)
    (hu1B : s(u, v1) ∈ Bf) (hu2B : s(u, v2) ∈ Bf)
    {D : Finset (Fin n)} (hDcard : D.card ≤ 2)
    (hDavoid : ∀ a : Fin n, a ∉ D → ¬ (s(v1, ι a) ∈ Rf ∧ s(v2, ι a) ∈ Rf))
    (hwM : (graphOf Bf).cliqueNum < (graphOf Rf).cliqueNum)
    (hwN : (graphOf bf).cliqueNum < (graphOf rf).cliqueNum) : False := by
  have h4_le_rf : 4 ≤ (graphOf rf).cliqueNum := four_le_cliqueNum_of_lt hn hdisjrfbf hcovN hwN
  have hrf_le_Bf : (graphOf rf).cliqueNum ≤ (graphOf Bf).cliqueNum :=
    cliqueNum_le_of_restrict_subset ι hrf_sub
  obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  let C0 : Finset (Fin n) := Finset.univ.filter fun a => ι a ∈ C
  have hcl0 : (graphOf bf).IsClique (C0 : Set (Fin n)) := isClique_preimage_of_restrict ι hRf_sub hC.1
  have hnot_u1 : ¬ (u ∈ C ∧ v1 ∈ C) := fun ⟨huC, hv1C⟩ =>
    Finset.disjoint_left.mp hdisjRfBf ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 huC hv1C huv1)).1 hu1B
  have hnot_u2 : ¬ (u ∈ C ∧ v2 ∈ C) := fun ⟨huC, hv2C⟩ =>
    Finset.disjoint_left.mp hdisjRfBf ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 huC hv2C huv2)).1 hu2B
  have hRf_le : (graphOf Rf).cliqueNum ≤ max 4 ((graphOf bf).cliqueNum + 1) := by
    rw [← hC.2]
    by_cases h12C : v1 ∈ C ∧ v2 ∈ C
    · have hu_not : u ∉ C := fun huC => hnot_u1 ⟨huC, h12C.1⟩
      have hsub : C ⊆ ({v1, v2} : Finset (Fin (n + 3))) ∪ D.map ι := by
        intro w hw
        by_cases hw1 : w = v1
        · rw [hw1]; exact Finset.mem_union_left _ (by simp)
        · by_cases hw2 : w = v2
          · rw [hw2]; exact Finset.mem_union_left _ (by simp)
          · have hwu : w ≠ u := fun h => hu_not (h ▸ hw)
            obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
            refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ?_, rfl⟩)
            by_contra haD
            have h1R : s(v1, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 h12C.1 hw (hι1 a).symm)).1
            have h2R : s(v2, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 h12C.2 hw (hι2 a).symm)).1
            exact hDavoid a haD ⟨h1R, h2R⟩
      have hcard : C.card ≤ 4 := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : ({v1, v2} : Finset (Fin (n + 3))).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_map] at h1; omega
      exact hcard.trans (le_max_left _ _)
    · have hsingle : ∃ s : Fin (n + 3), C ⊆ insert s (C0.map ι) := by
        by_cases huC : u ∈ C
        · refine ⟨u, fun w hw => ?_⟩
          by_cases hwu : w = u
          · rw [hwu]; exact Finset.mem_insert_self _ _
          · have hw1 : w ≠ v1 := fun h => hnot_u1 ⟨huC, h ▸ hw⟩
            have hw2 : w ≠ v2 := fun h => hnot_u2 ⟨huC, h ▸ hw⟩
            obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
        · rcases not_and_or.mp h12C with hn1 | hn2
          · refine ⟨v2, fun w hw => ?_⟩
            by_cases hw2 : w = v2
            · rw [hw2]; exact Finset.mem_insert_self _ _
            · have hwu : w ≠ u := fun h => huC (h ▸ hw)
              have hw1 : w ≠ v1 := fun h => hn1 (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
          · refine ⟨v1, fun w hw => ?_⟩
            by_cases hw1 : w = v1
            · rw [hw1]; exact Finset.mem_insert_self _ _
            · have hwu : w ≠ u := fun h => huC (h ▸ hw)
              have hw2 : w ≠ v2 := fun h => hn2 (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      obtain ⟨s, hsub⟩ := hsingle
      have hcard : C.card ≤ C0.card + 1 :=
        (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
      exact (hcard.trans (Nat.add_le_add_right (card_le_cliqueNum hcl0) 1)).trans (le_max_right _ _)
  omega

lemma phase2_enter {n : ℕ} (hn : 10 ≤ n)
    {u v1 v2 : Fin (n + 3)} (huv1 : u ≠ v1) (huv2 : u ≠ v2) (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin (n + 3))
    (hιu : ∀ a, ι a ≠ u) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2)
    (hsurj : ∀ w : Fin (n + 3), w ≠ u → w ≠ v1 → w ≠ v2 → ∃ a, ι a = w)
    {fuelM fuelN : ℕ}
    {R B : Finset (Sym2 (Fin (n + 3)))} {r b : Finset (Sym2 (Fin n))}
    (hfuelM : (boardEdges (n + 3) \ (R ∪ B)).card ≤ fuelM)
    (hfuelN : (boardEdges n \ (r ∪ b)).card ≤ fuelN)
    (hR : R ⊆ boardEdges (n + 3)) (hB : B ⊆ boardEdges (n + 3)) (hdisjRB : Disjoint R B)
    (hr : r ⊆ boardEdges n) (hb : b ⊆ boardEdges n) (hdisjrb : Disjoint r b)
    (hr_sub : r ⊆ restrictEdges ι B) (hR_sub : restrictEdges ι R ⊆ b)
    (hB_sub : boardEdges n \ (r ∪ b) ≠ ∅ → restrictEdges ι B ⊆ r)
    (hu1B : s(u, v1) ∈ B) (hu2B : s(u, v2) ∈ B)
    (c1 c2 : Sym2 (Fin (n + 3)))
    (hR_hit : ∀ a : Fin n, (s(v1, ι a) ∈ R ∨ s(v2, ι a) ∈ R) →
      s(v1, ι a) = c1 ∨ s(v2, ι a) = c1 ∨ s(v1, ι a) = c2 ∨ s(v2, ι a) = c2)
    (hWM : FirstWins (n + 3) 1 1
      (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true R B)
    (hWN : FirstWins n 1 1
      (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN false r b) :
    False := by
  set D : Finset (Fin n) := Finset.univ.filter fun a : Fin n =>
    s(v1, ι a) = c1 ∨ s(v2, ι a) = c1 ∨ s(v1, ι a) = c2 ∨ s(v2, ι a) = c2
  have hDcard : D.card ≤ 2 := card_filter_hit_two_edges hv12 ι hι1 hι2 c1 c2
  set Good : Finset (Fin n) := Finset.univ.filter fun a : Fin n => a ∉ D
  set outPairs : Finset (Sym2 (Fin (n + 3))) :=
    (Good.image fun a => s(v1, ι a)) ∪ (Good.image fun a => s(v2, ι a))
  let pair : Sym2 (Fin (n + 3)) → Sym2 (Fin (n + 3)) := fun e => e.map (Equiv.swap v1 v2)
  have hout_sub : outPairs ⊆ boardEdges (n + 3) := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h <;>
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    · exact (hι1 a).symm
    · exact (hι2 a).symm
  have hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs := fun e _ he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
    · exact not_map_eq_of_mem hι1 (Sym2.mem_mk_left v1 (ι a)) hEq.symm
    · exact not_map_eq_of_mem hι2 (Sym2.mem_mk_left v2 (ι a)) hEq.symm
  have hpair_mem : ∀ e ∈ outPairs, pair e ∈ outPairs := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
  have hpair_inv : ∀ e ∈ outPairs, pair (pair e) = e := fun e _ => swap_sym2_invol v1 v2 e
  have hpair_ne : ∀ e ∈ outPairs, pair e ≠ e := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    · dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
      exact s2_ne (Or.inl hv12.symm) (Or.inl (hι2 a).symm)
    · dsimp only [pair]; rw [sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
      exact s2_ne (Or.inl hv12) (Or.inl (hι1 a).symm)
  have hpair_init : ∀ x ∈ outPairs, x ∈ R → pair x ∈ B := fun x hx hxR => by
    exfalso
    rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    · have haNotD : a ∉ D := (Finset.mem_filter.mp ha).2
      exact haNotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_hit a (Or.inl hxR)⟩)
    · have haNotD : a ∉ D := (Finset.mem_filter.mp ha).2
      exact haNotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_hit a (Or.inr hxR)⟩)
  obtain ⟨Rf, Bf, rf, bf, _, hBBf, _, _, _, hdisjRfBf, _, _, _, hdisjrfbf, hcovN,
    hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
    strategy_steal_pairing ι _ _ outPairs pair hout_sub hout_disj hpair_mem hpair_inv hpair_ne
      (boardEdges (n + 3) \ (R ∪ B)).card fuelM fuelN R B r b rfl hfuelM hfuelN
      hR hB hdisjRB hr hb hdisjrb hr_sub hR_sub hB_sub hpair_init hWM hWN
  have hDavoid : ∀ a : Fin n, a ∉ D → ¬ (s(v1, ι a) ∈ Rf ∧ s(v2, ι a) ∈ Rf) := by
    intro a haD ⟨h1R, h2R⟩
    have hout : s(v1, ι a) ∈ outPairs :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩, rfl⟩)
    have hp := hpair_f s(v1, ι a) hout h1R
    dsimp only [pair] at hp
    rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)] at hp
    exact Finset.disjoint_left.mp hdisjRfBf h2R hp
  exact clique_add_three_finish hn huv1 huv2 hv12 ι hιu hι1 hι2 hsurj
    hdisjRfBf hdisjrfbf hcovN hrf_sub hRf_sub (hBBf hu1B) (hBBf hu2B) hDcard hDavoid hwM hwN

lemma phase1_until_touch {n : ℕ} (hn : 10 ≤ n)
    {x y z : Fin (n + 3)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ι : Fin n ↪ Fin (n + 3))
    (hιx : ∀ a, ι a ≠ x) (hιy : ∀ a, ι a ≠ y) (hιz : ∀ a, ι a ≠ z)
    (hsurj : ∀ w : Fin (n + 3), w ≠ x → w ≠ y → w ≠ z → ∃ a, ι a = w)
    {b0 : Fin n} {eR2 : Sym2 (Fin (n + 3))}
    (heR1_eq : ∀ a : Fin n, s(y, ι a) ≠ s(x, ι b0) ∧ s(z, ι a) ≠ s(x, ι b0)) :
    ∀ k : ℕ,
      ∀ (fuelM fuelN : ℕ)
        (R B : Finset (Sym2 (Fin (n + 3))))
        (r b : Finset (Sym2 (Fin n))),
        (boardEdges (n + 3) \ (R ∪ B)).card = k →
        k ≤ fuelM →
        (boardEdges n \ (r ∪ b)).card ≤ fuelN →
        R ⊆ boardEdges (n + 3) → B ⊆ boardEdges (n + 3) → Disjoint R B →
        r ⊆ boardEdges n → b ⊆ boardEdges n → Disjoint r b →
        r ⊆ restrictEdges ι B →
        restrictEdges ι R ⊆ b →
        (boardEdges n \ (r ∪ b) ≠ ∅ → restrictEdges ι B ⊆ r) →
        s(x, y) ∈ B →
        s(x, z) ∉ R ∪ B →
        s(y, z) ∉ R ∪ B →
        (∀ e ∈ R, (∃ e' ∈ boardEdges n, e'.map ι = e) ∨ e = s(x, ι b0) ∨ e = eR2) →
        FirstWins (n + 3) 1 1
          (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true R B →
        FirstWins n 1 1
          (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN false r b →
        False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuelM fuelN R B r b hk hfuelM hfuelN hR hB hdisjRB hr hb hdisjrb
      hr_sub hR_sub hB_sub hxyB hxzFree hyzFree hRform hWM hWN
    have hxz_board : s(x, z) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hxz
    have hyz_board : s(y, z) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hyz
    have hfreeM : boardEdges (n + 3) \ (R ∪ B) ≠ ∅ :=
      Finset.ne_empty_iff_nonempty.mpr ⟨s(x, z), Finset.mem_sdiff.mpr ⟨hxz_board, hxzFree⟩⟩
    obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM (hk.symm ▸ hfuelM) hWM
    have heA_board : eA ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heA).1
    have heA_notRB : eA ∉ R ∪ B := (Finset.mem_sdiff.mp heA).2
    have heA_notB : eA ∉ B := fun h => heA_notRB (Finset.mem_union_right _ h)
    set R' := insert eA R
    have hR'_board : R' ⊆ boardEdges (n + 3) := Finset.insert_subset heA_board hR
    have hdisjR'B : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨heA_notB, hdisjRB⟩
    have hk1 : (boardEdges (n + 3) \ (R' ∪ B)).card + 1 = k := by
      rw [← hk, Finset.insert_union]; exact sdiff_insert_card_eq heA
    -- Helper to enter Phase 2 by claiming s(x, z) (so u = x, v1 = y, v2 = z)
    have enter_xz : eA ≠ s(x, z) →
        ∀ (r' b' : Finset (Sym2 (Fin n))) (fuelN' : ℕ),
          (boardEdges n \ (r' ∪ b')).card ≤ fuelN' →
          r' ⊆ boardEdges n → b' ⊆ boardEdges n → Disjoint r' b' →
          r' ⊆ restrictEdges ι B →
          restrictEdges ι R' ⊆ b' →
          (boardEdges n \ (r' ∪ b') ≠ ∅ → restrictEdges ι B ⊆ r') →
          FirstWins n 1 1
            (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN' false r' b' →
          False := by
      intro hne_xz r' b' fuelN' hfuelN' hr' hb' hdisjr'b' hr'_sub hR'_sub hB'_sub hWN'
      have hxz_free1 : s(x, z) ∈ boardEdges (n + 3) \ (R' ∪ B) := by
        refine Finset.mem_sdiff.mpr ⟨hxz_board, ?_⟩
        simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hne_xz.symm, fun h => hxzFree (Finset.mem_union_left _ h)⟩,
          fun h => hxzFree (Finset.mem_union_right _ h)⟩
      obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hxz_free1 hfuelM1 hWM1
      have hB'_board : insert s(x, z) B ⊆ boardEdges (n + 3) := Finset.insert_subset hxz_board hB
      have hdisjR'B' : Disjoint R' (insert s(x, z) B) :=
        Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hxz_free1).2 (Finset.mem_union_left _ h), hdisjR'B⟩
      have hR'_hit : ∀ a : Fin n, (s(y, ι a) ∈ R' ∨ s(z, ι a) ∈ R') →
          s(y, ι a) = eR2 ∨ s(z, ι a) = eR2 ∨ s(y, ι a) = eA ∨ s(z, ι a) = eA := by
        intro a ha
        rcases ha with hyR' | hzR'
        · rcases Finset.mem_insert.mp hyR' with hEq | hInR
          · exact Or.inr (Or.inr (Or.inl hEq))
          · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
            · exact (not_map_eq_of_mem hιy (Sym2.mem_mk_left y (ι a)) hImg).elim
            · exact ((heR1_eq a).1 h1).elim
            · exact Or.inl h2
        · rcases Finset.mem_insert.mp hzR' with hEq | hInR
          · exact Or.inr (Or.inr (Or.inr hEq))
          · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
            · exact (not_map_eq_of_mem hιz (Sym2.mem_mk_left z (ι a)) hImg).elim
            · exact ((heR1_eq a).2 h1).elim
            · exact Or.inr (Or.inl h2)
      exact phase2_enter hn hxy hxz hyz ι hιx hιy hιz hsurj hfuelM2 hfuelN'
        hR'_board hB'_board hdisjR'B' hr' hb' hdisjr'b'
        (hr'_sub.trans (fun e he => by rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
        hR'_sub
        (fun hne => by
          rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x z))]
          exact hB'_sub hne)
        (Finset.mem_insert_of_mem hxyB) (Finset.mem_insert_self _ _) eR2 eA hR'_hit hWM2 hWN'
    by_cases heA_img : ∃ e ∈ boardEdges n, e.map ι = eA
    · obtain ⟨e, he_b, he_eq⟩ := heA_img
      have hne_xz : eA ≠ s(x, z) := he_eq ▸ not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)
      by_cases he_in_rb : e ∈ r ∪ b
      · rcases Finset.mem_union.mp he_in_rb with he_r | he_b_mem
        · exact (heA_notB (he_eq ▸ (mem_restrictEdges.mp (hr_sub he_r)).2)).elim
        · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
            rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
            exact Finset.insert_subset he_b_mem hR_sub
          exact enter_xz hne_xz r b fuelN hfuelN hr hb hdisjrb hr_sub hR'_sub_b hB_sub hWN
      · have he_freeN : e ∈ boardEdges n \ (r ∪ b) := Finset.mem_sdiff.mpr ⟨he_b, he_in_rb⟩
        have hfreeN : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he_freeN⟩
        have he_not_r : e ∉ r := fun h => he_in_rb (Finset.mem_union_left _ h)
        obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step he_freeN hfuelN hWN
        have hb1 : insert e b ⊆ boardEdges n := Finset.insert_subset he_b hb
        have hdisjrb1 : Disjoint r (insert e b) := Finset.disjoint_insert_right.mpr ⟨he_not_r, hdisjrb⟩
        have hR'_sub_b1 : restrictEdges ι R' ⊆ insert e b := by
          rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
          exact Finset.insert_subset_insert _ hR_sub
        by_cases hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅
        · exact enter_xz hne_xz r (insert e b) (fuelN - 1) hfuelN1 hr hb1 hdisjrb1
            hr_sub hR'_sub_b1 (fun hne => (hne hfreeN1).elim) (firstWins_of_empty_turn hfreeN1 hWN1)
        · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
          have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
          have heRep_not : eRep ∉ r ∪ insert e b := (Finset.mem_sdiff.mp heRep).2
          have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
          have heRep_not_b1 : eRep ∉ insert e b := fun h => heRep_not (Finset.mem_union_right _ h)
          have heRep_freeM : eRep.map ι ∈ boardEdges (n + 3) \ (R' ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
            intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
            · exact heRep_not_b1 (hR'_sub_b1 (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩))
            · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
          obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step heRep_freeM hfuelM1 hWM1
          have hk2 : (boardEdges (n + 3) \ (R' ∪ insert (eRep.map ι) B)).card < k := by
            have := sdiff_insert_card_eq heRep_freeM; rw [Finset.union_insert]; omega
          have hdisjR'B' : Disjoint R' (insert (eRep.map ι) B) :=
            Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp heRep_freeM).2 (Finset.mem_union_left _ h), hdisjR'B⟩
          have hxzFree' : s(x, z) ∉ R' ∪ insert (eRep.map ι) B := by
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨hne_xz.symm, fun h => hxzFree (Finset.mem_union_left _ h)⟩,
              ⟨(not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)).symm, fun h => hxzFree (Finset.mem_union_right _ h)⟩⟩
          have hyzFree' : s(y, z) ∉ R' ∪ insert (eRep.map ι) B := by
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨(he_eq ▸ not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, fun h => hyzFree (Finset.mem_union_left _ h)⟩,
              ⟨(not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, fun h => hyzFree (Finset.mem_union_right _ h)⟩⟩
          have hRform' : ∀ e0 ∈ R', (∃ e' ∈ boardEdges n, e'.map ι = e0) ∨ e0 = s(x, ι b0) ∨ e0 = eR2 := by
            intro e0 he0; rcases Finset.mem_insert.mp he0 with rfl | hInR
            · exact Or.inl ⟨e, he_b, he_eq⟩
            · exact hRform e0 hInR
          exact ih _ hk2 (fuelM - 1 - 1) (fuelN - 1 - 1) R' (insert (eRep.map ι) B)
            (insert eRep r) (insert e b) rfl hfuelM2 hfuelN2
            hR'_board (Finset.insert_subset (map_mem_boardEdges ι heRep_b) hB) hdisjR'B'
            (Finset.insert_subset heRep_b hr) hb1 (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
            (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
            hR'_sub_b1
            (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
            (Finset.mem_insert_of_mem hxyB) hxzFree' hyzFree' hRform' hWM2 hWN2
    · -- Red touched outside K_n!
      have hR'_sub_b : restrictEdges ι R' ⊆ b := by
        rw [restrictEdges_insert_not_map ι (fun e he hEq => heA_img ⟨e, he, hEq⟩)]
        exact hR_sub
      by_cases hxzEq : eA = s(x, z)
      · -- Blue claims s(y, z), setting u = y, v1 = x, v2 = z!
        have hyz_free1 : s(y, z) ∈ boardEdges (n + 3) \ (R' ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨hyz_board, ?_⟩
          simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
          exact ⟨⟨by rw [hxzEq]; exact s2_ne (Or.inl hxy.symm) (Or.inl hyz), fun h => hyzFree (Finset.mem_union_left _ h)⟩,
            fun h => hyzFree (Finset.mem_union_right _ h)⟩
        obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hyz_free1 hfuelM1 hWM1
        have hB'_board : insert s(y, z) B ⊆ boardEdges (n + 3) := Finset.insert_subset hyz_board hB
        have hdisjR'B' : Disjoint R' (insert s(y, z) B) :=
          Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hyz_free1).2 (Finset.mem_union_left _ h), hdisjR'B⟩
        have hR'_hit : ∀ a : Fin n, (s(x, ι a) ∈ R' ∨ s(z, ι a) ∈ R') →
            s(x, ι a) = s(x, ι b0) ∨ s(z, ι a) = s(x, ι b0) ∨ s(x, ι a) = eR2 ∨ s(z, ι a) = eR2 := by
          intro a ha
          rcases ha with hxR' | hzR'
          · rcases Finset.mem_insert.mp hxR' with hEq | hInR
            · rw [hxzEq] at hEq; exact (s2_ne (Or.inr (hιz a)) (Or.inl hxz) hEq).elim
            · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
              · exact (not_map_eq_of_mem hιx (Sym2.mem_mk_left x (ι a)) hImg).elim
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inl h2))
          · rcases Finset.mem_insert.mp hzR' with hEq | hInR
            · rw [hxzEq] at hEq; exact (s2_ne (Or.inl hxz.symm) (Or.inr (hιx a)) hEq).elim
            · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
              · exact (not_map_eq_of_mem hιz (Sym2.mem_mk_left z (ι a)) hImg).elim
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Or.inr h2))
        exact phase2_enter hn hxy.symm hyz hxz ι hιy hιx hιz
          (fun w hwy hwx hwz => hsurj w hwx hwy hwz) hfuelM2 hfuelN
          hR'_board hB'_board hdisjR'B' hr hb hdisjrb
          (hr_sub.trans (fun e he => by rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
          hR'_sub_b
          (fun hne => by
            rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιy (Sym2.mem_mk_left y z))]
            exact hB_sub hne)
          (Finset.mem_insert_of_mem (Sym2.eq_swap ▸ hxyB)) (Finset.mem_insert_self _ _)
          s(x, ι b0) eR2 hR'_hit hWM2 hWN
      · exact enter_xz hxzEq r b fuelN hfuelN hr hb hdisjrb hr_sub hR'_sub_b hB_sub hWN

lemma not_aliceWinsClique_add_three_of_ge10 {n : ℕ} (hn : 10 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  intro h3; unfold AliceWinsClique BiasedFirstWins at h h3
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfreeM0 : boardEdges (n + 3) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 3) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 3)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
  have he1_b : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
  -- Move 1 (Red): eR1 = s(x, b)
  obtain ⟨eR1, heR1, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 h3
  have heR1_b : eR1 ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heR1).1
  induction eR1 using Sym2.ind with
  | _ x b =>
    have hxb : x ≠ b := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heR1_b; exact heR1_b
    -- Move 1 (Blue): pick y outside {x, b}, play s(x, y)
    obtain ⟨y, hy_not⟩ := exists_vertex_outside_finset ({x, b} : Finset (Fin (n + 3)))
      (by have := Finset.card_le_two (a := x) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    have hxy : x ≠ y := Ne.symm hy_not.1
    have hby : b ≠ y := Ne.symm hy_not.2
    have hxy_board : s(x, y) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hxy
    have hxy_free : s(x, y) ∈ boardEdges (n + 3) \ ({s(x, b)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hxy_board, s2_ne (Or.inr hby.symm) (Or.inl hxb)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hxy_free hfuelM1 hWM1
    -- Move 2 (Red): board still has many free edges (pick any w outside {x, y, b} for s(y, w))
    obtain ⟨w0, hw0_not⟩ := exists_vertex_outside_finset ({x, y, b} : Finset (Fin (n + 3)))
      (by have := Finset.card_insert_le x ({y, b} : Finset (Fin (n + 3)))
          have := Finset.card_le_two (a := y) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0_not
    have hfreeM2 : boardEdges (n + 3) \ ({s(x, b)} ∪ {s(x, y)}) ≠ ∅ := by
      refine Finset.ne_empty_iff_nonempty.mpr ⟨s(y, w0), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact Ne.symm hw0_not.2.1
      · simp only [Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨s2_ne (Or.inl hxy.symm) (Or.inl hby.symm), s2_ne (Or.inl hxy.symm) (Or.inr hw0_not.1)⟩
    obtain ⟨eR2, heR2, hfuelM3, hWM3⟩ := firstWins_true_step hfreeM2 hfuelM2 hWM2
    have heR2_b : eR2 ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heR2).1
    have heR2_not : eR2 ∉ ({s(x, b)} ∪ {s(x, y)} : Finset (Sym2 (Fin (n + 3)))) :=
      (Finset.mem_sdiff.mp heR2).2
    have heR2_ne_xb : eR2 ≠ s(x, b) := fun h => heR2_not (by simp [h])
    have heR2_ne_xy : eR2 ≠ s(x, y) := fun h => heR2_not (by simp [h])
    -- Choose z ∉ {x, y, b} such that eR2 ≠ s(x, z), eR2 ≠ s(y, z), and (x ∈ eR2 ∨ y ∈ eR2 ∨ z ∈ eR2)
    have hz_exists : ∃ z : Fin (n + 3),
        z ≠ x ∧ z ≠ y ∧ z ≠ b ∧ eR2 ≠ s(x, z) ∧ eR2 ≠ s(y, z) ∧ (x ∈ eR2 ∨ y ∈ eR2 ∨ z ∈ eR2) := by
      induction eR2 using Sym2.ind with
      | _ p q =>
        have hpq : p ≠ q := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heR2_b; exact heR2_b
        by_cases hpx : p = x
        · rcases hpx.symm with rfl
          obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, q} : Finset (Fin (n + 3)))
            (by have h1 := Finset.card_insert_le x ({y, b, q} : Finset (Fin (n + 3)))
                have h2 := Finset.card_insert_le y ({b, q} : Finset (Fin (n + 3)))
                have h3 := Finset.card_le_two (a := b) (b := q); omega)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inr (Ne.symm hz.2.2.2)) (Or.inl (Ne.symm hz.1)),
            s2_ne (Or.inl hxy) (Or.inl (Ne.symm hz.1)), Or.inl (Sym2.mem_mk_left _ _)⟩
        · by_cases hqx : q = x
          · rcases hqx.symm with rfl
            obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, p} : Finset (Fin (n + 3)))
              (by have h1 := Finset.card_insert_le x ({y, b, p} : Finset (Fin (n + 3)))
                  have h2 := Finset.card_insert_le y ({b, p} : Finset (Fin (n + 3)))
                  have h3 := Finset.card_le_two (a := b) (b := p); omega)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hpx) (Or.inl (Ne.symm hz.2.2.2)),
              s2_ne (Or.inr (Ne.symm hz.1)) (Or.inl (Ne.symm hz.2.2.2)), Or.inl (Sym2.mem_mk_right _ _)⟩
          · by_cases hpy : p = y
            · rcases hpy.symm with rfl
              obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, q} : Finset (Fin (n + 3)))
                (by have h1 := Finset.card_insert_le x ({y, b, q} : Finset (Fin (n + 3)))
                    have h2 := Finset.card_insert_le y ({b, q} : Finset (Fin (n + 3)))
                    have h3 := Finset.card_le_two (a := b) (b := q); omega)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hxy.symm) (Or.inl (Ne.symm hz.2.1)),
                s2_ne (Or.inr (Ne.symm hz.2.2.2)) (Or.inl (Ne.symm hz.2.1)), Or.inr (Or.inl (Sym2.mem_mk_left _ _))⟩
            · by_cases hqy : q = y
              · rcases hqy.symm with rfl
                obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, p} : Finset (Fin (n + 3)))
                  (by have h1 := Finset.card_insert_le x ({y, b, p} : Finset (Fin (n + 3)))
                      have h2 := Finset.card_insert_le y ({b, p} : Finset (Fin (n + 3)))
                      have h3 := Finset.card_le_two (a := b) (b := p); omega)
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
                exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hpx) (Or.inl (Ne.symm hz.2.2.2)),
                  s2_ne (Or.inl hpy) (Or.inl (Ne.symm hz.2.2.2)), Or.inr (Or.inl (Sym2.mem_mk_right _ _))⟩
              · -- Neither p nor q is in {x, y}; pick z = p if p ≠ b else q
                by_cases hpb : p = b
                · exact ⟨q, hqx, hqy, hpb ▸ hpq.symm, s2_ne (Or.inl hpx) (Or.inr hqx),
                    s2_ne (Or.inl hpy) (Or.inr hqy), Or.inr (Or.inr (Sym2.mem_mk_right _ _))⟩
                · exact ⟨p, hpx, hpy, hpb, s2_ne (Or.inl hpx) (Or.inr hqx),
                    s2_ne (Or.inl hpy) (Or.inr hqy), Or.inr (Or.inr (Sym2.mem_mk_left _ _))⟩
    obtain ⟨z, hzx, hzy, hzb, heR2_ne_xz, heR2_ne_yz, heR2_touch⟩ := hz_exists
    obtain ⟨ι, hιx, hιy, hιz, hsurj⟩ := exists_emb_avoiding_three (n := n) hxy hzx.symm hzy.symm
    obtain ⟨b0, hb0⟩ := hsurj b hxb.symm hby hzb.symm
    have heR2_not_img : ∀ e ∈ boardEdges n, e.map ι ≠ eR2 := fun e _ => by
      rcases heR2_touch with hx | hy | hz
      · exact not_map_eq_of_mem hιx hx
      · exact not_map_eq_of_mem hιy hy
      · exact not_map_eq_of_mem hιz hz
    have he1M_free : e1.map ι ∈ boardEdges (n + 3) \ (insert eR2 {s(x, b)} ∪ {s(x, y)}) := by
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_singleton, not_or, not_or]
      exact ⟨map_mem_boardEdges ι he1_b,
        ⟨heR2_not_img e1 he1_b, not_map_eq_of_mem hιx (Sym2.mem_mk_left x b)⟩,
        not_map_eq_of_mem hιx (Sym2.mem_mk_left x y)⟩
    obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step he1M_free hfuelM3 hWM3
    set R0 : Finset (Sym2 (Fin (n + 3))) := insert eR2 {s(x, b)}
    set B0 : Finset (Sym2 (Fin (n + 3))) := insert (e1.map ι) {s(x, y)}
    have hR0_empty : restrictEdges ι R0 = ∅ := by
      rw [restrictEdges_insert_not_map ι heR2_not_img]
      change restrictEdges ι (insert s(x, b) ∅) = ∅
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x b)),
        restrictEdges_empty]
    have hB0_eq : restrictEdges ι B0 = {e1} := by
      rw [restrictEdges_insert_map ι he1_b]
      change insert e1 (restrictEdges ι (insert s(x, y) ∅)) = {e1}
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x y)),
        restrictEdges_empty]; rfl
    have hR0_board : R0 ⊆ boardEdges (n + 3) := Finset.insert_subset heR2_b (Finset.singleton_subset_iff.mpr heR1_b)
    have hB0_board : B0 ⊆ boardEdges (n + 3) :=
      Finset.insert_subset (map_mem_boardEdges ι he1_b) (Finset.singleton_subset_iff.mpr hxy_board)
    have hdisj0 : Disjoint R0 B0 := by
      rw [Finset.disjoint_left]; intro e heR heB
      simp only [R0, B0, Finset.mem_insert, Finset.mem_singleton] at heR heB
      rcases heR with rfl | rfl <;> rcases heB with h | h
      · exact heR2_not_img e1 he1_b h.symm
      · exact heR2_ne_xy h
      · exact not_map_eq_of_mem hιx (Sym2.mem_mk_left x b) h.symm
      · exact s2_ne (Or.inr hby) (Or.inl hxy) h
    have hxzFree : s(x, z) ∉ R0 ∪ B0 := by
      simp only [R0, B0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨heR2_ne_xz.symm, s2_ne (Or.inr hzb) (Or.inl hxb)⟩,
        ⟨(not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)).symm, s2_ne (Or.inr hzy) (Or.inl hxy)⟩⟩
    have hyzFree : s(y, z) ∉ R0 ∪ B0 := by
      simp only [R0, B0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨heR2_ne_yz.symm, s2_ne (Or.inl hxy.symm) (Or.inl hby.symm)⟩,
        ⟨(not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, s2_ne (Or.inl hxy.symm) (Or.inr hzx)⟩⟩
    have hRform : ∀ e ∈ R0, (∃ e' ∈ boardEdges n, e'.map ι = e) ∨ e = s(x, ι b0) ∨ e = eR2 := by
      intro e he; simp only [R0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (by rw [hb0]))
    have heR1_eq : ∀ a : Fin n, s(y, ι a) ≠ s(x, ι b0) ∧ s(z, ι a) ≠ s(x, ι b0) := fun a =>
      ⟨s2_ne (Or.inl hxy.symm) (Or.inl (hιy b0).symm),
       s2_ne (Or.inl hzx) (Or.inl (hιz b0).symm)⟩
    exact phase1_until_touch hn hxy hzx.symm hzy.symm ι hιx hιy hιz hsurj heR1_eq
      (boardEdges (n + 3) \ (R0 ∪ B0)).card _ _ R0 B0 {e1} ∅ rfl hfuelM4 hfuelN1
      hR0_board hB0_board hdisj0 (Finset.singleton_subset_iff.mpr he1_b)
      (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by rw [hB0_eq]) (by rw [hR0_empty]) (fun _ => by rw [hB0_eq])
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxzFree hyzFree hRform hWM4 hWN1

end CliqueProof

namespace StarProof

open scoped Classical

lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

lemma s2_ne {α : Type*} {a b c d : α} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := by
  intro h; rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

lemma not_map_eq_of_mem {n m : ℕ} {ι : Fin n ↪ Fin m} {v : Fin m}
    (hv : ∀ a, ι a ≠ v) {e : Sym2 (Fin n)} {x : Sym2 (Fin m)} (hx : v ∈ x) :
    e.map ι ≠ x := by
  intro hEq
  have hv_in : v ∈ e.map ι := hEq ▸ hx
  rw [Sym2.mem_map] at hv_in
  obtain ⟨a, _, ha⟩ := hv_in
  exact hv a ha

lemma swap_sym2_invol {α : Type*} [DecidableEq α] (v1 v2 : α) (e : Sym2 α) :
    (e.map (Equiv.swap v1 v2)).map (Equiv.swap v1 v2) = e := by
  induction e using Sym2.ind with | _ a b => simp

lemma override2_inj {α : Type*} [DecidableEq α] {P : α → Prop} {a b x y : α}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hout : ∀ u, P u → u ≠ a → u ≠ b → u ≠ x ∧ u ≠ y) :
    ∀ u1 u2, P u1 → P u2 →
      (if u1 = a then x else if u1 = b then y else u1) =
      (if u2 = a then x else if u2 = b then y else u2) → u1 = u2 := by
  intro u1 u2 h1 h2 hEq
  by_cases h1a : u1 = a <;> by_cases h1b : u1 = b <;>
    by_cases h2a : u2 = a <;> by_cases h2b : u2 = b
  all_goals try exact (hab (h1a.symm.trans h1b)).elim
  all_goals try exact (hab (h2a.symm.trans h2b)).elim
  all_goals simp only [h1a, h1b, h2a, h2b, hab.symm, ↓reduceIte] at hEq
  · exact h1a.trans h2a.symm
  · exact (hxy hEq).elim
  · exact ((hout u2 h2 h2a h2b).1 hEq.symm).elim
  · exact (hxy hEq.symm).elim
  · exact h1b.trans h2b.symm
  · exact ((hout u2 h2 h2a h2b).2 hEq.symm).elim
  · exact ((hout u1 h1 h1a h1b).1 hEq).elim
  · exact ((hout u1 h1 h1a h1b).2 hEq).elim
  · exact hEq

lemma mem_boardEdges_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ boardEdges n ↔ ¬ e.IsDiag := by
  simp [boardEdges]

lemma map_mem_boardEdges {n m : ℕ} (ι : Fin n ↪ Fin m) {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n) : e.map ι ∈ boardEdges m := by
  rw [mem_boardEdges_iff] at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [sym2_map_mk, Sym2.mk_isDiag_iff]
    rw [Sym2.mk_isDiag_iff] at he
    exact fun h => he (ι.injective h)

def restrictEdges {n m : ℕ} (ι : Fin n ↪ Fin m) (s : Finset (Sym2 (Fin m))) :
    Finset (Sym2 (Fin n)) :=
  (boardEdges n).filter fun e => e.map ι ∈ s

lemma mem_restrictEdges {n m : ℕ} {ι : Fin n ↪ Fin m} {s : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin n)} :
    e ∈ restrictEdges ι s ↔ e ∈ boardEdges n ∧ e.map ι ∈ s := by
  simp [restrictEdges]

lemma restrictEdges_empty {n m : ℕ} (ι : Fin n ↪ Fin m) :
    restrictEdges ι ∅ = ∅ := by
  ext e; simp [restrictEdges]

lemma restrictEdges_insert_map {n m : ℕ} (ι : Fin n ↪ Fin m)
    {s : Finset (Sym2 (Fin m))} {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    restrictEdges ι (insert (e.map ι) s) = insert e (restrictEdges ι s) := by
  ext x; simp only [mem_restrictEdges, Finset.mem_insert]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact Or.inl (Sym2.map.injective ι.injective h)
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨hx, Or.inr h⟩

lemma restrictEdges_insert_not_map {n m : ℕ} (ι : Fin n ↪ Fin m)
    {s : Finset (Sym2 (Fin m))} {x : Sym2 (Fin m)}
    (hx : ∀ e ∈ boardEdges n, e.map ι ≠ x) :
    restrictEdges ι (insert x s) = restrictEdges ι s := by
  ext e; simp only [mem_restrictEdges, Finset.mem_insert]
  constructor
  · rintro ⟨he, h | h⟩
    · exact (hx e he h).elim
    · exact ⟨he, h⟩
  · rintro ⟨he, h⟩; exact ⟨he, Or.inr h⟩

lemma exists_singleton_move {n : ℕ} {free S : Finset (Sym2 (Fin n))}
    (hS_sub : S ⊆ free) (hS_card : S.card = min 1 free.card) (hfree : free ≠ ∅) :
    ∃ e ∈ free, S = {e} := by
  have hpos : 0 < free.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hfree)
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact ⟨e, hS_sub (Finset.mem_singleton_self e), rfl⟩

lemma singleton_card_eq_min {n : ℕ} {free : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ free) :
    ({e} : Finset (Sym2 (Fin n))).card = min 1 free.card := by
  have hpos : 0 < free.card := Finset.card_pos.mpr ⟨e, he⟩
  simp only [Finset.card_singleton]; omega

lemma sdiff_insert_card_eq {α : Type*} [DecidableEq α] {U A : Finset α} {x : α}
    (hx : x ∈ U \ A) :
    (U \ insert x A).card + 1 = (U \ A).card := by
  have hEq : U \ A = insert x (U \ insert x A) := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · intro ⟨hyU, hyA⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyU, fun h => h.elim hyx hyA⟩
    · rintro (rfl | ⟨hyU, hy⟩)
      · exact Finset.mem_sdiff.mp hx
      · exact ⟨hyU, fun h => hy (Or.inr h)⟩
  have hnot : x ∉ U \ insert x A := by simp
  rw [hEq, Finset.card_insert_of_notMem hnot]

lemma firstWins_base_of_empty {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {turn : Bool} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) = ∅) (hW : FirstWins n 1 1 win fuel turn r b) :
    win r b := by
  cases fuel with
  | zero => exact hW
  | succ f => simp only [FirstWins, hfree, ↓reduceIte] at hW; exact hW

lemma firstWins_of_empty_turn {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {t1 t2 : Bool} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) = ∅) (hW : FirstWins n 1 1 win fuel t1 r b) :
    FirstWins n 1 1 win fuel t2 r b := by
  have hw := firstWins_base_of_empty hfree hW
  cases fuel with
  | zero => exact hw
  | succ f => simp only [FirstWins, hfree, ↓reduceIte]; exact hw

lemma firstWins_true_step {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {r b : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (r ∪ b) ≠ ∅)
    (hfuel : (boardEdges n \ (r ∪ b)).card ≤ fuel)
    (hW : FirstWins n 1 1 win fuel true r b) :
    ∃ e ∈ boardEdges n \ (r ∪ b),
      (boardEdges n \ (insert e r ∪ b)).card ≤ fuel - 1 ∧
      FirstWins n 1 1 win (fuel - 1) false (insert e r) b := by
  have hpos : 0 < (boardEdges n \ (r ∪ b)).card :=
    Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hfree)
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [FirstWins, hfree, ↓reduceIte] at hW
    obtain ⟨S, hS_sub, hS_card, hW'⟩ := hW
    obtain ⟨e, he, rfl⟩ := exists_singleton_move hS_sub hS_card hfree
    have hr_eq : r ∪ {e} = insert e r := by ext x; simp
    rw [hr_eq] at hW'
    have hcard : (boardEdges n \ (insert e r ∪ b)).card + 1 = (boardEdges n \ (r ∪ b)).card := by
      rw [Finset.insert_union]; exact sdiff_insert_card_eq he
    exact ⟨e, he, by omega, hW'⟩

lemma firstWins_false_step {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {r b : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n \ (r ∪ b))
    (hfuel : (boardEdges n \ (r ∪ b)).card ≤ fuel)
    (hW : FirstWins n 1 1 win fuel false r b) :
    (boardEdges n \ (r ∪ insert e b)).card ≤ fuel - 1 ∧
    FirstWins n 1 1 win (fuel - 1) true r (insert e b) := by
  have hfree : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he⟩
  have hpos : 0 < (boardEdges n \ (r ∪ b)).card := Finset.card_pos.mpr ⟨e, he⟩
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [FirstWins, hfree, ↓reduceIte] at hW
    have hW' := hW {e} (Finset.singleton_subset_iff.mpr he) (singleton_card_eq_min he)
    have hb_eq : b ∪ {e} = insert e b := by ext x; simp
    rw [hb_eq] at hW'
    have hcard : (boardEdges n \ (r ∪ insert e b)).card + 1 = (boardEdges n \ (r ∪ b)).card := by
      rw [Finset.union_insert]; exact sdiff_insert_card_eq he
    exact ⟨by omega, hW'⟩

/-! ### Core Strategy-Stealing + Outside-Pairing Induction -/

lemma strategy_steal_pairing {n m : ℕ}
    (ι : Fin n ↪ Fin m)
    (winM : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop)
    (winN : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (outPairs : Finset (Sym2 (Fin m)))
    (pair : Sym2 (Fin m) → Sym2 (Fin m))
    (hout_sub : outPairs ⊆ boardEdges m)
    (hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs)
    (hpair_mem : ∀ x ∈ outPairs, pair x ∈ outPairs)
    (hpair_inv : ∀ x ∈ outPairs, pair (pair x) = x)
    (hpair_ne : ∀ x ∈ outPairs, pair x ≠ x) :
    ∀ k : ℕ,
      ∀ (fuelM fuelN : ℕ)
        (R B : Finset (Sym2 (Fin m)))
        (r b : Finset (Sym2 (Fin n))),
        (boardEdges m \ (R ∪ B)).card = k →
        k ≤ fuelM →
        (boardEdges n \ (r ∪ b)).card ≤ fuelN →
        R ⊆ boardEdges m → B ⊆ boardEdges m → Disjoint R B →
        r ⊆ boardEdges n → b ⊆ boardEdges n → Disjoint r b →
        r.card ≤ b.card + 1 →
        r ⊆ restrictEdges ι B →
        restrictEdges ι R ⊆ b →
        (boardEdges n \ (r ∪ b) ≠ ∅ → restrictEdges ι B ⊆ r) →
        (∀ x ∈ outPairs, x ∈ R → pair x ∈ B) →
        FirstWins m 1 1 winM fuelM true R B →
        FirstWins n 1 1 winN fuelN false r b →
        ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
          R ⊆ Rf ∧ B ⊆ Bf ∧
          Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
          Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
          rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧
          Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
          rf.card ≤ bf.card + 1 ∧
          rf ⊆ restrictEdges ι Bf ∧
          restrictEdges ι Rf ⊆ bf ∧
          (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧
          winM Rf Bf ∧ winN rf bf := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuelM fuelN R B r b hk hfuelM hfuelN hR hB hdisjRB hr hb hdisjrb hcard_rb
      hr_sub hR_sub hB_sub hpair_inv_RB hWM hWN
    have hfreeN_of_empty : ∀ (R1 B1 : Finset (Sym2 (Fin m))) (r1 b1 : Finset (Sym2 (Fin n))),
        boardEdges m \ (R1 ∪ B1) = ∅ →
        restrictEdges ι R1 ⊆ b1 →
        (boardEdges n \ (r1 ∪ b1) ≠ ∅ → restrictEdges ι B1 ⊆ r1) →
        boardEdges n \ (r1 ∪ b1) = ∅ := by
      intro R1 B1 r1 b1 hEm hR1b1 hB1r1
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have he_board : e ∈ boardEdges n := (Finset.mem_sdiff.mp he).1
      have he_not : e ∉ r1 ∪ b1 := (Finset.mem_sdiff.mp he).2
      have hm_in : e.map ι ∈ R1 ∪ B1 := by
        by_contra hnot
        have : e.map ι ∈ boardEdges m \ (R1 ∪ B1) :=
          Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι he_board, hnot⟩
        rw [hEm] at this; exact Finset.notMem_empty _ this
      rcases Finset.mem_union.mp hm_in with hR1 | hB1
      · exact he_not (Finset.mem_union_right _ (hR1b1 (mem_restrictEdges.mpr ⟨he_board, hR1⟩)))
      · exact he_not (Finset.mem_union_left _ (hB1r1 hne (mem_restrictEdges.mpr ⟨he_board, hB1⟩)))
    by_cases hfreeM : boardEdges m \ (R ∪ B) = ∅
    · have hfreeN : boardEdges n \ (r ∪ b) = ∅ := hfreeN_of_empty R B r b hfreeM hR_sub hB_sub
      exact ⟨R, B, r, b, Finset.Subset.refl _, Finset.Subset.refl _, hR, hB, hdisjRB,
        Finset.sdiff_eq_empty_iff_subset.mp hfreeM, hr, hb, hdisjrb,
        Finset.sdiff_eq_empty_iff_subset.mp hfreeN, hcard_rb, hr_sub, hR_sub, hpair_inv_RB,
        firstWins_base_of_empty hfreeM hWM, firstWins_base_of_empty hfreeN hWN⟩
    · obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM (hk.symm ▸ hfuelM) hWM
      have heA_board : eA ∈ boardEdges m := (Finset.mem_sdiff.mp heA).1
      have heA_notRB : eA ∉ R ∪ B := (Finset.mem_sdiff.mp heA).2
      have heA_notR : eA ∉ R := fun h => heA_notRB (Finset.mem_union_left _ h)
      have heA_notB : eA ∉ B := fun h => heA_notRB (Finset.mem_union_right _ h)
      set R' := insert eA R
      have hR'_board : R' ⊆ boardEdges m := Finset.insert_subset heA_board hR
      have hdisjR'B : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨heA_notB, hdisjRB⟩
      have hk1 : (boardEdges m \ (R' ∪ B)).card + 1 = k := by
        rw [← hk, Finset.insert_union]; exact sdiff_insert_card_eq heA
      have hstep_B : ∀ (eB : Sym2 (Fin m)) (r' b' : Finset (Sym2 (Fin n))) (fuelN' : ℕ),
          eB ∈ boardEdges m \ (R' ∪ B) →
          (boardEdges n \ (r' ∪ b')).card ≤ fuelN' →
          r' ⊆ boardEdges n → b' ⊆ boardEdges n → Disjoint r' b' →
          r'.card ≤ b'.card + 1 →
          r' ⊆ restrictEdges ι (insert eB B) →
          restrictEdges ι R' ⊆ b' →
          (boardEdges n \ (r' ∪ b') ≠ ∅ → restrictEdges ι (insert eB B) ⊆ r') →
          (∀ x ∈ outPairs, x ∈ R' → pair x ∈ insert eB B) →
          FirstWins n 1 1 winN fuelN' false r' b' →
          ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
            R ⊆ Rf ∧ B ⊆ Bf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
            Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
            rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧ Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
            rf.card ≤ bf.card + 1 ∧ rf ⊆ restrictEdges ι Bf ∧ restrictEdges ι Rf ⊆ bf ∧
            (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf ∧ winN rf bf := by
        intro eB r' b' fuelN' heB hfuelN' hr' hb' hdisjr'b' hcard' hr'_sub hR'_sub hB'_sub hpair' hWN'
        obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step heB hfuelM1 hWM1
        have heB_board : eB ∈ boardEdges m := (Finset.mem_sdiff.mp heB).1
        have heB_notR'B : eB ∉ R' ∪ B := (Finset.mem_sdiff.mp heB).2
        have hB'_board : insert eB B ⊆ boardEdges m := Finset.insert_subset heB_board hB
        have hdisjR'B' : Disjoint R' (insert eB B) :=
          Finset.disjoint_insert_right.mpr ⟨fun h => heB_notR'B (Finset.mem_union_left _ h), hdisjR'B⟩
        have hk2 : (boardEdges m \ (R' ∪ insert eB B)).card < k := by
          have := sdiff_insert_card_eq heB; rw [Finset.union_insert]; omega
        obtain ⟨Rf, Bf, rf, bf, hR'Rf, hB'Bf, hRf_b, hBf_b, hdisjRfBf, hcovM,
          hrf_b, hbf_b, hdisjrfbf, hcovN, hcard_f, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
          ih _ hk2 (fuelM - 1 - 1) fuelN' R' (insert eB B) r' b' rfl hfuelM2 hfuelN'
            hR'_board hB'_board hdisjR'B' hr' hb' hdisjr'b' hcard' hr'_sub hR'_sub hB'_sub
            hpair' hWM2 hWN'
        exact ⟨Rf, Bf, rf, bf, (Finset.subset_insert _ _).trans hR'Rf,
          (Finset.subset_insert _ _).trans hB'Bf, hRf_b, hBf_b, hdisjRfBf, hcovM,
          hrf_b, hbf_b, hdisjrfbf, hcovN, hcard_f, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩
      have hfree_move :
          (∀ x ∈ outPairs, x ∈ R' → pair x ∈ B) →
          restrictEdges ι R' ⊆ b →
          ∃ (Rf Bf : Finset (Sym2 (Fin m))) (rf bf : Finset (Sym2 (Fin n))),
            R ⊆ Rf ∧ B ⊆ Bf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
            Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
            rf ⊆ boardEdges n ∧ bf ⊆ boardEdges n ∧ Disjoint rf bf ∧ boardEdges n ⊆ rf ∪ bf ∧
            rf.card ≤ bf.card + 1 ∧ rf ⊆ restrictEdges ι Bf ∧ restrictEdges ι Rf ⊆ bf ∧
            (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf ∧ winN rf bf := by
        intro hpairR' hR'_sub_b
        by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
        · have hfreeN : boardEdges n \ (r ∪ b) = ∅ :=
            hfreeN_of_empty R' B r b hfreeM1 hR'_sub_b hB_sub
          exact ⟨R', B, r, b, Finset.subset_insert _ _, Finset.Subset.refl _, hR'_board, hB,
            hdisjR'B, Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hr, hb, hdisjrb,
            Finset.sdiff_eq_empty_iff_subset.mp hfreeN, hcard_rb, hr_sub, hR'_sub_b, hpairR',
            firstWins_base_of_empty hfreeM1 hWM1, firstWins_base_of_empty hfreeN hWN⟩
        · by_cases hfreeN : boardEdges n \ (r ∪ b) = ∅
          · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
            exact hstep_B eB r b fuelN heB hfuelN hr hb hdisjrb hcard_rb
              (hr_sub.trans (fun e he => by
                rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
              hR'_sub_b (fun hne => (hne hfreeN).elim)
              (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN
          · obtain ⟨eSim, heSim⟩ := Finset.ne_empty_iff_nonempty.mp hfreeN
            have heSim_b : eSim ∈ boardEdges n := (Finset.mem_sdiff.mp heSim).1
            have heSim_not : eSim ∉ r ∪ b := (Finset.mem_sdiff.mp heSim).2
            have heSim_not_r : eSim ∉ r := fun h => heSim_not (Finset.mem_union_left _ h)
            have heSim_not_b : eSim ∉ b := fun h => heSim_not (Finset.mem_union_right _ h)
            obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step heSim hfuelN hWN
            have hb1 : insert eSim b ⊆ boardEdges n := Finset.insert_subset heSim_b hb
            have hdisjrb1 : Disjoint r (insert eSim b) :=
              Finset.disjoint_insert_right.mpr ⟨heSim_not_r, hdisjrb⟩
            by_cases hfreeN1 : boardEdges n \ (r ∪ insert eSim b) = ∅
            · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
              exact hstep_B eB r (insert eSim b) (fuelN - 1) heB hfuelN1 hr hb1 hdisjrb1
                (by rw [Finset.card_insert_of_notMem heSim_not_b]; omega)
                (hr_sub.trans (fun e he => by
                  rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
                (hR'_sub_b.trans (Finset.subset_insert _ _))
                (fun hne => (hne hfreeN1).elim)
                (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))
                (firstWins_of_empty_turn hfreeN1 hWN1)
            · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
              have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
              have heRep_not : eRep ∉ r ∪ insert eSim b := (Finset.mem_sdiff.mp heRep).2
              have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
              have heRep_not_b1 : eRep ∉ insert eSim b := fun h => heRep_not (Finset.mem_union_right _ h)
              have heRep_freeM : eRep.map ι ∈ boardEdges m \ (R' ∪ B) := by
                refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
                intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
                · exact heRep_not_b1 (Finset.mem_insert_of_mem (hR'_sub_b (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩)))
                · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
              exact hstep_B (eRep.map ι) (insert eRep r) (insert eSim b) (fuelN - 1 - 1)
                heRep_freeM hfuelN2 (Finset.insert_subset heRep_b hr) hb1
                (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
                (by rw [Finset.card_insert_of_notMem heRep_not_r, Finset.card_insert_of_notMem heSim_not_b]; omega)
                (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
                (hR'_sub_b.trans (Finset.subset_insert _ _))
                (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
                (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN2
      by_cases heA_out : eA ∈ outPairs
      · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
          rw [restrictEdges_insert_not_map ι (fun e he hEq => hout_disj e he (hEq ▸ heA_out))]
          exact hR_sub
        have hpeA_out : pair eA ∈ outPairs := hpair_mem eA heA_out
        by_cases hpeA_B : pair eA ∈ B
        · exact hfree_move (fun x hx hxR' => by
            rcases Finset.mem_insert.mp hxR' with rfl | hxR
            · exact hpeA_B
            · exact hpair_inv_RB x hx hxR) hR'_sub_b
        · have hpeA_notR : pair eA ∉ R := fun h => heA_notB (hpair_inv eA heA_out ▸ hpair_inv_RB _ hpeA_out h)
          have hpeA_freeM : pair eA ∈ boardEdges m \ (R' ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨hout_sub hpeA_out, ?_⟩
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨hpair_ne eA heA_out, hpeA_notR⟩, hpeA_B⟩
          exact hstep_B (pair eA) r b fuelN hpeA_freeM hfuelN hr hb hdisjrb hcard_rb
            (hr_sub.trans (fun e he => by
              rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
            hR'_sub_b
            (fun hne => by
              rw [restrictEdges_insert_not_map ι (fun e he hEq => hout_disj e he (hEq ▸ hpeA_out))]
              exact hB_sub hne)
            (fun x hx hxR' => by
              rcases Finset.mem_insert.mp hxR' with rfl | hxR
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hpair_inv_RB x hx hxR)) hWN
      · have hpairR' : ∀ x ∈ outPairs, x ∈ R' → pair x ∈ B := by
          intro x hx hxR'
          rcases Finset.mem_insert.mp hxR' with rfl | hxR
          · exact (heA_out hx).elim
          · exact hpair_inv_RB x hx hxR
        by_cases heA_img : ∃ e ∈ boardEdges n, e.map ι = eA
        · obtain ⟨e, he_b, he_eq⟩ := heA_img
          by_cases he_in_rb : e ∈ r ∪ b
          · rcases Finset.mem_union.mp he_in_rb with he_r | he_b_mem
            · exact (heA_notB (he_eq ▸ (mem_restrictEdges.mp (hr_sub he_r)).2)).elim
            · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
                rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
                exact Finset.insert_subset he_b_mem hR_sub
              exact hfree_move hpairR' hR'_sub_b
          · have he_freeN : e ∈ boardEdges n \ (r ∪ b) := Finset.mem_sdiff.mpr ⟨he_b, he_in_rb⟩
            have hfreeN : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he_freeN⟩
            have he_not_r : e ∉ r := fun h => he_in_rb (Finset.mem_union_left _ h)
            have he_not_b : e ∉ b := fun h => he_in_rb (Finset.mem_union_right _ h)
            obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step he_freeN hfuelN hWN
            have hb1 : insert e b ⊆ boardEdges n := Finset.insert_subset he_b hb
            have hdisjrb1 : Disjoint r (insert e b) := Finset.disjoint_insert_right.mpr ⟨he_not_r, hdisjrb⟩
            have hR'_sub_b1 : restrictEdges ι R' ⊆ insert e b := by
              rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
              exact Finset.insert_subset_insert _ hR_sub
            by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
            · have hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅ :=
                hfreeN_of_empty R' B r (insert e b) hfreeM1 hR'_sub_b1 (fun _ => hB_sub hfreeN)
              exact ⟨R', B, r, insert e b, Finset.subset_insert _ _, Finset.Subset.refl _, hR'_board, hB,
                hdisjR'B, Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hr, hb1, hdisjrb1,
                Finset.sdiff_eq_empty_iff_subset.mp hfreeN1,
                by rw [Finset.card_insert_of_notMem he_not_b]; omega,
                hr_sub, hR'_sub_b1, hpairR',
                firstWins_base_of_empty hfreeM1 hWM1, firstWins_base_of_empty hfreeN1 hWN1⟩
            · by_cases hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅
              · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
                exact hstep_B eB r (insert e b) (fuelN - 1) heB hfuelN1 hr hb1 hdisjrb1
                  (by rw [Finset.card_insert_of_notMem he_not_b]; omega)
                  (hr_sub.trans (fun x hx => by
                    rw [mem_restrictEdges] at hx ⊢; exact ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩))
                  hR'_sub_b1 (fun hne => (hne hfreeN1).elim)
                  (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))
                  (firstWins_of_empty_turn hfreeN1 hWN1)
              · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
                have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
                have heRep_not : eRep ∉ r ∪ insert e b := (Finset.mem_sdiff.mp heRep).2
                have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
                have heRep_not_b1 : eRep ∉ insert e b := fun h => heRep_not (Finset.mem_union_right _ h)
                have heRep_freeM : eRep.map ι ∈ boardEdges m \ (R' ∪ B) := by
                  refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
                  intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
                  · exact heRep_not_b1 (hR'_sub_b1 (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩))
                  · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
                exact hstep_B (eRep.map ι) (insert eRep r) (insert e b) (fuelN - 1 - 1)
                  heRep_freeM hfuelN2 (Finset.insert_subset heRep_b hr) hb1
                  (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
                  (by rw [Finset.card_insert_of_notMem heRep_not_r, Finset.card_insert_of_notMem he_not_b]; omega)
                  (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
                  hR'_sub_b1
                  (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
                  (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR')) hWN2
        · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
            rw [restrictEdges_insert_not_map ι (fun e he hEq => heA_img ⟨e, he, hEq⟩)]
            exact hR_sub
          exact hfree_move hpairR' hR'_sub_b

/-! ### Graph Degree & Handshaking Lemmas -/

lemma neighborFinset_graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) (v : Fin n) :
    (graphOf s).neighborFinset v = Finset.univ.filter fun u : Fin n => s(v, u) ∈ s ∧ v ≠ u := by
  ext u; simp [graphOf, SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]

lemma degree_graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) (v : Fin n) :
    (graphOf s).degree v = (Finset.univ.filter fun u : Fin n => s(v, u) ∈ s ∧ v ≠ u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_graphOf]

lemma degree_graphOf_mono {n : ℕ} {s t : Finset (Sym2 (Fin n))} (h : s ⊆ t) (v : Fin n) :
    (graphOf s).degree v ≤ (graphOf t).degree v := by
  rw [degree_graphOf, degree_graphOf]
  exact Finset.card_le_card fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨h hu.1, hu.2⟩

lemma maxDegree_graphOf_mono {n : ℕ} (hn : 0 < n) {s t : Finset (Sym2 (Fin n))}
    (h : s ⊆ t) : (graphOf s).maxDegree ≤ (graphOf t).maxDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := (graphOf s).exists_maximal_degree_vertex
  rw [hv]
  exact (degree_graphOf_mono h v).trans ((graphOf t).degree_le_maxDegree v)

lemma degree_restrict_le {n m : ℕ} (ι : Fin n ↪ Fin m) (B : Finset (Sym2 (Fin m)))
    (a : Fin n) : (graphOf (restrictEdges ι B)).degree a ≤ (graphOf B).degree (ι a) := by
  rw [degree_graphOf, degree_graphOf]
  set S := Finset.univ.filter fun b : Fin n => s(a, b) ∈ restrictEdges ι B ∧ a ≠ b
  set T := Finset.univ.filter fun u : Fin m => s(ι a, u) ∈ B ∧ ι a ≠ u
  have hsub : S.map ι ⊆ T := by
    intro u hu; rw [Finset.mem_map] at hu; obtain ⟨b, hb, rfl⟩ := hu
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, mem_restrictEdges,
      sym2_map_mk] at hb ⊢
    exact ⟨hb.1.2, fun h => hb.2 (ι.injective h)⟩
  simpa using Finset.card_le_card hsub

lemma maxDegree_restrict_le {n m : ℕ} (hn : 0 < n) (ι : Fin n ↪ Fin m)
    (B : Finset (Sym2 (Fin m))) :
    (graphOf (restrictEdges ι B)).maxDegree ≤ (graphOf B).maxDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := (graphOf (restrictEdges ι B)).exists_maximal_degree_vertex
  rw [ha]
  exact (degree_restrict_le ι B a).trans ((graphOf B).degree_le_maxDegree (ι a))

lemma sum_degree_graphOf {n : ℕ} {s : Finset (Sym2 (Fin n))} (hs : s ⊆ boardEdges n) :
    ∑ v : Fin n, (graphOf s).degree v = 2 * s.card := by
  induction s using Finset.induction_on with
  | empty => simp [degree_graphOf]
  | @insert e s he_not ih =>
    have he_b : e ∈ boardEdges n := hs (Finset.mem_insert_self _ _)
    have hs' : s ⊆ boardEdges n := (Finset.subset_insert _ _).trans hs
    rw [Finset.card_insert_of_notMem he_not, Nat.mul_succ, ← ih hs']
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he_b; exact he_b
      have hdeg : ∀ v : Fin n, (graphOf (insert s(a, b) s)).degree v =
          (graphOf s).degree v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        intro v; rw [degree_graphOf, degree_graphOf]
        set S0 := Finset.univ.filter fun u : Fin n => s(v, u) ∈ s ∧ v ≠ u
        set S1 := Finset.univ.filter fun u : Fin n => s(v, u) ∈ insert s(a, b) s ∧ v ≠ u
        by_cases hva : v = a
        · subst hva
          have hEq : S1 = insert b S0 := by
            ext u; simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert]
            constructor
            · rintro ⟨h | h, hne⟩
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
                · exact Or.inl rfl
                · exact (hab h1).elim
              · exact Or.inr ⟨h, hne⟩
            · rintro (rfl | ⟨h, hne⟩)
              · exact ⟨Or.inl rfl, hab⟩
              · exact ⟨Or.inr h, hne⟩
          have hb_not : b ∉ S0 := fun h =>
            he_not (Finset.mem_filter.mp h).2.1
          rw [hEq, Finset.card_insert_of_notMem hb_not]; simp only [hab, ↓reduceIte]
        · by_cases hvb : v = b
          · subst hvb
            have hEq : S1 = insert a S0 := by
              ext u; simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · rintro ⟨h | h, hne⟩
                · rw [Sym2.eq_iff] at h
                  rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                  · exact (hab h1.symm).elim
                  · exact Or.inl rfl
                · exact Or.inr ⟨h, hne⟩
              · rintro (rfl | ⟨h, hne⟩)
                · exact ⟨Or.inl Sym2.eq_swap, hab.symm⟩
                · exact ⟨Or.inr h, hne⟩
            have ha_not : a ∉ S0 := fun h => by
              have := (Finset.mem_filter.mp h).2.1; rw [Sym2.eq_swap] at this; exact he_not this
            rw [hEq, Finset.card_insert_of_notMem ha_not]; simp only [hva, ↓reduceIte, add_zero]
          · have hEq : S1 = S0 := by
              ext u; simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · rintro ⟨h | h, hne⟩
                · rw [Sym2.eq_iff] at h
                  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact (hva rfl).elim
                  · exact (hvb rfl).elim
                · exact ⟨h, hne⟩
              · rintro ⟨h, hne⟩; exact ⟨Or.inr h, hne⟩
            rw [hEq]; simp only [hva, hvb, ↓reduceIte, add_zero]
      have hsum : ∑ v : Fin n, (graphOf (insert s(a, b) s)).degree v =
          (∑ v : Fin n, (graphOf s).degree v) +
          (∑ v : Fin n, if v = a then 1 else 0) +
          (∑ v : Fin n, if v = b then 1 else 0) := by
        simp_rw [hdeg, Finset.sum_add_distrib]
      rw [hsum]; simp

lemma two_mul_card_boardEdges (n : ℕ) : 2 * (boardEdges n).card = n * (n - 1) := by
  have h := sum_degree_graphOf (Finset.Subset.refl (boardEdges n))
  have hdeg : ∀ v : Fin n, (graphOf (boardEdges n)).degree v = n - 1 := by
    intro v; rw [degree_graphOf]
    have hEq : (Finset.univ.filter fun u : Fin n => s(v, u) ∈ boardEdges n ∧ v ≠ u) =
        Finset.univ.erase v := by
      ext u; simp [Sym2.mk_isDiag_iff, ne_comm]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  simp_rw [hdeg] at h; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h.symm

lemma degree_add_compl {n : ℕ} {rf bf : Finset (Sym2 (Fin n))}
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf) (v : Fin n) :
    (graphOf rf).degree v + (graphOf bf).degree v = n - 1 := by
  rw [degree_graphOf, degree_graphOf]
  set Sr := Finset.univ.filter fun u : Fin n => s(v, u) ∈ rf ∧ v ≠ u
  set Sb := Finset.univ.filter fun u : Fin n => s(v, u) ∈ bf ∧ v ≠ u
  have hdisjS : Disjoint Sr Sb := by
    rw [Finset.disjoint_left]; intro u hur hub
    simp only [Sr, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hur hub
    exact Finset.disjoint_left.mp hdisj hur.1 hub.1
  have hunion : Sr ∪ Sb = Finset.univ.erase v := by
    ext u
    simp only [Sr, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne.symm
    · intro hne
      have hb_mem : s(v, u) ∈ boardEdges n := by
        rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hne.symm
      rcases Finset.mem_union.mp (hcov hb_mem) with h1 | h2
      · exact Or.inl ⟨h1, hne.symm⟩
      · exact Or.inr ⟨h2, hne.symm⟩
  rw [← Finset.card_union_of_disjoint hdisjS, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma maxDegree_bf_ge_half {n : ℕ} (hn : 3 ≤ n)
    {rf bf : Finset (Sym2 (Fin n))}
    (hr : rf ⊆ boardEdges n) (hb : bf ⊆ boardEdges n)
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf)
    (hcard : rf.card ≤ bf.card + 1) :
    n / 2 ≤ (graphOf bf).maxDegree := by
  have hunion : rf ∪ bf = boardEdges n := Finset.Subset.antisymm (Finset.union_subset hr hb) hcov
  have hsum_cards : rf.card + bf.card = (boardEdges n).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2board : 2 * (boardEdges n).card = n * (n - 1) := two_mul_card_boardEdges n
  have hhand := sum_degree_graphOf hb
  set M := (graphOf bf).maxDegree
  have hsum_le : ∑ v : Fin n, (graphOf bf).degree v ≤ n * M := by
    have haux : ∀ (S : Finset (Fin n)), ∑ v ∈ S, (graphOf bf).degree v ≤ S.card * M := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
        have hda := (graphOf bf).degree_le_maxDegree a; omega
    simpa using haux Finset.univ
  have hbound : n * (n - 1) ≤ 2 * (n * M) + 2 := by omega
  rw [← Nat.mul_assoc] at hbound
  by_contra hlt; push Not at hlt
  set q := n / 2
  have h2nM : 2 * n * M ≤ 2 * n * (q - 1) := Nat.mul_le_mul_left _ (by omega)
  have hmod : n = 2 * q ∨ n = 2 * q + 1 := by omega
  rcases hmod with hq | hq
  · set t := q - 2
    have hnt : n = 2 * t + 4 := by omega
    have hsub1 : n - 1 = 2 * t + 3 := by omega
    have hsub2 : q - 1 = t + 1 := by omega
    rw [hsub1, hnt] at hbound; rw [hnt, hsub2] at h2nM
    have hsq1 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Nat.mul_assoc 2 t (2 * t), Nat.mul_left_comm t 2 t, ← Nat.mul_assoc 2 2 (t * t)]
    have hsq2 : 2 * (2 * t) * t = 4 * (t * t) := by
      rw [← Nat.mul_assoc 2 2 t, Nat.mul_assoc]
    have hL : (2 * t + 4) * (2 * t + 3) = 4 * (t * t) + 14 * t + 12 := by
      simp only [Nat.mul_add, Nat.add_mul, hsq1]; omega
    have hR : 2 * (2 * t + 4) * (t + 1) = 4 * (t * t) + 12 * t + 8 := by
      simp only [Nat.mul_add, Nat.add_mul, hsq2]; omega
    omega
  · set t := q - 1
    have hnt : n = 2 * t + 3 := by omega
    have hsub1 : n - 1 = 2 * t + 2 := by omega
    rw [hsub1, hnt] at hbound; rw [hnt] at h2nM
    have hsq1 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Nat.mul_assoc 2 t (2 * t), Nat.mul_left_comm t 2 t, ← Nat.mul_assoc 2 2 (t * t)]
    have hsq2 : 2 * (2 * t) * t = 4 * (t * t) := by
      rw [← Nat.mul_assoc 2 2 t, Nat.mul_assoc]
    have hL : (2 * t + 3) * (2 * t + 2) = 4 * (t * t) + 10 * t + 6 := by
      simp only [Nat.mul_add, Nat.add_mul, hsq1]; omega
    have hR : 2 * (2 * t + 3) * t = 4 * (t * t) + 6 * t := by
      simp only [Nat.mul_add, Nat.add_mul, hsq2]
    omega

lemma card_le_half_of_involution {α : Type*} [DecidableEq α]
    {S A : Finset α} (pair : α → α) (hAS : A ⊆ S)
    (hmem : ∀ x ∈ S, pair x ∈ S) (hinv : ∀ x ∈ S, pair (pair x) = x)
    (havoid : ∀ x ∈ A, pair x ∉ A) : 2 * A.card ≤ S.card := by
  have himg_sub : A.image pair ⊆ S := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmem x (hAS hx)
  have hdisj : Disjoint A (A.image pair) := Finset.disjoint_right.mpr fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact havoid x hx
  have hcard_img : (A.image pair).card = A.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
    have := congrArg pair hxy; rw [hinv x (hAS hx), hinv y (hAS hy)] at this; exact this
  have hle := Finset.card_le_card (Finset.union_subset hAS himg_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle; omega

lemma boardEdges_ne_empty {n : ℕ} (hn : 2 ≤ n) : boardEdges n ≠ ∅ :=
  Finset.ne_empty_iff_nonempty.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by
    rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

lemma degree_le_of_neighbor_inj {m : ℕ}
    {Rf Bf : Finset (Sym2 (Fin m))} {v w : Fin m} (f : Fin m → Fin m)
    (hmap : ∀ u : Fin m, s(v, u) ∈ Rf → v ≠ u → s(w, f u) ∈ Bf ∧ w ≠ f u)
    (hinj : ∀ u1 u2 : Fin m, (s(v, u1) ∈ Rf ∧ v ≠ u1) → (s(v, u2) ∈ Rf ∧ v ≠ u2) →
      f u1 = f u2 → u1 = u2) :
    (graphOf Rf).degree v ≤ (graphOf Bf).degree w := by
  rw [degree_graphOf, degree_graphOf]
  set S := Finset.univ.filter fun u : Fin m => s(v, u) ∈ Rf ∧ v ≠ u
  set T := Finset.univ.filter fun u : Fin m => s(w, u) ∈ Bf ∧ w ≠ u
  have hsub : S.image f ⊆ T := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hmap u hu.1 hu.2
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn fun u1 h1 u2 h2 => by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hinj u1 u2 h1 h2
  rw [← hcard]; exact Finset.card_le_card hsub

/-! ### Part 1: `¬ AliceWinsStar (n + 1)` (Proposition 9 of [MaSp24]) -/

lemma not_aliceWinsStar_succ_one {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) := by
  intro hA; unfold AliceWinsStar BiasedFirstWins at h hA
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfreeM0 : boardEdges (n + 1) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 1) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 1)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 hA
  have heA_board : eA ∈ boardEdges (n + 1) := (Finset.mem_sdiff.mp heA).1
  induction eA using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heA_board; exact heA_board
    set ι : Fin n ↪ Fin (n + 1) := x.succAboveEmb
    obtain ⟨y0, hy0⟩ := Fin.exists_succAbove_eq hxy.symm
    set lastIdx : Fin n := ⟨n - 1, by omega⟩
    set τ : Fin n ≃ Fin n := Equiv.swap y0 lastIdx
    set kPair : ℕ := (n - 1) / 2
    let pairFin : Fin n → Fin n := fun j =>
      if h0 : j.val < 2 * kPair then
        if j.val % 2 = 0 then ⟨j.val + 1, by omega⟩ else ⟨j.val - 1, by omega⟩
      else j
    have hpairFin_inv : ∀ j : Fin n, pairFin (pairFin j) = j := by
      intro j; dsimp only [pairFin]
      by_cases h0 : j.val < 2 * kPair
      · by_cases hev : j.val % 2 = 0
        · have h1 : j.val + 1 < 2 * kPair := by omega
          have h2 : (j.val + 1) % 2 ≠ 0 := by omega
          simp only [h0, hev, ↓reduceDIte, ↓reduceIte, h1, h2]
          ext; dsimp
        · have h1 : j.val - 1 < 2 * kPair := by omega
          have h2 : (j.val - 1) % 2 = 0 := by omega
          simp only [h0, hev, ↓reduceDIte, ↓reduceIte, h1, h2]
          ext; dsimp; omega
      · simp only [h0, ↓reduceDIte]
    have hpairFin_lt : ∀ j : Fin n, j.val < 2 * kPair → (pairFin j).val < 2 * kPair := by
      intro j hj; dsimp only [pairFin]; simp only [hj, ↓reduceDIte]; split_ifs <;> dsimp <;> omega
    have hpairFin_ne : ∀ j : Fin n, j.val < 2 * kPair → pairFin j ≠ j := by
      intro j hj hEq; have hv := congrArg Fin.val hEq; dsimp only [pairFin] at hv
      simp only [hj, ↓reduceDIte] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    set outIdx : Finset (Fin n) := Finset.univ.filter fun a : Fin n => (τ a).val < 2 * kPair
    set outPairs : Finset (Sym2 (Fin (n + 1))) := outIdx.image fun a => s(x, ι a)
    let pairEdge : Sym2 (Fin (n + 1)) → Sym2 (Fin (n + 1)) := fun e =>
      if h1 : ∃ a ∈ outIdx, e = s(x, ι a) then s(x, ι (τ.symm (pairFin (τ h1.choose)))) else e
    have hι_ne_x : ∀ a : Fin n, ι a ≠ x := fun a => x.succAbove_ne a
    have hout_inj : ∀ a b : Fin n, s(x, ι a) = s(x, ι b) → a = b := by
      intro a b hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ι.injective h2
      · exact (hι_ne_x b h1.symm).elim
    have hpairEdge_eq : ∀ a ∈ outIdx, pairEdge s(x, ι a) = s(x, ι (τ.symm (pairFin (τ a)))) := by
      intro a ha; dsimp only [pairEdge]
      have hex : ∃ b ∈ outIdx, s(x, ι a) = s(x, ι b) := ⟨a, ha, rfl⟩
      simp only [hex, ↓reduceDIte]; exact congrArg (fun b => s(x, ι (τ.symm (pairFin (τ b))))) (hout_inj _ _ hex.choose_spec.2).symm
    have hout_sub : outPairs ⊆ boardEdges (n + 1) := fun e he => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
      exact (hι_ne_x a).symm
    have hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs := fun e _ he => by
      obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp he
      exact not_map_eq_of_mem hι_ne_x (Sym2.mem_mk_left x (ι a)) hEq.symm
    have hpair_mem : ∀ e ∈ outPairs, pairEdge e ∈ outPairs := fun e he => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      rw [hpairEdge_eq a ha]
      refine Finset.mem_image.mpr ⟨τ.symm (pairFin (τ a)), ?_, rfl⟩
      simp only [outIdx, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at ha ⊢
      exact hpairFin_lt (τ a) ha
    have hpair_inv : ∀ e ∈ outPairs, pairEdge (pairEdge e) = e := fun e he => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      have ha' : τ.symm (pairFin (τ a)) ∈ outIdx := by
        simp only [outIdx, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at ha ⊢
        exact hpairFin_lt (τ a) ha
      rw [hpairEdge_eq a ha, hpairEdge_eq _ ha', Equiv.apply_symm_apply, hpairFin_inv, Equiv.symm_apply_apply]
    have hpair_ne : ∀ e ∈ outPairs, pairEdge e ≠ e := fun e he hEq => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      rw [hpairEdge_eq a ha] at hEq
      have ha_eq := hout_inj _ _ hEq
      have hτ : pairFin (τ a) = τ a := by simpa using congrArg τ ha_eq
      simp only [outIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact hpairFin_ne (τ a) ha hτ
    obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
    have he1_board : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
    have he1M_free : e1.map ι ∈ boardEdges (n + 1) \ ({s(x, y)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨map_mem_boardEdges ι he1_board, not_map_eq_of_mem hι_ne_x (Sym2.mem_mk_left x y)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step he1M_free hfuelM1 hWM1
    have hy0_not : y0 ∉ outIdx := by
      simp only [outIdx, Finset.mem_filter, Finset.mem_univ, true_and, τ, Equiv.swap_apply_left,
        lastIdx]
      omega
    have hR0_not_out : s(x, y) ∉ outPairs := fun hIn => by
      obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hIn
      have hEq' : s(x, ι a) = s(x, ι y0) := hEq.trans (by rw [← hy0]; rfl)
      exact hy0_not (hout_inj a y0 hEq' ▸ ha)
    have hR0_empty : restrictEdges ι ({s(x, y)} : Finset (Sym2 (Fin (n + 1)))) = ∅ := by
      change restrictEdges ι (insert s(x, y) ∅) = ∅
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_ne_x (Sym2.mem_mk_left x y)),
        restrictEdges_empty]
    have hB0_eq : restrictEdges ι ({e1.map ι} : Finset (Sym2 (Fin (n + 1)))) = {e1} := by
      change restrictEdges ι (insert (e1.map ι) ∅) = {e1}
      rw [restrictEdges_insert_map ι he1_board, restrictEdges_empty]; rfl
    obtain ⟨Rf, Bf, rf, bf, _, _, _, _, hdisjRfBf, _, hrf_b, hbf_b, hdisjrfbf, hcovN,
      hcard_f, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
      strategy_steal_pairing ι _ _ outPairs pairEdge hout_sub hout_disj hpair_mem hpair_inv hpair_ne
        (boardEdges (n + 1) \ ({s(x, y)} ∪ {e1.map ι})).card _ _
        {s(x, y)} {e1.map ι} {e1} ∅ rfl hfuelM2 hfuelN1
        (Finset.singleton_subset_iff.mpr heA_board)
        (Finset.singleton_subset_iff.mpr (map_mem_boardEdges ι he1_board))
        (Finset.disjoint_singleton.mpr (Ne.symm (not_map_eq_of_mem hι_ne_x (Sym2.mem_mk_left x y))))
        (Finset.singleton_subset_iff.mpr he1_board) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (by simp) (by rw [hB0_eq]) (by rw [hR0_empty])
        (fun _ => by rw [hB0_eq])
        (fun z hz hzR => (hR0_not_out (Finset.mem_singleton.mp hzR ▸ hz)).elim)
        hWM2 hWN1
    have hdeg_x : (graphOf Rf).degree x ≤ n - kPair := by
      rw [degree_graphOf]
      set Sx := Finset.univ.filter fun u : Fin (n + 1) => s(x, u) ∈ Rf ∧ x ≠ u
      set A := outPairs.filter fun e => e ∈ Rf
      have hA_le : 2 * A.card ≤ outPairs.card :=
        card_le_half_of_involution pairEdge (Finset.filter_subset _ _) hpair_mem hpair_inv
          (fun e he hpe => Finset.disjoint_left.mp hdisjRfBf (Finset.mem_filter.mp hpe).2
            (hpair_f e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2))
      have hout_card : outPairs.card = 2 * kPair := by
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hout_inj a b h)]
        have hEq : outIdx = (Finset.univ.filter fun j : Fin n => j.val < 2 * kPair).map τ.symm.toEmbedding := by
          ext a; simp only [outIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨τ a, h, Equiv.symm_apply_apply τ a⟩, fun ⟨j, hj, hEq⟩ => by subst hEq; simpa using hj⟩
        rw [hEq, Finset.card_map]
        have hlt_card : (Finset.univ.filter fun j : Fin n => j.val < 2 * kPair).card = 2 * kPair := by
          have hbij : (Finset.univ.filter fun j : Fin n => j.val < 2 * kPair) =
              (Finset.range (2 * kPair)).attach.image fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun hj => ⟨j.val, hj, by ext; rfl⟩, fun ⟨m, hm, hEq⟩ => by rw [← hEq]; exact hm⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => by ext; exact congrArg Fin.val h),
            Finset.card_attach, Finset.card_range]
        exact hlt_card
      have hA_le' : A.card ≤ kPair := by omega
      set U := (Finset.univ.filter fun a : Fin n => a ∉ outIdx).image fun a => s(x, ι a)
      have hU_card : U.card + 2 * kPair = n := by
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hout_inj a b h)]
        have hflt : (Finset.univ.filter fun a : Fin n => a ∉ outIdx) = Finset.univ \ outIdx := by ext a; simp
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ outIdx)
        rw [← hflt, Finset.card_univ, Fintype.card_fin] at hsum
        have houtIdx_card : outIdx.card = 2 * kPair := by
          rw [← hout_card, Finset.card_image_of_injOn (fun a _ b _ h => hout_inj a b h)]
        omega
      have hSx_le : Sx.card ≤ (A ∪ U).card := by
        have hsub : Sx.image (fun u => s(x, u)) ⊆ A ∪ U := fun e he => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hu.2.symm
          by_cases ha : a ∈ outIdx
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, hu.1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        have hinj : Set.InjOn (fun u : Fin (n + 1) => s(x, u)) (Sx : Set (Fin (n + 1))) := fun u1 h1 u2 h2 hEq => by
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact ((Finset.mem_filter.mp h2).2.2 h).elim
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      have hAU := Finset.card_union_le A U
      omega
    have hdeg_in : ∀ a : Fin n, (graphOf Rf).degree (ι a) ≤ (graphOf bf).degree a + 1 := by
      intro a; rw [degree_graphOf, degree_graphOf]
      set S := Finset.univ.filter fun u : Fin (n + 1) => s(ι a, u) ∈ Rf ∧ ι a ≠ u
      set Ba := Finset.univ.filter fun b : Fin n => s(a, b) ∈ bf ∧ a ≠ b
      have hsub : S.erase x ⊆ Ba.map ι := fun u hu => by
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hu.1
        refine Finset.mem_map.mpr ⟨b, ?_, rfl⟩
        simp only [Ba, Finset.mem_filter, Finset.mem_univ, true_and]
        have hab : a ≠ b := fun h => hu.2.2 (congrArg ι h)
        exact ⟨hRf_sub (mem_restrictEdges.mpr ⟨by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab, hu.2.1⟩), hab⟩
      have h1 : (S.erase x).card ≤ Ba.card := by simpa using Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one (s := S) (a := x)
      by_cases hxS : x ∈ S
      · have := h2 hxS; omega
      · rw [Finset.erase_eq_of_notMem hxS] at h1; omega
    have hbf_half : n / 2 ≤ (graphOf bf).maxDegree :=
      maxDegree_bf_ge_half hn hrf_b hbf_b hdisjrfbf hcovN hcard_f
    have hrf_le_Bf : (graphOf rf).maxDegree ≤ (graphOf Bf).maxDegree :=
      (maxDegree_graphOf_mono (by omega) hrf_sub).trans (maxDegree_restrict_le (by omega) ι Bf)
    have : Nonempty (Fin (n + 1)) := ⟨x⟩
    obtain ⟨u, hu⟩ := (graphOf Rf).exists_maximal_degree_vertex
    rw [hu] at hwM
    by_cases hux : u = x
    · subst hux; omega
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hux
      have hda : (graphOf Rf).degree (x.succAbove a) ≤ (graphOf bf).degree a + 1 := hdeg_in a
      have := (graphOf bf).degree_le_maxDegree a
      omega

/-! ### Part 2: `¬ AliceWinsStar (n + 2)` (Proposition 10 of [MaSp24]) -/

lemma star_kn_finish {n : ℕ} (hn : 3 ≤ n)
    {v1 v2 : Fin (n + 2)}
    (ι : Fin n ↪ Fin (n + 2))
    (hι_v1 : ∀ a : Fin n, ι a ≠ v1) (hι_v2 : ∀ a : Fin n, ι a ≠ v2)
    (hι_surj : ∀ u : Fin (n + 2), u ≠ v1 → u ≠ v2 → ∃ a : Fin n, ι a = u)
    {Rf Bf : Finset (Sym2 (Fin (n + 2)))} {rf bf : Finset (Sym2 (Fin n))}
    (hdisj_RfBf : Disjoint Rf Bf)
    (hrf_board : rf ⊆ boardEdges n) (hbf_board : bf ⊆ boardEdges n)
    (hdisj_rfbf : Disjoint rf bf) (hcov_n : boardEdges n ⊆ rf ∪ bf)
    (hcard_rfbf : rf.card ≤ bf.card + 1)
    (hrf_sub : rf ⊆ restrictEdges ι Bf) (hRf_sub : restrictEdges ι Rf ⊆ bf)
    (hdeg_v1 : (graphOf Rf).degree v1 ≤ (graphOf Bf).degree v2)
    (hdeg_v2 : (graphOf Rf).degree v2 ≤ (graphOf Bf).degree v1)
    (hy_blue : ∃ y : Fin n, ∀ a : Fin n, a ≠ y → s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf)
    (hwinM : (graphOf Bf).maxDegree < (graphOf Rf).maxDegree)
    (hwinN : (graphOf bf).maxDegree < (graphOf rf).maxDegree) : False := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (n + 2)) := ⟨v1⟩
  have hsub_in : ∀ a : Fin n,
      ((Finset.univ.filter fun u : Fin (n + 2) => s(ι a, u) ∈ Rf ∧ ι a ≠ u) \ {v1, v2}).card ≤
      (graphOf bf).degree a := by
    intro a; rw [degree_graphOf]
    set S := Finset.univ.filter fun u : Fin (n + 2) => s(ι a, u) ∈ Rf ∧ ι a ≠ u
    set Ba := Finset.univ.filter fun b : Fin n => s(a, b) ∈ bf ∧ a ≠ b
    have hsub : S \ {v1, v2} ⊆ Ba.map ι := fun u hu => by
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      obtain ⟨b, rfl⟩ := hι_surj u hu.2.1 hu.2.2
      refine Finset.mem_map.mpr ⟨b, ?_, rfl⟩
      simp only [Ba, Finset.mem_filter, Finset.mem_univ, true_and]
      have hab : a ≠ b := fun h => hu.1.2 (congrArg ι h)
      exact ⟨hRf_sub (mem_restrictEdges.mpr ⟨by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hab, hu.1.1⟩), hab⟩
    simpa using Finset.card_le_card hsub
  have hdeg_Rf_in : ∀ a : Fin n, (graphOf Rf).degree (ι a) ≤ (graphOf bf).degree a + 2 := by
    intro a; rw [degree_graphOf]
    set S := Finset.univ.filter fun u : Fin (n + 2) => s(ι a, u) ∈ Rf ∧ ι a ≠ u
    have h1 : (S \ {v1, v2}).card ≤ (graphOf bf).degree a := hsub_in a
    have h2 : S.card ≤ (S \ {v1, v2}).card + ({v1, v2} : Finset (Fin (n + 2))).card :=
      (Finset.card_le_card (fun u hu => by by_cases h : u ∈ ({v1, v2} : Finset (Fin (n + 2))) <;> simp [hu])).trans (Finset.card_union_le _ _)
    have h3 : ({v1, v2} : Finset (Fin (n + 2))).card ≤ 2 := Finset.card_le_two
    omega
  have hdeg_Rf_in_one : ∀ a : Fin n, (s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf) →
      (graphOf Rf).degree (ι a) ≤ (graphOf bf).degree a + 1 := by
    intro a hblue; rw [degree_graphOf]
    set S := Finset.univ.filter fun u : Fin (n + 2) => s(ι a, u) ∈ Rf ∧ ι a ≠ u
    have h1 : (S \ {v1, v2}).card ≤ (graphOf bf).degree a := hsub_in a
    rcases hblue with h1B | h2B
    · have hv1_not : v1 ∉ S := fun hv1S => by
        rw [Sym2.eq_swap] at h1B
        exact Finset.disjoint_left.mp hdisj_RfBf (Finset.mem_filter.mp hv1S).2.1 h1B
      have hsub2 : S ⊆ (S \ {v1, v2}) ∪ {v2} := fun u hu => by
        by_cases hu2 : u = v2
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hu2)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hv1_not (h ▸ hu), hu2⟩⟩)
      have h2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      simp only [Finset.card_singleton] at h2; omega
    · have hv2_not : v2 ∉ S := fun hv2S => by
        rw [Sym2.eq_swap] at h2B
        exact Finset.disjoint_left.mp hdisj_RfBf (Finset.mem_filter.mp hv2S).2.1 h2B
      have hsub2 : S ⊆ (S \ {v1, v2}) ∪ {v1} := fun u hu => by
        by_cases hu1 : u = v1
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hu1)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hu1, fun h => hv2_not (h ▸ hu)⟩⟩)
      have h2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      simp only [Finset.card_singleton] at h2; omega
  have hdeg_Bf_in_ge : ∀ a : Fin n, (graphOf rf).degree a ≤ (graphOf Bf).degree (ι a) := fun a =>
    (degree_graphOf_mono hrf_sub a).trans (degree_restrict_le ι Bf a)
  have hdeg_Bf_in_plus1 : ∀ a : Fin n, (s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf) →
      (graphOf rf).degree a + 1 ≤ (graphOf Bf).degree (ι a) := by
    intro a hblue; rw [degree_graphOf, degree_graphOf]
    set Ra := Finset.univ.filter fun b : Fin n => s(a, b) ∈ rf ∧ a ≠ b
    set SB := Finset.univ.filter fun u : Fin (n + 2) => s(ι a, u) ∈ Bf ∧ ι a ≠ u
    have hmap_sub : Ra.map ι ⊆ SB := fun u hu => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hu
      simp only [Ra, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨(mem_restrictEdges.mp (hrf_sub hb.1)).2, fun h => hb.2 (ι.injective h)⟩
    rcases hblue with h1B | h2B
    · have hcard := Finset.card_le_card (Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ h1B, hι_v1 a⟩) hmap_sub)
      rw [Finset.card_insert_of_notMem (fun h => by obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h; exact hι_v1 b hb),
        Finset.card_map] at hcard; exact hcard
    · have hcard := Finset.card_le_card (Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ h2B, hι_v2 a⟩) hmap_sub)
      rw [Finset.card_insert_of_notMem (fun h => by obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h; exact hι_v2 b hb),
        Finset.card_map] at hcard; exact hcard
  obtain ⟨y, hy⟩ := hy_blue
  obtain ⟨z, hz⟩ := (graphOf rf).exists_maximal_degree_vertex
  obtain ⟨u, hu⟩ := (graphOf Rf).exists_maximal_degree_vertex
  rw [hu] at hwinM
  by_cases huv1 : u = v1
  · subst huv1; have := (graphOf Bf).degree_le_maxDegree v2; omega
  · by_cases huv2 : u = v2
    · subst huv2; have := (graphOf Bf).degree_le_maxDegree v1; omega
    · obtain ⟨a, rfl⟩ := hι_surj u huv1 huv2
      by_cases hzy : z = y
      · by_cases hay : a = y
        · subst hay
          have hbf_half := maxDegree_bf_ge_half hn hrf_board hbf_board hdisj_rfbf hcov_n hcard_rfbf
          have hsum_z := degree_add_compl hdisj_rfbf hcov_n z
          have h1 := hdeg_Rf_in z; have h2 := hdeg_Bf_in_ge z
          have h3 := (graphOf Bf).degree_le_maxDegree (ι z)
          rw [← hzy] at hwinM; omega
        · have h1 := hdeg_Rf_in_one a (hy a hay); have h2 := (graphOf bf).degree_le_maxDegree a
          have h3 := hdeg_Bf_in_ge z; have h4 := (graphOf Bf).degree_le_maxDegree (ι z); omega
      · have h1 := hdeg_Rf_in a; have h2 := (graphOf bf).degree_le_maxDegree a
        have h3 := hdeg_Bf_in_plus1 z (hy z hzy); have h4 := (graphOf Bf).degree_le_maxDegree (ι z); omega

lemma not_win_from_S3 {n : ℕ} (hn : 3 ≤ n)
    {v1 v2 : Fin (n + 2)} (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin (n + 2))
    (hι_v1 : ∀ a : Fin n, ι a ≠ v1) (hι_v2 : ∀ a : Fin n, ι a ≠ v2)
    (hι_surj : ∀ u : Fin (n + 2), u ≠ v1 → u ≠ v2 → ∃ a : Fin n, ι a = u)
    {w1 w2 : Fin n} (hw12 : w1 ≠ w2)
    {e1 : Sym2 (Fin n)} (he1_board : e1 ∈ boardEdges n)
    {fuelM fuelN : ℕ}
    (hfuelM : (boardEdges (n + 2) \
      ({s(v1, ι w1), s(v2, ι w2)} ∪ {s(v1, v2), e1.map ι})).card ≤ fuelM)
    (hfuelN : (boardEdges n \ ({e1} ∪ ∅)).card ≤ fuelN)
    (hWM : FirstWins (n + 2) 1 1
      (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree)
      fuelM true {s(v1, ι w1), s(v2, ι w2)} {s(v1, v2), e1.map ι})
    (hWN : FirstWins n 1 1
      (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree)
      fuelN false {e1} ∅) : False := by
  set R0 : Finset (Sym2 (Fin (n + 2))) := {s(v1, ι w1), s(v2, ι w2)}
  set B0 : Finset (Sym2 (Fin (n + 2))) := {s(v1, v2), e1.map ι}
  set outPairs : Finset (Sym2 (Fin (n + 2))) :=
    (boardEdges (n + 2)).filter fun e =>
      (v1 ∈ e ∨ v2 ∈ e) ∧ e ≠ s(v1, v2) ∧ e ≠ s(v1, ι w1) ∧ e ≠ s(v2, ι w2)
  let pair : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := fun e =>
    if e = s(v1, ι w2) then s(v2, ι w1)
    else if e = s(v2, ι w1) then s(v1, ι w2)
    else e.map (Equiv.swap v1 v2)
  have hιw12 : ι w1 ≠ ι w2 := fun h => hw12 (ι.injective h)
  have hne_s12_s21 : s(v1, ι w2) ≠ s(v2, ι w1) := s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm)
  have hmem_s12 : s(v1, ι w2) ∈ outPairs := by
    simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact ⟨(hι_v1 w2).symm, Or.inl (Sym2.mem_mk_left _ _),
      s2_ne (Or.inr (hι_v2 w2)) (Or.inl hv12), s2_ne (Or.inr hιw12.symm) (Or.inl (hι_v1 w1).symm),
      s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
  have hmem_s21 : s(v2, ι w1) ∈ outPairs := by
    simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact ⟨(hι_v2 w1).symm, Or.inr (Sym2.mem_mk_left _ _),
      s2_ne (Or.inl hv12.symm) (Or.inr (hι_v1 w1)), s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w1).symm),
      s2_ne (Or.inr hιw12) (Or.inl (hι_v2 w2).symm)⟩
  have hswap_other : ∀ {e : Sym2 (Fin (n + 2))}, e ∈ outPairs →
      e ≠ s(v1, ι w2) → e ≠ s(v2, ι w1) →
      e.map (Equiv.swap v1 v2) ∈ outPairs ∧
      e.map (Equiv.swap v1 v2) ≠ s(v1, ι w2) ∧
      e.map (Equiv.swap v1 v2) ≠ s(v2, ι w1) ∧
      e.map (Equiv.swap v1 v2) ≠ e := by
    intro e he hne1 hne2
    simp only [outPairs, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he; exact he.1
      have hcase : ∀ (v1' v2' : Fin (n + 2)) (u : Fin (n + 2)),
          v1' ≠ v2' → u ≠ v1' → u ≠ v2' →
          (s(v1', u)).map (Equiv.swap v1' v2') = s(v2', u) := fun v1' v2' u _ hu1 hu2 => by
        rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
      have hmain : ∀ u : Fin (n + 2), u ≠ v1 → u ≠ v2 → u ≠ ι w1 → u ≠ ι w2 →
          s(v1, u) ≠ s(v2, u) ∧ s(v2, u) ∈ outPairs ∧ s(v1, u) ∈ outPairs ∧
          s(v2, u) ≠ s(v1, ι w2) ∧ s(v2, u) ≠ s(v2, ι w1) ∧
          s(v1, u) ≠ s(v1, ι w2) ∧ s(v1, u) ≠ s(v2, ι w1) := fun u hu1 hu2 huw1 huw2 =>
        ⟨s2_ne (Or.inl hv12) (Or.inl hu1.symm),
         by simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
            exact ⟨hu2.symm, Or.inr (Sym2.mem_mk_left _ _), s2_ne (Or.inl hv12.symm) (Or.inr hu1),
              s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w1).symm), s2_ne (Or.inr huw2) (Or.inl (hι_v2 w2).symm)⟩,
         by simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
            exact ⟨hu1.symm, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr hu2) (Or.inl hv12),
              s2_ne (Or.inr huw1) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩,
         s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w2).symm), s2_ne (Or.inr huw1) (Or.inl (hι_v2 w1).symm),
         s2_ne (Or.inr huw2) (Or.inl (hι_v1 w2).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm)⟩
      rcases he.2.1 with hv1 | hv2
      · rw [Sym2.mem_iff] at hv1
        rcases hv1 with rfl | rfl
        · have hy2 : y ≠ v2 := fun h => he.2.2.1 (by rw [h])
          have hyw1 : y ≠ ι w1 := fun h => he.2.2.2.1 (by rw [h])
          have hyw2 : y ≠ ι w2 := fun h => hne1 (by rw [h])
          rw [hcase v1 v2 y hv12 hxy.symm hy2]
          have hm := hmain y hxy.symm hy2 hyw1 hyw2
          exact ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.1.symm⟩
        · have hx2 : x ≠ v2 := fun h => he.2.2.1 (by rw [h, Sym2.eq_swap])
          have hxw1 : x ≠ ι w1 := fun h => he.2.2.2.1 (by rw [h, Sym2.eq_swap])
          have hxw2 : x ≠ ι w2 := fun h => hne1 (by rw [h, Sym2.eq_swap])
          rw [Sym2.eq_swap, hcase v1 v2 x hv12 hxy hx2]
          have hm := hmain x hxy hx2 hxw1 hxw2
          exact ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.1.symm⟩
      · rw [Sym2.mem_iff] at hv2
        rcases hv2 with rfl | rfl
        · have hy1 : y ≠ v1 := fun h => he.2.2.1 (by rw [h, Sym2.eq_swap])
          have hyw1 : y ≠ ι w1 := fun h => hne2 (by rw [h])
          have hyw2 : y ≠ ι w2 := fun h => he.2.2.2.2 (by rw [h])
          rw [Equiv.swap_comm, hcase v2 v1 y hv12.symm hxy.symm hy1]
          have hm := hmain y hy1 hxy.symm hyw1 hyw2
          exact ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hm.1⟩
        · have hx1 : x ≠ v1 := fun h => he.2.2.1 (by rw [h])
          have hxw1 : x ≠ ι w1 := fun h => hne2 (by rw [h, Sym2.eq_swap])
          have hxw2 : x ≠ ι w2 := fun h => he.2.2.2.2 (by rw [h, Sym2.eq_swap])
          rw [Sym2.eq_swap, Equiv.swap_comm, hcase v2 v1 x hv12.symm hxy hx1]
          have hm := hmain x hx1 hxy hxw1 hxw2
          exact ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hm.1⟩
  have hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs := fun e _ he => by
    rcases (Finset.mem_filter.mp he).2.1 with h | h
    · exact not_map_eq_of_mem hι_v1 h rfl
    · exact not_map_eq_of_mem hι_v2 h rfl
  have hpair_mem : ∀ e ∈ outPairs, pair e ∈ outPairs := fun e he => by
    dsimp only [pair]; split_ifs with h1 h2
    · exact hmem_s21
    · exact hmem_s12
    · exact (hswap_other he h1 h2).1
  have hpair_inv : ∀ e ∈ outPairs, pair (pair e) = e := fun e he => by
    by_cases h1 : e = s(v1, ι w2)
    · subst h1; simp only [pair, hne_s12_s21.symm, ↓reduceIte]
    · by_cases h2 : e = s(v2, ι w1)
      · subst h2; simp only [pair, hne_s12_s21.symm, ↓reduceIte]
      · have ho := hswap_other he h1 h2
        simp only [pair, h1, h2, ho.2.1, ho.2.2.1, ↓reduceIte, swap_sym2_invol]
  have hpair_ne : ∀ e ∈ outPairs, pair e ≠ e := fun e he => by
    dsimp only [pair]; split_ifs with h1 h2
    · exact h1 ▸ hne_s12_s21.symm
    · exact h2 ▸ hne_s12_s21
    · exact (hswap_other he h1 h2).2.2.2
  have hR0_empty : restrictEdges ι R0 = ∅ := by
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v1 (Sym2.mem_mk_left _ _))]
    change restrictEdges ι (insert s(v2, ι w2) ∅) = ∅
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _)),
      restrictEdges_empty]
  have hB0_eq : restrictEdges ι B0 = {e1} := by
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v1 (Sym2.mem_mk_left _ _))]
    change restrictEdges ι (insert (e1.map ι) ∅) = {e1}
    rw [restrictEdges_insert_map ι he1_board, restrictEdges_empty]; rfl
  obtain ⟨Rf, Bf, rf, bf, hR0Rf, hB0Bf, _, _, hdisjRfBf, hcovM, hrf_b, hbf_b, hdisjrfbf, hcovN,
    hcard_f, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
    strategy_steal_pairing ι _ _ outPairs pair (Finset.filter_subset _ _) hout_disj
      hpair_mem hpair_inv hpair_ne
      (boardEdges (n + 2) \ (R0 ∪ B0)).card _ _ R0 B0 {e1} ∅ rfl hfuelM hfuelN
      (by intro e he; simp only [R0, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
          · exact (hι_v1 w1).symm
          · exact (hι_v2 w2).symm)
      (by intro e he; simp only [B0, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hv12
          · exact map_mem_boardEdges ι he1_board)
      (by rw [Finset.disjoint_left]; intro e heR heB
          simp only [R0, B0, Finset.mem_insert, Finset.mem_singleton] at heR heB
          rcases heR with rfl | rfl <;> rcases heB with h | h
          · exact s2_ne (Or.inr (hι_v2 w1)) (Or.inl hv12) h
          · exact not_map_eq_of_mem hι_v1 (Sym2.mem_mk_left _ _) h.symm
          · exact s2_ne (Or.inl hv12.symm) (Or.inr (hι_v1 w2)) h
          · exact not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _) h.symm)
      (Finset.singleton_subset_iff.mpr he1_board) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by simp) (by rw [hB0_eq]) (by rw [hR0_empty])
      (fun _ => by rw [hB0_eq])
      (fun x hx hxR => by
        simp only [outPairs, R0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hxR
        rcases hxR with rfl | rfl
        · exact (hx.2.2.2.1 rfl).elim
        · exact (hx.2.2.2.2 rfl).elim)
      hWM hWN
  have hv12_Bf : s(v1, v2) ∈ Bf := hB0Bf (Finset.mem_insert_self _ _)
  have hdeg_v1 : (graphOf Rf).degree v1 ≤ (graphOf Bf).degree v2 := by
    refine degree_le_of_neighbor_inj (fun u => if u = ι w1 then v1 else if u = ι w2 then ι w1 else u) ?_ ?_
    · intro u huR hv1u
      have huv2 : u ≠ v2 := fun h => Finset.disjoint_left.mp hdisjRfBf (h ▸ huR) hv12_Bf
      split_ifs with h1 h2
      · exact ⟨Sym2.eq_swap ▸ hv12_Bf, hv12.symm⟩
      · have hp := hpair_f s(v1, ι w2) hmem_s12 (h2 ▸ huR)
        simp only [pair, ↓reduceIte] at hp; exact ⟨hp, (hι_v2 w1).symm⟩
      · have hout : s(v1, u) ∈ outPairs := by
          simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
          exact ⟨hv1u, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr huv2) (Or.inl hv12),
            s2_ne (Or.inr h1) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
        have hp := hpair_f s(v1, u) hout huR
        have hne1 : s(v1, u) ≠ s(v1, ι w2) := s2_ne (Or.inr h2) (Or.inl (hι_v1 w2).symm)
        have hne2 : s(v1, u) ≠ s(v2, ι w1) := s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm)
        simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hv1u.symm huv2] at hp
        exact ⟨hp, huv2.symm⟩
    · exact override2_inj hιw12 (hι_v1 w1).symm (fun u hu h1 _ => ⟨hu.2.symm, h1⟩)
  have hdeg_v2 : (graphOf Rf).degree v2 ≤ (graphOf Bf).degree v1 := by
    refine degree_le_of_neighbor_inj (fun u => if u = ι w2 then v2 else if u = ι w1 then ι w2 else u) ?_ ?_
    · intro u huR hv2u
      have huv1 : u ≠ v1 := fun h => Finset.disjoint_left.mp hdisjRfBf (by rw [h, Sym2.eq_swap] at huR; exact huR) hv12_Bf
      split_ifs with h1 h2
      · exact ⟨hv12_Bf, hv12⟩
      · have hp := hpair_f s(v2, ι w1) hmem_s21 (h2 ▸ huR)
        simp only [pair, hne_s12_s21.symm, ↓reduceIte] at hp; exact ⟨hp, (hι_v1 w2).symm⟩
      · have hout : s(v2, u) ∈ outPairs := by
          simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
          exact ⟨hv2u, Or.inr (Sym2.mem_mk_left _ _), s2_ne (Or.inl hv12.symm) (Or.inr huv1),
            s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w1).symm), s2_ne (Or.inr h1) (Or.inl (hι_v2 w2).symm)⟩
        have hp := hpair_f s(v2, u) hout huR
        have hne1 : s(v2, u) ≠ s(v1, ι w2) := s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w2).symm)
        have hne2 : s(v2, u) ≠ s(v2, ι w1) := s2_ne (Or.inr h2) (Or.inl (hι_v2 w1).symm)
        simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne huv1 hv2u.symm] at hp
        exact ⟨hp, huv1.symm⟩
    · exact override2_inj hιw12.symm (hι_v2 w2).symm (fun u hu h1 _ => ⟨hu.2.symm, h1⟩)
  have hother : ∀ a : Fin n, a ≠ w1 → a ≠ w2 → s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf := by
    intro a haw1 haw2
    have hb1 : s(v1, ι a) ∈ boardEdges (n + 2) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact (hι_v1 a).symm
    rcases Finset.mem_union.mp (hcovM hb1) with hR1 | hB1
    · right
      have hout : s(v1, ι a) ∈ outPairs := by
        simp only [outPairs, Finset.mem_filter]
        exact ⟨hb1, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr (hι_v2 a)) (Or.inl hv12),
          s2_ne (Or.inr fun h => haw1 (ι.injective h)) (Or.inl (hι_v1 w1).symm),
          s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
      have hp := hpair_f s(v1, ι a) hout hR1
      have hne1 : s(v1, ι a) ≠ s(v1, ι w2) := s2_ne (Or.inr fun h => haw2 (ι.injective h)) (Or.inl (hι_v1 w2).symm)
      have hne2 : s(v1, ι a) ≠ s(v2, ι w1) := s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm)
      simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hι_v1 a) (hι_v2 a)] at hp
      exact hp
    · exact Or.inl hB1
  have hy_blue : ∃ y : Fin n, ∀ a : Fin n, a ≠ y → s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf := by
    rcases Finset.mem_union.mp (hcovM (Finset.mem_filter.mp hmem_s12).1) with h12R | h12B
    · refine ⟨w2, fun a haw2 => ?_⟩
      by_cases haw1 : a = w1
      · subst haw1; right; have hp := hpair_f s(v1, ι w2) hmem_s12 h12R; simp only [pair, ↓reduceIte] at hp; exact hp
      · exact hother a haw1 haw2
    · refine ⟨w1, fun a haw1 => ?_⟩
      by_cases haw2 : a = w2
      · subst haw2; exact Or.inl h12B
      · exact hother a haw1 haw2
  exact star_kn_finish hn ι hι_v1 hι_v2 hι_surj hdisjRfBf hrf_b hbf_b hdisjrfbf hcovN
    hcard_f hrf_sub hRf_sub hdeg_v1 hdeg_v2 hy_blue hwM hwN

lemma not_win_from_S4 {n : ℕ} (hn : 3 ≤ n)
    {v1 v2 : Fin (n + 2)} (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin (n + 2))
    (hι_v1 : ∀ a : Fin n, ι a ≠ v1) (hι_v2 : ∀ a : Fin n, ι a ≠ v2)
    (hι_surj : ∀ u : Fin (n + 2), u ≠ v1 → u ≠ v2 → ∃ a : Fin n, ι a = u)
    {w1 w2 : Fin n} (hw12 : w1 ≠ w2)
    {e1 : Sym2 (Fin n)} (he1_board : e1 ∈ boardEdges n)
    {fuelM fuelN : ℕ}
    (hfuelM : (boardEdges (n + 2) \
      ({s(v2, ι w1), s(v2, ι w2)} ∪ {s(v1, v2), e1.map ι})).card ≤ fuelM)
    (hfuelN : (boardEdges n \ ({e1} ∪ ∅)).card ≤ fuelN)
    (hWM : FirstWins (n + 2) 1 1
      (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree)
      fuelM true {s(v2, ι w1), s(v2, ι w2)} {s(v1, v2), e1.map ι})
    (hWN : FirstWins n 1 1
      (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree)
      fuelN false {e1} ∅) : False := by
  set R0 : Finset (Sym2 (Fin (n + 2))) := {s(v2, ι w1), s(v2, ι w2)}
  set B0 : Finset (Sym2 (Fin (n + 2))) := {s(v1, v2), e1.map ι}
  set outPairs : Finset (Sym2 (Fin (n + 2))) :=
    (boardEdges (n + 2)).filter fun e =>
      (v1 ∈ e ∨ v2 ∈ e) ∧ e ≠ s(v1, v2) ∧ e ≠ s(v2, ι w1) ∧ e ≠ s(v2, ι w2)
  let pair : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := fun e =>
    if e = s(v1, ι w1) then s(v1, ι w2)
    else if e = s(v1, ι w2) then s(v1, ι w1)
    else e.map (Equiv.swap v1 v2)
  have hιw12 : ι w1 ≠ ι w2 := fun h => hw12 (ι.injective h)
  have hne_11_12 : s(v1, ι w1) ≠ s(v1, ι w2) := s2_ne (Or.inr hιw12) (Or.inl (hι_v1 w2).symm)
  have hmem_11 : s(v1, ι w1) ∈ outPairs := by
    simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact ⟨(hι_v1 w1).symm, Or.inl (Sym2.mem_mk_left _ _),
      s2_ne (Or.inr (hι_v2 w1)) (Or.inl hv12), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm),
      s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
  have hmem_12 : s(v1, ι w2) ∈ outPairs := by
    simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact ⟨(hι_v1 w2).symm, Or.inl (Sym2.mem_mk_left _ _),
      s2_ne (Or.inr (hι_v2 w2)) (Or.inl hv12), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm),
      s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
  have hswap_other : ∀ {e : Sym2 (Fin (n + 2))}, e ∈ outPairs →
      e ≠ s(v1, ι w1) → e ≠ s(v1, ι w2) →
      e.map (Equiv.swap v1 v2) ∈ outPairs ∧
      e.map (Equiv.swap v1 v2) ≠ s(v1, ι w1) ∧
      e.map (Equiv.swap v1 v2) ≠ s(v1, ι w2) ∧
      e.map (Equiv.swap v1 v2) ≠ e := by
    intro e he hne1 hne2
    simp only [outPairs, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he; exact he.1
      have hcase : ∀ (v1' v2' : Fin (n + 2)) (u : Fin (n + 2)),
          v1' ≠ v2' → u ≠ v1' → u ≠ v2' →
          (s(v1', u)).map (Equiv.swap v1' v2') = s(v2', u) := fun v1' v2' u _ hu1 hu2 => by
        rw [sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
      have hmain : ∀ u : Fin (n + 2), u ≠ v1 → u ≠ v2 → u ≠ ι w1 → u ≠ ι w2 →
          s(v1, u) ≠ s(v2, u) ∧ s(v2, u) ∈ outPairs ∧ s(v1, u) ∈ outPairs ∧
          s(v2, u) ≠ s(v1, ι w1) ∧ s(v2, u) ≠ s(v1, ι w2) ∧
          s(v1, u) ≠ s(v1, ι w1) ∧ s(v1, u) ≠ s(v1, ι w2) := fun u hu1 hu2 huw1 huw2 =>
        ⟨s2_ne (Or.inl hv12) (Or.inl hu1.symm),
         by simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
            exact ⟨hu2.symm, Or.inr (Sym2.mem_mk_left _ _), s2_ne (Or.inl hv12.symm) (Or.inr hu1),
              s2_ne (Or.inr huw1) (Or.inl (hι_v2 w1).symm), s2_ne (Or.inr huw2) (Or.inl (hι_v2 w2).symm)⟩,
         by simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
            exact ⟨hu1.symm, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr hu2) (Or.inl hv12),
              s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩,
         s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w1).symm), s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w2).symm),
         s2_ne (Or.inr huw1) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inr huw2) (Or.inl (hι_v1 w2).symm)⟩
      rcases he.2.1 with hv1 | hv2
      · rw [Sym2.mem_iff] at hv1
        rcases hv1 with rfl | rfl
        · have hy2 : y ≠ v2 := fun h => he.2.2.1 (by rw [h])
          have hyw1 : y ≠ ι w1 := fun h => hne1 (by rw [h])
          have hyw2 : y ≠ ι w2 := fun h => hne2 (by rw [h])
          rw [hcase v1 v2 y hv12 hxy.symm hy2]
          have hm := hmain y hxy.symm hy2 hyw1 hyw2
          exact ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.1.symm⟩
        · have hx2 : x ≠ v2 := fun h => he.2.2.1 (by rw [h, Sym2.eq_swap])
          have hxw1 : x ≠ ι w1 := fun h => hne1 (by rw [h, Sym2.eq_swap])
          have hxw2 : x ≠ ι w2 := fun h => hne2 (by rw [h, Sym2.eq_swap])
          rw [Sym2.eq_swap, hcase v1 v2 x hv12 hxy hx2]
          have hm := hmain x hxy hx2 hxw1 hxw2
          exact ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.1.symm⟩
      · rw [Sym2.mem_iff] at hv2
        rcases hv2 with rfl | rfl
        · have hy1 : y ≠ v1 := fun h => he.2.2.1 (by rw [h, Sym2.eq_swap])
          have hyw1 : y ≠ ι w1 := fun h => he.2.2.2.1 (by rw [h])
          have hyw2 : y ≠ ι w2 := fun h => he.2.2.2.2 (by rw [h])
          rw [Equiv.swap_comm, hcase v2 v1 y hv12.symm hxy.symm hy1]
          have hm := hmain y hy1 hxy.symm hyw1 hyw2
          exact ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hm.1⟩
        · have hx1 : x ≠ v1 := fun h => he.2.2.1 (by rw [h])
          have hxw1 : x ≠ ι w1 := fun h => he.2.2.2.1 (by rw [h, Sym2.eq_swap])
          have hxw2 : x ≠ ι w2 := fun h => he.2.2.2.2 (by rw [h, Sym2.eq_swap])
          rw [Sym2.eq_swap, Equiv.swap_comm, hcase v2 v1 x hv12.symm hxy hx1]
          have hm := hmain x hx1 hxy hxw1 hxw2
          exact ⟨hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, hm.1⟩
  have hout_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs := fun e _ he => by
    rcases (Finset.mem_filter.mp he).2.1 with h | h
    · exact not_map_eq_of_mem hι_v1 h rfl
    · exact not_map_eq_of_mem hι_v2 h rfl
  have hpair_mem : ∀ e ∈ outPairs, pair e ∈ outPairs := fun e he => by
    dsimp only [pair]; split_ifs with h1 h2
    · exact hmem_12
    · exact hmem_11
    · exact (hswap_other he h1 h2).1
  have hpair_inv : ∀ e ∈ outPairs, pair (pair e) = e := fun e he => by
    by_cases h1 : e = s(v1, ι w1)
    · subst h1; simp only [pair, hne_11_12.symm, ↓reduceIte]
    · by_cases h2 : e = s(v1, ι w2)
      · subst h2; simp only [pair, hne_11_12.symm, ↓reduceIte]
      · have ho := hswap_other he h1 h2
        simp only [pair, h1, h2, ho.2.1, ho.2.2.1, ↓reduceIte, swap_sym2_invol]
  have hpair_ne : ∀ e ∈ outPairs, pair e ≠ e := fun e he => by
    dsimp only [pair]; split_ifs with h1 h2
    · exact h1 ▸ hne_11_12.symm
    · exact h2 ▸ hne_11_12
    · exact (hswap_other he h1 h2).2.2.2
  have hR0_empty : restrictEdges ι R0 = ∅ := by
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _))]
    change restrictEdges ι (insert s(v2, ι w2) ∅) = ∅
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _)),
      restrictEdges_empty]
  have hB0_eq : restrictEdges ι B0 = {e1} := by
    rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hι_v1 (Sym2.mem_mk_left _ _))]
    change restrictEdges ι (insert (e1.map ι) ∅) = {e1}
    rw [restrictEdges_insert_map ι he1_board, restrictEdges_empty]; rfl
  obtain ⟨Rf, Bf, rf, bf, _, hB0Bf, _, _, hdisjRfBf, hcovM, hrf_b, hbf_b, hdisjrfbf, hcovN,
    hcard_f, hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
    strategy_steal_pairing ι _ _ outPairs pair (Finset.filter_subset _ _) hout_disj
      hpair_mem hpair_inv hpair_ne
      (boardEdges (n + 2) \ (R0 ∪ B0)).card _ _ R0 B0 {e1} ∅ rfl hfuelM hfuelN
      (by intro e he; simp only [R0, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
          · exact (hι_v2 w1).symm
          · exact (hι_v2 w2).symm)
      (by intro e he; simp only [B0, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hv12
          · exact map_mem_boardEdges ι he1_board)
      (by rw [Finset.disjoint_left]; intro e heR heB
          simp only [R0, B0, Finset.mem_insert, Finset.mem_singleton] at heR heB
          rcases heR with rfl | rfl <;> rcases heB with h | h
          · exact s2_ne (Or.inl hv12.symm) (Or.inr (hι_v1 w1)) h
          · exact not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _) h.symm
          · exact s2_ne (Or.inl hv12.symm) (Or.inr (hι_v1 w2)) h
          · exact not_map_eq_of_mem hι_v2 (Sym2.mem_mk_left _ _) h.symm)
      (Finset.singleton_subset_iff.mpr he1_board) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by simp) (by rw [hB0_eq]) (by rw [hR0_empty])
      (fun _ => by rw [hB0_eq])
      (fun x hx hxR => by
        simp only [outPairs, R0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hxR
        rcases hxR with rfl | rfl
        · exact (hx.2.2.2.1 rfl).elim
        · exact (hx.2.2.2.2 rfl).elim)
      hWM hWN
  have hv12_Bf : s(v1, v2) ∈ Bf := hB0Bf (Finset.mem_insert_self _ _)
  have hnot_both : ¬ (s(v1, ι w1) ∈ Rf ∧ s(v1, ι w2) ∈ Rf) := fun ⟨h1, h2⟩ => by
    have hp := hpair_f s(v1, ι w1) hmem_11 h1; simp only [pair, ↓reduceIte] at hp
    exact Finset.disjoint_left.mp hdisjRfBf h2 hp
  have hdeg_v1 : (graphOf Rf).degree v1 ≤ (graphOf Bf).degree v2 := by
    refine degree_le_of_neighbor_inj (fun u => if u = ι w1 ∨ u = ι w2 then v1 else u) ?_ ?_
    · intro u huR hv1u
      have huv2 : u ≠ v2 := fun h => Finset.disjoint_left.mp hdisjRfBf (h ▸ huR) hv12_Bf
      split_ifs with h12
      · exact ⟨Sym2.eq_swap ▸ hv12_Bf, hv12.symm⟩
      · push Not at h12
        have hout : s(v1, u) ∈ outPairs := by
          simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
          exact ⟨hv1u, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr huv2) (Or.inl hv12),
            s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
        have hp := hpair_f s(v1, u) hout huR
        have hne1 : s(v1, u) ≠ s(v1, ι w1) := s2_ne (Or.inr h12.1) (Or.inl (hι_v1 w1).symm)
        have hne2 : s(v1, u) ≠ s(v1, ι w2) := s2_ne (Or.inr h12.2) (Or.inl (hι_v1 w2).symm)
        simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hv1u.symm huv2] at hp
        exact ⟨hp, huv2.symm⟩
    · intro u1 u2 h1 h2 hEq
      by_cases c1 : u1 = ι w1 ∨ u1 = ι w2 <;> by_cases c2 : u2 = ι w1 ∨ u2 = ι w2
      · rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
        · rfl
        · exact (hnot_both ⟨h1.1, h2.1⟩).elim
        · exact (hnot_both ⟨h2.1, h1.1⟩).elim
        · rfl
      · simp only [c1, c2, ↓reduceIte] at hEq; exact (h2.2 hEq).elim
      · simp only [c1, c2, ↓reduceIte] at hEq; exact (h1.2 hEq.symm).elim
      · simp only [c1, c2, ↓reduceIte] at hEq; exact hEq
  have h11_or_12 : s(v1, ι w1) ∈ Bf ∨ s(v1, ι w2) ∈ Bf := by
    rcases Finset.mem_union.mp (hcovM (Finset.mem_filter.mp hmem_11).1) with hR1 | hB1
    · right; have hp := hpair_f s(v1, ι w1) hmem_11 hR1; simp only [pair, ↓reduceIte] at hp; exact hp
    · exact Or.inl hB1
  have hdeg_v2 : (graphOf Rf).degree v2 ≤ (graphOf Bf).degree v1 := by
    have hmap_other : ∀ u : Fin (n + 2), s(v2, u) ∈ Rf → v2 ≠ u → u ≠ ι w1 → u ≠ ι w2 →
        s(v1, u) ∈ Bf ∧ v1 ≠ u := fun u huR hv2u huw1 huw2 => by
      have huv1 : u ≠ v1 := fun h => Finset.disjoint_left.mp hdisjRfBf (by rw [h, Sym2.eq_swap] at huR; exact huR) hv12_Bf
      have hout : s(v2, u) ∈ outPairs := by
        simp only [outPairs, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
        exact ⟨hv2u, Or.inr (Sym2.mem_mk_left _ _), s2_ne (Or.inl hv12.symm) (Or.inr huv1),
          s2_ne (Or.inr huw1) (Or.inl (hι_v2 w1).symm), s2_ne (Or.inr huw2) (Or.inl (hι_v2 w2).symm)⟩
      have hp := hpair_f s(v2, u) hout huR
      have hne1 : s(v2, u) ≠ s(v1, ι w1) := s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w1).symm)
      have hne2 : s(v2, u) ≠ s(v1, ι w2) := s2_ne (Or.inl hv12.symm) (Or.inl (hι_v2 w2).symm)
      simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne huv1 hv2u.symm] at hp
      exact ⟨hp, huv1.symm⟩
    rcases h11_or_12 with h11B | h12B
    · refine degree_le_of_neighbor_inj (fun u => if u = ι w2 then v2 else u) ?_ ?_
      · intro u huR hv2u; split_ifs with h2
        · exact ⟨hv12_Bf, hv12⟩
        · by_cases h1 : u = ι w1
          · subst h1; exact ⟨h11B, (hι_v1 w1).symm⟩
          · exact hmap_other u huR hv2u h1 h2
      · intro u1 u2 h1 h2 hEq
        by_cases c1 : u1 = ι w2 <;> by_cases c2 : u2 = ι w2
        · exact c1.trans c2.symm
        · simp only [c1, c2, ↓reduceIte] at hEq; exact (h2.2 hEq).elim
        · simp only [c1, c2, ↓reduceIte] at hEq; exact (h1.2 hEq.symm).elim
        · simp only [c1, c2, ↓reduceIte] at hEq; exact hEq
    · refine degree_le_of_neighbor_inj (fun u => if u = ι w1 then v2 else u) ?_ ?_
      · intro u huR hv2u; split_ifs with h1
        · exact ⟨hv12_Bf, hv12⟩
        · by_cases h2 : u = ι w2
          · subst h2; exact ⟨h12B, (hι_v1 w2).symm⟩
          · exact hmap_other u huR hv2u h1 h2
      · intro u1 u2 h1 h2 hEq
        by_cases c1 : u1 = ι w1 <;> by_cases c2 : u2 = ι w1
        · exact c1.trans c2.symm
        · simp only [c1, c2, ↓reduceIte] at hEq; exact (h2.2 hEq).elim
        · simp only [c1, c2, ↓reduceIte] at hEq; exact (h1.2 hEq.symm).elim
        · simp only [c1, c2, ↓reduceIte] at hEq; exact hEq
  have hother : ∀ a : Fin n, a ≠ w1 → a ≠ w2 → s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf := by
    intro a haw1 haw2
    have hb1 : s(v1, ι a) ∈ boardEdges (n + 2) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact (hι_v1 a).symm
    rcases Finset.mem_union.mp (hcovM hb1) with hR1 | hB1
    · right
      have hout : s(v1, ι a) ∈ outPairs := by
        simp only [outPairs, Finset.mem_filter]
        exact ⟨hb1, Or.inl (Sym2.mem_mk_left _ _), s2_ne (Or.inr (hι_v2 a)) (Or.inl hv12),
          s2_ne (Or.inl hv12) (Or.inl (hι_v1 w1).symm), s2_ne (Or.inl hv12) (Or.inl (hι_v1 w2).symm)⟩
      have hp := hpair_f s(v1, ι a) hout hR1
      have hne1 : s(v1, ι a) ≠ s(v1, ι w1) := s2_ne (Or.inr fun h => haw1 (ι.injective h)) (Or.inl (hι_v1 w1).symm)
      have hne2 : s(v1, ι a) ≠ s(v1, ι w2) := s2_ne (Or.inr fun h => haw2 (ι.injective h)) (Or.inl (hι_v1 w2).symm)
      simp only [pair, hne1, hne2, ↓reduceIte, sym2_map_mk, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hι_v1 a) (hι_v2 a)] at hp
      exact hp
    · exact Or.inl hB1
  have hy_blue : ∃ y : Fin n, ∀ a : Fin n, a ≠ y → s(v1, ι a) ∈ Bf ∨ s(v2, ι a) ∈ Bf := by
    rcases h11_or_12 with h11B | h12B
    · refine ⟨w2, fun a haw2 => ?_⟩
      by_cases haw1 : a = w1
      · subst haw1; exact Or.inl h11B
      · exact hother a haw1 haw2
    · refine ⟨w1, fun a haw1 => ?_⟩
      by_cases haw2 : a = w2
      · subst haw2; exact Or.inl h12B
      · exact hother a haw1 haw2
  exact star_kn_finish hn ι hι_v1 hι_v2 hι_surj hdisjRfBf hrf_b hbf_b hdisjrfbf hcovN
    hcard_f hrf_sub hRf_sub hdeg_v1 hdeg_v2 hy_blue hwM hwN

lemma exists_emb_avoiding_two {n : ℕ} {v1 v2 : Fin (n + 2)} (hv12 : v1 ≠ v2) :
    ∃ ι : Fin n ↪ Fin (n + 2),
      (∀ a, ι a ≠ v1) ∧ (∀ a, ι a ≠ v2) ∧ (∀ u, u ≠ v1 → u ≠ v2 → ∃ a, ι a = u) := by
  obtain ⟨v2', hv2'⟩ := Fin.exists_succAbove_eq hv12.symm
  refine ⟨v2'.succAboveEmb.trans v1.succAboveEmb, ?_, ?_, ?_⟩
  · intro a; exact v1.succAbove_ne _
  · intro a h; rw [← hv2'] at h; exact v2'.succAbove_ne a (v1.succAbove_right_injective h)
  · intro u hu1 hu2
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu1
    have hu'2 : u' ≠ v2' := fun h => hu2 (by rw [← hv2', h])
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hu'2
    exact ⟨a, rfl⟩

lemma exists_emb_avoiding_two_map_edge {n : ℕ}
    {v1 v2 x y : Fin (n + 2)} (hv12 : v1 ≠ v2) (hxy : x ≠ y)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hy1 : y ≠ v1) (hy2 : y ≠ v2)
    {e1 : Sym2 (Fin n)} (he1 : e1 ∈ boardEdges n) :
    ∃ ι : Fin n ↪ Fin (n + 2),
      (∀ a, ι a ≠ v1) ∧ (∀ a, ι a ≠ v2) ∧
      (∀ u, u ≠ v1 → u ≠ v2 → ∃ a, ι a = u) ∧
      e1.map ι = s(x, y) := by
  obtain ⟨ι0, h1, h2, hsurj⟩ := exists_emb_avoiding_two (n := n) hv12
  obtain ⟨ax, hax⟩ := hsurj x hx1 hx2
  obtain ⟨ay, hay⟩ := hsurj y hy1 hy2
  have haxy : ax ≠ ay := fun h => hxy (by rw [← hax, ← hay, h])
  induction e1 using Sym2.ind with
  | _ p q =>
    have hpq : p ≠ q := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he1; exact he1
    let σ1 : Fin n ≃ Fin n := Equiv.swap p ax
    have hσ1q : σ1 q ≠ ax := fun h => hpq (σ1.injective (h.trans (Equiv.swap_apply_left p ax).symm)).symm
    let σ2 : Fin n ≃ Fin n := Equiv.swap (σ1 q) ay
    let σ : Fin n ≃ Fin n := σ1.trans σ2
    refine ⟨σ.toEmbedding.trans ι0, fun a => h1 _, fun a => h2 _,
      fun u hu1 hu2 => by obtain ⟨a, ha⟩ := hsurj u hu1 hu2; exact ⟨σ.symm a, by simp [ha]⟩, ?_⟩
    rw [sym2_map_mk]
    have hp_eq : σ p = ax := by
      dsimp only [σ, Equiv.trans_apply, σ1, σ2]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hσ1q.symm haxy]
    have hq_eq : σ q = ay := by dsimp only [σ, Equiv.trans_apply, σ2]; rw [Equiv.swap_apply_left]
    change s(ι0 (σ p), ι0 (σ q)) = s(x, y)
    rw [hp_eq, hq_eq, hax, hay]

lemma exists_vertex_outside_finset {m : ℕ} (S : Finset (Fin m)) (h : S.card < m) :
    ∃ v : Fin m, v ∉ S := by
  have hpos : 0 < (Finset.univ \ S).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_sdiff.mp hv).2⟩

lemma not_aliceWinsStar_succ_two {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 2) := by
  intro hA; unfold AliceWinsStar BiasedFirstWins at h hA
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfreeM0 : boardEdges (n + 2) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 2) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 2)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
  have he1_board : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
  obtain ⟨eA1, heA1, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 hA
  have heA1_board : eA1 ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp heA1).1
  induction eA1 using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heA1_board; exact heA1_board
    obtain ⟨c, hc_not⟩ := exists_vertex_outside_finset ({a, b} : Finset (Fin (n + 2)))
      (by have := Finset.card_le_two (a := a) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
    have hac : a ≠ c := Ne.symm hc_not.1
    have hbc : b ≠ c := Ne.symm hc_not.2
    have hsac_free : s(a, c) ∈ boardEdges (n + 2) \ ({s(a, b)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton, mem_boardEdges_iff,
        Sym2.mk_isDiag_iff]
      exact ⟨hac, s2_ne (Or.inr hbc.symm) (Or.inl hab)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hsac_free hfuelM1 hWM1
    have hfreeM2 : boardEdges (n + 2) \ ({s(a, b)} ∪ {s(a, c)}) ≠ ∅ := by
      intro hEq
      have hcard := Finset.card_sdiff_add_card_inter (boardEdges (n + 2)) ({s(a, b)} ∪ {s(a, c)})
      rw [hEq, Finset.card_empty, zero_add] at hcard
      have h2 : 2 * (boardEdges (n + 2)).card = (n + 2) * (n + 1) := by
        simpa using two_mul_card_boardEdges (n + 2)
      have hle : (boardEdges (n + 2) ∩ ({s(a, b)} ∪ {s(a, c)})).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans ((Finset.card_union_le _ _).trans (by simp))
      have hge : 5 * 4 ≤ (n + 2) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨eA2, heA2, hfuelM3, hWM3⟩ := firstWins_true_step hfreeM2 hfuelM2 hWM2
    have heA2_board : eA2 ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp heA2).1
    have heA2_not : eA2 ∉ ({s(a, b)} ∪ {s(a, c)} : Finset (Sym2 (Fin (n + 2)))) :=
      (Finset.mem_sdiff.mp heA2).2
    have finish_S4 : ∀ d : Fin (n + 2), eA2 = s(a, d) → d ≠ a → d ≠ b → d ≠ c → False := by
      intro d hEq hda hdb hdc
      obtain ⟨ι, hι1, hι2, hι_surj⟩ := exists_emb_avoiding_two (v1 := c) (v2 := a) hac.symm
      obtain ⟨wb, hwb⟩ := hι_surj b hbc hab.symm
      obtain ⟨wd, hwd⟩ := hι_surj d hdc hda
      have hwbd : wb ≠ wd := fun h => hdb (by rw [← hwd, ← hwb, h])
      have he1M_free : e1.map ι ∈ boardEdges (n + 2) \ (insert eA2 {s(a, b)} ∪ {s(a, c)}) := by
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_singleton, not_or, not_or]
        exact ⟨map_mem_boardEdges ι he1_board,
          ⟨not_map_eq_of_mem hι2 (hEq ▸ Sym2.mem_mk_left _ _),
           not_map_eq_of_mem hι2 (Sym2.mem_mk_left _ _)⟩,
          not_map_eq_of_mem hι2 (Sym2.mem_mk_left _ _)⟩
      obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step he1M_free hfuelM3 hWM3
      have hR_eq : insert eA2 ({s(a, b)} : Finset (Sym2 (Fin (n + 2)))) = {s(a, ι wb), s(a, ι wd)} := by
        ext e; simp [hEq, hwb, hwd, or_comm]
      have hB_eq : insert (e1.map ι) ({s(a, c)} : Finset (Sym2 (Fin (n + 2)))) = {s(c, a), e1.map ι} := by
        ext e; simp [Sym2.eq_swap, or_comm]
      rw [hR_eq, hB_eq] at hfuelM4 hWM4
      exact not_win_from_S4 hn hac.symm ι hι1 hι2 hι_surj hwbd he1_board hfuelM4 hfuelN1 hWM4 hWN1
    have finish_S3_cd : ∀ d : Fin (n + 2), eA2 = s(c, d) → d ≠ a → d ≠ b → d ≠ c → False := by
      intro d hEq hda hdb hdc
      obtain ⟨ι, hι1, hι2, hι_surj⟩ := exists_emb_avoiding_two (v1 := a) (v2 := c) hac
      obtain ⟨wb, hwb⟩ := hι_surj b hab.symm hbc
      obtain ⟨wd, hwd⟩ := hι_surj d hda hdc
      have hwbd : wb ≠ wd := fun h => hdb (by rw [← hwd, ← hwb, h])
      have he1M_free : e1.map ι ∈ boardEdges (n + 2) \ (insert eA2 {s(a, b)} ∪ {s(a, c)}) := by
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_singleton, not_or, not_or]
        exact ⟨map_mem_boardEdges ι he1_board,
          ⟨not_map_eq_of_mem hι2 (hEq ▸ Sym2.mem_mk_left _ _),
           not_map_eq_of_mem hι1 (Sym2.mem_mk_left _ _)⟩,
          not_map_eq_of_mem hι1 (Sym2.mem_mk_left _ _)⟩
      obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step he1M_free hfuelM3 hWM3
      have hR_eq : insert eA2 ({s(a, b)} : Finset (Sym2 (Fin (n + 2)))) = {s(a, ι wb), s(c, ι wd)} := by
        ext e; simp [hEq, hwb, hwd, or_comm]
      have hB_eq : insert (e1.map ι) ({s(a, c)} : Finset (Sym2 (Fin (n + 2)))) = {s(a, c), e1.map ι} := by
        ext e; simp [or_comm]
      rw [hR_eq, hB_eq] at hfuelM4 hWM4
      exact not_win_from_S3 hn hac ι hι1 hι2 hι_surj hwbd he1_board hfuelM4 hfuelN1 hWM4 hWN1
    have heA2_ne_ab : eA2 ≠ s(a, b) := fun h => heA2_not (by simp [h])
    have heA2_ne_ac : eA2 ≠ s(a, c) := fun h => heA2_not (by simp [h])
    have finish_S4_b : ∀ d : Fin (n + 2), eA2 = s(b, d) → d ≠ a → d ≠ b → False := by
      intro d hEq hda hdb
      obtain ⟨v1, hv1_not⟩ := exists_vertex_outside_finset ({a, b, c, d} : Finset (Fin (n + 2)))
        (by have h1 : ({a, b, c, d} : Finset (Fin (n + 2))).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                  (by have := Finset.card_le_two (a := c) (b := d); omega)) 1)
            omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv1_not
      have hv1a : v1 ≠ a := hv1_not.1; have hv1b : v1 ≠ b := hv1_not.2.1
      have hv1c : v1 ≠ c := hv1_not.2.2.1; have hv1d : v1 ≠ d := hv1_not.2.2.2
      obtain ⟨ι, hι1, hι2, hι_surj, hι_e1⟩ :=
        exists_emb_avoiding_two_map_edge hv1b hac hv1a.symm hab hv1c.symm hbc.symm he1_board
      obtain ⟨wa, hwa⟩ := hι_surj a hv1a.symm hab
      obtain ⟨wd, hwd⟩ := hι_surj d hv1d.symm hdb
      have hwad : wa ≠ wd := fun h => hda (by rw [← hwd, ← hwa, h])
      have hv1b_free : s(v1, b) ∈ boardEdges (n + 2) \ (insert eA2 {s(a, b)} ∪ {s(a, c)}) := by
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_singleton, mem_boardEdges_iff, Sym2.mk_isDiag_iff, not_or, not_or]
        exact ⟨hv1b, ⟨hEq ▸ s2_ne (Or.inl hv1b) (Or.inl hv1d), s2_ne (Or.inl hv1a) (Or.inl hv1b)⟩,
          s2_ne (Or.inl hv1a) (Or.inl hv1c)⟩
      obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step hv1b_free hfuelM3 hWM3
      have hR_eq : insert eA2 ({s(a, b)} : Finset (Sym2 (Fin (n + 2)))) = {s(b, ι wa), s(b, ι wd)} := by
        ext e; simp [hEq, hwa, hwd, Sym2.eq_swap, or_comm]
      have hB_eq : insert s(v1, b) ({s(a, c)} : Finset (Sym2 (Fin (n + 2)))) = {s(v1, b), e1.map ι} := by
        rw [hι_e1]
      rw [hR_eq, hB_eq] at hfuelM4 hWM4
      exact not_win_from_S4 hn hv1b ι hι1 hι2 hι_surj hwad he1_board hfuelM4 hfuelN1 hWM4 hWN1
    have finish_S3_pq : ∀ p q : Fin (n + 2), eA2 = s(p, q) → p ≠ q →
        p ≠ a → p ≠ b → p ≠ c → q ≠ a → q ≠ b → q ≠ c → False := by
      intro p q hEq hpq hpa hpb hpc hqa hqb hqc
      obtain ⟨ι, hι1, hι2, hι_surj, hι_e1⟩ :=
        exists_emb_avoiding_two_map_edge hpb.symm hac hab hpa.symm hbc.symm hpc.symm he1_board
      obtain ⟨wa, hwa⟩ := hι_surj a hab hpa.symm
      obtain ⟨wq, hwq⟩ := hι_surj q hqb hpq.symm
      have hwaq : wa ≠ wq := fun h => hqa (by rw [← hwq, ← hwa, h])
      have hsbp_free : s(b, p) ∈ boardEdges (n + 2) \ (insert eA2 {s(a, b)} ∪ {s(a, c)}) := by
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_singleton, mem_boardEdges_iff, Sym2.mk_isDiag_iff, not_or, not_or]
        exact ⟨hpb.symm, ⟨hEq ▸ s2_ne (Or.inl hpb.symm) (Or.inl hqb.symm),
          s2_ne (Or.inl hab.symm) (Or.inr hpa)⟩, s2_ne (Or.inl hab.symm) (Or.inl hbc)⟩
      obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step hsbp_free hfuelM3 hWM3
      have hR_eq : insert eA2 ({s(a, b)} : Finset (Sym2 (Fin (n + 2)))) = {s(b, ι wa), s(p, ι wq)} := by
        ext e; simp [hEq, hwa, hwq, Sym2.eq_swap, or_comm]
      have hB_eq : insert s(b, p) ({s(a, c)} : Finset (Sym2 (Fin (n + 2)))) = {s(b, p), e1.map ι} := by
        rw [hι_e1]
      rw [hR_eq, hB_eq] at hfuelM4 hWM4
      exact not_win_from_S3 hn hpb.symm ι hι1 hι2 hι_surj hwaq he1_board hfuelM4 hfuelN1 hWM4 hWN1
    induction eA2 using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heA2_board; exact heA2_board
      by_cases hpa : p = a
      · subst hpa
        exact finish_S4 q rfl hpq.symm (fun h => heA2_ne_ab (by rw [h])) (fun h => heA2_ne_ac (by rw [h]))
      · by_cases hqa : q = a
        · subst hqa
          exact finish_S4 p Sym2.eq_swap hpq (fun h => heA2_ne_ab (by rw [h, Sym2.eq_swap]))
            (fun h => heA2_ne_ac (by rw [h, Sym2.eq_swap]))
        · by_cases hpb : p = b
          · subst hpb; exact finish_S4_b q rfl hqa hpq.symm
          · by_cases hqb : q = b
            · subst hqb; exact finish_S4_b p Sym2.eq_swap hpa hpq
            · by_cases hpc : p = c
              · subst hpc; exact finish_S3_cd q rfl hqa hqb hpq.symm
              · by_cases hqc : q = c
                · subst hqc; exact finish_S3_cd p Sym2.eq_swap hpa hpb hpq
                · exact finish_S3_pq p q rfl hpq hpa hpb hpc hqa hqb hqc

end StarProof

namespace NewAdvances

open Filter
open scoped Topology

private lemma f5_01 : (0 : Fin 5) ≠ 1 := fun h => nomatch h
private lemma f5_02 : (0 : Fin 5) ≠ 2 := fun h => nomatch h
private lemma f5_03 : (0 : Fin 5) ≠ 3 := fun h => nomatch h
private lemma f5_04 : (0 : Fin 5) ≠ 4 := fun h => nomatch h
private lemma f5_10 : (1 : Fin 5) ≠ 0 := fun h => nomatch h
private lemma f5_12 : (1 : Fin 5) ≠ 2 := fun h => nomatch h
private lemma f5_13 : (1 : Fin 5) ≠ 3 := fun h => nomatch h
private lemma f5_14 : (1 : Fin 5) ≠ 4 := fun h => nomatch h
private lemma f5_20 : (2 : Fin 5) ≠ 0 := fun h => nomatch h
private lemma f5_21 : (2 : Fin 5) ≠ 1 := fun h => nomatch h
private lemma f5_23 : (2 : Fin 5) ≠ 3 := fun h => nomatch h
private lemma f5_24 : (2 : Fin 5) ≠ 4 := fun h => nomatch h
private lemma f5_30 : (3 : Fin 5) ≠ 0 := fun h => nomatch h
private lemma f5_31 : (3 : Fin 5) ≠ 1 := fun h => nomatch h
private lemma f5_32 : (3 : Fin 5) ≠ 2 := fun h => nomatch h
private lemma f5_34 : (3 : Fin 5) ≠ 4 := fun h => nomatch h
private lemma f5_40 : (4 : Fin 5) ≠ 0 := fun h => nomatch h
private lemma f5_41 : (4 : Fin 5) ≠ 1 := fun h => nomatch h
private lemma f5_42 : (4 : Fin 5) ≠ 2 := fun h => nomatch h
private lemma f5_43 : (4 : Fin 5) ≠ 3 := fun h => nomatch h
private lemma f6_01 : (0 : Fin 6) ≠ 1 := fun h => nomatch h
private lemma f6_02 : (0 : Fin 6) ≠ 2 := fun h => nomatch h
private lemma f6_03 : (0 : Fin 6) ≠ 3 := fun h => nomatch h
private lemma f6_04 : (0 : Fin 6) ≠ 4 := fun h => nomatch h
private lemma f6_05 : (0 : Fin 6) ≠ 5 := fun h => nomatch h
private lemma f6_10 : (1 : Fin 6) ≠ 0 := fun h => nomatch h
private lemma f6_12 : (1 : Fin 6) ≠ 2 := fun h => nomatch h
private lemma f6_13 : (1 : Fin 6) ≠ 3 := fun h => nomatch h
private lemma f6_14 : (1 : Fin 6) ≠ 4 := fun h => nomatch h
private lemma f6_15 : (1 : Fin 6) ≠ 5 := fun h => nomatch h
private lemma f6_20 : (2 : Fin 6) ≠ 0 := fun h => nomatch h
private lemma f6_21 : (2 : Fin 6) ≠ 1 := fun h => nomatch h
private lemma f6_23 : (2 : Fin 6) ≠ 3 := fun h => nomatch h
private lemma f6_24 : (2 : Fin 6) ≠ 4 := fun h => nomatch h
private lemma f6_25 : (2 : Fin 6) ≠ 5 := fun h => nomatch h
private lemma f6_30 : (3 : Fin 6) ≠ 0 := fun h => nomatch h
private lemma f6_31 : (3 : Fin 6) ≠ 1 := fun h => nomatch h
private lemma f6_32 : (3 : Fin 6) ≠ 2 := fun h => nomatch h
private lemma f6_34 : (3 : Fin 6) ≠ 4 := fun h => nomatch h
private lemma f6_35 : (3 : Fin 6) ≠ 5 := fun h => nomatch h
private lemma f6_40 : (4 : Fin 6) ≠ 0 := fun h => nomatch h
private lemma f6_41 : (4 : Fin 6) ≠ 1 := fun h => nomatch h
private lemma f6_42 : (4 : Fin 6) ≠ 2 := fun h => nomatch h
private lemma f6_43 : (4 : Fin 6) ≠ 3 := fun h => nomatch h
private lemma f6_45 : (4 : Fin 6) ≠ 5 := fun h => nomatch h
private lemma f6_50 : (5 : Fin 6) ≠ 0 := fun h => nomatch h
private lemma f6_51 : (5 : Fin 6) ≠ 1 := fun h => nomatch h
private lemma f6_52 : (5 : Fin 6) ≠ 2 := fun h => nomatch h
private lemma f6_53 : (5 : Fin 6) ≠ 3 := fun h => nomatch h
private lemma f6_54 : (5 : Fin 6) ≠ 4 := fun h => nomatch h

private def Pairwise8 {α : Type*} (e1 e2 e3 e4 e5 e6 e7 e8 : α) : Prop :=
  e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e1 ≠ e5 ∧ e1 ≠ e6 ∧ e1 ≠ e7 ∧ e1 ≠ e8 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ e5 ∧ e2 ≠ e6 ∧ e2 ≠ e7 ∧ e2 ≠ e8 ∧ e3 ≠ e4 ∧ e3 ≠ e5 ∧ e3 ≠ e6 ∧ e3 ≠ e7 ∧ e3 ≠ e8 ∧ e4 ≠ e5 ∧ e4 ≠ e6 ∧ e4 ≠ e7 ∧ e4 ≠ e8 ∧ e5 ≠ e6 ∧ e5 ≠ e7 ∧ e5 ≠ e8 ∧ e6 ≠ e7 ∧ e6 ≠ e8 ∧ e7 ≠ e8

private def Pairwise10 {α : Type*} (e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : α) : Prop :=
  e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e1 ≠ e5 ∧ e1 ≠ e6 ∧ e1 ≠ e7 ∧ e1 ≠ e8 ∧ e1 ≠ e9 ∧ e1 ≠ e10 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ e5 ∧ e2 ≠ e6 ∧ e2 ≠ e7 ∧ e2 ≠ e8 ∧ e2 ≠ e9 ∧ e2 ≠ e10 ∧ e3 ≠ e4 ∧ e3 ≠ e5 ∧ e3 ≠ e6 ∧ e3 ≠ e7 ∧ e3 ≠ e8 ∧ e3 ≠ e9 ∧ e3 ≠ e10 ∧ e4 ≠ e5 ∧ e4 ≠ e6 ∧ e4 ≠ e7 ∧ e4 ≠ e8 ∧ e4 ≠ e9 ∧ e4 ≠ e10 ∧ e5 ≠ e6 ∧ e5 ≠ e7 ∧ e5 ≠ e8 ∧ e5 ≠ e9 ∧ e5 ≠ e10 ∧ e6 ≠ e7 ∧ e6 ≠ e8 ∧ e6 ≠ e9 ∧ e6 ≠ e10 ∧ e7 ≠ e8 ∧ e7 ≠ e9 ∧ e7 ≠ e10 ∧ e8 ≠ e9 ∧ e8 ≠ e10 ∧ e9 ≠ e10

lemma mem_board_of_ne {m : ℕ} {a b : Fin m} (h : a ≠ b) :
    s(a, b) ∈ boardEdges m := by
  rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact h

lemma pair_sub_board {m : ℕ} {a1 b1 a2 b2 : Fin m} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    ({s(a1, b1), s(a2, b2)} : Finset (Sym2 (Fin m))) ⊆ boardEdges m :=
  Finset.insert_subset (mem_board_of_ne h1) (Finset.singleton_subset_iff.mpr (mem_board_of_ne h2))

lemma pair_disjoint_pair {α : Type*} [DecidableEq α] {r1 r2 b1 b2 : α}
    (h11 : r1 ≠ b1) (h12 : r1 ≠ b2) (h21 : r2 ≠ b1) (h22 : r2 ≠ b2) :
    Disjoint ({r1, r2} : Finset α) {b1, b2} := by
  rw [Finset.disjoint_left]
  intro x hxR hxB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxR hxB
  rcases hxR with rfl | rfl <;> rcases hxB with h | h
  · exact h11 h
  · exact h12 h
  · exact h21 h
  · exact h22 h

lemma not_mem_pair {α : Type*} [DecidableEq α] {x a b : α} (h1 : x ≠ a) (h2 : x ≠ b) :
    x ∉ ({a, b} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩

lemma eight_in_board {m : ℕ}
    {u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7 u8 v8 : Fin m}
    (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (h3 : u3 ≠ v3) (h4 : u4 ≠ v4)
    (h5 : u5 ≠ v5) (h6 : u6 ≠ v6) (h7 : u7 ≠ v7) (h8 : u8 ≠ v8) :
    s(u1, v1) ∈ boardEdges m ∧ s(u2, v2) ∈ boardEdges m ∧
    s(u3, v3) ∈ boardEdges m ∧ s(u4, v4) ∈ boardEdges m ∧
    s(u5, v5) ∈ boardEdges m ∧ s(u6, v6) ∈ boardEdges m ∧
    s(u7, v7) ∈ boardEdges m ∧ s(u8, v8) ∈ boardEdges m :=
  ⟨mem_board_of_ne h1, mem_board_of_ne h2, mem_board_of_ne h3, mem_board_of_ne h4,
   mem_board_of_ne h5, mem_board_of_ne h6, mem_board_of_ne h7, mem_board_of_ne h8⟩

lemma ten_in_board {m : ℕ}
    {u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7 u8 v8 u9 v9 u10 v10 : Fin m}
    (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (h3 : u3 ≠ v3) (h4 : u4 ≠ v4) (h5 : u5 ≠ v5)
    (h6 : u6 ≠ v6) (h7 : u7 ≠ v7) (h8 : u8 ≠ v8) (h9 : u9 ≠ v9) (h10 : u10 ≠ v10) :
    s(u1, v1) ∈ boardEdges m ∧ s(u2, v2) ∈ boardEdges m ∧
    s(u3, v3) ∈ boardEdges m ∧ s(u4, v4) ∈ boardEdges m ∧
    s(u5, v5) ∈ boardEdges m ∧ s(u6, v6) ∈ boardEdges m ∧
    s(u7, v7) ∈ boardEdges m ∧ s(u8, v8) ∈ boardEdges m ∧
    s(u9, v9) ∈ boardEdges m ∧ s(u10, v10) ∈ boardEdges m :=
  ⟨mem_board_of_ne h1, mem_board_of_ne h2, mem_board_of_ne h3, mem_board_of_ne h4, mem_board_of_ne h5,
   mem_board_of_ne h6, mem_board_of_ne h7, mem_board_of_ne h8, mem_board_of_ne h9, mem_board_of_ne h10⟩

/-! ### Pure Alice-Turn Pairing Engine -/

lemma pure_pairing_alice {m : ℕ}
    (winM : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop)
    (outPairs : Finset (Sym2 (Fin m)))
    (pair : Sym2 (Fin m) → Sym2 (Fin m))
    (hout_sub : outPairs ⊆ boardEdges m)
    (hpair_mem : ∀ x ∈ outPairs, pair x ∈ outPairs)
    (hpair_inv : ∀ x ∈ outPairs, pair (pair x) = x)
    (hpair_ne : ∀ x ∈ outPairs, pair x ≠ x) :
    ∀ k : ℕ, ∀ (fuelM : ℕ) (R B : Finset (Sym2 (Fin m))),
      (boardEdges m \ (R ∪ B)).card = k →
      k ≤ fuelM →
      R ⊆ boardEdges m → B ⊆ boardEdges m → Disjoint R B →
      (∀ x ∈ outPairs, x ∈ R → pair x ∈ B) →
      FirstWins m 1 1 winM fuelM true R B →
      ∃ Rf Bf : Finset (Sym2 (Fin m)),
        R ⊆ Rf ∧ B ⊆ Bf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
        Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
        (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuelM R B hk hfuelM hR hB hdisjRB hpairRB hWM
    by_cases hfreeM : boardEdges m \ (R ∪ B) = ∅
    · exact ⟨R, B, Finset.Subset.refl _, Finset.Subset.refl _, hR, hB, hdisjRB,
        Finset.sdiff_eq_empty_iff_subset.mp hfreeM, hpairRB,
        CliqueProof.firstWins_base_of_empty hfreeM hWM⟩
    · obtain ⟨eA, heA, hfuelM1, hWM1⟩ := CliqueProof.firstWins_true_step hfreeM (hk.symm ▸ hfuelM) hWM
      have heA_board : eA ∈ boardEdges m := (Finset.mem_sdiff.mp heA).1
      have heA_notRB : eA ∉ R ∪ B := (Finset.mem_sdiff.mp heA).2
      have heA_notB : eA ∉ B := fun h => heA_notRB (Finset.mem_union_right _ h)
      set R' := insert eA R
      have hR'_board : R' ⊆ boardEdges m := Finset.insert_subset heA_board hR
      have hdisjR'B : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨heA_notB, hdisjRB⟩
      have hk1 : (boardEdges m \ (R' ∪ B)).card + 1 = k := by
        rw [← hk, Finset.insert_union]; exact CliqueProof.sdiff_insert_card_eq heA
      have hstep : ∀ eB ∈ boardEdges m \ (R' ∪ B),
          (∀ x ∈ outPairs, x ∈ R' → pair x ∈ insert eB B) →
          ∃ Rf Bf : Finset (Sym2 (Fin m)),
            R ⊆ Rf ∧ B ⊆ Bf ∧ Rf ⊆ boardEdges m ∧ Bf ⊆ boardEdges m ∧
            Disjoint Rf Bf ∧ boardEdges m ⊆ Rf ∪ Bf ∧
            (∀ x ∈ outPairs, x ∈ Rf → pair x ∈ Bf) ∧ winM Rf Bf := by
        intro eB heB hpair'
        obtain ⟨hfuelM2, hWM2⟩ := CliqueProof.firstWins_false_step heB hfuelM1 hWM1
        have heB_board : eB ∈ boardEdges m := (Finset.mem_sdiff.mp heB).1
        have heB_not : eB ∉ R' ∪ B := (Finset.mem_sdiff.mp heB).2
        have hdisj' : Disjoint R' (insert eB B) :=
          Finset.disjoint_insert_right.mpr ⟨fun h => heB_not (Finset.mem_union_left _ h), hdisjR'B⟩
        have hk2 : (boardEdges m \ (R' ∪ insert eB B)).card < k := by
          have := CliqueProof.sdiff_insert_card_eq heB; rw [Finset.union_insert]; omega
        obtain ⟨Rf, Bf, hR'Rf, hB'Bf, hRf_b, hBf_b, hd, hcov, hp, hw⟩ :=
          ih _ hk2 (fuelM - 1 - 1) R' (insert eB B) rfl hfuelM2 hR'_board
            (Finset.insert_subset heB_board hB) hdisj' hpair' hWM2
        exact ⟨Rf, Bf, (Finset.subset_insert _ _).trans hR'Rf,
          (Finset.subset_insert _ _).trans hB'Bf, hRf_b, hBf_b, hd, hcov, hp, hw⟩
      by_cases heA_out : eA ∈ outPairs
      · have hpeA_out : pair eA ∈ outPairs := hpair_mem eA heA_out
        by_cases hpeA_B : pair eA ∈ B
        · have hpairR' : ∀ x ∈ outPairs, x ∈ R' → pair x ∈ B := by
            intro x hx hxR'
            rcases Finset.mem_insert.mp hxR' with rfl | hxR
            · exact hpeA_B
            · exact hpairRB x hx hxR
          by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
          · exact ⟨R', B, Finset.subset_insert _ _, Finset.Subset.refl _, hR'_board, hB, hdisjR'B,
              Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hpairR',
              CliqueProof.firstWins_base_of_empty hfreeM1 hWM1⟩
          · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
            exact hstep eB heB (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))
        · have hpeA_notR : pair eA ∉ R := fun h =>
            heA_notB (hpair_inv eA heA_out ▸ hpairRB _ hpeA_out h)
          have hpeA_free : pair eA ∈ boardEdges m \ (R' ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨hout_sub hpeA_out, ?_⟩
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨hpair_ne eA heA_out, hpeA_notR⟩, hpeA_B⟩
          exact hstep (pair eA) hpeA_free (fun x hx hxR' => by
            rcases Finset.mem_insert.mp hxR' with rfl | hxR
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hpairRB x hx hxR))
      · have hpairR' : ∀ x ∈ outPairs, x ∈ R' → pair x ∈ B := by
          intro x hx hxR'
          rcases Finset.mem_insert.mp hxR' with rfl | hxR
          · exact (heA_out hx).elim
          · exact hpairRB x hx hxR
        by_cases hfreeM1 : boardEdges m \ (R' ∪ B) = ∅
        · exact ⟨R', B, Finset.subset_insert _ _, Finset.Subset.refl _, hR'_board, hB, hdisjR'B,
            Finset.sdiff_eq_empty_iff_subset.mp hfreeM1, hpairR',
            CliqueProof.firstWins_base_of_empty hfreeM1 hWM1⟩
        · obtain ⟨eB, heB⟩ := Finset.ne_empty_iff_nonempty.mp hfreeM1
          exact hstep eB heB (fun x hx hxR' => Finset.mem_insert_of_mem (hpairR' x hx hxR'))

set_option maxHeartbeats 800000 in
lemma four_pairs_from_alice {m : ℕ}
    {winM : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
    {fuelM : ℕ} {R B : Finset (Sym2 (Fin m))}
    (a1 b1 a2 b2 a3 b3 a4 b4 : Sym2 (Fin m))
    (hfuelM : (boardEdges m \ (R ∪ B)).card ≤ fuelM)
    (hR : R ⊆ boardEdges m) (hB : B ⊆ boardEdges m) (hdisjRB : Disjoint R B)
    (hboard : a1 ∈ boardEdges m ∧ b1 ∈ boardEdges m ∧ a2 ∈ boardEdges m ∧ b2 ∈ boardEdges m ∧
              a3 ∈ boardEdges m ∧ b3 ∈ boardEdges m ∧ a4 ∈ boardEdges m ∧ b4 ∈ boardEdges m)
    (hnotR : a1 ∉ R ∧ b1 ∉ R ∧ a2 ∉ R ∧ b2 ∉ R ∧ a3 ∉ R ∧ b3 ∉ R ∧ a4 ∉ R ∧ b4 ∉ R)
    (hpw : Pairwise8 a1 b1 a2 b2 a3 b3 a4 b4)
    (hW : FirstWins m 1 1 winM fuelM true R B)
    (hleaves : ∀ Rf Bf : Finset (Sym2 (Fin m)),
      Rf ⊆ boardEdges m → Bf ⊆ boardEdges m → Disjoint Rf Bf → boardEdges m ⊆ Rf ∪ Bf →
      B ⊆ Bf →
      (a1 ∈ Bf ∨ b1 ∈ Bf) → (a2 ∈ Bf ∨ b2 ∈ Bf) → (a3 ∈ Bf ∨ b3 ∈ Bf) → (a4 ∈ Bf ∨ b4 ∈ Bf) →
      ¬ winM Rf Bf) : False := by
  rcases hboard with ⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4⟩
  rcases hnotR with ⟨hna1, hnb1, hna2, hnb2, hna3, hnb3, hna4, hnb4⟩
  rcases hpw with ⟨h12, h13, h14, h15, h16, h17, h18,
    h23, h24, h25, h26, h27, h28,
    h34, h35, h36, h37, h38,
    h45, h46, h47, h48,
    h56, h57, h58,
    h67, h68,
    h78⟩
  set outPairs : Finset (Sym2 (Fin m)) := {a1, b1, a2, b2, a3, b3, a4, b4}
  let pair' : Sym2 (Fin m) → Sym2 (Fin m) := fun x =>
    if x = a1 then b1 else if x = b1 then a1 else
    if x = a2 then b2 else if x = b2 then a2 else
    if x = a3 then b3 else if x = b3 then a3 else
    if x = a4 then b4 else a4
  have hout_sub : outPairs ⊆ boardEdges m := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpair_mem : ∀ x ∈ outPairs, pair' x ∈ outPairs := by
    intro x _; dsimp only [pair']; split_ifs <;> simp [outPairs]
  have hpair_inv : ∀ x ∈ outPairs, pair' (pair' x) = x := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [pair'] <;>
      simp [h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm, h16, h16.symm, h17, h17.symm, h18, h18.symm,
            h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm, h27, h27.symm, h28, h28.symm,
            h34, h34.symm, h35, h35.symm, h36, h36.symm, h37, h37.symm, h38, h38.symm,
            h45, h45.symm, h46, h46.symm, h47, h47.symm, h48, h48.symm,
            h56, h56.symm, h57, h57.symm, h58, h58.symm,
            h67, h67.symm, h68, h68.symm, h78, h78.symm]
  have hpair_ne : ∀ x ∈ outPairs, pair' x ≠ x := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [pair'] <;>
      simp [h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm, h16, h16.symm, h17, h17.symm, h18, h18.symm,
            h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm, h27, h27.symm, h28, h28.symm,
            h34, h34.symm, h35, h35.symm, h36, h36.symm, h37, h37.symm, h38, h38.symm,
            h45, h45.symm, h46, h46.symm, h47, h47.symm, h48, h48.symm,
            h56, h56.symm, h57, h57.symm, h58, h58.symm,
            h67, h67.symm, h68, h68.symm, h78, h78.symm]
  have hinit : ∀ x ∈ outPairs, x ∈ R → pair' x ∈ B := by
    intro x hx hxR; exfalso
    simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  obtain ⟨Rf, Bf, _, hBBf, hRfb, hBfb, hdisj, hcov, hpf, hw⟩ :=
    pure_pairing_alice winM outPairs pair' hout_sub hpair_mem hpair_inv hpair_ne
      (boardEdges m \ (R ∪ B)).card fuelM R B rfl hfuelM hR hB hdisjRB hinit hW
  have ho1 : a1 ∈ Bf ∨ b1 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha1) with h | h
    · right; have hp := hpf a1 (by simp [outPairs]) h; dsimp only [pair'] at hp; simp at hp; exact hp
    · exact Or.inl h
  have ho2 : a2 ∈ Bf ∨ b2 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha2) with h | h
    · right; have hp := hpf a2 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h13.symm, h23.symm] at hp; exact hp
    · exact Or.inl h
  have ho3 : a3 ∈ Bf ∨ b3 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha3) with h | h
    · right; have hp := hpf a3 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h15.symm, h25.symm, h35.symm, h45.symm] at hp; exact hp
    · exact Or.inl h
  have ho4 : a4 ∈ Bf ∨ b4 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha4) with h | h
    · right; have hp := hpf a4 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h17.symm, h27.symm, h37.symm, h47.symm, h57.symm, h67.symm] at hp; exact hp
    · exact Or.inl h
  exact hleaves Rf Bf hRfb hBfb hdisj hcov hBBf ho1 ho2 ho3 ho4 hw

set_option maxHeartbeats 800000 in
lemma five_pairs_from_alice {m : ℕ}
    {winM : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
    {fuelM : ℕ} {R B : Finset (Sym2 (Fin m))}
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Sym2 (Fin m))
    (hfuelM : (boardEdges m \ (R ∪ B)).card ≤ fuelM)
    (hR : R ⊆ boardEdges m) (hB : B ⊆ boardEdges m) (hdisjRB : Disjoint R B)
    (hboard : a1 ∈ boardEdges m ∧ b1 ∈ boardEdges m ∧ a2 ∈ boardEdges m ∧ b2 ∈ boardEdges m ∧
              a3 ∈ boardEdges m ∧ b3 ∈ boardEdges m ∧ a4 ∈ boardEdges m ∧ b4 ∈ boardEdges m ∧
              a5 ∈ boardEdges m ∧ b5 ∈ boardEdges m)
    (hnotR : a1 ∉ R ∧ b1 ∉ R ∧ a2 ∉ R ∧ b2 ∉ R ∧ a3 ∉ R ∧ b3 ∉ R ∧
             a4 ∉ R ∧ b4 ∉ R ∧ a5 ∉ R ∧ b5 ∉ R)
    (hpw : Pairwise10 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5)
    (hW : FirstWins m 1 1 winM fuelM true R B)
    (hleaves : ∀ Rf Bf : Finset (Sym2 (Fin m)),
      Rf ⊆ boardEdges m → Bf ⊆ boardEdges m → Disjoint Rf Bf → boardEdges m ⊆ Rf ∪ Bf →
      B ⊆ Bf →
      (a1 ∈ Bf ∨ b1 ∈ Bf) → (a2 ∈ Bf ∨ b2 ∈ Bf) → (a3 ∈ Bf ∨ b3 ∈ Bf) →
      (a4 ∈ Bf ∨ b4 ∈ Bf) → (a5 ∈ Bf ∨ b5 ∈ Bf) →
      ¬ winM Rf Bf) : False := by
  rcases hboard with ⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5⟩
  rcases hnotR with ⟨hna1, hnb1, hna2, hnb2, hna3, hnb3, hna4, hnb4, hna5, hnb5⟩
  rcases hpw with ⟨h12, h13, h14, h15, h16, h17, h18, h19, h1_10,
    h23, h24, h25, h26, h27, h28, h29, h2_10,
    h34, h35, h36, h37, h38, h39, h3_10,
    h45, h46, h47, h48, h49, h4_10,
    h56, h57, h58, h59, h5_10,
    h67, h68, h69, h6_10,
    h78, h79, h7_10,
    h89, h8_10,
    h9_10⟩
  set outPairs : Finset (Sym2 (Fin m)) := {a1, b1, a2, b2, a3, b3, a4, b4, a5, b5}
  let pair' : Sym2 (Fin m) → Sym2 (Fin m) := fun x =>
    if x = a1 then b1 else if x = b1 then a1 else
    if x = a2 then b2 else if x = b2 then a2 else
    if x = a3 then b3 else if x = b3 then a3 else
    if x = a4 then b4 else if x = b4 then a4 else
    if x = a5 then b5 else a5
  have hout_sub : outPairs ⊆ boardEdges m := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpair_mem : ∀ x ∈ outPairs, pair' x ∈ outPairs := by
    intro x _; dsimp only [pair']; split_ifs <;> simp [outPairs]
  have hpair_inv : ∀ x ∈ outPairs, pair' (pair' x) = x := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [pair'] <;>
      simp [h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm, h16, h16.symm,
            h17, h17.symm, h18, h18.symm, h19, h19.symm, h1_10, h1_10.symm,
            h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm, h27, h27.symm,
            h28, h28.symm, h29, h29.symm, h2_10, h2_10.symm,
            h34, h34.symm, h35, h35.symm, h36, h36.symm, h37, h37.symm, h38, h38.symm,
            h39, h39.symm, h3_10, h3_10.symm,
            h45, h45.symm, h46, h46.symm, h47, h47.symm, h48, h48.symm, h49, h49.symm, h4_10, h4_10.symm,
            h56, h56.symm, h57, h57.symm, h58, h58.symm, h59, h59.symm, h5_10, h5_10.symm,
            h67, h67.symm, h68, h68.symm, h69, h69.symm, h6_10, h6_10.symm,
            h78, h78.symm, h79, h79.symm, h7_10, h7_10.symm,
            h89, h89.symm, h8_10, h8_10.symm, h9_10, h9_10.symm]
  have hpair_ne : ∀ x ∈ outPairs, pair' x ≠ x := by
    intro x hx; simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [pair'] <;>
      simp [h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm, h16, h16.symm,
            h17, h17.symm, h18, h18.symm, h19, h19.symm, h1_10, h1_10.symm,
            h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm, h27, h27.symm,
            h28, h28.symm, h29, h29.symm, h2_10, h2_10.symm,
            h34, h34.symm, h35, h35.symm, h36, h36.symm, h37, h37.symm, h38, h38.symm,
            h39, h39.symm, h3_10, h3_10.symm,
            h45, h45.symm, h46, h46.symm, h47, h47.symm, h48, h48.symm, h49, h49.symm, h4_10, h4_10.symm,
            h56, h56.symm, h57, h57.symm, h58, h58.symm, h59, h59.symm, h5_10, h5_10.symm,
            h67, h67.symm, h68, h68.symm, h69, h69.symm, h6_10, h6_10.symm,
            h78, h78.symm, h79, h79.symm, h7_10, h7_10.symm,
            h89, h89.symm, h8_10, h8_10.symm, h9_10, h9_10.symm]
  have hinit : ∀ x ∈ outPairs, x ∈ R → pair' x ∈ B := by
    intro x hx hxR; exfalso
    simp only [outPairs, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  obtain ⟨Rf, Bf, _, hBBf, hRfb, hBfb, hdisj, hcov, hpf, hw⟩ :=
    pure_pairing_alice winM outPairs pair' hout_sub hpair_mem hpair_inv hpair_ne
      (boardEdges m \ (R ∪ B)).card fuelM R B rfl hfuelM hR hB hdisjRB hinit hW
  have ho1 : a1 ∈ Bf ∨ b1 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha1) with h | h
    · right; have hp := hpf a1 (by simp [outPairs]) h; dsimp only [pair'] at hp; simp at hp; exact hp
    · exact Or.inl h
  have ho2 : a2 ∈ Bf ∨ b2 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha2) with h | h
    · right; have hp := hpf a2 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h13.symm, h23.symm] at hp; exact hp
    · exact Or.inl h
  have ho3 : a3 ∈ Bf ∨ b3 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha3) with h | h
    · right; have hp := hpf a3 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h15.symm, h25.symm, h35.symm, h45.symm] at hp; exact hp
    · exact Or.inl h
  have ho4 : a4 ∈ Bf ∨ b4 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha4) with h | h
    · right; have hp := hpf a4 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h17.symm, h27.symm, h37.symm, h47.symm, h57.symm, h67.symm] at hp; exact hp
    · exact Or.inl h
  have ho5 : a5 ∈ Bf ∨ b5 ∈ Bf := by
    rcases Finset.mem_union.mp (hcov ha5) with h | h
    · right; have hp := hpf a5 (by simp [outPairs]) h; dsimp only [pair'] at hp
      simp [h19.symm, h29.symm, h39.symm, h49.symm, h59.symm, h69.symm, h79.symm, h89.symm] at hp
      exact hp
    · exact Or.inl h
  exact hleaves Rf Bf hRfb hBfb hdisj hcov hBBf ho1 ho2 ho3 ho4 ho5 hw

/-! ### Permutation Equivariance of `FirstWins` -/

def mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    Finset (Sym2 (Fin m)) :=
  s.image (Sym2.map σ)

lemma mapEdges_inj {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Function.Injective (Sym2.map (σ : Fin m → Fin m)) :=
  Sym2.map.injective σ.injective

lemma mapEdges_empty {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    mapEdges σ (∅ : Finset (Sym2 (Fin m))) = ∅ :=
  Finset.image_empty _

lemma mapEdges_union {m : ℕ} (σ : Equiv.Perm (Fin m)) (s t : Finset (Sym2 (Fin m))) :
    mapEdges σ (s ∪ t) = mapEdges σ s ∪ mapEdges σ t :=
  Finset.image_union _ _

lemma mapEdges_sdiff {m : ℕ} (σ : Equiv.Perm (Fin m)) (s t : Finset (Sym2 (Fin m))) :
    mapEdges σ (s \ t) = mapEdges σ s \ mapEdges σ t := by
  ext x; simp only [mapEdges, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨⟨y, hy1, rfl⟩, fun ⟨z, hz, hEq⟩ => hy2 (mapEdges_inj σ hEq ▸ hz)⟩
  · rintro ⟨⟨y, hy1, rfl⟩, hnot⟩
    exact ⟨y, ⟨hy1, fun hy2 => hnot ⟨y, hy2, rfl⟩⟩, rfl⟩

lemma mem_mapEdges_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) {s : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin m)} :
    Sym2.map σ e ∈ mapEdges σ s ↔ e ∈ s := by
  simp only [mapEdges, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hEq⟩ => mapEdges_inj σ hEq ▸ hy, fun h => ⟨e, h, rfl⟩⟩

lemma mapEdges_symm_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    mapEdges σ.symm (mapEdges σ s) = s := by
  ext e; simp only [mapEdges, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have : Sym2.map σ.symm (Sym2.map σ y) = y := by
      induction y using Sym2.ind with | _ a b => simp
    rwa [this]
  · intro he
    refine ⟨Sym2.map σ e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with | _ a b => simp

lemma mapEdges_mapEdges_symm {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    mapEdges σ (mapEdges σ.symm s) = s := by
  simpa using mapEdges_symm_mapEdges σ.symm s

lemma mapEdges_boardEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    mapEdges σ (boardEdges m) = boardEdges m := by
  ext e; simp only [mapEdges, Finset.mem_image, CliqueProof.mem_boardEdges_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    induction y using Sym2.ind with
    | _ a b =>
      rw [CliqueProof.sym2_map_mk, Sym2.mk_isDiag_iff]
      rw [Sym2.mk_isDiag_iff] at hy
      exact fun h => hy (σ.injective h)
  · intro he
    refine ⟨Sym2.map σ.symm e, ?_, ?_⟩
    · induction e using Sym2.ind with
      | _ a b =>
        rw [CliqueProof.sym2_map_mk, Sym2.mk_isDiag_iff]
        rw [Sym2.mk_isDiag_iff] at he
        exact fun h => he (σ.symm.injective h)
    · induction e using Sym2.ind with | _ a b => simp

lemma mapEdges_card {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    (mapEdges σ s).card = s.card :=
  Finset.card_image_of_injective s (mapEdges_inj σ)

lemma firstWins_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m))
    {win : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
    (hwin : ∀ r b, win r b → win (mapEdges σ r) (mapEdges σ b)) :
    ∀ (fuel : ℕ) (turn : Bool) (R B : Finset (Sym2 (Fin m))),
      FirstWins m 1 1 win fuel turn R B →
      FirstWins m 1 1 win fuel turn (mapEdges σ R) (mapEdges σ B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro turn R B hW; exact hwin R B hW
  | succ f ih =>
    intro turn R B hW
    have hfree_eq : boardEdges m \ (mapEdges σ R ∪ mapEdges σ B) =
        mapEdges σ (boardEdges m \ (R ∪ B)) := by
      rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union]
    by_cases hfree : boardEdges m \ (R ∪ B) = ∅
    · have hfree' : boardEdges m \ (mapEdges σ R ∪ mapEdges σ B) = ∅ := by
        rw [hfree_eq, hfree]; simp [mapEdges]
      simp only [FirstWins, hfree, hfree', ↓reduceIte] at hW ⊢
      exact hwin R B hW
    · have hfree' : boardEdges m \ (mapEdges σ R ∪ mapEdges σ B) ≠ ∅ := by
        intro hEq
        have := congrArg (mapEdges σ.symm) (hfree_eq.symm.trans hEq)
        rw [mapEdges_symm_mapEdges] at this
        exact hfree (by simpa [mapEdges] using this)
      simp only [FirstWins, hfree, hfree', ↓reduceIte] at hW ⊢
      cases turn with
      | true =>
        simp only [↓reduceIte] at hW ⊢
        obtain ⟨S, hS_sub, hS_card, hW'⟩ := hW
        refine ⟨mapEdges σ S, ?_, ?_, ?_⟩
        · rw [hfree_eq]; exact Finset.image_subset_image hS_sub
        · rw [hfree_eq, mapEdges_card, mapEdges_card, hS_card]
        · rw [← mapEdges_union]; exact ih false (R ∪ S) B hW'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
        intro S' hS'_sub hS'_card
        set S := mapEdges σ.symm S'
        have hS_sub : S ⊆ boardEdges m \ (R ∪ B) := by
          have := Finset.image_subset_image (f := Sym2.map σ.symm) hS'_sub
          change mapEdges σ.symm S' ⊆ mapEdges σ.symm (boardEdges m \ (mapEdges σ R ∪ mapEdges σ B)) at this
          rw [hfree_eq, mapEdges_symm_mapEdges] at this
          exact this
        have hS_card : S.card = min 1 (boardEdges m \ (R ∪ B)).card := by
          dsimp only [S]; rw [mapEdges_card, hS'_card, hfree_eq, mapEdges_card]
        have hstep := ih true R (B ∪ S) (hW S hS_sub hS_card)
        have hBS : mapEdges σ (B ∪ S) = mapEdges σ B ∪ S' := by
          rw [mapEdges_union, mapEdges_mapEdges_symm]
        rw [hBS] at hstep; exact hstep

lemma degree_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) (v : Fin m) :
    (graphOf (mapEdges σ s)).degree (σ v) = (graphOf s).degree v := by
  rw [StarProof.degree_graphOf, StarProof.degree_graphOf]
  set S1 := Finset.univ.filter fun u : Fin m => s(v, u) ∈ s ∧ v ≠ u
  set S2 := Finset.univ.filter fun u : Fin m => s(σ v, u) ∈ mapEdges σ s ∧ σ v ≠ u
  have hEq : S2 = S1.map σ.toEmbedding := by
    ext u; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro ⟨hm, hne⟩
      refine ⟨σ.symm u, ⟨?_, fun h => hne (by rw [h, Equiv.apply_symm_apply])⟩, Equiv.apply_symm_apply _ _⟩
      have hm' : Sym2.map σ s(v, σ.symm u) ∈ mapEdges σ s := by
        rw [CliqueProof.sym2_map_mk, Equiv.apply_symm_apply]; exact hm
      exact (mem_mapEdges_iff σ).mp hm'
    · rintro ⟨a, ⟨hm, hne⟩, rfl⟩
      refine ⟨?_, fun h => hne (σ.injective h)⟩
      have hm' : Sym2.map σ s(v, a) ∈ mapEdges σ s := (mem_mapEdges_iff σ).mpr hm
      simpa [CliqueProof.sym2_map_mk] using hm'
  rw [hEq, Finset.card_map]

lemma maxDegree_le_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    (graphOf s).maxDegree ≤ (graphOf (mapEdges σ s)).maxDegree := by
  by_cases hm : m = 0
  · subst hm; simp
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨v, hv⟩ := (graphOf s).exists_maximal_degree_vertex
    rw [hv, ← degree_mapEdges σ s v]
    exact (graphOf (mapEdges σ s)).degree_le_maxDegree (σ v)

lemma maxDegree_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    (graphOf (mapEdges σ s)).maxDegree = (graphOf s).maxDegree := by
  apply le_antisymm
  · have := maxDegree_le_mapEdges σ.symm (mapEdges σ s)
    rwa [mapEdges_symm_mapEdges] at this
  · exact maxDegree_le_mapEdges σ s

lemma cliqueNum_le_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    (graphOf s).cliqueNum ≤ (graphOf (mapEdges σ s)).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf s).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  let C' : Finset (Fin m) := C.map σ.toEmbedding
  have hcl' : (graphOf (mapEdges σ s)).IsClique (C' : Set (Fin m)) := by
    intro x hx y hy hxy
    simp only [C', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg σ h)
    have hadj := (SimpleGraph.fromEdgeSet_adj _).mp (hC.1 ha hb hab)
    rw [graphOf, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, hxy⟩
    have hm : Sym2.map σ s(a, b) ∈ mapEdges σ s := (mem_mapEdges_iff σ).mpr hadj.1
    simpa [CliqueProof.sym2_map_mk] using hm
  have hcard : C'.card = C.card := Finset.card_map _
  rw [← hC.2, ← hcard]
  exact CliqueProof.card_le_cliqueNum hcl'

lemma cliqueNum_mapEdges {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Sym2 (Fin m))) :
    (graphOf (mapEdges σ s)).cliqueNum = (graphOf s).cliqueNum := by
  apply le_antisymm
  · have := cliqueNum_le_mapEdges σ.symm (mapEdges σ s)
    rwa [mapEdges_symm_mapEdges] at this
  · exact cliqueNum_le_mapEdges σ s

lemma perm_map_edge_to_01 {m : ℕ} (hm : 2 ≤ m) {u v : Fin m} (huv : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin m),
      σ u = ⟨0, by omega⟩ ∧ σ v = ⟨1, by omega⟩ := by
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let σ1 : Equiv.Perm (Fin m) := Equiv.swap u z0
  have hv1_ne : σ1 v ≠ z0 := by
    intro h
    have : σ1 v = σ1 u := h.trans (Equiv.swap_apply_left u z0).symm
    exact huv (σ1.injective this).symm
  let σ2 : Equiv.Perm (Fin m) := Equiv.swap (σ1 v) z1
  refine ⟨σ1.trans σ2, ?_, ?_⟩
  · dsimp only [Equiv.trans_apply, σ1, σ2]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv1_ne.symm h01]
  · dsimp only [Equiv.trans_apply, σ2]; rw [Equiv.swap_apply_left]

/-! ### Fast Degree and Clique Leaf Combinators (0 `decide`) -/

lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have hx := x.isLt
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
  rcases hv with h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have hx := x.isLt
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by omega
  rcases hv with h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

lemma deg6_ge_1 {Bf : Finset (Sym2 (Fin 6))} (v u1 : Fin 6)
    (hv1 : v ≠ u1) (hm1 : s(v, u1) ∈ Bf) :
    1 ≤ (graphOf Bf).degree v := by
  rw [StarProof.degree_graphOf]
  have hsub : ({u1} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun u => s(v, u) ∈ Bf ∧ v ≠ u) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hv1⟩)
  simpa using Finset.card_le_card hsub

lemma deg6_ge_2 {Bf : Finset (Sym2 (Fin 6))} (v u1 u2 : Fin 6)
    (hv1 : v ≠ u1) (hv2 : v ≠ u2) (h12 : u1 ≠ u2)
    (hm1 : s(v, u1) ∈ Bf) (hm2 : s(v, u2) ∈ Bf) :
    2 ≤ (graphOf Bf).degree v := by
  rw [StarProof.degree_graphOf]
  set T := Finset.univ.filter (fun u : Fin 6 => s(v, u) ∈ Bf ∧ v ≠ u)
  have hsub : ({u1, u2} : Finset (Fin 6)) ⊆ T :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hv1⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hv2⟩))
  have hc : ({u1, u2} : Finset (Fin 6)).card = 2 := Finset.card_pair h12
  rw [← hc]; exact Finset.card_le_card hsub

lemma deg6_ge_3 {Bf : Finset (Sym2 (Fin 6))} (v u1 u2 u3 : Fin 6)
    (hv1 : v ≠ u1) (hv2 : v ≠ u2) (hv3 : v ≠ u3)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hm1 : s(v, u1) ∈ Bf) (hm2 : s(v, u2) ∈ Bf) (hm3 : s(v, u3) ∈ Bf) :
    3 ≤ (graphOf Bf).degree v := by
  rw [StarProof.degree_graphOf]
  set T := Finset.univ.filter (fun u : Fin 6 => s(v, u) ∈ Bf ∧ v ≠ u)
  have hsub : ({u1, u2, u3} : Finset (Fin 6)) ⊆ T :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hv1⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hv2⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3, hv3⟩)))
  have hc : ({u1, u2, u3} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [← hc]; exact Finset.card_le_card hsub

lemma deg6_ge_4 {Bf : Finset (Sym2 (Fin 6))} (v u1 u2 u3 u4 : Fin 6)
    (hv1 : v ≠ u1) (hv2 : v ≠ u2) (hv3 : v ≠ u3) (hv4 : v ≠ u4)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h14 : u1 ≠ u4)
    (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h34 : u3 ≠ u4)
    (hm1 : s(v, u1) ∈ Bf) (hm2 : s(v, u2) ∈ Bf) (hm3 : s(v, u3) ∈ Bf) (hm4 : s(v, u4) ∈ Bf) :
    4 ≤ (graphOf Bf).degree v := by
  rw [StarProof.degree_graphOf]
  set T := Finset.univ.filter (fun u : Fin 6 => s(v, u) ∈ Bf ∧ v ≠ u)
  have hsub : ({u1, u2, u3, u4} : Finset (Fin 6)) ⊆ T :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hv1⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hv2⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3, hv3⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm4, hv4⟩))))
  have hc : ({u1, u2, u3, u4} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  rw [← hc]; exact Finset.card_le_card hsub

lemma deg6_ge_5 {Bf : Finset (Sym2 (Fin 6))} (v u1 u2 u3 u4 u5 : Fin 6)
    (hv1 : v ≠ u1) (hv2 : v ≠ u2) (hv3 : v ≠ u3) (hv4 : v ≠ u4) (hv5 : v ≠ u5)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h15 : u1 ≠ u5)
    (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h25 : u2 ≠ u5)
    (h34 : u3 ≠ u4) (h35 : u3 ≠ u5) (h45 : u4 ≠ u5)
    (hm1 : s(v, u1) ∈ Bf) (hm2 : s(v, u2) ∈ Bf) (hm3 : s(v, u3) ∈ Bf)
    (hm4 : s(v, u4) ∈ Bf) (hm5 : s(v, u5) ∈ Bf) :
    5 ≤ (graphOf Bf).degree v := by
  rw [StarProof.degree_graphOf]
  set T := Finset.univ.filter (fun u : Fin 6 => s(v, u) ∈ Bf ∧ v ≠ u)
  have hsub : ({u1, u2, u3, u4, u5} : Finset (Fin 6)) ⊆ T :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hv1⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hv2⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3, hv3⟩)
          (Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm4, hv4⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm5, hv5⟩)))))
  have hc : ({u1, u2, u3, u4, u5} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45]
  rw [← hc]; exact Finset.card_le_card hsub

lemma star6_not_win_of_center {Rf Bf : Finset (Sym2 (Fin 6))}
    (hdisj : Disjoint Rf Bf) (hcov : boardEdges 6 ⊆ Rf ∪ Bf)
    (c : Fin 6)
    (h0 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 0)
    (h1 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 1)
    (h2 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 2)
    (h3 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 3)
    (h4 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 4)
    (h5 : 5 ≤ (graphOf Bf).degree c + (graphOf Bf).degree 5) :
    ¬ ((graphOf Bf).maxDegree < (graphOf Rf).maxDegree) := by
  intro hlt
  obtain ⟨u, hu⟩ := (graphOf Rf).exists_maximal_degree_vertex
  rw [hu] at hlt
  have hcm := (graphOf Bf).degree_le_maxDegree c
  have hsum := StarProof.degree_add_compl hdisj hcov u
  rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma three_le_cliqueNum_of_tri {m : ℕ} {Bf : Finset (Sym2 (Fin m))} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (m1 : s(a, b) ∈ Bf) (m2 : s(a, c) ∈ Bf) (m3 : s(b, c) ∈ Bf) :
    3 ≤ (graphOf Bf).cliqueNum := by
  have hcl : (graphOf Bf).IsClique (({a, b, c} : Finset (Fin m)) : Set (Fin m)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hxy⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact m1
    · exact m2
    · rw [Sym2.eq_swap]; exact m1
    · exact (hxy rfl).elim
    · exact m3
    · rw [Sym2.eq_swap]; exact m2
    · rw [Sym2.eq_swap]; exact m3
    · exact (hxy rfl).elim
  have hc : ({a, b, c} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  rw [← hc]; exact CliqueProof.card_le_cliqueNum hcl

lemma not_both_in_clique {m : ℕ} {Rf Bf : Finset (Sym2 (Fin m))}
    (hdisj : Disjoint Rf Bf) {C : Finset (Fin m)} (hC : (graphOf Rf).IsClique (C : Set (Fin m)))
    {u v : Fin m} (huv : u ≠ v) (hB : s(u, v) ∈ Bf) (hu : u ∈ C) (hv : v ∈ C) : False := by
  have hadj := (SimpleGraph.fromEdgeSet_adj _).mp (hC hu hv huv)
  exact Finset.disjoint_left.mp hdisj hadj.1 hB

lemma exists_two_avoiding_of_compl_le_two {m : ℕ} (hm : 3 ≤ m)
    (C : Finset (Fin m)) (hC : m - 2 ≤ C.card) :
    ∃ u v : Fin m, u.val < v.val ∧ ∀ w : Fin m, w ≠ u → w ≠ v → w ∈ C := by
  set D := Finset.univ \ C
  have hDsum : D.card + C.card = (Finset.univ : Finset (Fin m)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  rw [Finset.card_univ, Fintype.card_fin] at hDsum
  have hDle : D.card ≤ 2 := by omega
  have hpair_ord : ∀ a b : Fin m, a ≠ b → (∀ w : Fin m, w ≠ a → w ≠ b → w ∈ C) →
      ∃ u v : Fin m, u.val < v.val ∧ ∀ w : Fin m, w ≠ u → w ≠ v → w ∈ C := by
    intro a b hab hw
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact ⟨a, b, hlt, hw⟩
    · exact ⟨b, a, hgt, fun w h1 h2 => hw w h2 h1⟩
  by_cases hD0 : D = ∅
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by dsimp; omega, fun w _ _ => ?_⟩
    by_contra hwC
    have : w ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩
    rw [hD0] at this; exact Finset.notMem_empty _ this
  · obtain ⟨a, haD⟩ := Finset.ne_empty_iff_nonempty.mp hD0
    set D' := D.erase a
    have hD'le : D'.card ≤ 1 := by
      have hDe : D'.card + 1 = D.card := Finset.card_erase_add_one haD; omega
    by_cases hD'0 : D' = ∅
    · by_cases ha0 : a = ⟨0, by omega⟩
      · refine hpair_ord a ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val (ha0.symm.trans h); dsimp at this; omega) (fun w hwa _ => ?_)
        by_contra hwC
        have hwD' : w ∈ D' := Finset.mem_erase.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩⟩
        rw [hD'0] at hwD'; exact Finset.notMem_empty _ hwD'
      · refine hpair_ord a ⟨0, by omega⟩ ha0 (fun w hwa _ => ?_)
        by_contra hwC
        have hwD' : w ∈ D' := Finset.mem_erase.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩⟩
        rw [hD'0] at hwD'; exact Finset.notMem_empty _ hwD'
    · obtain ⟨b, hbD'⟩ := Finset.ne_empty_iff_nonempty.mp hD'0
      have hba : b ≠ a := (Finset.mem_erase.mp hbD').1
      refine hpair_ord a b hba.symm (fun w hwa hwb => ?_)
      by_contra hwC
      have hwD' : w ∈ D' := Finset.mem_erase.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩⟩
      have hEq : w = b := Finset.card_le_one.mp hD'le w hwD' b hbD'
      exact hwb hEq

lemma cliqueNum_rf_le_three_fin5 {Rf Bf : Finset (Sym2 (Fin 5))}
    (hdisj : Disjoint Rf Bf)
    (h0 : s((1 : Fin 5), 4) ∈ Bf ∨ s(2, 3) ∈ Bf)
    (h1 : s((0 : Fin 5), 2) ∈ Bf ∨ s(3, 4) ∈ Bf)
    (h2 : s((0 : Fin 5), 4) ∈ Bf ∨ s(1, 3) ∈ Bf)
    (h3 : s((2 : Fin 5), 4) ∈ Bf)
    (h4 : s((0 : Fin 5), 3) ∈ Bf ∨ s(1, 2) ∈ Bf) :
    (graphOf Rf).cliqueNum ≤ 3 := by
  obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  rw [← hC.2]
  by_contra hgt
  set D := Finset.univ \ C
  have hDsum : D.card + C.card = (Finset.univ : Finset (Fin 5)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  rw [Finset.card_univ, Fintype.card_fin] at hDsum
  have hDle : D.card ≤ 1 := by omega
  have hall_but : ∃ u : Fin 5, ∀ w : Fin 5, w ≠ u → w ∈ C := by
    by_cases hD0 : D = ∅
    · refine ⟨0, fun w _ => ?_⟩
      by_contra hwC
      have : w ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩
      rw [hD0] at this; exact Finset.notMem_empty _ this
    · obtain ⟨u, huD⟩ := Finset.ne_empty_iff_nonempty.mp hD0
      refine ⟨u, fun w hwu => ?_⟩
      by_contra hwC
      have hwD : w ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩
      exact hwu (Finset.card_le_one.mp hDle w hwD u huD)
  obtain ⟨u, hu⟩ := hall_but
  rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
  · rcases h0 with h | h
    · exact not_both_in_clique hdisj hC.1 f5_14 h (hu 1 f5_10) (hu 4 f5_40)
    · exact not_both_in_clique hdisj hC.1 f5_23 h (hu 2 f5_20) (hu 3 f5_30)
  · rcases h1 with h | h
    · exact not_both_in_clique hdisj hC.1 f5_02 h (hu 0 f5_01) (hu 2 f5_21)
    · exact not_both_in_clique hdisj hC.1 f5_34 h (hu 3 f5_31) (hu 4 f5_41)
  · rcases h2 with h | h
    · exact not_both_in_clique hdisj hC.1 f5_04 h (hu 0 f5_02) (hu 4 f5_42)
    · exact not_both_in_clique hdisj hC.1 f5_13 h (hu 1 f5_12) (hu 3 f5_32)
  · exact not_both_in_clique hdisj hC.1 f5_24 h3 (hu 2 f5_23) (hu 4 f5_43)
  · rcases h4 with h | h
    · exact not_both_in_clique hdisj hC.1 f5_03 h (hu 0 f5_04) (hu 3 f5_34)
    · exact not_both_in_clique hdisj hC.1 f5_12 h (hu 1 f5_14) (hu 2 f5_24)

lemma cliqueNum_rf_le_two_fin5 {Rf Bf : Finset (Sym2 (Fin 5))}
    (hdisj : Disjoint Rf Bf)
    (t012 : s((0 : Fin 5), 1) ∈ Bf ∨ s(0, 2) ∈ Bf ∨ s(1, 2) ∈ Bf)
    (t013 : s((0 : Fin 5), 1) ∈ Bf ∨ s(0, 3) ∈ Bf ∨ s(1, 3) ∈ Bf)
    (t014 : s((0 : Fin 5), 1) ∈ Bf ∨ s(0, 4) ∈ Bf ∨ s(1, 4) ∈ Bf)
    (t023 : s((0 : Fin 5), 2) ∈ Bf ∨ s(0, 3) ∈ Bf ∨ s(2, 3) ∈ Bf)
    (t024 : s((0 : Fin 5), 2) ∈ Bf ∨ s(0, 4) ∈ Bf ∨ s(2, 4) ∈ Bf)
    (t034 : s((0 : Fin 5), 3) ∈ Bf ∨ s(0, 4) ∈ Bf ∨ s(3, 4) ∈ Bf)
    (t123 : s((1 : Fin 5), 2) ∈ Bf ∨ s(1, 3) ∈ Bf ∨ s(2, 3) ∈ Bf)
    (t124 : s((1 : Fin 5), 2) ∈ Bf ∨ s(1, 4) ∈ Bf ∨ s(2, 4) ∈ Bf)
    (t134 : s((1 : Fin 5), 3) ∈ Bf ∨ s(1, 4) ∈ Bf ∨ s(3, 4) ∈ Bf)
    (t234 : s((2 : Fin 5), 3) ∈ Bf ∨ s(2, 4) ∈ Bf ∨ s(3, 4) ∈ Bf) :
    (graphOf Rf).cliqueNum ≤ 2 := by
  obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  rw [← hC.2]
  by_contra hgt
  obtain ⟨u, v, huv, hw⟩ := exists_two_avoiding_of_compl_le_two (by omega : 3 ≤ 5) C (by omega)
  have elim3 : ∀ (a b c : Fin 5), a ≠ b → a ≠ c → b ≠ c →
      a ∈ C → b ∈ C → c ∈ C → (s(a, b) ∈ Bf ∨ s(a, c) ∈ Bf ∨ s(b, c) ∈ Bf) → False := by
    intro a b c hab hac hbc ha hb hc ht
    rcases ht with h | h | h
    · exact not_both_in_clique hdisj hC.1 hab h ha hb
    · exact not_both_in_clique hdisj hC.1 hac h ha hc
    · exact not_both_in_clique hdisj hC.1 hbc h hb hc
  rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;>
    try (dsimp at huv; omega)
  · exact elim3 2 3 4 f5_23 f5_24 f5_34 (hw 2 f5_20 f5_21) (hw 3 f5_30 f5_31) (hw 4 f5_40 f5_41) t234
  · exact elim3 1 3 4 f5_13 f5_14 f5_34 (hw 1 f5_10 f5_12) (hw 3 f5_30 f5_32) (hw 4 f5_40 f5_42) t134
  · exact elim3 1 2 4 f5_12 f5_14 f5_24 (hw 1 f5_10 f5_13) (hw 2 f5_20 f5_23) (hw 4 f5_40 f5_43) t124
  · exact elim3 1 2 3 f5_12 f5_13 f5_23 (hw 1 f5_10 f5_14) (hw 2 f5_20 f5_24) (hw 3 f5_30 f5_34) t123
  · exact elim3 0 3 4 f5_03 f5_04 f5_34 (hw 0 f5_01 f5_02) (hw 3 f5_31 f5_32) (hw 4 f5_41 f5_42) t034
  · exact elim3 0 2 4 f5_02 f5_04 f5_24 (hw 0 f5_01 f5_03) (hw 2 f5_21 f5_23) (hw 4 f5_41 f5_43) t024
  · exact elim3 0 2 3 f5_02 f5_03 f5_23 (hw 0 f5_01 f5_04) (hw 2 f5_21 f5_24) (hw 3 f5_31 f5_34) t023
  · exact elim3 0 1 4 f5_01 f5_04 f5_14 (hw 0 f5_02 f5_03) (hw 1 f5_12 f5_13) (hw 4 f5_42 f5_43) t014
  · exact elim3 0 1 3 f5_01 f5_03 f5_13 (hw 0 f5_02 f5_04) (hw 1 f5_12 f5_14) (hw 3 f5_32 f5_34) t013
  · exact elim3 0 1 2 f5_01 f5_02 f5_12 (hw 0 f5_03 f5_04) (hw 1 f5_13 f5_14) (hw 2 f5_23 f5_24) t012

def QuadHit6 (Bf : Finset (Sym2 (Fin 6))) (a b c d : Fin 6) : Prop :=
  s(a, b) ∈ Bf ∨ s(a, c) ∈ Bf ∨ s(a, d) ∈ Bf ∨ s(b, c) ∈ Bf ∨ s(b, d) ∈ Bf ∨ s(c, d) ∈ Bf

lemma hit_quad6_1 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(a, b) ∈ Bf) : QuadHit6 Bf a b c d := Or.inl h
lemma hit_quad6_2 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(a, c) ∈ Bf) : QuadHit6 Bf a b c d := Or.inr (Or.inl h)
lemma hit_quad6_3 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(a, d) ∈ Bf) : QuadHit6 Bf a b c d := Or.inr (Or.inr (Or.inl h))
lemma hit_quad6_4 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(b, c) ∈ Bf) : QuadHit6 Bf a b c d := Or.inr (Or.inr (Or.inr (Or.inl h)))
lemma hit_quad6_5 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(b, d) ∈ Bf) : QuadHit6 Bf a b c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
lemma hit_quad6_6 {Bf : Finset (Sym2 (Fin 6))} {a b c d : Fin 6} (h : s(c, d) ∈ Bf) : QuadHit6 Bf a b c d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

lemma cliqueNum_rf_le_three_fin6 {Rf Bf : Finset (Sym2 (Fin 6))}
    (hdisj : Disjoint Rf Bf)
    (q0123 : QuadHit6 Bf 0 1 2 3)
    (q0124 : QuadHit6 Bf 0 1 2 4)
    (q0125 : QuadHit6 Bf 0 1 2 5)
    (q0134 : QuadHit6 Bf 0 1 3 4)
    (q0135 : QuadHit6 Bf 0 1 3 5)
    (q0145 : QuadHit6 Bf 0 1 4 5)
    (q0234 : QuadHit6 Bf 0 2 3 4)
    (q0235 : QuadHit6 Bf 0 2 3 5)
    (q0245 : QuadHit6 Bf 0 2 4 5)
    (q0345 : QuadHit6 Bf 0 3 4 5)
    (q1234 : QuadHit6 Bf 1 2 3 4)
    (q1235 : QuadHit6 Bf 1 2 3 5)
    (q1245 : QuadHit6 Bf 1 2 4 5)
    (q1345 : QuadHit6 Bf 1 3 4 5)
    (q2345 : QuadHit6 Bf 2 3 4 5) :
    (graphOf Rf).cliqueNum ≤ 3 := by
  obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  rw [← hC.2]
  by_contra hgt
  obtain ⟨u, v, huv, hw⟩ := exists_two_avoiding_of_compl_le_two (by omega : 3 ≤ 6) C (by omega)
  have elim4 : ∀ (a b c d : Fin 6),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ∈ C → b ∈ C → c ∈ C → d ∈ C → QuadHit6 Bf a b c d → False := by
    intro a b c d hab hac had hbc hbd hcd ha hb hc hd hq
    rcases hq with h | h | h | h | h | h
    · exact not_both_in_clique hdisj hC.1 hab h ha hb
    · exact not_both_in_clique hdisj hC.1 hac h ha hc
    · exact not_both_in_clique hdisj hC.1 had h ha hd
    · exact not_both_in_clique hdisj hC.1 hbc h hb hc
    · exact not_both_in_clique hdisj hC.1 hbd h hb hd
    · exact not_both_in_clique hdisj hC.1 hcd h hc hd
  rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (dsimp at huv; omega)
  · exact elim4 2 3 4 5 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 (hw 2 f6_20 f6_21) (hw 3 f6_30 f6_31) (hw 4 f6_40 f6_41) (hw 5 f6_50 f6_51) q2345
  · exact elim4 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (hw 1 f6_10 f6_12) (hw 3 f6_30 f6_32) (hw 4 f6_40 f6_42) (hw 5 f6_50 f6_52) q1345
  · exact elim4 1 2 4 5 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 (hw 1 f6_10 f6_13) (hw 2 f6_20 f6_23) (hw 4 f6_40 f6_43) (hw 5 f6_50 f6_53) q1245
  · exact elim4 1 2 3 5 f6_12 f6_13 f6_15 f6_23 f6_25 f6_35 (hw 1 f6_10 f6_14) (hw 2 f6_20 f6_24) (hw 3 f6_30 f6_34) (hw 5 f6_50 f6_54) q1235
  · exact elim4 1 2 3 4 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 (hw 1 f6_10 f6_15) (hw 2 f6_20 f6_25) (hw 3 f6_30 f6_35) (hw 4 f6_40 f6_45) q1234
  · exact elim4 0 3 4 5 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (hw 0 f6_01 f6_02) (hw 3 f6_31 f6_32) (hw 4 f6_41 f6_42) (hw 5 f6_51 f6_52) q0345
  · exact elim4 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 (hw 0 f6_01 f6_03) (hw 2 f6_21 f6_23) (hw 4 f6_41 f6_43) (hw 5 f6_51 f6_53) q0245
  · exact elim4 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 (hw 0 f6_01 f6_04) (hw 2 f6_21 f6_24) (hw 3 f6_31 f6_34) (hw 5 f6_51 f6_54) q0235
  · exact elim4 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 (hw 0 f6_01 f6_05) (hw 2 f6_21 f6_25) (hw 3 f6_31 f6_35) (hw 4 f6_41 f6_45) q0234
  · exact elim4 0 1 4 5 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (hw 0 f6_02 f6_03) (hw 1 f6_12 f6_13) (hw 4 f6_42 f6_43) (hw 5 f6_52 f6_53) q0145
  · exact elim4 0 1 3 5 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (hw 0 f6_02 f6_04) (hw 1 f6_12 f6_14) (hw 3 f6_32 f6_34) (hw 5 f6_52 f6_54) q0135
  · exact elim4 0 1 3 4 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (hw 0 f6_02 f6_05) (hw 1 f6_12 f6_15) (hw 3 f6_32 f6_35) (hw 4 f6_42 f6_45) q0134
  · exact elim4 0 1 2 5 f6_01 f6_02 f6_05 f6_12 f6_15 f6_25 (hw 0 f6_03 f6_04) (hw 1 f6_13 f6_14) (hw 2 f6_23 f6_24) (hw 5 f6_53 f6_54) q0125
  · exact elim4 0 1 2 4 f6_01 f6_02 f6_04 f6_12 f6_14 f6_24 (hw 0 f6_03 f6_05) (hw 1 f6_13 f6_15) (hw 2 f6_23 f6_25) (hw 4 f6_43 f6_45) q0124
  · exact elim4 0 1 2 3 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (hw 0 f6_04 f6_05) (hw 1 f6_14 f6_15) (hw 2 f6_24 f6_25) (hw 3 f6_34 f6_35) q0123

/-! ### Base Cases `n = 0, 1, 2, 3` for Clique and Star (0 `decide`) -/

lemma boardEdges_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) : boardEdges n = ∅ := by
  ext e
  simp only [CliqueProof.mem_boardEdges_iff, Finset.notMem_empty, iff_false, Classical.not_not]
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff]
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

lemma not_biasedFirstWins_of_le_one {n : ℕ} (hn : n ≤ 1)
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hirr : ¬ win ∅ ∅) : ¬ BiasedFirstWins n 1 1 win := by
  unfold BiasedFirstWins
  rw [boardEdges_eq_empty_of_le_one hn, Finset.card_empty]
  exact hirr

lemma not_aliceWinsClique_zero : ¬ AliceWinsClique 0 :=
  not_biasedFirstWins_of_le_one (by omega) (lt_irrefl _)

lemma not_aliceWinsClique_one : ¬ AliceWinsClique 1 :=
  not_biasedFirstWins_of_le_one (by omega) (lt_irrefl _)

lemma not_aliceWinsStar_zero : ¬ AliceWinsStar 0 :=
  not_biasedFirstWins_of_le_one (by omega) (lt_irrefl _)

lemma not_aliceWinsStar_one : ¬ AliceWinsStar 1 :=
  not_biasedFirstWins_of_le_one (by omega) (lt_irrefl _)

lemma boardEdges_two_eq : boardEdges 2 = {s((0 : Fin 2), 1)} := by
  ext e
  simp only [CliqueProof.mem_boardEdges_iff, Finset.mem_singleton]
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff]
    constructor
    · intro hab
      have ha : a.val = 0 ∨ a.val = 1 := by have := a.isLt; omega
      have hb : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hab (Fin.ext (ha.trans hb.symm))).elim
      · have h1 : a = 0 := Fin.ext ha; have h2 : b = 1 := Fin.ext hb; subst h1 h2; rfl
      · have h1 : a = 1 := Fin.ext ha; have h2 : b = 0 := Fin.ext hb; subst h1 h2; exact Sym2.eq_swap
      · exact (hab (Fin.ext (ha.trans hb.symm))).elim
    · intro hEq
      intro hdiag; subst hdiag
      have := Sym2.mk_isDiag_iff.mpr (rfl : a = a)
      rw [hEq, Sym2.mk_isDiag_iff] at this
      exact (fun h : (0 : Fin 2) = 1 => nomatch h) this

lemma cliqueNum_empty_le_one (n : ℕ) :
    (graphOf (∅ : Finset (Sym2 (Fin n)))).cliqueNum ≤ 1 := by
  have hne : ({k : ℕ | ∃ s : Finset (Fin n), (graphOf ∅).IsNClique k s}).Nonempty :=
    ⟨0, ∅, by simp⟩
  refine csSup_le hne ?_
  rintro k ⟨s, hs⟩
  rw [SimpleGraph.isNClique_iff] at hs
  rw [← hs.2]
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have hadj := (SimpleGraph.fromEdgeSet_adj _).mp (hs.1 ha hb hab)
  exact Finset.notMem_empty _ (Finset.mem_coe.mp hadj.1)

lemma aliceWinsClique_two : AliceWinsClique 2 := by
  unfold AliceWinsClique BiasedFirstWins
  have hcard : (boardEdges 2).card = 1 := by rw [boardEdges_two_eq, Finset.card_singleton]
  rw [hcard]
  unfold FirstWins
  have hfree : boardEdges 2 \ (∅ ∪ ∅) = {s((0 : Fin 2), 1)} := by
    rw [Finset.union_empty, Finset.sdiff_empty, boardEdges_two_eq]
  have hne : boardEdges 2 \ (∅ ∪ ∅) ≠ ∅ := by rw [hfree]; exact (Finset.singleton_nonempty _).ne_empty
  simp only [hne, ↓reduceIte]
  refine ⟨{s(0, 1)}, by rw [hfree], by rw [hfree]; simp, ?_⟩
  unfold FirstWins
  rw [Finset.empty_union]
  have h1 : (graphOf (∅ : Finset (Sym2 (Fin 2)))).cliqueNum ≤ 1 := cliqueNum_empty_le_one 2
  have h2 : 2 ≤ (graphOf ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2)))).cliqueNum :=
    CliqueProof.two_le_cliqueNum_of_mem (Finset.mem_singleton_self _)
      (by rw [boardEdges_two_eq]; exact Finset.mem_singleton_self _)
  omega

lemma aliceWinsStar_two : AliceWinsStar 2 := by
  unfold AliceWinsStar BiasedFirstWins
  have hcard : (boardEdges 2).card = 1 := by rw [boardEdges_two_eq, Finset.card_singleton]
  rw [hcard]
  unfold FirstWins
  have hfree : boardEdges 2 \ (∅ ∪ ∅) = {s((0 : Fin 2), 1)} := by
    rw [Finset.union_empty, Finset.sdiff_empty, boardEdges_two_eq]
  have hne : boardEdges 2 \ (∅ ∪ ∅) ≠ ∅ := by rw [hfree]; exact (Finset.singleton_nonempty _).ne_empty
  simp only [hne, ↓reduceIte]
  refine ⟨{s(0, 1)}, by rw [hfree], by rw [hfree]; simp, ?_⟩
  unfold FirstWins
  rw [Finset.empty_union]
  have h0 : (graphOf (∅ : Finset (Sym2 (Fin 2)))).maxDegree = 0 := by
    obtain ⟨v, hv⟩ := (graphOf (∅ : Finset (Sym2 (Fin 2)))).exists_maximal_degree_vertex
    rw [hv, StarProof.degree_graphOf]; simp
  have h1 : 1 ≤ (graphOf ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2)))).maxDegree := by
    refine le_trans ?_ ((graphOf ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2)))).degree_le_maxDegree 0)
    rw [StarProof.degree_graphOf]
    have hsub : ({(1 : Fin 2)} : Finset (Fin 2)) ⊆
        Finset.univ.filter (fun u : Fin 2 => s((0 : Fin 2), u) ∈ ({s((0 : Fin 2), 1)} : Finset _) ∧ (0 : Fin 2) ≠ u) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, fun h => nomatch h⟩)
    simpa using Finset.card_le_card hsub
  omega

lemma boardEdges_three_eq :
    boardEdges 3 = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by
  ext e
  simp only [CliqueProof.mem_boardEdges_iff, Finset.mem_insert, Finset.mem_singleton]
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
      have := a.isLt
      have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
      have := b.isLt
      have hv : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    constructor
    · intro hab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact (hab rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact (hab rfl).elim
    · rintro (h | h | h) hdiag <;> subst hdiag
      · have := Sym2.mk_isDiag_iff.mpr (rfl : a = a); rw [h, Sym2.mk_isDiag_iff] at this; exact (fun h : (0 : Fin 3) = 1 => nomatch h) this
      · have := Sym2.mk_isDiag_iff.mpr (rfl : a = a); rw [h, Sym2.mk_isDiag_iff] at this; exact (fun h : (0 : Fin 3) = 2 => nomatch h) this
      · have := Sym2.mk_isDiag_iff.mpr (rfl : a = a); rw [h, Sym2.mk_isDiag_iff] at this; exact (fun h : (1 : Fin 3) = 2 => nomatch h) this

lemma star3_maxDegree_singleton_le_one {a b : Fin 3} (hab : a ≠ b) :
    (graphOf ({s(a, b)} : Finset (Sym2 (Fin 3)))).maxDegree ≤ 1 := by
  obtain ⟨v, hv⟩ := (graphOf ({s(a, b)} : Finset (Sym2 (Fin 3)))).exists_maximal_degree_vertex
  rw [hv, StarProof.degree_graphOf]
  rw [Finset.card_le_one]
  intro u1 h1 u2 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sym2.eq_iff] at h1 h2
  rcases h1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h4.symm
  · exact (hab h3).elim
  · exact (hab h3.symm).elim
  · exact h4.symm

lemma star3_two_le_maxDegree {c u1 u2 : Fin 3} (hc1 : c ≠ u1) (hc2 : c ≠ u2) (h12 : u1 ≠ u2) :
    2 ≤ (graphOf ({s(c, u1), s(c, u2)} : Finset (Sym2 (Fin 3)))).maxDegree := by
  refine le_trans ?_ ((graphOf ({s(c, u1), s(c, u2)} : Finset (Sym2 (Fin 3)))).degree_le_maxDegree c)
  rw [StarProof.degree_graphOf]
  have hsub : ({u1, u2} : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun u : Fin 3 => s(c, u) ∈ ({s(c, u1), s(c, u2)} : Finset _) ∧ c ≠ u) :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, hc1⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hc2⟩))
  have hc : ({u1, u2} : Finset (Fin 3)).card = 2 := Finset.card_pair h12
  rw [← hc]; exact Finset.card_le_card hsub

lemma aliceWinsStar_three : AliceWinsStar 3 := by
  unfold AliceWinsStar BiasedFirstWins
  have hne01_02 : s((0 : Fin 3), 1) ≠ s(0, 2) :=
    CliqueProof.s2_ne (Or.inr fun h => nomatch h) (Or.inl fun h => nomatch h)
  have hne01_12 : s((0 : Fin 3), 1) ≠ s(1, 2) :=
    CliqueProof.s2_ne (Or.inl fun h => nomatch h) (Or.inl fun h => nomatch h)
  have hne02_12 : s((0 : Fin 3), 2) ≠ s(1, 2) :=
    CliqueProof.s2_ne (Or.inl fun h => nomatch h) (Or.inl fun h => nomatch h)
  have hcard : (boardEdges 3).card = 3 := by
    rw [boardEdges_three_eq, Finset.card_insert_of_notMem (by simp [hne01_02, hne01_12]),
        Finset.card_pair hne02_12]
  rw [hcard]
  unfold FirstWins
  have hf0 : boardEdges 3 \ (∅ ∪ ∅) = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by
    rw [Finset.union_empty, Finset.sdiff_empty, boardEdges_three_eq]
  have hne0 : boardEdges 3 \ (∅ ∪ ∅) ≠ ∅ := by rw [hf0]; exact (Finset.insert_nonempty _ _).ne_empty
  simp only [hne0, ↓reduceIte]
  refine ⟨{s(0, 1)}, by rw [hf0]; simp, ?_, ?_⟩
  · rw [hf0, Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hne01_02, hne01_12]),
        Finset.card_pair hne02_12]; omega
  · unfold FirstWins
    rw [Finset.empty_union]
    have hf1 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ ∅) = {s(0, 2), s(1, 2)} := by
      ext e; simp only [boardEdges_three_eq, Finset.union_empty, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (h2 h).elim) id,
             fun h => h.elim (fun h0 => ⟨Or.inr (Or.inl h0), h0 ▸ hne01_02.symm⟩)
                             (fun h0 => ⟨Or.inr (Or.inr h0), h0 ▸ hne01_12.symm⟩)⟩
    have hne1 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ ∅) ≠ ∅ := by rw [hf1]; exact (Finset.insert_nonempty _ _).ne_empty
    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    intro Sb hSb_sub hSb_card
    obtain ⟨eB, heB, rfl⟩ := CliqueProof.exists_singleton_move hSb_sub hSb_card hne1
    rw [Finset.empty_union]
    rw [hf1, Finset.mem_insert, Finset.mem_singleton] at heB
    rcases heB with rfl | rfl
    · unfold FirstWins
      have hf2 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ {s(0, 2)}) = {s(1, 2)} := by
        ext e; simp only [boardEdges_three_eq, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (h2 (Or.inl h)).elim)
                 (fun h3 => h3.elim (fun h => (h2 (Or.inr h)).elim) id),
               fun h => ⟨Or.inr (Or.inr h), fun h2 => h2.elim (fun h3 => hne01_12.symm (h ▸ h3)) (fun h3 => hne02_12.symm (h ▸ h3))⟩⟩
      have hne2 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ {s(0, 2)}) ≠ ∅ := by rw [hf2]; exact (Finset.singleton_nonempty _).ne_empty
      simp only [hne2, ↓reduceIte]
      refine ⟨{s(1, 2)}, by rw [hf2], by rw [hf2]; simp, ?_⟩
      unfold FirstWins
      have hR_eq : ({s((0 : Fin 3), 1)} ∪ {s(1, 2)} : Finset (Sym2 (Fin 3))) = {s(1, 0), s(1, 2)} := by
        ext e; simp [Sym2.eq_swap]
      rw [hR_eq]
      have hB1 := star3_maxDegree_singleton_le_one (a := 0) (b := 2) (fun h => nomatch h)
      have hR2 := star3_two_le_maxDegree (c := 1) (u1 := 0) (u2 := 2)
        (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
      omega
    · unfold FirstWins
      have hf2 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ {s(1, 2)}) = {s(0, 2)} := by
        ext e; simp only [boardEdges_three_eq, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (h2 (Or.inl h)).elim)
                 (fun h3 => h3.elim id (fun h => (h2 (Or.inr h)).elim)),
               fun h => ⟨Or.inr (Or.inl h), fun h2 => h2.elim (fun h3 => hne01_02.symm (h ▸ h3)) (fun h3 => hne02_12 (h ▸ h3))⟩⟩
      have hne2 : boardEdges 3 \ ({s((0 : Fin 3), 1)} ∪ {s(1, 2)}) ≠ ∅ := by rw [hf2]; exact (Finset.singleton_nonempty _).ne_empty
      simp only [hne2, ↓reduceIte]
      refine ⟨{s(0, 2)}, by rw [hf2], by rw [hf2]; simp, ?_⟩
      unfold FirstWins
      have hR_eq : ({s((0 : Fin 3), 1)} ∪ {s(0, 2)} : Finset (Sym2 (Fin 3))) = {s(0, 1), s(0, 2)} := by
        ext e; simp
      rw [hR_eq]
      have hB1 := star3_maxDegree_singleton_le_one (a := 1) (b := 2) (fun h => nomatch h)
      have hR2 := star3_two_le_maxDegree (c := 0) (u1 := 1) (u2 := 2)
        (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
      omega


lemma clique5_after_first_move {fuelM : ℕ}
    (hfuelM : (boardEdges 5 \ ({s((0 : Fin 5), 1)} ∪ {s(2, 4)})).card ≤ fuelM)
    (hW : FirstWins 5 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true
      {s(0, 1)} {s(2, 4)}) : False := by
  refine four_pairs_from_alice s(1, 4) s(2, 3) s(0, 2) s(3, 4) s(0, 4) s(1, 3) s(0, 3) s(1, 2) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact Finset.singleton_subset_iff.mpr (mem_board_of_ne f5_01)
  · exact Finset.singleton_subset_iff.mpr (mem_board_of_ne f5_24)
  · exact Finset.disjoint_singleton.mpr (CliqueProof.s2_ne (a := 0) (b := 1) (c := 2) (d := 4) (Or.inl f5_02) (Or.inl f5_04))
  · exact eight_in_board f5_14 f5_23 f5_02 f5_34 f5_04 f5_13 f5_03 f5_12
  · exact ⟨(Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f5_10) (Or.inr f5_40))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 1) (Or.inl f5_20) (Or.inl f5_21))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 0) (b := 2) (c := 0) (d := 1) (Or.inr f5_21) (Or.inl f5_01))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f5_30) (Or.inl f5_31))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f5_41) (Or.inl f5_01))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f5_10) (Or.inr f5_30))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 1) (Or.inr f5_31) (Or.inl f5_01))), (Finset.notMem_singleton.mpr (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f5_10) (Or.inr f5_20)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 3) (Or.inl f5_12) (Or.inl f5_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 2) (Or.inl f5_10) (Or.inl f5_12)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f5_13) (Or.inl f5_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 4) (Or.inl f5_10) (Or.inl f5_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f5_43) (Or.inl f5_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 3) (Or.inl f5_10) (Or.inl f5_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 2) (Or.inr f5_42) (Or.inl f5_12)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 2) (Or.inl f5_20) (Or.inr f5_30)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 4) (Or.inl f5_23) (Or.inl f5_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 4) (Or.inl f5_20) (Or.inl f5_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 3) (Or.inl f5_21) (Or.inl f5_23)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 3) (Or.inl f5_20) (Or.inl f5_23)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 2) (Or.inl f5_21) (Or.inr f5_31)), (CliqueProof.s2_ne (a := 0) (b := 2) (c := 3) (d := 4) (Or.inl f5_03) (Or.inl f5_04)), (CliqueProof.s2_ne (a := 0) (b := 2) (c := 0) (d := 4) (Or.inr f5_24) (Or.inl f5_04)), (CliqueProof.s2_ne (a := 0) (b := 2) (c := 1) (d := 3) (Or.inl f5_01) (Or.inl f5_03)), (CliqueProof.s2_ne (a := 0) (b := 2) (c := 0) (d := 3) (Or.inr f5_23) (Or.inl f5_03)), (CliqueProof.s2_ne (a := 0) (b := 2) (c := 1) (d := 2) (Or.inl f5_01) (Or.inl f5_02)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 4) (Or.inl f5_30) (Or.inl f5_34)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 3) (Or.inl f5_31) (Or.inr f5_41)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 3) (Or.inl f5_30) (Or.inr f5_40)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 2) (Or.inl f5_31) (Or.inl f5_32)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 3) (Or.inl f5_01) (Or.inl f5_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 3) (Or.inr f5_43) (Or.inl f5_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f5_01) (Or.inl f5_02)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 3) (Or.inl f5_10) (Or.inl f5_13)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 2) (Or.inr f5_32) (Or.inl f5_12)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 2) (Or.inl f5_01) (Or.inl f5_02))⟩
  · intro Rf Bf _ _ hdisj _ hBsub h1 h2 h3 h4
    have hb0 : s((2 : Fin 5), 4) ∈ Bf := hBsub (Finset.mem_singleton_self _)
    have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin5 hdisj h1 h2 h3 hb0 h4
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_02 f5_04 f5_24 hc2 hc3 hb0))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_02 f5_04 f5_24 hc2 hc3 hb0))
        ·
          rcases h4 with hc4 | hc4
          ·
            have hRf2 : (graphOf Rf).cliqueNum ≤ 2 := cliqueNum_rf_le_two_fin5 hdisj (Or.inr (Or.inl hc2)) (Or.inr (Or.inl hc4)) (Or.inr (Or.inr hc1)) (Or.inl hc2) (Or.inl hc2) (Or.inl hc4) (Or.inr (Or.inl hc3)) (Or.inr (Or.inl hc1)) (Or.inl hc3) (Or.inr (Or.inl hb0))
            have hBf2 : 2 ≤ (graphOf Bf).cliqueNum := CliqueProof.two_le_cliqueNum_of_mem hb0 (mem_board_of_ne f5_24)
            exact not_lt_of_ge (hRf2.trans hBf2)
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_12 f5_14 f5_24 hc4 hc1 hb0))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_03 f5_04 f5_34 hc4 hc3 hc2))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_12 f5_14 f5_24 hc4 hc1 hb0))
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_13 f5_14 f5_34 hc3 hc1 hc2))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_12 f5_14 f5_24 hc4 hc1 hb0))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_02 f5_03 f5_23 hc2 hc4 hc1))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_02 f5_04 f5_24 hc2 hc3 hb0))
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_02 f5_03 f5_23 hc2 hc4 hc1))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_12 f5_13 f5_23 hc4 hc3 hc1))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_03 f5_04 f5_34 hc4 hc3 hc2))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_23 f5_24 f5_34 hc1 hb0 hc2))
        ·
          rcases h4 with hc4 | hc4
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_23 f5_24 f5_34 hc1 hb0 hc2))
          ·
            exact not_lt_of_ge (hRf3.trans (three_le_cliqueNum_of_tri f5_12 f5_13 f5_23 hc4 hc3 hc1))

lemma star6_orbit_1 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(1, 2)} ∪ {s(0, 2), s(1, 3)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) fuelM true
      {s(0, 1), s(1, 2)} {s(0, 2), s(1, 3)}) : False := by
  refine five_pairs_from_alice s(0, 3) s(2, 3) s(0, 4) s(2, 4) s(0, 5) s(2, 5) s(1, 4) s(3, 4) s(1, 5) s(3, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_12
  · exact pair_sub_board f6_02 f6_13
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13))
  · exact ten_in_board f6_03 f6_23 f6_04 f6_24 f6_05 f6_25 f6_14 f6_34 f6_15 f6_35
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 1) (Or.inr f6_31) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 2) (Or.inl f6_21) (Or.inr f6_31))), (not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f6_41) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 2) (Or.inl f6_21) (Or.inr f6_41))), (not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 2) (Or.inl f6_21) (Or.inr f6_51))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 2) (Or.inr f6_42) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 2) (Or.inl f6_31) (Or.inl f6_32))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 1) (d := 2) (Or.inr f6_52) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 2) (Or.inl f6_31) (Or.inl f6_32)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 4) (Or.inr f6_34) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 5) (Or.inr f6_35) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 4) (Or.inl f6_20) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 4) (Or.inr f6_34) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 5) (Or.inl f6_20) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 5) (Or.inr f6_35) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 5) (Or.inr f6_45) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 5) (Or.inl f6_20) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 5) (Or.inr f6_45) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 3) (d := 5) (Or.inr f6_45) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15))⟩
  · intro Rf Bf _ _ hdisj hcov hBsub h1 h2 h3 h4 h5
    have hb1 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((1 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc3)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hc1 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hc1 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hc1 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 2 3 f6_42 f6_43 f6_23 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 2 f6_42 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hb2 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 4 5 f6_20 f6_24 f6_25 f6_04 f6_05 f6_45 (Sym2.eq_swap ▸ hb1) hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 4 5 f6_20 f6_24 f6_25 f6_04 f6_05 f6_45 (Sym2.eq_swap ▸ hb1) hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc2)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_2 4 2 3 f6_42 f6_43 f6_23 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hb2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 2 f6_42 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc3)))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 1 2 4 5 f6_31 f6_32 f6_34 f6_35 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hb2 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 5 f6_20 f6_23 f6_25 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb1) hc1 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 5 f6_20 f6_23 f6_25 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb1) hc1 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 1 2 4 5 f6_31 f6_32 f6_34 f6_35 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc3)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hb2 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hc3)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 4 f6_20 f6_23 f6_24 f6_03 f6_04 f6_34 (Sym2.eq_swap ▸ hb1) hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hc3)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hb2 hc4)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 4 f6_20 f6_23 f6_24 f6_03 f6_04 f6_34 (Sym2.eq_swap ▸ hb1) hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hc3)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hb2 hc5)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc1)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 4 2 3 f6_42 f6_43 f6_23 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 1 2 4 5 f6_31 f6_32 f6_34 f6_35 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 2 f6_42 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc3)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 2 f6_42 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc1 hc2 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hb2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 2 f6_42 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc3)))

lemma star6_orbit_2 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(0, 3)} ∪ {s(0, 2), s(0, 4)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) fuelM true
      {s(0, 1), s(0, 3)} {s(0, 2), s(0, 4)}) : False := by
  refine five_pairs_from_alice s(1, 2) s(1, 4) s(1, 3) s(1, 5) s(2, 3) s(3, 4) s(2, 4) s(3, 5) s(2, 5) s(4, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_03
  · exact pair_sub_board f6_02 f6_04
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 4) (Or.inr f6_14) (Or.inl f6_04)) (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 2) (Or.inr f6_32) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 4) (Or.inr f6_34) (Or.inl f6_04))
  · exact ten_in_board f6_12 f6_14 f6_13 f6_15 f6_23 f6_34 f6_24 f6_35 f6_25 f6_45
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 3) (Or.inl f6_10) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 3) (Or.inl f6_10) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 3) (Or.inl f6_10) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 3) (Or.inl f6_10) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 3) (Or.inl f6_20) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 3) (Or.inl f6_30) (Or.inr f6_40))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 3) (Or.inl f6_20) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 3) (Or.inl f6_30) (Or.inr f6_50))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 3) (Or.inl f6_20) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 3) (Or.inl f6_40) (Or.inl f6_43)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 4) (Or.inr f6_24) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 5) (Or.inr f6_35) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 4) (Or.inr f6_34) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 5) (Or.inr f6_35) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 3) (d := 5) (Or.inr f6_45) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 5) (Or.inr f6_45) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25))⟩
  · intro Rf Bf _ _ hdisj hcov hBsub h1 h2 h3 h4 h5
    have hb1 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 4) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc4)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 3 f6_20 f6_21 f6_23 f6_01 f6_03 f6_13 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 3 4 f6_53 f6_54 f6_34 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 2 3 5 f6_40 f6_42 f6_43 f6_45 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 5 f6_20 f6_21 f6_25 f6_01 f6_05 f6_15 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 1 4 f6_31 f6_34 f6_14 (Sym2.eq_swap ▸ hc2) hc3)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc4)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 3 := (deg6_ge_3 3 1 4 5 f6_31 f6_34 f6_35 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hc2) hc3 hc4)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 1 4 f6_31 f6_34 f6_14 (Sym2.eq_swap ▸ hc2) hc3)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 5 3 4 f6_53 f6_54 f6_34 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc4)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 3 f6_20 f6_21 f6_23 f6_01 f6_03 f6_13 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc3)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 2 3 5 f6_40 f6_42 f6_43 f6_45 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc3)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 5 f6_20 f6_21 f6_25 f6_01 f6_05 f6_15 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1) hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc3 hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 3 5 f6_40 f6_43 f6_45 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc3 hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4)))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc3 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 5 f6_40 f6_41 f6_42 f6_45 f6_01 f6_02 f6_05 f6_12 f6_15 f6_25 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 5 f6_20 f6_23 f6_25 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb1) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc2 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc4)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 3 := (deg6_ge_3 3 1 2 5 f6_31 f6_32 f6_35 f6_12 f6_15 f6_25 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) hc4)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc2 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 3 4 f6_53 f6_54 f6_34 (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 3 f6_40 f6_41 f6_42 f6_43 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 4 := (deg6_ge_5 4 0 1 2 3 5 f6_40 f6_41 f6_42 f6_43 f6_45 f6_01 f6_02 f6_03 f6_05 f6_12 f6_13 f6_15 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 3 := (deg6_ge_3 3 1 4 5 f6_31 f6_34 f6_35 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hc2) hc3 hc4)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc2 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 1 4 f6_31 f6_34 f6_14 (Sym2.eq_swap ▸ hc2) hc3)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 2 3 f6_52 f6_53 f6_23 (Sym2.eq_swap ▸ hc5) (Sym2.eq_swap ▸ hc4)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 3 5 f6_40 f6_41 f6_43 f6_45 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 3 f6_53 (Sym2.eq_swap ▸ hc4)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc3 hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 5 f6_40 f6_41 f6_42 f6_45 f6_01 f6_02 f6_05 f6_12 f6_15 f6_25 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 5 f6_20 f6_23 f6_25 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb1) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 1 5 f6_40 f6_41 f6_45 f6_01 f6_05 f6_15 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc3)) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 3 f6_40 f6_41 f6_42 f6_43 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc3)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 4 := (deg6_ge_5 4 0 1 2 3 5 f6_40 f6_41 f6_42 f6_43 f6_45 f6_01 f6_02 f6_03 f6_05 f6_12 f6_13 f6_15 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 1 3 f6_40 f6_41 f6_43 f6_01 f6_03 f6_13 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc3))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc1 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc3 hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 3 5 f6_40 f6_41 f6_43 f6_45 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc3)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))

lemma star6_orbit_3 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(1, 3)} ∪ {s(0, 2), s(0, 4)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) fuelM true
      {s(0, 1), s(1, 3)} {s(0, 2), s(0, 4)}) : False := by
  refine five_pairs_from_alice s(0, 3) s(3, 5) s(1, 2) s(1, 4) s(1, 5) s(2, 4) s(2, 3) s(3, 4) s(2, 5) s(4, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_13
  · exact pair_sub_board f6_02 f6_04
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 4) (Or.inr f6_14) (Or.inl f6_04)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 4) (Or.inl f6_10) (Or.inl f6_14))
  · exact ten_in_board f6_03 f6_35 f6_12 f6_14 f6_15 f6_24 f6_23 f6_34 f6_25 f6_45
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 3) (c := 0) (d := 1) (Or.inr f6_31) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 3) (Or.inl f6_31) (Or.inr f6_51))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 1) (d := 3) (Or.inr f6_53) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 3) (Or.inl f6_21) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 1) (d := 3) (Or.inl f6_21) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 3) (Or.inl f6_31) (Or.inr f6_41))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 3) (Or.inl f6_21) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 1) (d := 3) (Or.inl f6_41) (Or.inl f6_43)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 3) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 3) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 2) (Or.inl f6_31) (Or.inl f6_32)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 4) (Or.inl f6_31) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 3) (Or.inl f6_32) (Or.inr f6_52)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 3) (d := 4) (Or.inr f6_54) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 4) (Or.inr f6_24) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 3) (Or.inr f6_43) (Or.inl f6_23)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 5) (Or.inr f6_45) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 5) (Or.inr f6_35) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25))⟩
  · intro Rf Bf _ _ hdisj hcov hBsub h1 h2 h3 h4 h5
    have hb1 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 4) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 0 2 f6_30 f6_32 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 1 4 f6_51 f6_54 f6_14 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hc1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hc1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 4 f6_51 f6_54 f6_14 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 2 3 5 f6_40 f6_42 f6_43 f6_45 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 2 f6_30 f6_32 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 2 f6_30 f6_32 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 4 f6_51 f6_54 f6_14 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hc1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 3 5 f6_40 f6_41 f6_43 f6_45 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc4 hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 5 f6_40 f6_41 f6_42 f6_45 f6_01 f6_02 f6_05 f6_12 f6_15 f6_25 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 4 f6_54 (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 3 f6_40 f6_41 f6_42 f6_43 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 4 := (deg6_ge_5 4 0 1 2 3 5 f6_40 f6_41 f6_42 f6_43 f6_45 f6_01 f6_02 f6_03 f6_05 f6_12 f6_13 f6_15 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc3)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 3 f6_20 f6_21 f6_23 f6_01 f6_03 f6_13 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc4) hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc1)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 1 5 f6_20 f6_21 f6_25 f6_01 f6_05 f6_15 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc4 hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 3 5 f6_40 f6_43 f6_45 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc4 hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc1)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 3 f6_53 (Sym2.eq_swap ▸ hc1)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 2 3 5 f6_40 f6_42 f6_43 f6_45 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 3 f6_53 (Sym2.eq_swap ▸ hc1)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 2 := (deg6_ge_3 2 0 3 5 f6_20 f6_23 f6_25 f6_03 f6_05 f6_35 (Sym2.eq_swap ▸ hb1) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc4) hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 1 5 f6_40 f6_41 f6_45 f6_01 f6_05 f6_15 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 2 5 f6_32 f6_35 f6_25 (Sym2.eq_swap ▸ hc4) hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc1)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 4 := (deg6_ge_3 4 0 1 3 f6_40 f6_41 f6_43 f6_01 f6_03 f6_13 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 4 5 f6_14 f6_15 f6_45 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 4 5 f6_34 f6_35 f6_45 hc4 hc1)) (Nat.add_le_add hdc (deg6_ge_2 4 0 1 f6_40 f6_41 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 3 5 f6_40 f6_41 f6_43 f6_45 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc3)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc4 hc3 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 5 f6_40 f6_41 f6_42 f6_45 f6_01 f6_02 f6_05 f6_12 f6_15 f6_25 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 3 f6_53 (Sym2.eq_swap ▸ hc1)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 4 := (deg6_ge_4 4 0 1 2 3 f6_40 f6_41 f6_42 f6_43 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 4 f6_34 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 5 2 f6_52 (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 4 := (deg6_ge_5 4 0 1 2 3 5 f6_40 f6_41 f6_42 f6_43 f6_45 f6_01 f6_02 f6_03 f6_05 f6_12 f6_13 f6_15 f6_23 f6_25 f6_35 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) hc5)
              exact star6_not_win_of_center hdisj hcov 4 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))

lemma star6_orbit_4 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(2, 3)} ∪ {s(0, 2), s(0, 3)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) fuelM true
      {s(0, 1), s(2, 3)} {s(0, 2), s(0, 3)}) : False := by
  refine five_pairs_from_alice s(0, 4) s(1, 4) s(0, 5) s(1, 5) s(1, 2) s(1, 3) s(2, 4) s(3, 4) s(2, 5) s(3, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_23
  · exact pair_sub_board f6_02 f6_03
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 3) (Or.inr f6_13) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 2) (Or.inl f6_20) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 3) (Or.inl f6_20) (Or.inl f6_23))
  · exact ten_in_board f6_04 f6_14 f6_05 f6_15 f6_12 f6_13 f6_24 f6_34 f6_25 f6_35
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f6_41) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 3) (Or.inr f6_43) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 3) (Or.inl f6_32) (Or.inr f6_42))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 3) (Or.inr f6_53) (Or.inl f6_23))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 3) (Or.inl f6_32) (Or.inr f6_52)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 5) (Or.inr f6_45) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 5) (Or.inl f6_10) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 2) (Or.inr f6_42) (Or.inl f6_12)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 1) (d := 2) (Or.inr f6_52) (Or.inl f6_12)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 1) (d := 3) (Or.inr f6_53) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 5) (Or.inr f6_45) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 3) (d := 5) (Or.inr f6_45) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25))⟩
  · intro Rf Bf _ _ hdisj hcov hBsub h1 h2 h3 h4 h5
    have hb1 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 0 := (deg6_ge_4 0 2 3 4 5 f6_02 f6_03 f6_04 f6_05 f6_23 f6_24 f6_25 f6_34 f6_35 f6_45 hb1 hb2 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 5 f6_30 f6_35 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 5 f6_12 f6_15 f6_25 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 4 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 hb1 hb2 hc1)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 0 3 f6_40 f6_43 f6_03 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 5 f6_30 f6_35 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 2 f6_50 f6_52 f6_02 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 2 f6_50 f6_52 f6_02 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 3 5 f6_02 f6_03 f6_05 f6_23 f6_25 f6_35 hb1 hb2 hc2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 0 2 f6_50 f6_52 f6_02 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hc2)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 4 5 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 5 f6_30 f6_35 f6_05 (Sym2.eq_swap ▸ hb2) hc5)) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 4 5 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 4 5 f6_12 f6_14 f6_15 f6_24 f6_25 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 4 f6_12 f6_14 f6_24 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 3 0 4 f6_30 f6_34 f6_04 (Sym2.eq_swap ▸ hb2) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 3 f6_51 f6_53 f6_13 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 3 f6_02 f6_03 f6_23 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 5 f6_20 f6_25 f6_05 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 0 1 f6_30 f6_31 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_2 4 1 3 f6_41 f6_43 f6_13 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 5 1 2 f6_51 f6_52 f6_12 (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc5)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 3 := (deg6_ge_4 3 0 1 4 5 f6_30 f6_31 f6_34 f6_35 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 3 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 0 f6_30 (Sym2.eq_swap ▸ hb2))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 1 f6_51 (Sym2.eq_swap ▸ hc2)))

lemma star6_orbit_5 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(3, 4)} ∪ {s(0, 2), s(0, 5)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) fuelM true
      {s(0, 1), s(3, 4)} {s(0, 2), s(0, 5)}) : False := by
  refine five_pairs_from_alice s(0, 4) s(1, 4) s(1, 2) s(1, 5) s(1, 3) s(2, 5) s(2, 3) s(3, 5) s(2, 4) s(4, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_34
  · exact pair_sub_board f6_02 f6_05
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 5) (Or.inr f6_15) (Or.inl f6_05)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 2) (Or.inl f6_30) (Or.inl f6_32)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 5) (Or.inl f6_30) (Or.inl f6_35))
  · exact ten_in_board f6_04 f6_14 f6_12 f6_15 f6_13 f6_25 f6_23 f6_35 f6_24 f6_45
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f6_41) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 3) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 3) (d := 4) (Or.inr f6_54) (Or.inl f6_34))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 3) (d := 4) (Or.inl f6_43) (Or.inr f6_53)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 2) (Or.inr f6_42) (Or.inl f6_12)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 1) (d := 3) (Or.inr f6_53) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 3) (Or.inl f6_12) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 3) (Or.inr f6_53) (Or.inl f6_23)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 4) (Or.inr f6_54) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 2) (d := 4) (Or.inr f6_34) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 3) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25))⟩
  · intro Rf Bf _ _ hdisj hcov hBsub h1 h2 h3 h4 h5
    have hb1 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 5) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 4 f6_50 f6_54 f6_04 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 2 3 4 f6_50 f6_52 f6_53 f6_54 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 0 5 f6_40 f6_45 f6_05 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 0 := (deg6_ge_3 0 2 4 5 f6_02 f6_04 f6_05 f6_24 f6_25 f6_45 hb1 hc1 hb2)
              exact star6_not_win_of_center hdisj hcov 0 (Nat.add_le_add hdc (deg6_ge_2 0 2 4 f6_02 f6_04 f6_24 hb1 hc1)) (Nat.add_le_add hdc (deg6_ge_2 1 3 5 f6_13 f6_15 f6_35 hc3 hc2)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 0 2 f6_40 f6_42 f6_02 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 3 4 f6_50 f6_51 f6_53 f6_54 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc4 hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 5 f6_15 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 2 4 f6_50 f6_51 f6_52 f6_54 f6_01 f6_02 f6_04 f6_12 f6_14 f6_24 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 5 f6_15 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 2 3 f6_50 f6_51 f6_52 f6_53 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 5 f6_15 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 0 f6_40 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 5 := (deg6_ge_5 5 0 1 2 3 4 f6_50 f6_51 f6_52 f6_53 f6_54 f6_01 f6_02 f6_03 f6_04 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 4 f6_20 f6_21 f6_23 f6_24 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 3 4 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 hc2 hc3 hc1)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 1 5 f6_41 f6_45 f6_15 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 4 f6_50 f6_54 f6_04 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc5)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 3 4 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 hc2 hc3 hc1)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 2 3 4 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 hc2 hc3 hc1)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 2 3 f6_12 f6_13 f6_23 hc2 hc3)) (Nat.add_le_add hdc (deg6_ge_2 2 0 1 f6_20 f6_21 f6_01 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2))) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 5 f6_41 f6_45 f6_15 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 3 f6_50 f6_53 f6_03 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc4)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 2 := (deg6_ge_5 2 0 1 3 4 5 f6_20 f6_21 f6_23 f6_24 f6_25 f6_01 f6_03 f6_04 f6_05 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 3 5 f6_20 f6_21 f6_23 f6_25 f6_01 f6_03 f6_05 f6_13 f6_15 f6_35 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc4 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 1 4 5 f6_20 f6_21 f6_24 f6_25 f6_01 f6_04 f6_05 f6_14 f6_15 f6_45 (Sym2.eq_swap ▸ hb1) (Sym2.eq_swap ▸ hc2) hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 2 3 4 f6_50 f6_52 f6_53 f6_54 f6_02 f6_03 f6_04 f6_23 f6_24 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 2 f6_12 hc2)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 3 f6_20 f6_23 f6_03 (Sym2.eq_swap ▸ hb1) hc4)) (Nat.add_le_add hdc (deg6_ge_2 3 1 2 f6_31 f6_32 f6_12 (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_2 4 1 5 f6_41 f6_45 f6_15 (Sym2.eq_swap ▸ hc1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 3 ≤ (graphOf Bf).degree 1 := (deg6_ge_3 1 3 4 5 f6_13 f6_14 f6_15 f6_34 f6_35 f6_45 hc3 hc1 hc2)
              exact star6_not_win_of_center hdisj hcov 1 (Nat.add_le_add hdc (deg6_ge_2 0 2 5 f6_02 f6_05 f6_25 hb1 hb2)) (Nat.add_le_add hdc (deg6_ge_2 1 3 4 f6_13 f6_14 f6_34 hc3 hc1)) (Nat.add_le_add hdc (deg6_ge_2 2 0 4 f6_20 f6_24 f6_04 (Sym2.eq_swap ▸ hb1) hc5)) (Nat.add_le_add hdc (deg6_ge_2 3 1 5 f6_31 f6_35 f6_15 (Sym2.eq_swap ▸ hc3) hc4)) (Nat.add_le_add hdc (deg6_ge_2 4 1 2 f6_41 f6_42 f6_12 (Sym2.eq_swap ▸ hc1) (Sym2.eq_swap ▸ hc5))) (Nat.add_le_add hdc (deg6_ge_2 5 0 1 f6_50 f6_51 f6_01 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 3 4 f6_50 f6_51 f6_53 f6_54 f6_01 f6_03 f6_04 f6_13 f6_14 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 3 f6_13 hc3)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 1 f6_31 (Sym2.eq_swap ▸ hc3))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 2 := (deg6_ge_4 2 0 3 4 5 f6_20 f6_23 f6_24 f6_25 f6_03 f6_04 f6_05 f6_34 f6_35 f6_45 (Sym2.eq_swap ▸ hb1) hc4 hc5 hc3)
              exact star6_not_win_of_center hdisj hcov 2 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 2 4 f6_50 f6_51 f6_52 f6_54 f6_01 f6_02 f6_04 f6_12 f6_14 f6_24 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 2 f6_32 (Sym2.eq_swap ▸ hc4))) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
          ·
            rcases h5 with hc5 | hc5
            ·
              have hdc : 4 ≤ (graphOf Bf).degree 5 := (deg6_ge_4 5 0 1 2 3 f6_50 f6_51 f6_52 f6_53 f6_01 f6_02 f6_03 f6_12 f6_13 f6_23 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (deg6_ge_1 0 2 f6_02 hb1)) (Nat.add_le_add hdc (deg6_ge_1 1 4 f6_14 hc1)) (Nat.add_le_add hdc (deg6_ge_1 2 0 f6_20 (Sym2.eq_swap ▸ hb1))) (Nat.add_le_add hdc (deg6_ge_1 3 5 f6_35 hc4)) (Nat.add_le_add hdc (deg6_ge_1 4 1 f6_41 (Sym2.eq_swap ▸ hc1))) (Nat.add_le_add hdc (deg6_ge_1 5 0 f6_50 (Sym2.eq_swap ▸ hb2)))
            ·
              have hdc : 5 ≤ (graphOf Bf).degree 5 := (deg6_ge_5 5 0 1 2 3 4 f6_50 f6_51 f6_52 f6_53 f6_54 f6_01 f6_02 f6_03 f6_04 f6_12 f6_13 f6_14 f6_23 f6_24 f6_34 (Sym2.eq_swap ▸ hb2) (Sym2.eq_swap ▸ hc2) (Sym2.eq_swap ▸ hc3) (Sym2.eq_swap ▸ hc4) (Sym2.eq_swap ▸ hc5))
              exact star6_not_win_of_center hdisj hcov 5 (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _)) (Nat.add_le_add hdc (Nat.zero_le _))

lemma clique6_orbit_1 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(0, 2)} ∪ {s(2, 3), s(0, 3)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true
      {s(0, 1), s(0, 2)} {s(2, 3), s(0, 3)}) : False := by
  refine five_pairs_from_alice s(0, 5) s(2, 5) s(1, 2) s(1, 4) s(1, 3) s(2, 4) s(1, 5) s(4, 5) s(3, 4) s(3, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_02
  · exact pair_sub_board f6_23 f6_03
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 3) (Or.inr f6_13) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 2) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 2) (c := 0) (d := 3) (Or.inr f6_23) (Or.inl f6_03))
  · exact ten_in_board f6_05 f6_25 f6_12 f6_14 f6_13 f6_24 f6_15 f6_45 f6_34 f6_35
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 2) (Or.inr f6_52) (Or.inl f6_02))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 2) (Or.inl f6_20) (Or.inr f6_50))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 2) (Or.inl f6_20) (Or.inr f6_40))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 2) (Or.inl f6_10) (Or.inl f6_12))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 2) (Or.inl f6_40) (Or.inl f6_42))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 2) (Or.inl f6_30) (Or.inl f6_32))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 2) (Or.inl f6_30) (Or.inl f6_32)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 2) (Or.inl f6_21) (Or.inr f6_51)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 3) (Or.inl f6_21) (Or.inl f6_23)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 4) (Or.inr f6_54) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 4) (Or.inr f6_24) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 5) (Or.inr f6_35) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 5) (Or.inl f6_23) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 3) (d := 4) (Or.inl f6_43) (Or.inr f6_53)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 3) (d := 5) (Or.inl f6_43) (Or.inl f6_45)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 3) (d := 5) (Or.inr f6_45) (Or.inl f6_35))⟩
  · intro Rf Bf _ _ hdisj _ hBsub h1 h2 h3 h4 h5
    have hb1 : s((2 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_5 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc3 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc3 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc4) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc4) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_4 hb1) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_4 hb1) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_03 f6_05 f6_35 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_15 f6_25 hc2 hc4 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_15 f6_25 hc2 hc4 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_4 hc2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_5 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc3 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc3 hc4 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_6 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc3 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_6 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hb2) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc4) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_5 hc4) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc4) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_6 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_4 hb1) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_3 hb2) (hit_quad6_5 hc2) (hit_quad6_6 hc1) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_4 hb1) (hit_quad6_2 hc2) (hit_quad6_2 hc2) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)

lemma clique6_orbit_2 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(0, 4)} ∪ {s(2, 3), s(0, 2)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true
      {s(0, 1), s(0, 4)} {s(2, 3), s(0, 2)}) : False := by
  refine five_pairs_from_alice s(0, 5) s(3, 5) s(1, 2) s(2, 5) s(1, 3) s(2, 4) s(1, 4) s(3, 4) s(1, 5) s(4, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_04
  · exact pair_sub_board f6_23 f6_02
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 2) (Or.inr f6_42) (Or.inl f6_02))
  · exact ten_in_board f6_05 f6_35 f6_12 f6_25 f6_13 f6_24 f6_14 f6_34 f6_15 f6_45
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 4) (Or.inr f6_54) (Or.inl f6_04))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 4) (Or.inl f6_30) (Or.inl f6_34))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 4) (Or.inl f6_10) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 4) (Or.inl f6_20) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 4) (Or.inl f6_10) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 4) (Or.inl f6_20) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 4) (Or.inl f6_10) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 4) (Or.inl f6_30) (Or.inl f6_34))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 4) (Or.inl f6_10) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 4) (Or.inl f6_40) (Or.inr f6_50)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 2) (Or.inl f6_31) (Or.inl f6_32)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 3) (Or.inl f6_31) (Or.inr f6_51)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 4) (Or.inl f6_31) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 3) (d := 4) (Or.inr f6_54) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 4) (Or.inr f6_24) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 3) (Or.inl f6_21) (Or.inl f6_23)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 4) (Or.inr f6_54) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 4) (Or.inr f6_34) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 5) (Or.inr f6_35) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 4) (Or.inl f6_21) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15))⟩
  · intro Rf Bf _ _ hdisj _ hBsub h1 h2 h3 h4 h5
    have hb1 : s((2 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc2 hc4 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc2 hc4 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_4 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc5) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_5 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc4) (hit_quad6_3 hc5) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_3 hc1) (hit_quad6_3 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hb1) (hit_quad6_4 hb1) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc1 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_5 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_6 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc2 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_5 hc5) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc2 hc4 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_6 hc1) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc2 hc4 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_5 hc5) (hit_quad6_5 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_6 hc1) (hit_quad6_6 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_1 hc2) (hit_quad6_4 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc3 hc5 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc2 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_5 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc5) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc3 hc5 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_6 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_5 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc2 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_5 hc5) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc4) (hit_quad6_3 hc5) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc2 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_6 hc1) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc2 hc1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_5 hc5) (hit_quad6_5 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hb1) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc4) (hit_quad6_6 hc1) (hit_quad6_6 hc5) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hb1) (hit_quad6_4 hb1) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc3 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)

lemma clique6_orbit_3 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(2, 4)} ∪ {s(2, 3), s(0, 2)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true
      {s(0, 1), s(2, 4)} {s(2, 3), s(0, 2)}) : False := by
  refine five_pairs_from_alice s(0, 4) s(1, 4) s(0, 5) s(3, 5) s(1, 2) s(4, 5) s(1, 3) s(2, 5) s(1, 5) s(3, 4) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_24
  · exact pair_sub_board f6_23 f6_02
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 3) (Or.inr f6_43) (Or.inl f6_23)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 2) (Or.inl f6_20) (Or.inr f6_40))
  · exact ten_in_board f6_04 f6_14 f6_05 f6_35 f6_12 f6_45 f6_13 f6_25 f6_15 f6_34
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f6_41) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 1) (Or.inl f6_40) (Or.inl f6_41)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 2) (d := 4) (Or.inl f6_42) (Or.inr f6_52))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 2) (d := 4) (Or.inr f6_54) (Or.inl f6_24))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 5) (Or.inr f6_45) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 5) (Or.inl f6_10) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 2) (Or.inr f6_42) (Or.inl f6_12)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 3) (Or.inr f6_43) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 2) (Or.inl f6_31) (Or.inl f6_32)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 3) (Or.inl f6_31) (Or.inr f6_51)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 3) (d := 4) (Or.inr f6_54) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 1) (d := 3) (Or.inl f6_41) (Or.inl f6_43)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 2) (d := 5) (Or.inl f6_42) (Or.inl f6_45)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 1) (d := 5) (Or.inl f6_41) (Or.inl f6_45)), (CliqueProof.s2_ne (a := 4) (b := 5) (c := 3) (d := 4) (Or.inl f6_43) (Or.inr f6_53)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 5) (Or.inr f6_35) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 1) (d := 5) (Or.inl f6_21) (Or.inl f6_25)), (CliqueProof.s2_ne (a := 2) (b := 5) (c := 3) (d := 4) (Or.inl f6_23) (Or.inl f6_24)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14))⟩
  · intro Rf Bf _ _ hdisj _ hBsub h1 h2 h3 h4 h5
    have hb1 : s((2 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_3 hc5) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_04 f6_05 f6_45 hc1 hc2 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_6 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_04 f6_05 f6_45 hc1 hc2 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_4 hb1) (hit_quad6_5 hc4) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_5 hc5) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_15 f6_25 hc3 hc5 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_6 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_3 hc5) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc4 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_6 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_34 f6_35 f6_45 hc5 hc2 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_5 hc5) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_3 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_6 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_4 hb1) (hit_quad6_5 hc4) (hit_quad6_4 hc5) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_14 f6_15 f6_45 hc1 hc5 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc4 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc1) (hit_quad6_3 hc5) (hit_quad6_2 hc1) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_3 hc1) (hit_quad6_4 hb1) (hit_quad6_2 hc1) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hc4) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hc4) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc5) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc3 hc4 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_5 hc5) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_15 f6_25 hc3 hc5 hc4
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_6 hc2) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc5) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_1 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hc4) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc4 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc4) (hit_quad6_4 hc4) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc5) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_14 f6_34 hc4 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_5 hc5) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_3 hc1) (hit_quad6_3 hc5) (hit_quad6_2 hc1) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_14 f6_15 f6_45 hc1 hc5 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc1) (hit_quad6_6 hc2) (hit_quad6_4 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc5) (hit_quad6_3 hc1) (hit_quad6_4 hb1) (hit_quad6_2 hc1) (hit_quad6_2 hc1) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)

lemma clique6_orbit_4 {fuelM : ℕ}
    (hfuelM : (boardEdges 6 \ ({s((0 : Fin 6), 1), s(4, 5)} ∪ {s(2, 3), s(0, 2)})).card ≤ fuelM)
    (hW : FirstWins 6 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true
      {s(0, 1), s(4, 5)} {s(2, 3), s(0, 2)}) : False := by
  refine five_pairs_from_alice s(0, 4) s(1, 2) s(0, 5) s(3, 5) s(1, 3) s(3, 4) s(1, 4) s(1, 5) s(2, 4) s(2, 5) hfuelM ?_ ?_ ?_ ?_ ?_ ?_ hW ?_
  · exact pair_sub_board f6_01 f6_45
  · exact pair_sub_board f6_23 f6_02
  · exact pair_disjoint_pair (CliqueProof.s2_ne (a := 0) (b := 1) (c := 2) (d := 3) (Or.inl f6_02) (Or.inl f6_03)) (CliqueProof.s2_ne (a := 0) (b := 1) (c := 0) (d := 2) (Or.inr f6_12) (Or.inl f6_02)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 2) (d := 3) (Or.inl f6_42) (Or.inl f6_43)) (CliqueProof.s2_ne (a := 4) (b := 5) (c := 0) (d := 2) (Or.inl f6_40) (Or.inl f6_42))
  · exact ten_in_board f6_04 f6_12 f6_05 f6_35 f6_13 f6_34 f6_14 f6_15 f6_24 f6_25
  · exact ⟨(not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 1) (Or.inr f6_41) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 4) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_20)) (CliqueProof.s2_ne (a := 1) (b := 2) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15))), (not_mem_pair (CliqueProof.s2_ne (a := 0) (b := 5) (c := 0) (d := 1) (Or.inr f6_51) (Or.inl f6_01)) (CliqueProof.s2_ne (a := 0) (b := 5) (c := 4) (d := 5) (Or.inl f6_04) (Or.inl f6_05))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 5) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 5) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 3) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_30)) (CliqueProof.s2_ne (a := 1) (b := 3) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15))), (not_mem_pair (CliqueProof.s2_ne (a := 3) (b := 4) (c := 0) (d := 1) (Or.inl f6_30) (Or.inl f6_31)) (CliqueProof.s2_ne (a := 3) (b := 4) (c := 4) (d := 5) (Or.inl f6_34) (Or.inl f6_35))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 4) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_40)) (CliqueProof.s2_ne (a := 1) (b := 4) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15))), (not_mem_pair (CliqueProof.s2_ne (a := 1) (b := 5) (c := 0) (d := 1) (Or.inl f6_10) (Or.inr f6_50)) (CliqueProof.s2_ne (a := 1) (b := 5) (c := 4) (d := 5) (Or.inl f6_14) (Or.inl f6_15))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 4) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 4) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25))), (not_mem_pair (CliqueProof.s2_ne (a := 2) (b := 5) (c := 0) (d := 1) (Or.inl f6_20) (Or.inl f6_21)) (CliqueProof.s2_ne (a := 2) (b := 5) (c := 4) (d := 5) (Or.inl f6_24) (Or.inl f6_25)))⟩
  · exact ⟨(CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 2) (Or.inl f6_01) (Or.inl f6_02)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 0) (d := 5) (Or.inr f6_45) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 4) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 0) (d := 5) (Or.inl f6_10) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 5) (Or.inl f6_13) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 3) (Or.inr f6_23) (Or.inl f6_13)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 4) (Or.inr f6_24) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 1) (d := 5) (Or.inr f6_25) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 2) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 5) (Or.inl f6_03) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 3) (Or.inl f6_01) (Or.inl f6_03)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 3) (d := 4) (Or.inl f6_03) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 4) (Or.inl f6_01) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 1) (d := 5) (Or.inl f6_01) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 4) (Or.inl f6_02) (Or.inl f6_04)), (CliqueProof.s2_ne (a := 0) (b := 5) (c := 2) (d := 5) (Or.inl f6_02) (Or.inl f6_05)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 3) (Or.inl f6_31) (Or.inr f6_51)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 3) (d := 4) (Or.inr f6_54) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 4) (Or.inl f6_31) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 5) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 3) (d := 4) (Or.inl f6_13) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 4) (Or.inr f6_34) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 1) (d := 5) (Or.inr f6_35) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 3) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 4) (Or.inl f6_31) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 1) (d := 5) (Or.inl f6_31) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 4) (Or.inl f6_32) (Or.inl f6_34)), (CliqueProof.s2_ne (a := 3) (b := 4) (c := 2) (d := 5) (Or.inl f6_32) (Or.inl f6_35)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 1) (d := 5) (Or.inr f6_45) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 4) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 4) (Or.inl f6_12) (Or.inl f6_14)), (CliqueProof.s2_ne (a := 1) (b := 5) (c := 2) (d := 5) (Or.inl f6_12) (Or.inl f6_15)), (CliqueProof.s2_ne (a := 2) (b := 4) (c := 2) (d := 5) (Or.inr f6_45) (Or.inl f6_25))⟩
  · intro Rf Bf _ _ hdisj _ hBsub h1 h2 h3 h4 h5
    have hb1 : s((2 : Fin 6), 3) ∈ Bf := hBsub (Finset.mem_insert_self _ _)
    have hb2 : s((0 : Fin 6), 2) ∈ Bf := hBsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases h1 with hc1 | hc1
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_3 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_2 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_4 hc3) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_2 hc3) (hit_quad6_2 hc3) (hit_quad6_3 hc4) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_13 f6_15 f6_35 hc3 hc4 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_6 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_6 hc2) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_3 hc4) (hit_quad6_4 hb1) (hit_quad6_2 hc4) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_5 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_04 f6_24 hb2 hc1 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_3 hc1) (hit_quad6_5 hc4) (hit_quad6_2 hc1) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_2 hc1) (hit_quad6_4 hb1) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
    ·
      rcases h2 with hc2 | hc2
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc1 hc4 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc5 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc3) (hit_quad6_3 hc2) (hit_quad6_3 hc2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_3 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_02 f6_05 f6_25 hb2 hc2 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
      ·
        rcases h3 with hc3 | hc3
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_5 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_4 hc3) (hit_quad6_4 hc3) (hit_quad6_5 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_5 hc2) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc3) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_13 f6_23 hc1 hc3 hb1
              exact not_lt_of_ge (hRf3.trans hBf3)
        ·
          rcases h4 with hc4 | hc4
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_6 hc2) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_14 f6_24 hc1 hc4 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_5 hc4) (hit_quad6_6 hc2) (hit_quad6_4 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_2 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_25 f6_35 hb1 hc5 hc2
              exact not_lt_of_ge (hRf3.trans hBf3)
          ·
            rcases h5 with hc5 | hc5
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc3) (hit_quad6_5 hc4) (hit_quad6_5 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_23 f6_24 f6_34 hb1 hc5 hc3
              exact not_lt_of_ge (hRf3.trans hBf3)
            ·
              have hRf3 : (graphOf Rf).cliqueNum ≤ 3 := cliqueNum_rf_le_three_fin6 hdisj (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_2 hb2) (hit_quad6_6 hc3) (hit_quad6_5 hc4) (hit_quad6_5 hc4) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_1 hb2) (hit_quad6_4 hc3) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_1 hc1) (hit_quad6_3 hc4) (hit_quad6_1 hb1)
              have hBf3 : 3 ≤ (graphOf Bf).cliqueNum := three_le_cliqueNum_of_tri f6_12 f6_15 f6_25 hc1 hc4 hc5
              exact not_lt_of_ge (hRf3.trans hBf3)

/-! ### Closing `¬ AliceWinsClique 5`, `¬ AliceWinsClique 6`, and `¬ AliceWinsStar 6` -/

lemma not_aliceWinsClique_five : ¬ AliceWinsClique 5 := by
  intro hA
  unfold AliceWinsClique BiasedFirstWins at hA
  have hfree0 : boardEdges 5 \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact CliqueProof.boardEdges_ne_empty (by omega)
  have hf0 : (boardEdges 5 \ (∅ ∪ ∅)).card ≤ (boardEdges 5).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuel1, hW1⟩ := CliqueProof.firstWins_true_step hfree0 hf0 hA
  have he1_b : e1 ∈ boardEdges 5 := (Finset.mem_sdiff.mp he1).1
  induction e1 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he1_b; exact he1_b
    obtain ⟨σ, hσu, hσv⟩ := perm_map_edge_to_01 (by omega : 2 ≤ 5) huv
    have hW1_map := firstWins_mapEdges σ
      (win := fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum)
      (fun r b h => by rw [cliqueNum_mapEdges, cliqueNum_mapEdges]; exact h)
      _ false (insert s(u, v) ∅) ∅ hW1
    have hR_map : mapEdges σ (insert s(u, v) ∅) = {s((0 : Fin 5), 1)} := by
      ext x; simp [mapEdges, CliqueProof.sym2_map_mk, hσu, hσv]
    have hB_map : mapEdges σ (∅ : Finset (Sym2 (Fin 5))) = ∅ := by simp [mapEdges]
    have hfuel1_map : (boardEdges 5 \ ({s((0 : Fin 5), 1)} ∪ ∅)).card ≤ (boardEdges 5).card - 1 := by
      have hEq : boardEdges 5 \ ({s((0 : Fin 5), 1)} ∪ ∅) = mapEdges σ (boardEdges 5 \ (insert s(u, v) ∅ ∪ ∅)) := by
        rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union, hR_map, mapEdges_empty]
      rw [hEq, mapEdges_card]; exact hfuel1
    rw [hR_map, hB_map] at hW1_map
    have hb1_free : s((2 : Fin 5), 4) ∈ boardEdges 5 \ ({s(0, 1)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨mem_board_of_ne f5_24, CliqueProof.s2_ne (Or.inl f5_20) (Or.inl f5_21)⟩
    obtain ⟨hfuel2, hW2⟩ := CliqueProof.firstWins_false_step hb1_free hfuel1_map hW1_map
    exact clique5_after_first_move hfuel2 hW2

lemma perm_fix_012_map_to_3 {w : Fin 6} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2) :
    ∃ τ : Equiv.Perm (Fin 6), τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ w = 3 := by
  refine ⟨Equiv.swap w 3, ?_, ?_, ?_, Equiv.swap_apply_left w 3⟩
  · exact Equiv.swap_apply_of_ne_of_ne hw0.symm f6_03
  · exact Equiv.swap_apply_of_ne_of_ne hw1.symm f6_13
  · exact Equiv.swap_apply_of_ne_of_ne hw2.symm f6_23

lemma perm_fix_012_map_pair_34 {p q : Fin 6} (hpq : p ≠ q)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
    ∃ τ : Equiv.Perm (Fin 6), τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ p = 3 ∧ τ q = 4 := by
  let τ1 : Equiv.Perm (Fin 6) := Equiv.swap p 3
  have hq1_ne3 : τ1 q ≠ 3 := fun h => hpq (τ1.injective (h.trans (Equiv.swap_apply_left p 3).symm)).symm
  have hq1_ne0 : τ1 q ≠ 0 := by
    have h0 : τ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne hp0.symm f6_03
    exact fun h => hq0 (τ1.injective (h.trans h0.symm))
  have hq1_ne1 : τ1 q ≠ 1 := by
    have h1 : τ1 1 = 1 := Equiv.swap_apply_of_ne_of_ne hp1.symm f6_13
    exact fun h => hq1 (τ1.injective (h.trans h1.symm))
  have hq1_ne2 : τ1 q ≠ 2 := by
    have h2 : τ1 2 = 2 := Equiv.swap_apply_of_ne_of_ne hp2.symm f6_23
    exact fun h => hq2 (τ1.injective (h.trans h2.symm))
  let τ2 : Equiv.Perm (Fin 6) := Equiv.swap (τ1 q) 4
  refine ⟨τ1.trans τ2, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Equiv.trans_apply, τ1, τ2]
    rw [Equiv.swap_apply_of_ne_of_ne hp0.symm f6_03, Equiv.swap_apply_of_ne_of_ne hq1_ne0.symm f6_04]
  · dsimp only [Equiv.trans_apply, τ1, τ2]
    rw [Equiv.swap_apply_of_ne_of_ne hp1.symm f6_13, Equiv.swap_apply_of_ne_of_ne hq1_ne1.symm f6_14]
  · dsimp only [Equiv.trans_apply, τ1, τ2]
    rw [Equiv.swap_apply_of_ne_of_ne hp2.symm f6_23, Equiv.swap_apply_of_ne_of_ne hq1_ne2.symm f6_24]
  · dsimp only [Equiv.trans_apply, τ1, τ2]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hq1_ne3.symm f6_34]
  · dsimp only [Equiv.trans_apply, τ2]; rw [Equiv.swap_apply_left]

lemma not_aliceWinsStar_six : ¬ AliceWinsStar 6 := by
  intro hA
  unfold AliceWinsStar BiasedFirstWins at hA
  have hwin_inv : ∀ (τ : Equiv.Perm (Fin 6)) (r b : Finset (Sym2 (Fin 6))),
      (graphOf b).maxDegree < (graphOf r).maxDegree →
      (graphOf (mapEdges τ b)).maxDegree < (graphOf (mapEdges τ r)).maxDegree := by
    intro τ r b h; rwa [maxDegree_mapEdges, maxDegree_mapEdges]
  have hfree0 : boardEdges 6 \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact CliqueProof.boardEdges_ne_empty (by omega)
  have hf0 : (boardEdges 6 \ (∅ ∪ ∅)).card ≤ (boardEdges 6).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuel1, hW1⟩ := CliqueProof.firstWins_true_step hfree0 hf0 hA
  have he1_b : e1 ∈ boardEdges 6 := (Finset.mem_sdiff.mp he1).1
  induction e1 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he1_b; exact he1_b
    obtain ⟨σ, hσu, hσv⟩ := perm_map_edge_to_01 (by omega : 2 ≤ 6) huv
    have hW1_map := firstWins_mapEdges σ (hwin_inv σ) _ false (insert s(u, v) ∅) ∅ hW1
    have hR1 : mapEdges σ (insert s(u, v) ∅) = {s((0 : Fin 6), 1)} := by
      ext x; simp [mapEdges, CliqueProof.sym2_map_mk, hσu, hσv]
    have hB1 : mapEdges σ (∅ : Finset (Sym2 (Fin 6))) = ∅ := by simp [mapEdges]
    have hfuel1_map : (boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ ∅)).card ≤ (boardEdges 6).card - 1 := by
      have hEq : boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ ∅) = mapEdges σ (boardEdges 6 \ (insert s(u, v) ∅ ∪ ∅)) := by
        rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union, hR1, mapEdges_empty]
      rw [hEq, mapEdges_card]; exact hfuel1
    rw [hR1, hB1] at hW1_map
    have hb1_free : s((0 : Fin 6), 2) ∈ boardEdges 6 \ ({s(0, 1)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨mem_board_of_ne f6_02, CliqueProof.s2_ne (Or.inr f6_21) (Or.inl f6_01)⟩
    obtain ⟨hfuel2, hW2⟩ := CliqueProof.firstWins_false_step hb1_free hfuel1_map hW1_map
    have hfree2 : boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ {s(0, 2)}) ≠ ∅ :=
      Finset.ne_empty_iff_nonempty.mpr ⟨s(3, 4), Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_34, by
        simp [CliqueProof.s2_ne (Or.inl f6_30) (Or.inl f6_31), CliqueProof.s2_ne (Or.inl f6_30) (Or.inl f6_32)]⟩⟩
    obtain ⟨e2, he2, hfuel3, hW3⟩ := CliqueProof.firstWins_true_step hfree2 hfuel2 hW2
    have he2_b : e2 ∈ boardEdges 6 := (Finset.mem_sdiff.mp he2).1
    have he2_not : e2 ∉ ({s((0 : Fin 6), 1)} ∪ {s(0, 2)} : Finset _) := (Finset.mem_sdiff.mp he2).2
    have he2_ne01 : e2 ≠ s(0, 1) := fun h => he2_not (by simp [h])
    have he2_ne02 : e2 ≠ s(0, 2) := fun h => he2_not (by simp [h])
    have run_orb : ∀ (τ : Equiv.Perm (Fin 6)) (r2 b2 : Sym2 (Fin 6)),
        τ 0 = 0 → τ 1 = 1 → τ 2 = 2 → Sym2.map τ e2 = r2 →
        b2 ∈ boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(0, 2)}) →
        (∀ f : ℕ, (boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(0, 2), b2})).card ≤ f →
          FirstWins 6 1 1 (fun red blue => (graphOf blue).maxDegree < (graphOf red).maxDegree) f true
            {s(0, 1), r2} {s(0, 2), b2} → False) → False := by
      intro τ r2 b2 h0 h1 h2 hr2 hb2_free horb
      have hW3' := firstWins_mapEdges τ (hwin_inv τ) _ false (insert e2 {s(0, 1)}) {s(0, 2)} hW3
      have hR2 : mapEdges τ (insert e2 {s(0, 1)}) = {s((0 : Fin 6), 1), r2} := by
        ext x; simp [mapEdges, CliqueProof.sym2_map_mk, h0, h1, hr2, or_comm]
      have hB2 : mapEdges τ ({s((0 : Fin 6), 2)} : Finset _) = {s(0, 2)} := by
        ext x; simp [mapEdges, CliqueProof.sym2_map_mk, h0, h2]
      have hfuel3' : (boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(0, 2)})).card ≤ (boardEdges 6).card - 1 - 1 - 1 := by
        have hEq : boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(0, 2)}) =
            mapEdges τ (boardEdges 6 \ (insert e2 {s(0, 1)} ∪ {s(0, 2)})) := by
          rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union, hR2, hB2]
        rw [hEq, mapEdges_card]; exact hfuel3
      rw [hR2, hB2] at hW3'
      obtain ⟨hfuel4, hW4⟩ := CliqueProof.firstWins_false_step hb2_free hfuel3' hW3'
      have hB2_ins : insert b2 ({s((0 : Fin 6), 2)} : Finset _) = {s(0, 2), b2} := by
        ext x; simp [or_comm]
      rw [hB2_ins] at hfuel4 hW4
      exact horb _ hfuel4 hW4
    have case_12 : e2 = s(1, 2) → False := by
      intro hEq
      refine run_orb (Equiv.refl _) s(1, 2) s(1, 3) rfl rfl rfl (by simp [hEq]) ?_ (fun _ hf hw => star6_orbit_1 hf hw)
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_13, ?_⟩
      simp [CliqueProof.s2_ne (Or.inl f6_10) (Or.inr f6_30), CliqueProof.s2_ne (Or.inr f6_32) (Or.inl f6_12),
            CliqueProof.s2_ne (Or.inl f6_10) (Or.inl f6_12)]
    have case_0w : ∀ w : Fin 6, e2 = s(0, w) → w ≠ 0 → w ≠ 1 → w ≠ 2 → False := by
      intro w hEq hw0 hw1 hw2
      obtain ⟨τ, h0, h1, h2, hw⟩ := perm_fix_012_map_to_3 hw0 hw1 hw2
      refine run_orb τ s(0, 3) s(0, 4) h0 h1 h2 (by rw [hEq, CliqueProof.sym2_map_mk, h0, hw]) ?_
        (fun _ hf hw' => star6_orbit_2 hf hw')
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_04, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_41) (Or.inl f6_01), CliqueProof.s2_ne (Or.inr f6_43) (Or.inl f6_03),
            CliqueProof.s2_ne (Or.inr f6_42) (Or.inl f6_02)]
    have case_1w : ∀ w : Fin 6, e2 = s(1, w) → w ≠ 0 → w ≠ 1 → w ≠ 2 → False := by
      intro w hEq hw0 hw1 hw2
      obtain ⟨τ, h0, h1, h2, hw⟩ := perm_fix_012_map_to_3 hw0 hw1 hw2
      refine run_orb τ s(1, 3) s(0, 4) h0 h1 h2 (by rw [hEq, CliqueProof.sym2_map_mk, h1, hw]) ?_
        (fun _ hf hw' => star6_orbit_3 hf hw')
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_04, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_41) (Or.inl f6_01), CliqueProof.s2_ne (Or.inl f6_01) (Or.inl f6_03),
            CliqueProof.s2_ne (Or.inr f6_42) (Or.inl f6_02)]
    have case_2w : ∀ w : Fin 6, e2 = s(2, w) → w ≠ 0 → w ≠ 1 → w ≠ 2 → False := by
      intro w hEq hw0 hw1 hw2
      obtain ⟨τ, h0, h1, h2, hw⟩ := perm_fix_012_map_to_3 hw0 hw1 hw2
      refine run_orb τ s(2, 3) s(0, 3) h0 h1 h2 (by rw [hEq, CliqueProof.sym2_map_mk, h2, hw]) ?_
        (fun _ hf hw' => star6_orbit_4 hf hw')
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_03, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_31) (Or.inl f6_01), CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_03),
            CliqueProof.s2_ne (Or.inr f6_32) (Or.inl f6_02)]
    induction e2 using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he2_b; exact he2_b
      by_cases hp0 : p = 0
      · subst hp0
        exact case_0w q rfl hpq.symm (fun h => he2_ne01 (by rw [h])) (fun h => he2_ne02 (by rw [h]))
      · by_cases hq0 : q = 0
        · subst hq0
          exact case_0w p Sym2.eq_swap hpq (fun h => he2_ne01 (by rw [h, Sym2.eq_swap]))
            (fun h => he2_ne02 (by rw [h, Sym2.eq_swap]))
        · by_cases hp1 : p = 1
          · subst hp1
            by_cases hq2 : q = 2
            · subst hq2; exact case_12 rfl
            · exact case_1w q rfl hq0 hpq.symm hq2
          · by_cases hq1 : q = 1
            · subst hq1
              by_cases hp2 : p = 2
              · subst hp2; exact case_12 Sym2.eq_swap
              · exact case_1w p Sym2.eq_swap hp0 hpq hp2
            · by_cases hp2 : p = 2
              · subst hp2; exact case_2w q rfl hq0 hq1 hpq.symm
              · by_cases hq2 : q = 2
                · subst hq2; exact case_2w p Sym2.eq_swap hp0 hp1 hpq
                · obtain ⟨τ, h0, h1, h2, hp, hq⟩ := perm_fix_012_map_pair_34 hpq hp0 hp1 hp2 hq0 hq1 hq2
                  refine run_orb τ s(3, 4) s(0, 5) h0 h1 h2 (by rw [CliqueProof.sym2_map_mk, hp, hq]) ?_
                    (fun _ hf hw' => star6_orbit_5 hf hw')
                  refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_05, ?_⟩
                  simp [CliqueProof.s2_ne (Or.inr f6_51) (Or.inl f6_01),
                        CliqueProof.s2_ne (Or.inl f6_03) (Or.inl f6_04),
                        CliqueProof.s2_ne (Or.inr f6_52) (Or.inl f6_02)]

lemma not_aliceWinsClique_six : ¬ AliceWinsClique 6 := by
  intro hA
  unfold AliceWinsClique BiasedFirstWins at hA
  have hwin_inv : ∀ (τ : Equiv.Perm (Fin 6)) (r b : Finset (Sym2 (Fin 6))),
      (graphOf b).cliqueNum < (graphOf r).cliqueNum →
      (graphOf (mapEdges τ b)).cliqueNum < (graphOf (mapEdges τ r)).cliqueNum := by
    intro τ r b h; rwa [cliqueNum_mapEdges, cliqueNum_mapEdges]
  have hfree0 : boardEdges 6 \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact CliqueProof.boardEdges_ne_empty (by omega)
  have hf0 : (boardEdges 6 \ (∅ ∪ ∅)).card ≤ (boardEdges 6).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuel1, hW1⟩ := CliqueProof.firstWins_true_step hfree0 hf0 hA
  have he1_b : e1 ∈ boardEdges 6 := (Finset.mem_sdiff.mp he1).1
  induction e1 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he1_b; exact he1_b
    obtain ⟨σ, hσu, hσv⟩ := perm_map_edge_to_01 (by omega : 2 ≤ 6) huv
    have hW1_map := firstWins_mapEdges σ (hwin_inv σ) _ false (insert s(u, v) ∅) ∅ hW1
    have hR1 : mapEdges σ (insert s(u, v) ∅) = {s((0 : Fin 6), 1)} := by
      ext x; simp [mapEdges, CliqueProof.sym2_map_mk, hσu, hσv]
    have hB1 : mapEdges σ (∅ : Finset (Sym2 (Fin 6))) = ∅ := by simp [mapEdges]
    have hfuel1_map : (boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ ∅)).card ≤ (boardEdges 6).card - 1 := by
      have hEq : boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ ∅) = mapEdges σ (boardEdges 6 \ (insert s(u, v) ∅ ∪ ∅)) := by
        rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union, hR1, mapEdges_empty]
      rw [hEq, mapEdges_card]; exact hfuel1
    rw [hR1, hB1] at hW1_map
    have hb1_free : s((2 : Fin 6), 3) ∈ boardEdges 6 \ ({s(0, 1)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨mem_board_of_ne f6_23, CliqueProof.s2_ne (Or.inl f6_20) (Or.inl f6_21)⟩
    obtain ⟨hfuel2, hW2⟩ := CliqueProof.firstWins_false_step hb1_free hfuel1_map hW1_map
    have hfree2 : boardEdges 6 \ ({s((0 : Fin 6), 1)} ∪ {s(2, 3)}) ≠ ∅ :=
      Finset.ne_empty_iff_nonempty.mpr ⟨s(4, 5), Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_45, by
        simp [CliqueProof.s2_ne (Or.inl f6_40) (Or.inl f6_41), CliqueProof.s2_ne (Or.inl f6_42) (Or.inl f6_43)]⟩⟩
    obtain ⟨e2, he2, hfuel3, hW3⟩ := CliqueProof.firstWins_true_step hfree2 hfuel2 hW2
    have he2_b : e2 ∈ boardEdges 6 := (Finset.mem_sdiff.mp he2).1
    have he2_not : e2 ∉ ({s((0 : Fin 6), 1)} ∪ {s(2, 3)} : Finset _) := (Finset.mem_sdiff.mp he2).2
    have he2_ne01 : e2 ≠ s(0, 1) := fun h => he2_not (by simp [h])
    have he2_ne23 : e2 ≠ s(2, 3) := fun h => he2_not (by simp [h])
    have run_orb : ∀ (τ : Equiv.Perm (Fin 6)) (r2 b2 : Sym2 (Fin 6)),
        s(τ 0, τ 1) = s(0, 1) → s(τ 2, τ 3) = s(2, 3) → Sym2.map τ e2 = r2 →
        b2 ∈ boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(2, 3)}) →
        (∀ f : ℕ, (boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(2, 3), b2})).card ≤ f →
          FirstWins 6 1 1 (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) f true
            {s(0, 1), r2} {s(2, 3), b2} → False) → False := by
      intro τ r2 b2 h01 h23 hr2 hb2_free horb
      have hW3' := firstWins_mapEdges τ (hwin_inv τ) _ false (insert e2 {s(0, 1)}) {s(2, 3)} hW3
      have hR2 : mapEdges τ (insert e2 {s(0, 1)}) = {s((0 : Fin 6), 1), r2} := by
        ext x; simp [mapEdges, CliqueProof.sym2_map_mk, h01, hr2, or_comm]
      have hB2 : mapEdges τ ({s((2 : Fin 6), 3)} : Finset _) = {s(2, 3)} := by
        ext x; simp [mapEdges, CliqueProof.sym2_map_mk, h23]
      have hfuel3' : (boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(2, 3)})).card ≤ (boardEdges 6).card - 1 - 1 - 1 := by
        have hEq : boardEdges 6 \ ({s((0 : Fin 6), 1), r2} ∪ {s(2, 3)}) =
            mapEdges τ (boardEdges 6 \ (insert e2 {s(0, 1)} ∪ {s(2, 3)})) := by
          rw [mapEdges_sdiff, mapEdges_boardEdges, mapEdges_union, hR2, hB2]
        rw [hEq, mapEdges_card]; exact hfuel3
      rw [hR2, hB2] at hW3'
      obtain ⟨hfuel4, hW4⟩ := CliqueProof.firstWins_false_step hb2_free hfuel3' hW3'
      have hB2_ins : insert b2 ({s((2 : Fin 6), 3)} : Finset _) = {s(2, 3), b2} := by
        ext x; simp [or_comm]
      rw [hB2_ins] at hfuel4 hW4
      exact horb _ hfuel4 hW4
    have b03_free02 : s((0 : Fin 6), 3) ∈ boardEdges 6 \ ({s(0, 1), s(0, 2)} ∪ {s(2, 3)}) := by
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_03, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_31) (Or.inl f6_01), CliqueProof.s2_ne (Or.inr f6_32) (Or.inl f6_02),
            CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_03)]
    have b02_free04 : s((0 : Fin 6), 2) ∈ boardEdges 6 \ ({s(0, 1), s(0, 4)} ∪ {s(2, 3)}) := by
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_02, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_21) (Or.inl f6_01), CliqueProof.s2_ne (Or.inr f6_24) (Or.inl f6_04),
            CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_03)]
    have b02_free24 : s((0 : Fin 6), 2) ∈ boardEdges 6 \ ({s(0, 1), s(2, 4)} ∪ {s(2, 3)}) := by
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_02, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_21) (Or.inl f6_01), CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_04),
            CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_03)]
    have b02_free45 : s((0 : Fin 6), 2) ∈ boardEdges 6 \ ({s(0, 1), s(4, 5)} ∪ {s(2, 3)}) := by
      refine Finset.mem_sdiff.mpr ⟨mem_board_of_ne f6_02, ?_⟩
      simp [CliqueProof.s2_ne (Or.inr f6_21) (Or.inl f6_01), CliqueProof.s2_ne (Or.inl f6_04) (Or.inl f6_05),
            CliqueProof.s2_ne (Or.inl f6_02) (Or.inl f6_03)]
    have s01_0 : (Equiv.swap (0 : Fin 6) 1) 0 = 1 := Equiv.swap_apply_left 0 1
    have s01_1 : (Equiv.swap (0 : Fin 6) 1) 1 = 0 := Equiv.swap_apply_right 0 1
    have s01_2 : (Equiv.swap (0 : Fin 6) 1) 2 = 2 := Equiv.swap_apply_of_ne_of_ne f6_20 f6_21
    have s01_3 : (Equiv.swap (0 : Fin 6) 1) 3 = 3 := Equiv.swap_apply_of_ne_of_ne f6_30 f6_31
    have s01_4 : (Equiv.swap (0 : Fin 6) 1) 4 = 4 := Equiv.swap_apply_of_ne_of_ne f6_40 f6_41
    have s01_5 : (Equiv.swap (0 : Fin 6) 1) 5 = 5 := Equiv.swap_apply_of_ne_of_ne f6_50 f6_51
    have s23_0 : (Equiv.swap (2 : Fin 6) 3) 0 = 0 := Equiv.swap_apply_of_ne_of_ne f6_02 f6_03
    have s23_1 : (Equiv.swap (2 : Fin 6) 3) 1 = 1 := Equiv.swap_apply_of_ne_of_ne f6_12 f6_13
    have s23_2 : (Equiv.swap (2 : Fin 6) 3) 2 = 3 := Equiv.swap_apply_left 2 3
    have s23_3 : (Equiv.swap (2 : Fin 6) 3) 3 = 2 := Equiv.swap_apply_right 2 3
    have s23_4 : (Equiv.swap (2 : Fin 6) 3) 4 = 4 := Equiv.swap_apply_of_ne_of_ne f6_42 f6_43
    have s23_5 : (Equiv.swap (2 : Fin 6) 3) 5 = 5 := Equiv.swap_apply_of_ne_of_ne f6_52 f6_53
    have s45_0 : (Equiv.swap (4 : Fin 6) 5) 0 = 0 := Equiv.swap_apply_of_ne_of_ne f6_04 f6_05
    have s45_1 : (Equiv.swap (4 : Fin 6) 5) 1 = 1 := Equiv.swap_apply_of_ne_of_ne f6_14 f6_15
    have s45_2 : (Equiv.swap (4 : Fin 6) 5) 2 = 2 := Equiv.swap_apply_of_ne_of_ne f6_24 f6_25
    have s45_3 : (Equiv.swap (4 : Fin 6) 5) 3 = 3 := Equiv.swap_apply_of_ne_of_ne f6_34 f6_35
    have s45_4 : (Equiv.swap (4 : Fin 6) 5) 4 = 5 := Equiv.swap_apply_left 4 5
    have s45_5 : (Equiv.swap (4 : Fin 6) 5) 5 = 4 := Equiv.swap_apply_right 4 5
    obtain ⟨p, q, he2_pq⟩ : ∃ p q : Fin 6, e2 = s(p, q) := by
      induction e2 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    have hpq : p ≠ q := by rw [he2_pq, CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff] at he2_b; exact he2_b
    have hdispatch :
        (e2 = s(0, 2) ∨ e2 = s(0, 3) ∨ e2 = s(1, 2) ∨ e2 = s(1, 3)) ∨
        (e2 = s(0, 4) ∨ e2 = s(0, 5) ∨ e2 = s(1, 4) ∨ e2 = s(1, 5)) ∨
        (e2 = s(2, 4) ∨ e2 = s(2, 5) ∨ e2 = s(3, 4) ∨ e2 = s(3, 5)) ∨
        e2 = s(4, 5) := by
      rw [he2_pq]
      rcases fin6_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (exact (hpq rfl).elim)
      · exact (he2_ne01 he2_pq).elim
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact (he2_ne01 (he2_pq.trans Sym2.eq_swap)).elim
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact (he2_ne23 he2_pq).elim
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact (he2_ne23 (he2_pq.trans Sym2.eq_swap)).elim
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))))
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    rcases hdispatch with (h | h | h | h) | (h | h | h | h) | (h | h | h | h) | h
    · exact run_orb (Equiv.refl _) s(0, 2) s(0, 3) rfl rfl (by simp [h]) b03_free02 (fun _ hf hw => clique6_orbit_1 hf hw)
    · exact run_orb (Equiv.swap 2 3) s(0, 2) s(0, 3) (by rw [s23_0, s23_1]) (by rw [s23_2, s23_3, Sym2.eq_swap]) (by rw [h, CliqueProof.sym2_map_mk, s23_0, s23_3]) b03_free02 (fun _ hf hw => clique6_orbit_1 hf hw)
    · exact run_orb (Equiv.swap 0 1) s(0, 2) s(0, 3) (by rw [s01_0, s01_1, Sym2.eq_swap]) (by rw [s01_2, s01_3]) (by rw [h, CliqueProof.sym2_map_mk, s01_1, s01_2]) b03_free02 (fun _ hf hw => clique6_orbit_1 hf hw)
    · exact run_orb ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) s(0, 2) s(0, 3) (by simp only [Equiv.trans_apply, s01_0, s01_1, s23_0, s23_1, Sym2.eq_swap]) (by simp only [Equiv.trans_apply, s01_2, s01_3, s23_2, s23_3, Sym2.eq_swap]) (by rw [h, CliqueProof.sym2_map_mk]; simp only [Equiv.trans_apply, s01_1, s01_3, s23_0, s23_3]) b03_free02 (fun _ hf hw => clique6_orbit_1 hf hw)
    · exact run_orb (Equiv.refl _) s(0, 4) s(0, 2) rfl rfl (by simp [h]) b02_free04 (fun _ hf hw => clique6_orbit_2 hf hw)
    · exact run_orb (Equiv.swap 4 5) s(0, 4) s(0, 2) (by rw [s45_0, s45_1]) (by rw [s45_2, s45_3]) (by rw [h, CliqueProof.sym2_map_mk, s45_0, s45_5]) b02_free04 (fun _ hf hw => clique6_orbit_2 hf hw)
    · exact run_orb (Equiv.swap 0 1) s(0, 4) s(0, 2) (by rw [s01_0, s01_1, Sym2.eq_swap]) (by rw [s01_2, s01_3]) (by rw [h, CliqueProof.sym2_map_mk, s01_1, s01_4]) b02_free04 (fun _ hf hw => clique6_orbit_2 hf hw)
    · exact run_orb ((Equiv.swap 0 1).trans (Equiv.swap 4 5)) s(0, 4) s(0, 2) (by simp only [Equiv.trans_apply, s01_0, s01_1, s45_0, s45_1, Sym2.eq_swap]) (by simp only [Equiv.trans_apply, s01_2, s01_3, s45_2, s45_3]) (by rw [h, CliqueProof.sym2_map_mk]; simp only [Equiv.trans_apply, s01_1, s01_5, s45_0, s45_5]) b02_free04 (fun _ hf hw => clique6_orbit_2 hf hw)
    · exact run_orb (Equiv.refl _) s(2, 4) s(0, 2) rfl rfl (by simp [h]) b02_free24 (fun _ hf hw => clique6_orbit_3 hf hw)
    · exact run_orb (Equiv.swap 4 5) s(2, 4) s(0, 2) (by rw [s45_0, s45_1]) (by rw [s45_2, s45_3]) (by rw [h, CliqueProof.sym2_map_mk, s45_2, s45_5]) b02_free24 (fun _ hf hw => clique6_orbit_3 hf hw)
    · exact run_orb (Equiv.swap 2 3) s(2, 4) s(0, 2) (by rw [s23_0, s23_1]) (by rw [s23_2, s23_3, Sym2.eq_swap]) (by rw [h, CliqueProof.sym2_map_mk, s23_3, s23_4]) b02_free24 (fun _ hf hw => clique6_orbit_3 hf hw)
    · exact run_orb ((Equiv.swap 2 3).trans (Equiv.swap 4 5)) s(2, 4) s(0, 2) (by simp only [Equiv.trans_apply, s23_0, s23_1, s45_0, s45_1]) (by simp only [Equiv.trans_apply, s23_2, s23_3, s45_2, s45_3, Sym2.eq_swap]) (by rw [h, CliqueProof.sym2_map_mk]; simp only [Equiv.trans_apply, s23_3, s23_5, s45_2, s45_5]) b02_free24 (fun _ hf hw => clique6_orbit_3 hf hw)
    · exact run_orb (Equiv.refl _) s(4, 5) s(0, 2) rfl rfl (by simp [h]) b02_free45 (fun _ hf hw => clique6_orbit_4 hf hw)

/-! ### Completion-Edge Cross-Pairing (`6 ≤ n`) & Computer-Free Observation 10 (`8 ≤ n`) -/

lemma four_le_cliqueNum_of_ge8 {n : ℕ} (hn : 8 ≤ n)
    {rf bf : Finset (Sym2 (Fin n))}
    (hr : rf ⊆ boardEdges n) (hb : bf ⊆ boardEdges n)
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf)
    (hcard : rf.card ≤ bf.card + 1)
    (hlt : (graphOf bf).cliqueNum < (graphOf rf).cliqueNum) :
    4 ≤ (graphOf rf).cliqueNum := by
  by_contra hlt4
  have hbf_deg : n / 2 ≤ (graphOf bf).maxDegree :=
    StarProof.maxDegree_bf_ge_half (by omega) hr hb hdisj hcov hcard
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (graphOf bf).exists_maximal_degree_vertex
  rw [hv] at hbf_deg
  rw [StarProof.degree_graphOf] at hbf_deg
  set Sb := Finset.univ.filter fun u : Fin n => s(v, u) ∈ bf ∧ v ≠ u
  have hSb4 : 4 ≤ Sb.card := by omega
  by_cases hex : ∃ a ∈ Sb, ∃ b ∈ Sb, a ≠ b ∧ s(a, b) ∈ bf
  · obtain ⟨a, ha, b, hb', hab, habb⟩ := hex
    have hva : v ≠ a := (Finset.mem_filter.mp ha).2.2
    have hvb : v ≠ b := (Finset.mem_filter.mp hb').2.2
    have h3 : 3 ≤ (graphOf bf).cliqueNum :=
      three_le_cliqueNum_of_tri hva hvb hab (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb').2.1 habb
    omega
  · have hcl : (graphOf rf).IsClique (Sb : Set (Fin n)) := by
      intro a ha b hb' hab
      rw [graphOf, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hab⟩
      rcases Finset.mem_union.mp (hcov (mem_board_of_ne hab)) with h1 | h2
      · exact h1
      · exact (hex ⟨a, ha, b, hb', hab, h2⟩).elim
    have hle := CliqueProof.card_le_cliqueNum hcl
    omega

lemma three_le_cliqueNum_of_lt_ge6 {n : ℕ} (hn : 6 ≤ n)
    {rf bf : Finset (Sym2 (Fin n))}
    (hdisj : Disjoint rf bf) (hcov : boardEdges n ⊆ rf ∪ bf)
    (hlt : (graphOf bf).cliqueNum < (graphOf rf).cliqueNum) :
    3 ≤ (graphOf rf).cliqueNum := by
  have huniv : 6 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hn
  rcases CliqueProof.exists_clique3_of_six hdisj hcov Finset.univ huniv with
    ⟨C, _, hCcard, hCcl⟩ | ⟨C, _, hCcard, hCcl⟩
  · have := CliqueProof.card_le_cliqueNum hCcl; omega
  · have := CliqueProof.card_le_cliqueNum hCcl; omega

lemma clique_add_three_finish_ge6 {n : ℕ} (hn : 6 ≤ n)
    {u v1 v2 : Fin (n + 3)} (huv1 : u ≠ v1) (huv2 : u ≠ v2)
    (ι : Fin n ↪ Fin (n + 3))
    (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2)
    (hsurj : ∀ w : Fin (n + 3), w ≠ u → w ≠ v1 → w ≠ v2 → ∃ a, ι a = w)
    {Rf Bf : Finset (Sym2 (Fin (n + 3)))} {rf bf : Finset (Sym2 (Fin n))}
    (hdisjRfBf : Disjoint Rf Bf)
    (hdisjrfbf : Disjoint rf bf) (hcovN : boardEdges n ⊆ rf ∪ bf)
    (hrf_sub : rf ⊆ CliqueProof.restrictEdges ι Bf) (hRf_sub : CliqueProof.restrictEdges ι Rf ⊆ bf)
    (hu1B : s(u, v1) ∈ Bf) (hu2B : s(u, v2) ∈ Bf)
    {Deff : Finset (Fin n)} (hDcard : Deff.card ≤ 1)
    (hDavoid : ∀ a : Fin n, a ∉ Deff → ¬ (s(v1, ι a) ∈ Rf ∧ s(v2, ι a) ∈ Rf))
    (hwM : (graphOf Bf).cliqueNum < (graphOf Rf).cliqueNum)
    (hwN : (graphOf bf).cliqueNum < (graphOf rf).cliqueNum) : False := by
  have h3_le_rf : 3 ≤ (graphOf rf).cliqueNum := three_le_cliqueNum_of_lt_ge6 hn hdisjrfbf hcovN hwN
  have hrf_le_Bf : (graphOf rf).cliqueNum ≤ (graphOf Bf).cliqueNum :=
    CliqueProof.cliqueNum_le_of_restrict_subset ι hrf_sub
  obtain ⟨C, hC⟩ := (graphOf Rf).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  let C0 : Finset (Fin n) := Finset.univ.filter fun a => ι a ∈ C
  have hcl0 : (graphOf bf).IsClique (C0 : Set (Fin n)) :=
    CliqueProof.isClique_preimage_of_restrict ι hRf_sub hC.1
  have hnot_u1 : ¬ (u ∈ C ∧ v1 ∈ C) := fun ⟨huC, hv1C⟩ =>
    Finset.disjoint_left.mp hdisjRfBf ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 huC hv1C huv1)).1 hu1B
  have hnot_u2 : ¬ (u ∈ C ∧ v2 ∈ C) := fun ⟨huC, hv2C⟩ =>
    Finset.disjoint_left.mp hdisjRfBf ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 huC hv2C huv2)).1 hu2B
  have hRf_le : (graphOf Rf).cliqueNum ≤ max 3 ((graphOf bf).cliqueNum + 1) := by
    rw [← hC.2]
    by_cases h12C : v1 ∈ C ∧ v2 ∈ C
    · have hu_not : u ∉ C := fun huC => hnot_u1 ⟨huC, h12C.1⟩
      have hsub : C ⊆ ({v1, v2} : Finset (Fin (n + 3))) ∪ Deff.map ι := by
        intro w hw
        by_cases hw1 : w = v1
        · rw [hw1]; exact Finset.mem_union_left _ (by simp)
        · by_cases hw2 : w = v2
          · rw [hw2]; exact Finset.mem_union_left _ (by simp)
          · have hwu : w ≠ u := fun h => hu_not (h ▸ hw)
            obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
            refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ?_, rfl⟩)
            by_contra haD
            have h1R : s(v1, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 h12C.1 hw (hι1 a).symm)).1
            have h2R : s(v2, ι a) ∈ Rf := ((SimpleGraph.fromEdgeSet_adj _).mp (hC.1 h12C.2 hw (hι2 a).symm)).1
            exact hDavoid a haD ⟨h1R, h2R⟩
      have hcard : C.card ≤ 3 := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : ({v1, v2} : Finset (Fin (n + 3))).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_map] at h1; omega
      exact hcard.trans (le_max_left _ _)
    · have hsingle : ∃ s0 : Fin (n + 3), C ⊆ insert s0 (C0.map ι) := by
        by_cases huC : u ∈ C
        · refine ⟨u, fun w hw => ?_⟩
          by_cases hwu : w = u
          · rw [hwu]; exact Finset.mem_insert_self _ _
          · have hw1 : w ≠ v1 := fun h => hnot_u1 ⟨huC, h ▸ hw⟩
            have hw2 : w ≠ v2 := fun h => hnot_u2 ⟨huC, h ▸ hw⟩
            obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
        · rcases not_and_or.mp h12C with hn1 | hn2
          · refine ⟨v2, fun w hw => ?_⟩
            by_cases hw2 : w = v2
            · rw [hw2]; exact Finset.mem_insert_self _ _
            · have hwu : w ≠ u := fun h => huC (h ▸ hw)
              have hw1 : w ≠ v1 := fun h => hn1 (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
          · refine ⟨v1, fun w hw => ?_⟩
            by_cases hw1 : w = v1
            · rw [hw1]; exact Finset.mem_insert_self _ _
            · have hwu : w ≠ u := fun h => huC (h ▸ hw)
              have hw2 : w ≠ v2 := fun h => hn2 (h ▸ hw)
              obtain ⟨a, rfl⟩ := hsurj w hwu hw1 hw2
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      obtain ⟨s0, hsub⟩ := hsingle
      have hcard : C.card ≤ C0.card + 1 :=
        (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map]))
      exact (hcard.trans (Nat.add_le_add_right (CliqueProof.card_le_cliqueNum hcl0) 1)).trans (le_max_right _ _)
  omega

lemma cross_edge_eq_vertex {n m : ℕ} {v1 v2 : Fin m}
    (ι : Fin n ↪ Fin m) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2)
    {a b : Fin n}
    (h : s(v1, ι a) = s(v1, ι b) ∨ s(v1, ι a) = s(v2, ι b) ∨
         s(v2, ι a) = s(v1, ι b) ∨ s(v2, ι a) = s(v2, ι b)) : a = b := by
  rcases h with h | h | h | h <;> rw [Sym2.eq_iff] at h
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ι.injective h2
    · exact (hι1 b h1.symm).elim
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ι.injective h2
    · exact (hι1 b h1.symm).elim
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ι.injective h2
    · exact (hι2 b h1.symm).elim
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ι.injective h2
    · exact (hι2 b h1.symm).elim

set_option maxHeartbeats 800000 in
lemma phase2_enter_ge6 {n : ℕ} (hn : 6 ≤ n)
    {u v1 v2 : Fin (n + 3)} (huv1 : u ≠ v1) (huv2 : u ≠ v2) (hv12 : v1 ≠ v2)
    (ι : Fin n ↪ Fin (n + 3))
    (_hιu : ∀ a, ι a ≠ u) (hι1 : ∀ a, ι a ≠ v1) (hι2 : ∀ a, ι a ≠ v2)
    (hsurj : ∀ w : Fin (n + 3), w ≠ u → w ≠ v1 → w ≠ v2 → ∃ a, ι a = w)
    {fuelM fuelN : ℕ}
    {R B : Finset (Sym2 (Fin (n + 3)))} {r b : Finset (Sym2 (Fin n))}
    (hfuelM : (boardEdges (n + 3) \ (R ∪ B)).card ≤ fuelM)
    (hfuelN : (boardEdges n \ (r ∪ b)).card ≤ fuelN)
    (hR : R ⊆ boardEdges (n + 3)) (hB : B ⊆ boardEdges (n + 3)) (hdisjRB : Disjoint R B)
    (hr : r ⊆ boardEdges n) (hb : b ⊆ boardEdges n) (hdisjrb : Disjoint r b)
    (hr_sub : r ⊆ CliqueProof.restrictEdges ι B) (hR_sub : CliqueProof.restrictEdges ι R ⊆ b)
    (hB_sub : boardEdges n \ (r ∪ b) ≠ ∅ → CliqueProof.restrictEdges ι B ⊆ r)
    (hu1B : s(u, v1) ∈ B) (hu2B : s(u, v2) ∈ B)
    (c1 c2 : Sym2 (Fin (n + 3)))
    (hR_hit : ∀ a : Fin n,
      (s(v1, ι a) ∈ R → s(v1, ι a) = c1 ∨ s(v1, ι a) = c2) ∧
      (s(v2, ι a) ∈ R → s(v2, ι a) = c1 ∨ s(v2, ι a) = c2))
    (hWM : FirstWins (n + 3) 1 1
      (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true R B)
    (hWN : FirstWins n 1 1
      (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN false r b) :
    False := by
  set D : Finset (Fin n) := Finset.univ.filter fun a : Fin n =>
    s(v1, ι a) = c1 ∨ s(v2, ι a) = c1 ∨ s(v1, ι a) = c2 ∨ s(v2, ι a) = c2
  have hDcard : D.card ≤ 2 := CliqueProof.card_filter_hit_two_edges hv12 ι hι1 hι2 c1 c2
  set Good : Finset (Fin n) := Finset.univ.filter fun a : Fin n => a ∉ D
  set GoodPairs : Finset (Sym2 (Fin (n + 3))) :=
    (Good.image fun a => s(v1, ι a)) ∪ (Good.image fun a => s(v2, ι a))
  have hGood_sub : GoodPairs ⊆ boardEdges (n + 3) := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h <;>
      rw [CliqueProof.mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    · exact (hι1 a).symm
    · exact (hι2 a).symm
  have hGood_disj : ∀ e ∈ boardEdges n, e.map ι ∉ GoodPairs := fun e _ he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
    · exact CliqueProof.not_map_eq_of_mem hι1 (Sym2.mem_mk_left v1 (ι a)) hEq.symm
    · exact CliqueProof.not_map_eq_of_mem hι2 (Sym2.mem_mk_left v2 (ι a)) hEq.symm
  have hGood_swap_mem : ∀ e ∈ GoodPairs, e.map (Equiv.swap v1 v2) ∈ GoodPairs := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    · apply Finset.mem_union_right; refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
    · apply Finset.mem_union_left; refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
  have hGood_ne : ∀ e ∈ GoodPairs, e.map (Equiv.swap v1 v2) ≠ e := fun e he => by
    rcases Finset.mem_union.mp he with h | h <;> obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    · rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
      exact CliqueProof.s2_ne (Or.inl hv12.symm) (Or.inl (hι2 a).symm)
    · rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)]
      exact CliqueProof.s2_ne (Or.inl hv12) (Or.inl (hι1 a).symm)
  have hGood_notR : ∀ x ∈ GoodPairs, x ∉ R := fun x hx hxR => by
    rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    · rcases (hR_hit a).1 hxR with hc | hc
      · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hc⟩)
      · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl hc))⟩)
    · rcases (hR_hit a).2 hxR with hc | hc
      · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl hc)⟩)
      · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr hc))⟩)
  by_cases hD1 : D.card ≤ 1
  · let pair1 : Sym2 (Fin (n + 3)) → Sym2 (Fin (n + 3)) := fun e => e.map (Equiv.swap v1 v2)
    obtain ⟨Rf, Bf, rf, bf, _, hBBf, _, _, _, hdisjRfBf, _, _, _, hdisjrfbf, hcovN,
      hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
      CliqueProof.strategy_steal_pairing ι _ _ GoodPairs pair1 hGood_sub hGood_disj
        hGood_swap_mem (fun e _ => CliqueProof.swap_sym2_invol v1 v2 e) hGood_ne
        (boardEdges (n + 3) \ (R ∪ B)).card fuelM fuelN R B r b rfl hfuelM hfuelN
        hR hB hdisjRB hr hb hdisjrb hr_sub hR_sub hB_sub
        (fun x hx hxR => (hGood_notR x hx hxR).elim) hWM hWN
    have hDavoid : ∀ a : Fin n, a ∉ D → ¬ (s(v1, ι a) ∈ Rf ∧ s(v2, ι a) ∈ Rf) := by
      intro a haD ⟨h1R, h2R⟩
      have hout : s(v1, ι a) ∈ GoodPairs :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩, rfl⟩)
      have hp := hpair_f s(v1, ι a) hout h1R
      dsimp only [pair1] at hp
      rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)] at hp
      exact Finset.disjoint_left.mp hdisjRfBf h2R hp
    exact clique_add_three_finish_ge6 hn huv1 huv2 ι hι1 hι2 hsurj
      hdisjRfBf hdisjrfbf hcovN hrf_sub hRf_sub (hBBf hu1B) (hBBf hu2B) hD1 hDavoid hwM hwN
  · obtain ⟨a1, a2, ha12, hDeq⟩ := Finset.card_eq_two.mp (by omega : D.card = 2)
    have ha1D : a1 ∈ D := by rw [hDeq]; exact Finset.mem_insert_self _ _
    have ha2D : a2 ∈ D := by rw [hDeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hnot_both_in_D : ∀ p q : Fin n, p ∈ D → q ∈ D → p ≠ q →
        ¬ (s(v1, ι p) ∈ R ∧ s(v2, ι p) ∈ R) := by
      intro p q hpD hqD hpq ⟨hp1, hp2⟩
      have hne_p : s(v1, ι p) ≠ s(v2, ι p) :=
        CliqueProof.s2_ne (Or.inl hv12) (Or.inl (hι1 p).symm)
      have h1_c12 : s(v1, ι p) = c1 ∨ s(v1, ι p) = c2 := (hR_hit p).1 hp1
      have h2_c12 : s(v2, ι p) = c1 ∨ s(v2, ι p) = c2 := (hR_hit p).2 hp2
      have hq_hit := (Finset.mem_filter.mp hqD).2
      have hboth : (c1 = s(v1, ι p) ∧ c2 = s(v2, ι p)) ∨ (c1 = s(v2, ι p) ∧ c2 = s(v1, ι p)) := by
        rcases h1_c12 with h1 | h1 <;> rcases h2_c12 with h2 | h2
        · exact (hne_p (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact (hne_p (h1.trans h2.symm)).elim
      rcases hboth with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> rw [hc1, hc2] at hq_hit
      · rcases hq_hit with h | h | h | h
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inl h))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inl h))))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inl h)))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inr h))))
      · rcases hq_hit with h | h | h | h
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inl h)))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inr h))))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inl h))
        · exact hpq.symm (cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inl h))))
    have hnb1 : ¬ (s(v1, ι a1) ∈ R ∧ s(v2, ι a1) ∈ R) := hnot_both_in_D a1 a2 ha1D ha2D ha12
    have hnb2 : ¬ (s(v1, ι a2) ∈ R ∧ s(v2, ι a2) ∈ R) := hnot_both_in_D a2 a1 ha2D ha1D ha12.symm
    let f1 : Sym2 (Fin (n + 3)) := if s(v1, ι a1) ∈ R then s(v2, ι a1) else s(v1, ι a1)
    let f2 : Sym2 (Fin (n + 3)) := if s(v1, ι a2) ∈ R then s(v2, ι a2) else s(v1, ι a2)
    have hf1_notR : f1 ∉ R := by
      dsimp only [f1]; split_ifs with h1
      · exact fun h2 => hnb1 ⟨h1, h2⟩
      · exact h1
    have hf2_notR : f2 ∉ R := by
      dsimp only [f2]; split_ifs with h1
      · exact fun h2 => hnb2 ⟨h1, h2⟩
      · exact h1
    have hf1_form : f1 = s(v1, ι a1) ∨ f1 = s(v2, ι a1) := by
      dsimp only [f1]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hf2_form : f2 = s(v1, ι a2) ∨ f2 = s(v2, ι a2) := by
      dsimp only [f2]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hf1_board : f1 ∈ boardEdges (n + 3) := by
      rcases hf1_form with h | h <;> rw [h]
      · exact mem_board_of_ne (hι1 a1).symm
      · exact mem_board_of_ne (hι2 a1).symm
    have hf2_board : f2 ∈ boardEdges (n + 3) := by
      rcases hf2_form with h | h <;> rw [h]
      · exact mem_board_of_ne (hι1 a2).symm
      · exact mem_board_of_ne (hι2 a2).symm
    have hf12_ne : f1 ≠ f2 := by
      intro hEq
      have : a1 = a2 := by
        rcases hf1_form with h1 | h1 <;> rcases hf2_form with h2 | h2 <;> rw [h1, h2] at hEq
        · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inl hEq)
        · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inl hEq))
        · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inl hEq)))
        · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inr hEq)))
      exact ha12 this
    have hf1_notGood : f1 ∉ GoodPairs := by
      intro hIn
      rcases Finset.mem_union.mp hIn with h | h <;> obtain ⟨b0, hb0, hEq⟩ := Finset.mem_image.mp h
      · have : b0 = a1 := by
          rcases hf1_form with h1 | h1 <;> rw [h1] at hEq
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inl hEq)
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inl hEq))
        exact (Finset.mem_filter.mp hb0).2 (this ▸ ha1D)
      · have : b0 = a1 := by
          rcases hf1_form with h1 | h1 <;> rw [h1] at hEq
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inl hEq)))
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inr hEq)))
        exact (Finset.mem_filter.mp hb0).2 (this ▸ ha1D)
    have hf2_notGood : f2 ∉ GoodPairs := by
      intro hIn
      rcases Finset.mem_union.mp hIn with h | h <;> obtain ⟨b0, hb0, hEq⟩ := Finset.mem_image.mp h
      · have : b0 = a2 := by
          rcases hf2_form with h2 | h2 <;> rw [h2] at hEq
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inl hEq)
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inl hEq))
        exact (Finset.mem_filter.mp hb0).2 (this ▸ ha2D)
      · have : b0 = a2 := by
          rcases hf2_form with h2 | h2 <;> rw [h2] at hEq
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inl hEq)))
          · exact cross_edge_eq_vertex ι hι1 hι2 (Or.inr (Or.inr (Or.inr hEq)))
        exact (Finset.mem_filter.mp hb0).2 (this ▸ ha2D)
    set outPairs2 : Finset (Sym2 (Fin (n + 3))) := insert f1 (insert f2 GoodPairs)
    let pair2 : Sym2 (Fin (n + 3)) → Sym2 (Fin (n + 3)) := fun e =>
      if e = f1 then f2 else if e = f2 then f1 else e.map (Equiv.swap v1 v2)
    have hout2_sub : outPairs2 ⊆ boardEdges (n + 3) :=
      Finset.insert_subset hf1_board (Finset.insert_subset hf2_board hGood_sub)
    have hout2_disj : ∀ e ∈ boardEdges n, e.map ι ∉ outPairs2 := by
      intro e he hIn
      rcases Finset.mem_insert.mp hIn with hEq | hIn1
      · rcases hf1_form with h1 | h1 <;> rw [h1] at hEq
        · exact CliqueProof.not_map_eq_of_mem hι1 (Sym2.mem_mk_left v1 (ι a1)) hEq
        · exact CliqueProof.not_map_eq_of_mem hι2 (Sym2.mem_mk_left v2 (ι a1)) hEq
      · rcases Finset.mem_insert.mp hIn1 with hEq | hIn2
        · rcases hf2_form with h2 | h2 <;> rw [h2] at hEq
          · exact CliqueProof.not_map_eq_of_mem hι1 (Sym2.mem_mk_left v1 (ι a2)) hEq
          · exact CliqueProof.not_map_eq_of_mem hι2 (Sym2.mem_mk_left v2 (ι a2)) hEq
        · exact hGood_disj e he hIn2
    have hpair2_mem : ∀ e ∈ outPairs2, pair2 e ∈ outPairs2 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · dsimp only [pair2]; simp [outPairs2]
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · dsimp only [pair2]; simp [hf12_ne.symm, outPairs2]
        · have hne1 : e ≠ f1 := fun h => hf1_notGood (h ▸ he2)
          have hne2 : e ≠ f2 := fun h => hf2_notGood (h ▸ he2)
          dsimp only [pair2]; simp only [hne1, hne2, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hGood_swap_mem e he2))
    have hpair2_inv : ∀ e ∈ outPairs2, pair2 (pair2 e) = e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · dsimp only [pair2]; simp [hf12_ne.symm]
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · dsimp only [pair2]; simp [hf12_ne.symm]
        · have hne1 : e ≠ f1 := fun h => hf1_notGood (h ▸ he2)
          have hne2 : e ≠ f2 := fun h => hf2_notGood (h ▸ he2)
          have hs_mem : e.map (Equiv.swap v1 v2) ∈ GoodPairs := hGood_swap_mem e he2
          have hs_ne1 : e.map (Equiv.swap v1 v2) ≠ f1 := fun h => hf1_notGood (h ▸ hs_mem)
          have hs_ne2 : e.map (Equiv.swap v1 v2) ≠ f2 := fun h => hf2_notGood (h ▸ hs_mem)
          dsimp only [pair2]
          simp only [hne1, hne2, hs_ne1, hs_ne2, ↓reduceIte, CliqueProof.swap_sym2_invol]
    have hpair2_ne : ∀ e ∈ outPairs2, pair2 e ≠ e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · dsimp only [pair2]; simp [hf12_ne.symm]
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · dsimp only [pair2]; simp [hf12_ne, hf12_ne.symm]
        · have hne1 : e ≠ f1 := fun h => hf1_notGood (h ▸ he2)
          have hne2 : e ≠ f2 := fun h => hf2_notGood (h ▸ he2)
          dsimp only [pair2]; simp only [hne1, hne2, ↓reduceIte]
          exact hGood_ne e he2
    have hpair2_init : ∀ x ∈ outPairs2, x ∈ R → pair2 x ∈ B := by
      intro x hx hxR; exfalso
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hf1_notR hxR
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hf2_notR hxR
        · exact hGood_notR x hx2 hxR
    obtain ⟨Rf, Bf, rf, bf, hRRf, hBBf, _, _, _, hdisjRfBf, _, _, _, hdisjrfbf, hcovN,
      hrf_sub, hRf_sub, hpair_f, hwM, hwN⟩ :=
      CliqueProof.strategy_steal_pairing ι _ _ outPairs2 pair2 hout2_sub hout2_disj
        hpair2_mem hpair2_inv hpair2_ne
        (boardEdges (n + 3) \ (R ∪ B)).card fuelM fuelN R B r b rfl hfuelM hfuelN
        hR hB hdisjRB hr hb hdisjrb hr_sub hR_sub hB_sub hpair2_init hWM hWN
    have hGood_avoid : ∀ a : Fin n, a ∉ D → ¬ (s(v1, ι a) ∈ Rf ∧ s(v2, ι a) ∈ Rf) := by
      intro a haD ⟨h1R, h2R⟩
      have houtG : s(v1, ι a) ∈ GoodPairs :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haD⟩, rfl⟩)
      have hne1 : s(v1, ι a) ≠ f1 := fun h => hf1_notGood (h ▸ houtG)
      have hne2 : s(v1, ι a) ≠ f2 := fun h => hf2_notGood (h ▸ houtG)
      have hp := hpair_f s(v1, ι a) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem houtG)) h1R
      dsimp only [pair2] at hp; simp only [hne1, hne2, ↓reduceIte] at hp
      rw [CliqueProof.sym2_map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hι1 a) (hι2 a)] at hp
      exact Finset.disjoint_left.mp hdisjRfBf h2R hp
    have hnot_both_a1_a2 :
        ¬ ((s(v1, ι a1) ∈ Rf ∧ s(v2, ι a1) ∈ Rf) ∧ (s(v1, ι a2) ∈ Rf ∧ s(v2, ι a2) ∈ Rf)) := by
      rintro ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
      have hf1R : f1 ∈ Rf := by dsimp only [f1]; split_ifs <;> assumption
      have hf2R : f2 ∈ Rf := by dsimp only [f2]; split_ifs <;> assumption
      have hp := hpair_f f1 (Finset.mem_insert_self _ _) hf1R
      dsimp only [pair2] at hp; simp only [↓reduceIte] at hp
      exact Finset.disjoint_left.mp hdisjRfBf hf2R hp
    rcases not_and_or.mp hnot_both_a1_a2 with hna1 | hna2
    · refine clique_add_three_finish_ge6 hn huv1 huv2 ι hι1 hι2 hsurj
        hdisjRfBf hdisjrfbf hcovN hrf_sub hRf_sub (hBBf hu1B) (hBBf hu2B)
        (Deff := {a2}) (by simp) ?_ hwM hwN
      intro a ha2_not
      by_cases ha1_eq : a = a1
      · exact ha1_eq ▸ hna1
      · refine hGood_avoid a (fun haD => ?_)
        rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at haD
        exact haD.elim ha1_eq (Finset.mem_singleton.not.mp ha2_not)
    · refine clique_add_three_finish_ge6 hn huv1 huv2 ι hι1 hι2 hsurj
        hdisjRfBf hdisjrfbf hcovN hrf_sub hRf_sub (hBBf hu1B) (hBBf hu2B)
        (Deff := {a1}) (by simp) ?_ hwM hwN
      intro a ha1_not
      by_cases ha2_eq : a = a2
      · exact ha2_eq ▸ hna2
      · refine hGood_avoid a (fun haD => ?_)
        rw [hDeq, Finset.mem_insert, Finset.mem_singleton] at haD
        exact haD.elim (Finset.mem_singleton.not.mp ha1_not) ha2_eq


section Phase1Ge6
open CliqueProof
lemma phase1_until_touch_ge6 {n : ℕ} (hn : 6 ≤ n)
    {x y z : Fin (n + 3)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ι : Fin n ↪ Fin (n + 3))
    (hιx : ∀ a, ι a ≠ x) (hιy : ∀ a, ι a ≠ y) (hιz : ∀ a, ι a ≠ z)
    (hsurj : ∀ w : Fin (n + 3), w ≠ x → w ≠ y → w ≠ z → ∃ a, ι a = w)
    {b0 : Fin n} {eR2 : Sym2 (Fin (n + 3))}
    (heR1_eq : ∀ a : Fin n, s(y, ι a) ≠ s(x, ι b0) ∧ s(z, ι a) ≠ s(x, ι b0)) :
    ∀ k : ℕ,
      ∀ (fuelM fuelN : ℕ)
        (R B : Finset (Sym2 (Fin (n + 3))))
        (r b : Finset (Sym2 (Fin n))),
        (boardEdges (n + 3) \ (R ∪ B)).card = k →
        k ≤ fuelM →
        (boardEdges n \ (r ∪ b)).card ≤ fuelN →
        R ⊆ boardEdges (n + 3) → B ⊆ boardEdges (n + 3) → Disjoint R B →
        r ⊆ boardEdges n → b ⊆ boardEdges n → Disjoint r b →
        r ⊆ restrictEdges ι B →
        restrictEdges ι R ⊆ b →
        (boardEdges n \ (r ∪ b) ≠ ∅ → restrictEdges ι B ⊆ r) →
        s(x, y) ∈ B →
        s(x, z) ∉ R ∪ B →
        s(y, z) ∉ R ∪ B →
        (∀ e ∈ R, (∃ e' ∈ boardEdges n, e'.map ι = e) ∨ e = s(x, ι b0) ∨ e = eR2) →
        FirstWins (n + 3) 1 1
          (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelM true R B →
        FirstWins n 1 1
          (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN false r b →
        False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuelM fuelN R B r b hk hfuelM hfuelN hR hB hdisjRB hr hb hdisjrb
      hr_sub hR_sub hB_sub hxyB hxzFree hyzFree hRform hWM hWN
    have hxz_board : s(x, z) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hxz
    have hyz_board : s(y, z) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hyz
    have hfreeM : boardEdges (n + 3) \ (R ∪ B) ≠ ∅ :=
      Finset.ne_empty_iff_nonempty.mpr ⟨s(x, z), Finset.mem_sdiff.mpr ⟨hxz_board, hxzFree⟩⟩
    obtain ⟨eA, heA, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM (hk.symm ▸ hfuelM) hWM
    have heA_board : eA ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heA).1
    have heA_notRB : eA ∉ R ∪ B := (Finset.mem_sdiff.mp heA).2
    have heA_notB : eA ∉ B := fun h => heA_notRB (Finset.mem_union_right _ h)
    set R' := insert eA R
    have hR'_board : R' ⊆ boardEdges (n + 3) := Finset.insert_subset heA_board hR
    have hdisjR'B : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨heA_notB, hdisjRB⟩
    have hk1 : (boardEdges (n + 3) \ (R' ∪ B)).card + 1 = k := by
      rw [← hk, Finset.insert_union]; exact sdiff_insert_card_eq heA
    -- Helper to enter Phase 2 by claiming s(x, z) (so u = x, v1 = y, v2 = z)
    have enter_xz : eA ≠ s(x, z) →
        ∀ (r' b' : Finset (Sym2 (Fin n))) (fuelN' : ℕ),
          (boardEdges n \ (r' ∪ b')).card ≤ fuelN' →
          r' ⊆ boardEdges n → b' ⊆ boardEdges n → Disjoint r' b' →
          r' ⊆ restrictEdges ι B →
          restrictEdges ι R' ⊆ b' →
          (boardEdges n \ (r' ∪ b') ≠ ∅ → restrictEdges ι B ⊆ r') →
          FirstWins n 1 1
            (fun red blue => (graphOf blue).cliqueNum < (graphOf red).cliqueNum) fuelN' false r' b' →
          False := by
      intro hne_xz r' b' fuelN' hfuelN' hr' hb' hdisjr'b' hr'_sub hR'_sub hB'_sub hWN'
      have hxz_free1 : s(x, z) ∈ boardEdges (n + 3) \ (R' ∪ B) := by
        refine Finset.mem_sdiff.mpr ⟨hxz_board, ?_⟩
        simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hne_xz.symm, fun h => hxzFree (Finset.mem_union_left _ h)⟩,
          fun h => hxzFree (Finset.mem_union_right _ h)⟩
      obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hxz_free1 hfuelM1 hWM1
      have hB'_board : insert s(x, z) B ⊆ boardEdges (n + 3) := Finset.insert_subset hxz_board hB
      have hdisjR'B' : Disjoint R' (insert s(x, z) B) :=
        Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hxz_free1).2 (Finset.mem_union_left _ h), hdisjR'B⟩
      have hR'_hit : ∀ a : Fin n,
          (s(y, ι a) ∈ R' → s(y, ι a) = eR2 ∨ s(y, ι a) = eA) ∧
          (s(z, ι a) ∈ R' → s(z, ι a) = eR2 ∨ s(z, ι a) = eA) := fun a =>
        ⟨fun hyR' => by
          rcases Finset.mem_insert.mp hyR' with hEq | hInR
          · exact Or.inr hEq
          · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
            · exact (not_map_eq_of_mem hιy (Sym2.mem_mk_left y (ι a)) hImg).elim
            · exact ((heR1_eq a).1 h1).elim
            · exact Or.inl h2,
         fun hzR' => by
          rcases Finset.mem_insert.mp hzR' with hEq | hInR
          · exact Or.inr hEq
          · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
            · exact (not_map_eq_of_mem hιz (Sym2.mem_mk_left z (ι a)) hImg).elim
            · exact ((heR1_eq a).2 h1).elim
            · exact Or.inl h2⟩
      exact phase2_enter_ge6 hn hxy hxz hyz ι hιx hιy hιz hsurj hfuelM2 hfuelN'
        hR'_board hB'_board hdisjR'B' hr' hb' hdisjr'b'
        (hr'_sub.trans (fun e he => by rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
        hR'_sub
        (fun hne => by
          rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x z))]
          exact hB'_sub hne)
        (Finset.mem_insert_of_mem hxyB) (Finset.mem_insert_self _ _) eR2 eA hR'_hit hWM2 hWN'
    by_cases heA_img : ∃ e ∈ boardEdges n, e.map ι = eA
    · obtain ⟨e, he_b, he_eq⟩ := heA_img
      have hne_xz : eA ≠ s(x, z) := he_eq ▸ not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)
      by_cases he_in_rb : e ∈ r ∪ b
      · rcases Finset.mem_union.mp he_in_rb with he_r | he_b_mem
        · exact (heA_notB (he_eq ▸ (mem_restrictEdges.mp (hr_sub he_r)).2)).elim
        · have hR'_sub_b : restrictEdges ι R' ⊆ b := by
            rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
            exact Finset.insert_subset he_b_mem hR_sub
          exact enter_xz hne_xz r b fuelN hfuelN hr hb hdisjrb hr_sub hR'_sub_b hB_sub hWN
      · have he_freeN : e ∈ boardEdges n \ (r ∪ b) := Finset.mem_sdiff.mpr ⟨he_b, he_in_rb⟩
        have hfreeN : boardEdges n \ (r ∪ b) ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨e, he_freeN⟩
        have he_not_r : e ∉ r := fun h => he_in_rb (Finset.mem_union_left _ h)
        obtain ⟨hfuelN1, hWN1⟩ := firstWins_false_step he_freeN hfuelN hWN
        have hb1 : insert e b ⊆ boardEdges n := Finset.insert_subset he_b hb
        have hdisjrb1 : Disjoint r (insert e b) := Finset.disjoint_insert_right.mpr ⟨he_not_r, hdisjrb⟩
        have hR'_sub_b1 : restrictEdges ι R' ⊆ insert e b := by
          rw [show R' = insert (e.map ι) R from by rw [he_eq], restrictEdges_insert_map ι he_b]
          exact Finset.insert_subset_insert _ hR_sub
        by_cases hfreeN1 : boardEdges n \ (r ∪ insert e b) = ∅
        · exact enter_xz hne_xz r (insert e b) (fuelN - 1) hfuelN1 hr hb1 hdisjrb1
            hr_sub hR'_sub_b1 (fun hne => (hne hfreeN1).elim) (firstWins_of_empty_turn hfreeN1 hWN1)
        · obtain ⟨eRep, heRep, hfuelN2, hWN2⟩ := firstWins_true_step hfreeN1 hfuelN1 hWN1
          have heRep_b : eRep ∈ boardEdges n := (Finset.mem_sdiff.mp heRep).1
          have heRep_not : eRep ∉ r ∪ insert e b := (Finset.mem_sdiff.mp heRep).2
          have heRep_not_r : eRep ∉ r := fun h => heRep_not (Finset.mem_union_left _ h)
          have heRep_not_b1 : eRep ∉ insert e b := fun h => heRep_not (Finset.mem_union_right _ h)
          have heRep_freeM : eRep.map ι ∈ boardEdges (n + 3) \ (R' ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨map_mem_boardEdges ι heRep_b, ?_⟩
            intro hIn; rcases Finset.mem_union.mp hIn with hInR' | hInB
            · exact heRep_not_b1 (hR'_sub_b1 (mem_restrictEdges.mpr ⟨heRep_b, hInR'⟩))
            · exact heRep_not_r (hB_sub hfreeN (mem_restrictEdges.mpr ⟨heRep_b, hInB⟩))
          obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step heRep_freeM hfuelM1 hWM1
          have hk2 : (boardEdges (n + 3) \ (R' ∪ insert (eRep.map ι) B)).card < k := by
            have := sdiff_insert_card_eq heRep_freeM; rw [Finset.union_insert]; omega
          have hdisjR'B' : Disjoint R' (insert (eRep.map ι) B) :=
            Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp heRep_freeM).2 (Finset.mem_union_left _ h), hdisjR'B⟩
          have hxzFree' : s(x, z) ∉ R' ∪ insert (eRep.map ι) B := by
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨hne_xz.symm, fun h => hxzFree (Finset.mem_union_left _ h)⟩,
              ⟨(not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)).symm, fun h => hxzFree (Finset.mem_union_right _ h)⟩⟩
          have hyzFree' : s(y, z) ∉ R' ∪ insert (eRep.map ι) B := by
            simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
            exact ⟨⟨(he_eq ▸ not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, fun h => hyzFree (Finset.mem_union_left _ h)⟩,
              ⟨(not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, fun h => hyzFree (Finset.mem_union_right _ h)⟩⟩
          have hRform' : ∀ e0 ∈ R', (∃ e' ∈ boardEdges n, e'.map ι = e0) ∨ e0 = s(x, ι b0) ∨ e0 = eR2 := by
            intro e0 he0; rcases Finset.mem_insert.mp he0 with rfl | hInR
            · exact Or.inl ⟨e, he_b, he_eq⟩
            · exact hRform e0 hInR
          exact ih _ hk2 (fuelM - 1 - 1) (fuelN - 1 - 1) R' (insert (eRep.map ι) B)
            (insert eRep r) (insert e b) rfl hfuelM2 hfuelN2
            hR'_board (Finset.insert_subset (map_mem_boardEdges ι heRep_b) hB) hdisjR'B'
            (Finset.insert_subset heRep_b hr) hb1 (Finset.disjoint_insert_left.mpr ⟨heRep_not_b1, hdisjrb1⟩)
            (by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ hr_sub)
            hR'_sub_b1
            (fun _ => by rw [restrictEdges_insert_map ι heRep_b]; exact Finset.insert_subset_insert _ (hB_sub hfreeN))
            (Finset.mem_insert_of_mem hxyB) hxzFree' hyzFree' hRform' hWM2 hWN2
    · -- Red touched outside K_n!
      have hR'_sub_b : restrictEdges ι R' ⊆ b := by
        rw [restrictEdges_insert_not_map ι (fun e he hEq => heA_img ⟨e, he, hEq⟩)]
        exact hR_sub
      by_cases hxzEq : eA = s(x, z)
      · -- Blue claims s(y, z), setting u = y, v1 = x, v2 = z!
        have hyz_free1 : s(y, z) ∈ boardEdges (n + 3) \ (R' ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨hyz_board, ?_⟩
          simp only [R', Finset.mem_union, Finset.mem_insert, not_or]
          exact ⟨⟨by rw [hxzEq]; exact s2_ne (Or.inl hxy.symm) (Or.inl hyz), fun h => hyzFree (Finset.mem_union_left _ h)⟩,
            fun h => hyzFree (Finset.mem_union_right _ h)⟩
        obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hyz_free1 hfuelM1 hWM1
        have hB'_board : insert s(y, z) B ⊆ boardEdges (n + 3) := Finset.insert_subset hyz_board hB
        have hdisjR'B' : Disjoint R' (insert s(y, z) B) :=
          Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hyz_free1).2 (Finset.mem_union_left _ h), hdisjR'B⟩
        have hR'_hit : ∀ a : Fin n,
            (s(x, ι a) ∈ R' → s(x, ι a) = s(x, ι b0) ∨ s(x, ι a) = eR2) ∧
            (s(z, ι a) ∈ R' → s(z, ι a) = s(x, ι b0) ∨ s(z, ι a) = eR2) := fun a =>
          ⟨fun hxR' => by
            rcases Finset.mem_insert.mp hxR' with hEq | hInR
            · rw [hxzEq] at hEq; exact (s2_ne (Or.inr (hιz a)) (Or.inl hxz) hEq).elim
            · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
              · exact (not_map_eq_of_mem hιx (Sym2.mem_mk_left x (ι a)) hImg).elim
              · exact Or.inl h1
              · exact Or.inr h2,
           fun hzR' => by
            rcases Finset.mem_insert.mp hzR' with hEq | hInR
            · rw [hxzEq] at hEq; exact (s2_ne (Or.inl hxz.symm) (Or.inr (hιx a)) hEq).elim
            · rcases hRform _ hInR with ⟨e', _, hImg⟩ | h1 | h2
              · exact (not_map_eq_of_mem hιz (Sym2.mem_mk_left z (ι a)) hImg).elim
              · exact Or.inl h1
              · exact Or.inr h2⟩
        exact phase2_enter_ge6 hn hxy.symm hyz hxz ι hιy hιx hιz
          (fun w hwy hwx hwz => hsurj w hwx hwy hwz) hfuelM2 hfuelN
          hR'_board hB'_board hdisjR'B' hr hb hdisjrb
          (hr_sub.trans (fun e he => by rw [mem_restrictEdges] at he ⊢; exact ⟨he.1, Finset.mem_insert_of_mem he.2⟩))
          hR'_sub_b
          (fun hne => by
            rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιy (Sym2.mem_mk_left y z))]
            exact hB_sub hne)
          (Finset.mem_insert_of_mem (Sym2.eq_swap ▸ hxyB)) (Finset.mem_insert_self _ _)
          s(x, ι b0) eR2 hR'_hit hWM2 hWN
      · exact enter_xz hxzEq r b fuelN hfuelN hr hb hdisjrb hr_sub hR'_sub_b hB_sub hWN

lemma not_aliceWinsClique_add_three_of_ge6 {n : ℕ} (hn : 6 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  intro h3; unfold AliceWinsClique BiasedFirstWins at h h3
  have hfreeN0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfreeM0 : boardEdges (n + 3) \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]; exact boardEdges_ne_empty (by omega)
  have hfN0 : (boardEdges n \ (∅ ∪ ∅)).card ≤ (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have hfM0 : (boardEdges (n + 3) \ (∅ ∪ ∅)).card ≤ (boardEdges (n + 3)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  obtain ⟨e1, he1, hfuelN1, hWN1⟩ := firstWins_true_step hfreeN0 hfN0 h
  have he1_b : e1 ∈ boardEdges n := (Finset.mem_sdiff.mp he1).1
  -- Move 1 (Red): eR1 = s(x, b)
  obtain ⟨eR1, heR1, hfuelM1, hWM1⟩ := firstWins_true_step hfreeM0 hfM0 h3
  have heR1_b : eR1 ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heR1).1
  induction eR1 using Sym2.ind with
  | _ x b =>
    have hxb : x ≠ b := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heR1_b; exact heR1_b
    -- Move 1 (Blue): pick y outside {x, b}, play s(x, y)
    obtain ⟨y, hy_not⟩ := exists_vertex_outside_finset ({x, b} : Finset (Fin (n + 3)))
      (by have := Finset.card_le_two (a := x) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    have hxy : x ≠ y := Ne.symm hy_not.1
    have hby : b ≠ y := Ne.symm hy_not.2
    have hxy_board : s(x, y) ∈ boardEdges (n + 3) := by
      rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact hxy
    have hxy_free : s(x, y) ∈ boardEdges (n + 3) \ ({s(x, b)} ∪ ∅) := by
      rw [Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hxy_board, s2_ne (Or.inr hby.symm) (Or.inl hxb)⟩
    obtain ⟨hfuelM2, hWM2⟩ := firstWins_false_step hxy_free hfuelM1 hWM1
    -- Move 2 (Red): board still has many free edges (pick any w outside {x, y, b} for s(y, w))
    obtain ⟨w0, hw0_not⟩ := exists_vertex_outside_finset ({x, y, b} : Finset (Fin (n + 3)))
      (by have := Finset.card_insert_le x ({y, b} : Finset (Fin (n + 3)))
          have := Finset.card_le_two (a := y) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0_not
    have hfreeM2 : boardEdges (n + 3) \ ({s(x, b)} ∪ {s(x, y)}) ≠ ∅ := by
      refine Finset.ne_empty_iff_nonempty.mpr ⟨s(y, w0), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact Ne.symm hw0_not.2.1
      · simp only [Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨s2_ne (Or.inl hxy.symm) (Or.inl hby.symm), s2_ne (Or.inl hxy.symm) (Or.inr hw0_not.1)⟩
    obtain ⟨eR2, heR2, hfuelM3, hWM3⟩ := firstWins_true_step hfreeM2 hfuelM2 hWM2
    have heR2_b : eR2 ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp heR2).1
    have heR2_not : eR2 ∉ ({s(x, b)} ∪ {s(x, y)} : Finset (Sym2 (Fin (n + 3)))) :=
      (Finset.mem_sdiff.mp heR2).2
    have heR2_ne_xb : eR2 ≠ s(x, b) := fun h => heR2_not (by simp [h])
    have heR2_ne_xy : eR2 ≠ s(x, y) := fun h => heR2_not (by simp [h])
    -- Choose z ∉ {x, y, b} such that eR2 ≠ s(x, z), eR2 ≠ s(y, z), and (x ∈ eR2 ∨ y ∈ eR2 ∨ z ∈ eR2)
    have hz_exists : ∃ z : Fin (n + 3),
        z ≠ x ∧ z ≠ y ∧ z ≠ b ∧ eR2 ≠ s(x, z) ∧ eR2 ≠ s(y, z) ∧ (x ∈ eR2 ∨ y ∈ eR2 ∨ z ∈ eR2) := by
      induction eR2 using Sym2.ind with
      | _ p q =>
        have hpq : p ≠ q := by rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff] at heR2_b; exact heR2_b
        by_cases hpx : p = x
        · rcases hpx.symm with rfl
          obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, q} : Finset (Fin (n + 3)))
            (by have h1 := Finset.card_insert_le x ({y, b, q} : Finset (Fin (n + 3)))
                have h2 := Finset.card_insert_le y ({b, q} : Finset (Fin (n + 3)))
                have h3 := Finset.card_le_two (a := b) (b := q); omega)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inr (Ne.symm hz.2.2.2)) (Or.inl (Ne.symm hz.1)),
            s2_ne (Or.inl hxy) (Or.inl (Ne.symm hz.1)), Or.inl (Sym2.mem_mk_left _ _)⟩
        · by_cases hqx : q = x
          · rcases hqx.symm with rfl
            obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, p} : Finset (Fin (n + 3)))
              (by have h1 := Finset.card_insert_le x ({y, b, p} : Finset (Fin (n + 3)))
                  have h2 := Finset.card_insert_le y ({b, p} : Finset (Fin (n + 3)))
                  have h3 := Finset.card_le_two (a := b) (b := p); omega)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hpx) (Or.inl (Ne.symm hz.2.2.2)),
              s2_ne (Or.inr (Ne.symm hz.1)) (Or.inl (Ne.symm hz.2.2.2)), Or.inl (Sym2.mem_mk_right _ _)⟩
          · by_cases hpy : p = y
            · rcases hpy.symm with rfl
              obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, q} : Finset (Fin (n + 3)))
                (by have h1 := Finset.card_insert_le x ({y, b, q} : Finset (Fin (n + 3)))
                    have h2 := Finset.card_insert_le y ({b, q} : Finset (Fin (n + 3)))
                    have h3 := Finset.card_le_two (a := b) (b := q); omega)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hxy.symm) (Or.inl (Ne.symm hz.2.1)),
                s2_ne (Or.inr (Ne.symm hz.2.2.2)) (Or.inl (Ne.symm hz.2.1)), Or.inr (Or.inl (Sym2.mem_mk_left _ _))⟩
            · by_cases hqy : q = y
              · rcases hqy.symm with rfl
                obtain ⟨z, hz⟩ := exists_vertex_outside_finset ({x, y, b, p} : Finset (Fin (n + 3)))
                  (by have h1 := Finset.card_insert_le x ({y, b, p} : Finset (Fin (n + 3)))
                      have h2 := Finset.card_insert_le y ({b, p} : Finset (Fin (n + 3)))
                      have h3 := Finset.card_le_two (a := b) (b := p); omega)
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
                exact ⟨z, hz.1, hz.2.1, hz.2.2.1, s2_ne (Or.inl hpx) (Or.inl (Ne.symm hz.2.2.2)),
                  s2_ne (Or.inl hpy) (Or.inl (Ne.symm hz.2.2.2)), Or.inr (Or.inl (Sym2.mem_mk_right _ _))⟩
              · -- Neither p nor q is in {x, y}; pick z = p if p ≠ b else q
                by_cases hpb : p = b
                · exact ⟨q, hqx, hqy, hpb ▸ hpq.symm, s2_ne (Or.inl hpx) (Or.inr hqx),
                    s2_ne (Or.inl hpy) (Or.inr hqy), Or.inr (Or.inr (Sym2.mem_mk_right _ _))⟩
                · exact ⟨p, hpx, hpy, hpb, s2_ne (Or.inl hpx) (Or.inr hqx),
                    s2_ne (Or.inl hpy) (Or.inr hqy), Or.inr (Or.inr (Sym2.mem_mk_left _ _))⟩
    obtain ⟨z, hzx, hzy, hzb, heR2_ne_xz, heR2_ne_yz, heR2_touch⟩ := hz_exists
    obtain ⟨ι, hιx, hιy, hιz, hsurj⟩ := exists_emb_avoiding_three (n := n) hxy hzx.symm hzy.symm
    obtain ⟨b0, hb0⟩ := hsurj b hxb.symm hby hzb.symm
    have heR2_not_img : ∀ e ∈ boardEdges n, e.map ι ≠ eR2 := fun e _ => by
      rcases heR2_touch with hx | hy | hz
      · exact not_map_eq_of_mem hιx hx
      · exact not_map_eq_of_mem hιy hy
      · exact not_map_eq_of_mem hιz hz
    have he1M_free : e1.map ι ∈ boardEdges (n + 3) \ (insert eR2 {s(x, b)} ∪ {s(x, y)}) := by
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_singleton, not_or, not_or]
      exact ⟨map_mem_boardEdges ι he1_b,
        ⟨heR2_not_img e1 he1_b, not_map_eq_of_mem hιx (Sym2.mem_mk_left x b)⟩,
        not_map_eq_of_mem hιx (Sym2.mem_mk_left x y)⟩
    obtain ⟨hfuelM4, hWM4⟩ := firstWins_false_step he1M_free hfuelM3 hWM3
    set R0 : Finset (Sym2 (Fin (n + 3))) := insert eR2 {s(x, b)}
    set B0 : Finset (Sym2 (Fin (n + 3))) := insert (e1.map ι) {s(x, y)}
    have hR0_empty : restrictEdges ι R0 = ∅ := by
      rw [restrictEdges_insert_not_map ι heR2_not_img]
      change restrictEdges ι (insert s(x, b) ∅) = ∅
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x b)),
        restrictEdges_empty]
    have hB0_eq : restrictEdges ι B0 = {e1} := by
      rw [restrictEdges_insert_map ι he1_b]
      change insert e1 (restrictEdges ι (insert s(x, y) ∅)) = {e1}
      rw [restrictEdges_insert_not_map ι (fun e _ => not_map_eq_of_mem hιx (Sym2.mem_mk_left x y)),
        restrictEdges_empty]; rfl
    have hR0_board : R0 ⊆ boardEdges (n + 3) := Finset.insert_subset heR2_b (Finset.singleton_subset_iff.mpr heR1_b)
    have hB0_board : B0 ⊆ boardEdges (n + 3) :=
      Finset.insert_subset (map_mem_boardEdges ι he1_b) (Finset.singleton_subset_iff.mpr hxy_board)
    have hdisj0 : Disjoint R0 B0 := by
      rw [Finset.disjoint_left]; intro e heR heB
      simp only [R0, B0, Finset.mem_insert, Finset.mem_singleton] at heR heB
      rcases heR with rfl | rfl <;> rcases heB with h | h
      · exact heR2_not_img e1 he1_b h.symm
      · exact heR2_ne_xy h
      · exact not_map_eq_of_mem hιx (Sym2.mem_mk_left x b) h.symm
      · exact s2_ne (Or.inr hby) (Or.inl hxy) h
    have hxzFree : s(x, z) ∉ R0 ∪ B0 := by
      simp only [R0, B0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨heR2_ne_xz.symm, s2_ne (Or.inr hzb) (Or.inl hxb)⟩,
        ⟨(not_map_eq_of_mem hιx (Sym2.mem_mk_left x z)).symm, s2_ne (Or.inr hzy) (Or.inl hxy)⟩⟩
    have hyzFree : s(y, z) ∉ R0 ∪ B0 := by
      simp only [R0, B0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨heR2_ne_yz.symm, s2_ne (Or.inl hxy.symm) (Or.inl hby.symm)⟩,
        ⟨(not_map_eq_of_mem hιy (Sym2.mem_mk_left y z)).symm, s2_ne (Or.inl hxy.symm) (Or.inr hzx)⟩⟩
    have hRform : ∀ e ∈ R0, (∃ e' ∈ boardEdges n, e'.map ι = e) ∨ e = s(x, ι b0) ∨ e = eR2 := by
      intro e he; simp only [R0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (by rw [hb0]))
    have heR1_eq : ∀ a : Fin n, s(y, ι a) ≠ s(x, ι b0) ∧ s(z, ι a) ≠ s(x, ι b0) := fun a =>
      ⟨s2_ne (Or.inl hxy.symm) (Or.inl (hιy b0).symm),
       s2_ne (Or.inl hzx) (Or.inl (hιz b0).symm)⟩
    exact phase1_until_touch_ge6 hn hxy hzx.symm hzy.symm ι hιx hιy hιz hsurj heR1_eq
      (boardEdges (n + 3) \ (R0 ∪ B0)).card _ _ R0 B0 {e1} ∅ rfl hfuelM4 hfuelN1
      hR0_board hB0_board hdisj0 (Finset.singleton_subset_iff.mpr he1_b)
      (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by rw [hB0_eq]) (by rw [hR0_empty]) (fun _ => by rw [hB0_eq])
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxzFree hyzFree hRform hWM4 hWN1

end Phase1Ge6

end NewAdvances

public theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) :=
  ⟨CliqueProof.not_aliceWinsClique_succ_one hn h, CliqueProof.not_aliceWinsClique_succ_two hn h⟩

public theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) :=
  CliqueProof.not_aliceWinsClique_add_three_of_ge10 (by omega) h

public theorem erdos_778.variants.clique_le_six_iff {n : ℕ} (hn : n ≤ 6) :
    AliceWinsClique n ↔ n = 2 := by
  have hnot34 := erdos_778.variants.clique_succ (by omega : 2 ≤ 2) NewAdvances.aliceWinsClique_two
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => (NewAdvances.not_aliceWinsClique_zero h).elim, fun h => by omega⟩
  · exact ⟨fun h => (NewAdvances.not_aliceWinsClique_one h).elim, fun h => by omega⟩
  · exact ⟨fun _ => rfl, fun _ => NewAdvances.aliceWinsClique_two⟩
  · exact ⟨fun h => (hnot34.1 h).elim, fun h => by omega⟩
  · exact ⟨fun h => (hnot34.2 h).elim, fun h => by omega⟩
  · exact ⟨fun h => (NewAdvances.not_aliceWinsClique_five h).elim, fun h => by omega⟩
  · exact ⟨fun h => (NewAdvances.not_aliceWinsClique_six h).elim, fun h => by omega⟩

public theorem erdos_778.variants.clique_add_three_all {n : ℕ} (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  by_cases hn6 : 6 ≤ n
  · exact NewAdvances.not_aliceWinsClique_add_three_of_ge6 hn6 h
  · have hn_le : n ≤ 6 := by omega
    have hn2 : n = 2 := (erdos_778.variants.clique_le_six_iff hn_le).mp h
    subst hn2
    exact NewAdvances.not_aliceWinsClique_five

namespace CliqueDensitySection

open Filter
open scoped Topology

open scoped Classical in
lemma card_bad_bound4_sharp (P : ℕ → Prop)
    (hsucc : ∀ n, P n → ¬ P (n + 1) ∧ ¬ P (n + 2) ∧ ¬ P (n + 3))
    (b : ℕ) :
    4 * ((Finset.range b).filter (fun n => P n)).card ≤ b + 3 := by
  let B := (Finset.range b).filter (fun n => P n)
  let f : ℕ × Fin 4 → ℕ := fun p => p.1 + p.2.val
  have hmaps : Set.MapsTo f ((B ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4))
      ((Finset.range (b + 3) : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
      B, Finset.mem_filter, Finset.mem_range] at hp ⊢
    have hlt : p.2.val < 4 := p.2.isLt
    dsimp only [f]
    omega
  have hinj : Set.InjOn f ((B ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
      B, Finset.mem_filter, Finset.mem_range] at hp hq
    dsimp only [f] at heq
    have hp2 : p.2.val < 4 := p.2.isLt
    have hq2 : q.2.val < 4 := q.2.isLt
    have h1 : p.1 = q.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ⟨h1, h2, h3⟩ := hsucc p.1 hp.2
        have hne1 : q.1 ≠ p.1 + 1 := fun h => h1 (h ▸ hq.2)
        have hne2 : q.1 ≠ p.1 + 2 := fun h => h2 (h ▸ hq.2)
        have hne3 : q.1 ≠ p.1 + 3 := fun h => h3 (h ▸ hq.2)
        omega
      · have ⟨h1, h2, h3⟩ := hsucc q.1 hq.2
        have hne1 : p.1 ≠ q.1 + 1 := fun h => h1 (h ▸ hp.2)
        have hne2 : p.1 ≠ q.1 + 2 := fun h => h2 (h ▸ hp.2)
        have hne3 : p.1 ≠ q.1 + 3 := fun h => h3 (h ▸ hp.2)
        omega
    have h2 : p.2 = q.2 := Fin.ext (by omega)
    exact Prod.ext h1 h2
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at hcard
  change 4 * B.card ≤ b + 3
  omega

lemma partialDensity_ge_of_gap4_sharp (P : ℕ → Prop)
    (hsucc : ∀ n, P n → ¬ P (n + 1) ∧ ¬ P (n + 2) ∧ ¬ P (n + 3))
    (b : ℕ) (hb : 1 ≤ b) :
    (3 : ℝ) / 4 - 3 / (4 * (b : ℝ)) ≤ Set.partialDensity {n | ¬ P n} Set.univ b := by
  classical
  unfold Set.partialDensity
  rw [Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio b).ncard = b := by
    have hset : Set.Iio b = (Finset.range b : Set ℕ) := by
      ext x; simp [Set.mem_Iio]
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hS : ({n | ¬ P n} ∩ Set.Iio b).ncard = ((Finset.range b).filter (fun n => ¬ P n)).card := by
    have hset : {n | ¬ P n} ∩ Set.Iio b = (((Finset.range b).filter (fun n => ¬ P n)) : Set ℕ) := by
      ext x; simp [Set.mem_Iio, Finset.mem_range, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hIio, hS]
  have hsum : ((Finset.range b).filter (fun n => ¬ P n)).card +
      ((Finset.range b).filter (fun n => P n)).card = b := by
    have hu : (Finset.range b).filter (fun n => ¬ P n) ∪ (Finset.range b).filter (fun n => P n) = Finset.range b := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases hp : P x <;> [right; left] <;> exact ⟨hx, hp⟩
    have hd : Disjoint ((Finset.range b).filter (fun n => ¬ P n)) ((Finset.range b).filter (fun n => P n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hx1.2 hx2.2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
  have hbad := card_bad_bound4_sharp P hsucc b
  have hgood : 3 * b ≤ 4 * ((Finset.range b).filter (fun n => ¬ P n)).card + 3 := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hgoodR : (3 : ℝ) * (b : ℝ) ≤ 4 * (((Finset.range b).filter (fun n => ¬ P n)).card : ℝ) + 3 := by
    exact_mod_cast hgood
  rw [le_div_iff₀ hbpos]
  have hmul : ((3 : ℝ) / 4 - 3 / (4 * (b : ℝ))) * (b : ℝ) = (3 * (b : ℝ) - 3) / 4 := by
    field_simp
  rw [hmul]
  linarith

lemma lowerDensity_ge_three_fourths_sharp (P : ℕ → Prop)
    (hsucc : ∀ n, P n → ¬ P (n + 1) ∧ ¬ P (n + 2) ∧ ¬ P (n + 3)) :
    (3 : ℝ) / 4 ≤ ({n | ¬ P n} : Set ℕ).lowerDensity := by
  unfold Set.lowerDensity
  let g : ℕ → ℝ := fun b => (3 : ℝ) / 4 - 3 / (4 * (b : ℝ))
  have hgtend : Tendsto g atTop (𝓝 ((3 : ℝ) / 4)) := by
    have hinv : Tendsto (fun b : ℕ => (3 : ℝ) / (4 * (b : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℕ => (b : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul ((3 : ℝ) / 4)
      simp only [mul_zero] at h2
      refine h2.congr (fun b => ?_)
      ring
    have h3 := tendsto_const_nhds (x := (3 : ℝ) / 4) |>.sub hinv
    simpa [g] using h3
  have hglim : atTop.liminf g = (3 : ℝ) / 4 := hgtend.liminf_eq
  rw [← hglim]
  apply Filter.liminf_le_liminf
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    exact partialDensity_ge_of_gap4_sharp P hsucc b hb
  · exact hgtend.isBoundedUnder_ge
  · refine Filter.isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) (fun b => ?_)
    unfold Set.partialDensity
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right)

end CliqueDensitySection

public theorem erdos_778.variants.clique_density :
    3 / 4 ≤ {n | ¬ AliceWinsClique n}.lowerDensity :=
  CliqueDensitySection.lowerDensity_ge_three_fourths_sharp AliceWinsClique (fun n h => by
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with rfl | rfl
      · exact NewAdvances.not_aliceWinsClique_zero h
      · exact NewAdvances.not_aliceWinsClique_one h
    exact ⟨(erdos_778.variants.clique_succ hn2 h).1,
           (erdos_778.variants.clique_succ hn2 h).2,
           erdos_778.variants.clique_add_three_all h⟩)

public theorem erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) :=
  ⟨StarProof.not_aliceWinsStar_succ_one hn h, StarProof.not_aliceWinsStar_succ_two hn h⟩

namespace StarDensitySection


open Filter
open scoped Topology

open scoped Classical in
private lemma card_bad_bound (P : ℕ → Prop)
    (hsucc : ∀ n, 3 ≤ n → P n → ¬ P (n + 1) ∧ ¬ P (n + 2))
    (b : ℕ) :
    3 * ((Finset.range b).filter (fun n => P n)).card ≤ b + 11 := by
  let B := (Finset.range b).filter (fun n => P n)
  let Bsmall := B.filter (fun n => n < 3)
  let Bbig := B.filter (fun n => 3 ≤ n)
  have hsplit : B.card = Bsmall.card + Bbig.card := by
    have h1 : Bsmall ∪ Bbig = B := by
      ext x
      simp only [Finset.mem_union, Bsmall, Bbig, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : x < 3
        · left; exact ⟨hx, h⟩
        · right; exact ⟨hx, by omega⟩
    have hdisj : Disjoint Bsmall Bbig := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Bsmall, Bbig, Finset.mem_filter] at hx1 hx2
      omega
    rw [← h1, Finset.card_union_of_disjoint hdisj]
  have hsmall : Bsmall.card ≤ 3 := by
    have hsub : Bsmall ⊆ Finset.range 3 := by
      intro x hx
      simp only [Bsmall, Finset.mem_filter] at hx
      exact Finset.mem_range.mpr hx.2
    simpa using Finset.card_le_card hsub
  have hbig : 3 * Bbig.card ≤ b + 2 := by
    let f : ℕ × Fin 3 → ℕ := fun p => p.1 + p.2.val
    have hmaps : Set.MapsTo f ((Bbig ×ˢ (Finset.univ : Finset (Fin 3)) : Finset (ℕ × Fin 3)) : Set (ℕ × Fin 3))
        ((Finset.range (b + 2) : Finset ℕ) : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
        Bbig, B, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hlt : p.2.val < 3 := p.2.isLt
      dsimp only [f]
      omega
    have hinj : Set.InjOn f ((Bbig ×ˢ (Finset.univ : Finset (Fin 3)) : Finset (ℕ × Fin 3)) : Set (ℕ × Fin 3)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
        Bbig, B, Finset.mem_filter, Finset.mem_range] at hp hq
      dsimp only [f] at heq
      have hp2 : p.2.val < 3 := p.2.isLt
      have hq2 : q.2.val < 3 := q.2.isLt
      have h1 : p.1 = q.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ⟨h1, h2⟩ := hsucc p.1 hp.2 hp.1.2
          have hne1 : q.1 ≠ p.1 + 1 := fun h => h1 (h ▸ hq.1.2)
          have hne2 : q.1 ≠ p.1 + 2 := fun h => h2 (h ▸ hq.1.2)
          omega
        · have ⟨h1, h2⟩ := hsucc q.1 hq.2 hq.1.2
          have hne1 : p.1 ≠ q.1 + 1 := fun h => h1 (h ▸ hp.1.2)
          have hne2 : p.1 ≠ q.1 + 2 := fun h => h2 (h ▸ hp.1.2)
          omega
      have h2 : p.2 = q.2 := Fin.ext (by omega)
      exact Prod.ext h1 h2
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at hcard
    omega
  change 3 * B.card ≤ b + 11
  omega

private lemma partialDensity_ge_of_gap3 (P : ℕ → Prop)
    (hsucc : ∀ n, 3 ≤ n → P n → ¬ P (n + 1) ∧ ¬ P (n + 2))
    (b : ℕ) (hb : 1 ≤ b) :
    (2 : ℝ) / 3 - 11 / (3 * (b : ℝ)) ≤ Set.partialDensity {n | ¬ P n} Set.univ b := by
  classical
  unfold Set.partialDensity
  rw [Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio b).ncard = b := by
    have hset : Set.Iio b = (Finset.range b : Set ℕ) := by
      ext x; simp [Set.mem_Iio]
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hS : ({n | ¬ P n} ∩ Set.Iio b).ncard = ((Finset.range b).filter (fun n => ¬ P n)).card := by
    have hset : {n | ¬ P n} ∩ Set.Iio b = (((Finset.range b).filter (fun n => ¬ P n)) : Set ℕ) := by
      ext x; simp [Set.mem_Iio, Finset.mem_range, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hIio, hS]
  have hsum : ((Finset.range b).filter (fun n => ¬ P n)).card +
      ((Finset.range b).filter (fun n => P n)).card = b := by
    have hu : (Finset.range b).filter (fun n => ¬ P n) ∪ (Finset.range b).filter (fun n => P n) = Finset.range b := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases hp : P x <;> [right; left] <;> exact ⟨hx, hp⟩
    have hd : Disjoint ((Finset.range b).filter (fun n => ¬ P n)) ((Finset.range b).filter (fun n => P n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hx1.2 hx2.2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
  have hbad := card_bad_bound P hsucc b
  have hgood : 2 * b ≤ 3 * ((Finset.range b).filter (fun n => ¬ P n)).card + 11 := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hgoodR : (2 : ℝ) * (b : ℝ) ≤ 3 * (((Finset.range b).filter (fun n => ¬ P n)).card : ℝ) + 11 := by
    exact_mod_cast hgood
  rw [le_div_iff₀ hbpos]
  have hmul : ((2 : ℝ) / 3 - 11 / (3 * (b : ℝ))) * (b : ℝ) = (2 * (b : ℝ) - 11) / 3 := by
    field_simp
  rw [hmul]
  linarith

private lemma lowerDensity_ge_two_thirds (P : ℕ → Prop)
    (hsucc : ∀ n, 3 ≤ n → P n → ¬ P (n + 1) ∧ ¬ P (n + 2)) :
    (2 : ℝ) / 3 ≤ ({n | ¬ P n} : Set ℕ).lowerDensity := by
  unfold Set.lowerDensity
  let g : ℕ → ℝ := fun b => (2 : ℝ) / 3 - 11 / (3 * (b : ℝ))
  have hgtend : Tendsto g atTop (𝓝 ((2 : ℝ) / 3)) := by
    have hinv : Tendsto (fun b : ℕ => (11 : ℝ) / (3 * (b : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℕ => (b : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul ((11 : ℝ) / 3)
      simp only [mul_zero] at h2
      refine h2.congr (fun b => ?_)
      ring
    have h3 := tendsto_const_nhds (x := (2 : ℝ) / 3) |>.sub hinv
    simpa [g] using h3
  have hglim : atTop.liminf g = (2 : ℝ) / 3 := hgtend.liminf_eq
  rw [← hglim]
  apply Filter.liminf_le_liminf
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    exact partialDensity_ge_of_gap3 P hsucc b hb
  · exact hgtend.isBoundedUnder_ge
  · refine Filter.isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) (fun b => ?_)
    unfold Set.partialDensity
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right)


end StarDensitySection

public theorem erdos_778.variants.star_density :
    2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity :=
  StarDensitySection.lowerDensity_ge_two_thirds AliceWinsStar (fun _ hn h =>
    erdos_778.variants.star_succ hn h)

public theorem erdos_778.variants.star_four_five_six :
    ¬ AliceWinsStar 4 ∧ ¬ AliceWinsStar 5 ∧ ¬ AliceWinsStar 6 := by
  have h45 := erdos_778.variants.star_succ (by omega : 3 ≤ 3) NewAdvances.aliceWinsStar_three
  exact ⟨h45.1, h45.2, NewAdvances.not_aliceWinsStar_six⟩

public theorem erdos_778.variants.star_le_six_iff {n : ℕ} (hn : n ≤ 6) :
    AliceWinsStar n ↔ n = 2 ∨ n = 3 := by
  have h456 := erdos_778.variants.star_four_five_six
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => (NewAdvances.not_aliceWinsStar_zero h).elim, fun h => by omega⟩
  · exact ⟨fun h => (NewAdvances.not_aliceWinsStar_one h).elim, fun h => by omega⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => NewAdvances.aliceWinsStar_two⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => NewAdvances.aliceWinsStar_three⟩
  · exact ⟨fun h => (h456.1 h).elim, fun h => by omega⟩
  · exact ⟨fun h => (h456.2.1 h).elim, fun h => by omega⟩
  · exact ⟨fun h => (h456.2.2 h).elim, fun h => by omega⟩

end Erdos778
