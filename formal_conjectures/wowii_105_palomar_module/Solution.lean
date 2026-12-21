module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt

/-!
# Written on the Wall II - Conjecture 105 (Complete Algebraic Counterexample Proof)

*What IS proved:*
The negation of WOWII Conjecture 105 (`WrittenOnTheWallII.GraphConjecture105.conjecture105`),
showing that the 18-vertex, 23-edge connected graph `G105` on `Fin 18` (two adjacent hubs `0, 1`,
5 leaves `{2..6}` on `0`, 5 leaves `{7..11}` on `1`, and 6 common neighbors `{12..17}`) satisfies:
1. `G105.Connected` (purely structural 1- or 2-step walks to vertex `0`).
2. `16 ≤ G105.indepNum` via the independent set `{2..17}`.
3. `G105.dominationNumber ≤ 2` via the dominating set `{0, 1}`.
4. `G105.largestInducedTreeSize ≤ 12` (purely structural: any induced tree containing both `0, 1`
   excludes `{12..17}`; excluding `0` isolates `{2..6}`; excluding `1` isolates `{7..11}`).
5. `12 * √2 - 1 < 16` via `17^2 = 289 > 288 = 144 * 2`.
Zero `sorry`, zero `native_decide`, standard axioms only.

*What is NOT proved:*
Minimality of `n = 18` among all counterexamples, or classification of all counterexamples.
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

private def g105AdjBool (u v : Fin 18) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || (2 <= b && b <= 6) || (12 <= b && b <= 17))) ||
  (a == 1 && ((7 <= b && b <= 11) || (12 <= b && b <= 17)))

private def G105 : SimpleGraph (Fin 18) where
  Adj u v := g105AdjBool u v = true
  symm := ⟨by
    intro u v h
    simpa [g105AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨by
    intro u h
    have hu := u.isLt
    simp only [g105AdjBool, min_self, max_self, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    omega⟩

private instance : DecidableRel G105.Adj :=
  fun u v => inferInstanceAs (Decidable (g105AdjBool u v = true))

private lemma g105_adj_0_1 : G105.Adj 0 1 := by decide

private lemma g105_adj_0_of (v : Fin 18) (hv : (2 ≤ v.val ∧ v.val ≤ 6) ∨ 12 ≤ v.val) :
    G105.Adj 0 v := by
  change g105AdjBool 0 v = true
  have hlt := v.isLt
  simp only [g105AdjBool, Fin.val_zero, Nat.zero_min, Nat.zero_max, beq_self_eq_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  left
  rcases hv with ⟨h1, h2⟩ | h3
  · left; right; exact ⟨h1, h2⟩
  · right; exact ⟨h3, by omega⟩

private lemma g105_adj_1_of (v : Fin 18) (hv : 7 ≤ v.val) : G105.Adj 1 v := by
  change g105AdjBool 1 v = true
  have hlt := v.isLt
  have hmin : min 1 v.val = 1 := Nat.min_eq_left (by omega)
  have hmax : max 1 v.val = v.val := Nat.max_eq_right (by omega)
  simp only [g105AdjBool, Fin.val_one, hmin, hmax, beq_self_eq_true, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  right
  by_cases h11 : v.val ≤ 11
  · left; exact ⟨hv, h11⟩
  · right; exact ⟨by omega, by omega⟩

private lemma g105_reachable_zero (v : Fin 18) : G105.Reachable 0 v := by
  by_cases h0 : v.val = 0
  · have : v = 0 := Fin.ext h0
    subst this; exact SimpleGraph.Reachable.refl 0
  · by_cases h1 : v.val = 1
    · have : v = 1 := Fin.ext h1
      subst this; exact g105_adj_0_1.reachable
    · by_cases h7 : 7 ≤ v.val ∧ v.val ≤ 11
      · exact g105_adj_0_1.reachable.trans (g105_adj_1_of v h7.1).reachable
      · exact (g105_adj_0_of v (by omega)).reachable

private lemma g105_connected : G105.Connected := by
  refine ⟨fun u v => (g105_reachable_zero u).symm.trans (g105_reachable_zero v)⟩

private def S105 : Finset (Fin 18) := Finset.univ.filter (fun v => 2 ≤ v.val)

private lemma s105_card : S105.card = 16 := by decide

private lemma s105_indep : G105.IsIndepSet (S105 : Set (Fin 18)) := by
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, S105, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  change g105AdjBool u v = true at hadj
  simp only [g105AdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
  omega

private lemma g105_indepNum_ge : 16 ≤ G105.indepNum := by
  calc 16 = S105.card := s105_card.symm
    _ ≤ G105.indepNum := s105_indep.card_le_indepNum

private def D105 : Finset (Fin 18) := {0, 1}

private lemma d105_card : D105.card = 2 := by decide

private lemma d105_dom : G105.IsDominating (D105 : Set (Fin 18)) := by
  intro v
  by_cases h0 : v.val = 0
  · left; simp [D105, Fin.ext (by omega : v.val = (0 : Fin 18).val)]
  · by_cases h1 : v.val = 1
    · left; simp [D105, Fin.ext (by omega : v.val = (1 : Fin 18).val)]
    · right
      by_cases h7 : 7 ≤ v.val ∧ v.val ≤ 11
      · exact ⟨1, by simp [D105], (g105_adj_1_of v h7.1).symm⟩
      · exact ⟨0, by simp [D105], (g105_adj_0_of v (by omega)).symm⟩

private lemma g105_domNum_le : G105.dominationNumber ≤ 2 := by
  exact Nat.sInf_le ⟨D105, d105_dom, d105_card⟩

private lemma g105_adj_only_zero {v w : Fin 18} (hv1 : 2 ≤ v.val) (hv2 : v.val ≤ 6)
    (hadj : G105.Adj v w) : w = 0 := by
  change g105AdjBool v w = true at hadj
  simp only [g105AdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
  exact Fin.ext (by omega)

private lemma g105_adj_only_one {v w : Fin 18} (hv1 : 7 ≤ v.val) (hv2 : v.val ≤ 11)
    (hadj : G105.Adj v w) : w = 1 := by
  change g105AdjBool v w = true at hadj
  simp only [g105AdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
  exact Fin.ext (by omega)

private lemma card_filter_lt12 : (Finset.univ.filter (fun v : Fin 18 => v.val < 12)).card = 12 := by
  decide

private lemma card_filter_no0 :
    (Finset.univ.filter (fun v : Fin 18 => v.val = 1 ∨ 7 ≤ v.val)).card = 12 := by
  decide

private lemma card_filter_no1 :
    (Finset.univ.filter
      (fun v : Fin 18 => v.val = 0 ∨ (2 ≤ v.val ∧ v.val ≤ 6) ∨ 12 ≤ v.val)).card = 12 := by
  decide

private lemma g105_induced_tree_card_le (s : Finset (Fin 18))
    (ht : (G105.induce (s : Set (Fin 18))).IsTree) : s.card ≤ 12 := by
  by_cases h0 : (0 : Fin 18) ∈ s
  · by_cases h1 : (1 : Fin 18) ∈ s
    · have hsub : s ⊆ Finset.univ.filter (fun v : Fin 18 => v.val < 12) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hw12 : 12 ≤ w.val := by omega
        let a : (s : Set (Fin 18)) := ⟨0, h0⟩
        let b : (s : Set (Fin 18)) := ⟨1, h1⟩
        let c : (s : Set (Fin 18)) := ⟨w, hw⟩
        have hab : (G105.induce (s : Set (Fin 18))).Adj a b := g105_adj_0_1
        have hbc : (G105.induce (s : Set (Fin 18))).Adj b c := g105_adj_1_of w (by omega)
        have hca : (G105.induce (s : Set (Fin 18))).Adj c a := (g105_adj_0_of w (Or.inr hw12)).symm
        let p : (G105.induce (s : Set (Fin 18))).Walk a a :=
          SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil))
        have hne_ab : a ≠ b := hab.ne
        have hne_bc : b ≠ c := hbc.ne
        have hne_ca : c ≠ a := hca.ne
        have hcyc : p.IsCycle := by
          refine ⟨⟨⟨?_⟩, by simp [p]⟩, ?_⟩
          · dsimp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
            simp [hne_ab, hne_bc, hne_ca, hne_ab.symm, hne_ca.symm]
          · dsimp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons]
            simp [hne_bc, hne_ca, hne_ab.symm]
        exact ht.isAcyclic p hcyc
      exact (Finset.card_le_card hsub).trans card_filter_lt12.le
    · by_cases hleaf : ∃ v ∈ s, 7 ≤ v.val ∧ v.val ≤ 11
      · obtain ⟨v, hv, hv7, hv11⟩ := hleaf
        have hsub : s ⊆ {v} := by
          intro u hu
          rw [Finset.mem_singleton]
          obtain ⟨p⟩ := ht.connected.preconnected ⟨v, hv⟩ ⟨u, hu⟩
          cases p with
          | nil => rfl
          | @cons _ w _ hadj _ =>
            have hw1 : w.val = 1 := g105_adj_only_one hv7 hv11 hadj
            exact absurd (hw1 ▸ w.property) h1
        exact (Finset.card_le_card hsub).trans (by simp)
      · push Not at hleaf
        have hsub : s ⊆ Finset.univ.filter
            (fun v : Fin 18 => v.val = 0 ∨ (2 ≤ v.val ∧ v.val ≤ 6) ∨ 12 ≤ v.val) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne1 : v.val ≠ 1 :=
            fun heq => h1 (Fin.ext (by omega : v.val = (1 : Fin 18).val) ▸ hv)
          have hnot := hleaf v hv
          omega
        exact (Finset.card_le_card hsub).trans card_filter_no1.le
  · by_cases hleaf : ∃ v ∈ s, 2 ≤ v.val ∧ v.val ≤ 6
    · obtain ⟨v, hv, hv2, hv6⟩ := hleaf
      have hsub : s ⊆ {v} := by
        intro u hu
        rw [Finset.mem_singleton]
        obtain ⟨p⟩ := ht.connected.preconnected ⟨v, hv⟩ ⟨u, hu⟩
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ =>
          have hw0 : w.val = 0 := g105_adj_only_zero hv2 hv6 hadj
          exact absurd (hw0 ▸ w.property) h0
      exact (Finset.card_le_card hsub).trans (by simp)
    · push Not at hleaf
      have hsub : s ⊆ Finset.univ.filter (fun v : Fin 18 => v.val = 1 ∨ 7 ≤ v.val) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne0 : v.val ≠ 0 := fun heq => h0 (Fin.ext (by omega : v.val = (0 : Fin 18).val) ▸ hv)
        have hnot := hleaf v hv
        omega
      exact (Finset.card_le_card hsub).trans card_filter_no0.le

private lemma g105_tree_le : G105.largestInducedTreeSize ≤ 12 := by
  apply csSup_le'
  rintro n ⟨s, rfl, ht⟩
  exact g105_induced_tree_card_le s ht

open scoped Classical in
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := by
  intro h
  have h105 := h (Fin 18) G105 g105_connected
  have hind : (16 : ℝ) ≤ (G105.indepNum : ℝ) := by exact_mod_cast g105_indepNum_ge
  have htree : (G105.largestInducedTreeSize : ℝ) ≤ 12 := by exact_mod_cast g105_tree_le
  have hdom : (G105.dominationNumber : ℝ) ≤ 2 := by exact_mod_cast g105_domNum_le
  have hsqrt : Real.sqrt (G105.dominationNumber : ℝ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hdom
  have hmul : (G105.largestInducedTreeSize : ℝ) * Real.sqrt (G105.dominationNumber : ℝ) ≤
      12 * Real.sqrt 2 := by
    exact mul_le_mul htree hsqrt (Real.sqrt_nonneg _) (by norm_num)
  have h17 : (17 : ℝ) ≤ 12 * Real.sqrt 2 := by linarith
  have hsq : (17 : ℝ) * 17 ≤ (12 * Real.sqrt 2) * (12 * Real.sqrt 2) :=
    mul_self_le_mul_self (by norm_num) h17
  have h2 : (12 * Real.sqrt 2) * (12 * Real.sqrt 2) = 288 := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linarith

end WrittenOnTheWallII.GraphConjecture105
