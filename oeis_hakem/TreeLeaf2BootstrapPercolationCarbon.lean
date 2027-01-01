/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

/-!
# Universal Structural & Series-Reduced Tree Theorems for Leaf-Seeded Bootstrap Percolation

Formalization accompanying AlpLab `OEIS-02122-A33D2E-1` (Carbon COI=0 blind referee & KONU-4
extension, `mahmutmaho3169@gmail.com`): unlabeled trees `T` on `n` vertices whose leaves alone
2-bootstrap percolate `V(T)`.

## Main Universal Theorems (0 `sorryAx`)
1. `bootClosure_isBootClosed` & `bootClosure_minimal`: `r`-neighbor bootstrap percolation closure
   `bootClosure G r A` in `Fintype.card V` steps is the unique least `r`-closed superset of `A`.
2. `bootClosure_eq_univ_iff_no_obstruction`: `A` `r`-percolates `V` if and only if `V \ A` contains
   no nonempty subset `S` in which every `u ∈ S` has fewer than `r` neighbors outside `S`.
3. `obstruction_card_ge_two`: For 2-bootstrap percolation from leaves (`deg ≤ 1`), every nonempty
   unpercolated obstruction `S` has minimum induced degree at least `1` and cardinality `2 ≤ S.card`.
4. `acyclic_no_min_induced_degree_two`: No nonempty subset `S` of a finite acyclic simple graph
   `G` can have `2 ≤ |N_G(u) ∩ S|` for every `u ∈ S`.
5. `acyclic_leafSet_percolates_of_no_degree_eq` & `tree_leaves_2percolate_of_no_degree_two`:
   For every `r ≥ 1`, every finite forest/tree with no vertex of degree `r` `r`-bootstrap percolates
   completely from `{v | deg(v) < r}`. In particular (`r = 2`), every homeomorphically irreducible
   (series-reduced) tree (no vertex of degree `2`, OEIS A000014) 2-bootstrap percolates `V(T)`
   from its leaves alone (`{v | deg(v) ≤ 1}`).
6. `p4_leaves_do_not_2percolate`: Finite `Fin 4` (`decide`-assisted) sharpness witness on `P_4`,
   the unique smallest tree whose leaves fail to 2-bootstrap percolate `V(T)` (`a(4) = 1 < 2`).
-/

@[expose] public section

namespace AlpLab.BootstrapPercolation

open SimpleGraph

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One synchronous round of `r`-neighbor bootstrap percolation on `Finset V`. -/
def bootStep (r : ℕ) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun v => r ≤ (G.neighborFinset v ∩ A).card)

/-- A vertex set `C` is closed under `r`-bootstrap percolation if `bootStep G r C = C`. -/
def IsBootClosed (r : ℕ) (C : Finset V) : Prop :=
  bootStep G r C = C

/-- Finite-horizon bootstrap closure after `Fintype.card V` rounds. -/
def bootClosure (r : ℕ) (A : Finset V) : Finset V :=
  (bootStep G r)^[Fintype.card V] A

/-- Vertices of degree strictly less than `r` (for `r = 2`, vertices of degree `≤ 1`, i.e. leaves). -/
def leafSet (r : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.degree v < r)

/-- Leaves of `G` (`deg(v) ≤ 1`, coinciding with `leafSet G 2`). -/
def leaves : Finset V :=
  leafSet G 2

lemma subset_bootStep (r : ℕ) (A : Finset V) : A ⊆ bootStep G r A :=
  Finset.subset_union_left

lemma bootStep_mono (r : ℕ) : Monotone (bootStep G r) := by
  intro A B hAB v hv
  simp only [bootStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hA | hcard
  · exact Or.inl (hAB hA)
  · refine Or.inr (le_trans hcard (Finset.card_le_card ?_))
    exact Finset.inter_subset_inter_left hAB

lemma isBootClosed_iff (r : ℕ) (C : Finset V) :
    IsBootClosed G r C ↔ ∀ v ∉ C, (G.neighborFinset v ∩ C).card < r := by
  unfold IsBootClosed bootStep
  constructor
  · intro h v hvC
    by_contra hge
    have hmem : v ∈ C ∪ Finset.univ.filter (fun w => r ≤ (G.neighborFinset w ∩ C).card) := by
      rw [Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨Finset.mem_univ v, le_of_not_gt hge⟩
    rw [h] at hmem
    exact hvC hmem
  · intro h
    apply Finset.Subset.antisymm
    · intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with hC | hge
      · exact hC
      · by_contra hvC
        exact not_lt_of_ge hge (h v hvC)
    · exact Finset.subset_union_left

lemma iterate_subset_succ (r : ℕ) (A : Finset V) (k : ℕ) :
    (bootStep G r)^[k] A ⊆ (bootStep G r)^[k + 1] A := by
  rw [Function.iterate_succ_apply']
  exact subset_bootStep G r _

lemma subset_iterate_bootStep (r : ℕ) (A : Finset V) (k : ℕ) :
    A ⊆ (bootStep G r)^[k] A := by
  induction k with
  | zero => exact Finset.Subset.refl A
  | succ k ih => exact ih.trans (iterate_subset_succ G r A k)

lemma subset_bootClosure (r : ℕ) (A : Finset V) :
    A ⊆ bootClosure G r A :=
  subset_iterate_bootStep G r A (Fintype.card V)

private lemma card_ge_of_strict_growth (r : ℕ) (A : Finset V) :
    ∀ k : ℕ,
      (∀ j < k, (bootStep G r)^[j + 1] A ≠ (bootStep G r)^[j] A) →
      k ≤ ((bootStep G r)^[k] A).card := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ k ih =>
    intro hstrict
    have hk : k ≤ ((bootStep G r)^[k] A).card :=
      ih (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
    have hsub : (bootStep G r)^[k] A ⊆ (bootStep G r)^[k + 1] A :=
      iterate_subset_succ G r A k
    have hne : (bootStep G r)^[k] A ≠ (bootStep G r)^[k + 1] A :=
      (hstrict k (Nat.lt_succ_self k)).symm
    have hssub : (bootStep G r)^[k] A ⊂ (bootStep G r)^[k + 1] A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hk (Finset.card_lt_card hssub))

lemma iterate_fixed_from (r : ℕ) (A : Finset V) {j : ℕ}
    (hfix : (bootStep G r)^[j + 1] A = (bootStep G r)^[j] A) :
    ∀ m ≥ j, (bootStep G r)^[m + 1] A = (bootStep G r)^[m] A := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hfix
  | succ d ih =>
    have hm' : j ≤ j + d := Nat.le_add_right j d
    have hprev := ih hm'
    have h1 : (bootStep G r)^[j + (d + 1) + 1] A = bootStep G r ((bootStep G r)^[j + d + 1] A) := by
      have : j + (d + 1) + 1 = (j + d + 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
    have h2 : (bootStep G r)^[j + (d + 1)] A = bootStep G r ((bootStep G r)^[j + d] A) := by
      have : j + (d + 1) = (j + d) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
    rw [h1, hprev, ← h2]

theorem bootClosure_isBootClosed (r : ℕ) (A : Finset V) :
    IsBootClosed G r (bootClosure G r A) := by
  unfold IsBootClosed bootClosure
  by_cases hex : ∃ j < Fintype.card V, (bootStep G r)^[j + 1] A = (bootStep G r)^[j] A
  · rcases hex with ⟨j, hj, hfix⟩
    have := iterate_fixed_from G r A hfix (Fintype.card V) (le_of_lt hj)
    simpa [Function.iterate_succ_apply'] using this
  · have hex' : ∀ j < Fintype.card V, (bootStep G r)^[j + 1] A ≠ (bootStep G r)^[j] A :=
      fun j hj h => hex ⟨j, hj, h⟩
    have hcard : Fintype.card V ≤ ((bootStep G r)^[Fintype.card V] A).card :=
      card_ge_of_strict_growth G r A (Fintype.card V) hex'
    have huniv : (bootStep G r)^[Fintype.card V] A = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    rw [huniv]
    exact Finset.eq_univ_of_forall (fun v => subset_bootStep G r Finset.univ (Finset.mem_univ v))

theorem bootClosure_minimal (r : ℕ) {A C : Finset V}
    (hAC : A ⊆ C) (hC : IsBootClosed G r C) :
    bootClosure G r A ⊆ C := by
  unfold bootClosure
  suffices ∀ k : ℕ, (bootStep G r)^[k] A ⊆ C from this (Fintype.card V)
  intro k
  induction k with
  | zero => exact hAC
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      bootStep G r ((bootStep G r)^[k] A) ⊆ bootStep G r C := bootStep_mono G r ih
      _ = C := hC

/-- Universal If-And-Only-If Obstruction Theorem for `r`-neighbor bootstrap percolation. -/
theorem bootClosure_eq_univ_iff_no_obstruction (r : ℕ) (A : Finset V) :
    bootClosure G r A = Finset.univ ↔
      ¬ ∃ S : Finset V, S.Nonempty ∧ Disjoint S A ∧
        ∀ u ∈ S, (G.neighborFinset u \ S).card < r := by
  constructor
  · rintro hcl ⟨S, ⟨u₀, hu₀⟩, hdisj, hobs⟩
    let C : Finset V := Finset.univ \ S
    have hAC : A ⊆ C := by
      intro a ha
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ a, Finset.disjoint_right.mp hdisj ha⟩
    have hClosed : IsBootClosed G r C := by
      rw [isBootClosed_iff]
      intro v hvC
      have hvS : v ∈ S := by
        by_contra hnotS
        exact hvC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnotS⟩)
      have heq : G.neighborFinset v ∩ C = G.neighborFinset v \ S := by
        ext w
        simp only [C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [heq]
      exact hobs v hvS
    have hsub : Finset.univ ⊆ C := by
      rw [← hcl]
      exact bootClosure_minimal G r hAC hClosed
    have : u₀ ∈ C := hsub (Finset.mem_univ u₀)
    exact (Finset.mem_sdiff.mp this).2 hu₀
  · intro hno
    by_contra hne
    let C := bootClosure G r A
    let S := Finset.univ \ C
    have hS_nonempty : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hS_empty
      exact hne (Finset.Subset.antisymm (Finset.subset_univ C) hS_empty)
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro u huS huA
      exact (Finset.mem_sdiff.mp huS).2 (subset_bootClosure G r A huA)
    have hobs : ∀ u ∈ S, (G.neighborFinset u \ S).card < r := by
      have hC := (isBootClosed_iff G r C).mp (bootClosure_isBootClosed G r A)
      intro u huS
      have huC : u ∉ C := (Finset.mem_sdiff.mp huS).2
      have heq : G.neighborFinset u \ S = G.neighborFinset u ∩ C := by
        ext w
        simp only [S, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and, not_not]
      rw [heq]
      exact hC u huC
    exact hno ⟨S, hS_nonempty, hdisj, hobs⟩

/-- Neighbor partition identity inside vs. outside any subset `S`. -/
lemma degree_eq_inter_add_sdiff (S : Finset V) (u : V) :
    G.degree u = (G.neighborFinset u ∩ S).card + (G.neighborFinset u \ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]

/-- Every vertex in an unpercolated obstruction disjoint from `leafSet G r` (`r ≥ 1`) has
induced degree at least `G.degree u - (r - 1)` inside `S`, and in particular at least `1`. -/
lemma obstruction_induced_degree_ge {r : ℕ} (hr : 1 ≤ r) {S : Finset V}
    (hdisj : Disjoint S (leafSet G r))
    (hobs : ∀ u ∈ S, (G.neighborFinset u \ S).card < r)
    {u : V} (hu : u ∈ S) :
    G.degree u - (r - 1) ≤ (G.neighborFinset u ∩ S).card ∧
      1 ≤ (G.neighborFinset u ∩ S).card := by
  have hnotleaf : u ∉ leafSet G r := Finset.disjoint_left.mp hdisj hu
  simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotleaf
  have hout : (G.neighborFinset u \ S).card ≤ r - 1 := Nat.le_sub_one_of_lt (hobs u hu)
  have hpart := degree_eq_inter_add_sdiff G S u
  omega

/-- For 2-bootstrap percolation from leaves (`deg ≤ 1`), every nonempty obstruction `S`
has no isolated vertices and therefore satisfies `2 ≤ S.card`. -/
theorem obstruction_card_ge_two {S : Finset V} (hS : S.Nonempty)
    (hdisj : Disjoint S (leaves G))
    (hobs : ∀ u ∈ S, (G.neighborFinset u \ S).card < 2) :
    2 ≤ S.card := by
  rcases hS with ⟨u, hu⟩
  have h1 : 1 ≤ (G.neighborFinset u ∩ S).card :=
    (obstruction_induced_degree_ge G (by decide : 1 ≤ 2) hdisj hobs hu).2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1)
  have hw_adj : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
  have hwS : w ∈ S := (Finset.mem_inter.mp hw).2
  have hne : u ≠ w := G.ne_of_adj hw_adj
  have hpair : ({u, w} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({u, w} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ S.card := Finset.card_le_card hpair

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma walk_mem_support_of_mem_edges {x y : V} (p : G.Walk x y) :
    ∀ {e : Sym2 V}, e ∈ p.edges → ∀ z ∈ e, z ∈ p.support := by
  induction p with
  | nil =>
    intro e he
    simp at he
  | @cons a b c h q ih =>
    intro e he z hz
    simp only [Walk.edges_cons, List.mem_cons] at he
    simp only [Walk.support_cons, List.mem_cons]
    rcases he with rfl | heq
    · simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Walk.start_mem_support q)
    · exact Or.inr (ih heq z hz)

/-- Universal Acyclic Minimum-Degree Lemma: In a finite acyclic simple graph `G`, no nonempty
subset `S` can induce minimum degree `≥ 2` (`∀ u ∈ S, 2 ≤ |N_G(u) ∩ S|`). -/
theorem acyclic_no_min_induced_degree_two (hAcyc : G.IsAcyclic) :
    ¬ ∃ S : Finset V, S.Nonempty ∧ ∀ u ∈ S, 2 ≤ (G.neighborFinset u ∩ S).card := by
  rintro ⟨S, ⟨u₀, hu₀⟩, hdeg⟩
  have extend : ∀ (k : ℕ) {u v : V} (p : G.Walk u v),
      p.IsPath → 1 ≤ p.length → (∀ x ∈ p.support, x ∈ S) →
      k = Fintype.card V - p.length → False := by
    intro k
    induction k with
    | zero =>
      intro u v p hp _ _ hk
      have hnodup : p.support.Nodup := hp.support_nodup
      have hlen_le : p.support.length ≤ Fintype.card V := hnodup.length_le_card
      rw [Walk.length_support] at hlen_le
      omega
    | succ k ih =>
      intro u v p hp hplen hsupp hk
      cases p with
      | nil => simp at hplen
      | @cons _ w _ hadj p' =>
        have huS : u ∈ S := hsupp u (by simp)
        have hcard_erase : 1 ≤ ((G.neighborFinset u ∩ S).erase w).card := by
          have h2 := hdeg u huS
          have hsub_ins : G.neighborFinset u ∩ S ⊆ insert w ((G.neighborFinset u ∩ S).erase w) := by
            intro x hx
            by_cases hxw : x = w <;> simp [hx, hxw]
          have hge : (G.neighborFinset u ∩ S).card ≤ ((G.neighborFinset u ∩ S).erase w).card + 1 :=
            le_trans (Finset.card_le_card hsub_ins) (Finset.card_insert_le _ _)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcard_erase)
        have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
        have hz_inter : z ∈ G.neighborFinset u ∩ S := (Finset.mem_erase.mp hz).2
        have hzu_adj : G.Adj z u := ((G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz_inter).1).symm
        have hzS : z ∈ S := (Finset.mem_inter.mp hz_inter).2
        have hnodup_cons : (u :: p'.support).Nodup := by
          simpa [Walk.support_cons] using hp.support_nodup
        have hu_not_p' : u ∉ p'.support := (List.nodup_cons.mp hnodup_cons).1
        have hp'_path : p'.IsPath := Walk.IsPath.of_cons hp
        by_cases hz_mem : z ∈ p'.support
        · let q : G.Walk w z := p'.takeUntil z hz_mem
          have hq_path : q.IsPath := hp'_path.takeUntil hz_mem
          have hu_not_q : u ∉ q.support := fun huq =>
            hu_not_p' (Walk.support_takeUntil_subset_support p' hz_mem huq)
          let p_uz : G.Walk u z := Walk.cons hadj q
          have hp_uz_path : p_uz.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
            exact ⟨hu_not_q, hq_path.support_nodup⟩
          have hedge_not_mem : s(z, u) ∉ p_uz.edges := by
            simp only [p_uz, Walk.edges_cons, List.mem_cons, not_or]
            constructor
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact G.ne_of_adj hzu_adj h1
              · exact hzw h1
            · intro hmem_q
              have := walk_mem_support_of_mem_edges G q hmem_q u (Sym2.mem_mk_right z u)
              exact hu_not_q this
          have hcyc : (Walk.cons hzu_adj p_uz).IsCycle :=
            (Walk.cons_isCycle_iff p_uz hzu_adj).mpr ⟨hp_uz_path, hedge_not_mem⟩
          exact hAcyc (Walk.cons hzu_adj p_uz) hcyc
        · have hzu_ne : z ≠ u := G.ne_of_adj hzu_adj
          have hz_not_p : z ∉ (Walk.cons hadj p').support := by
            simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hzu_ne, hz_mem⟩
          let p_ext : G.Walk z v := Walk.cons hzu_adj (Walk.cons hadj p')
          have hp_ext_path : p_ext.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
            exact ⟨hz_not_p, hp.support_nodup⟩
          have hp_ext_supp : ∀ x ∈ p_ext.support, x ∈ S := by
            intro x hx
            simp only [p_ext, Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hzS
            · exact hsupp x (by simpa [Walk.support_cons] using hx')
          have hnodup : (Walk.cons hadj p').support.Nodup := hp.support_nodup
          have hlen_lt : p'.length + 1 < Fintype.card V := by
            have := hnodup.length_le_card
            rw [Walk.length_support, Walk.length_cons] at this
            omega
          have hk_next : k = Fintype.card V - p_ext.length := by
            simp only [Walk.length_cons] at hk
            simp only [p_ext, Walk.length_cons]
            omega
          exact ih p_ext hp_ext_path (by simp [p_ext]) hp_ext_supp hk_next
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hdeg u₀ hu₀))
  have hadj₀ : G.Adj u₀ u₁ := (G.mem_neighborFinset u₀ u₁).mp (Finset.mem_inter.mp hu₁).1
  have hu₁S : u₁ ∈ S := (Finset.mem_inter.mp hu₁).2
  let p₀ : G.Walk u₀ u₁ := Walk.cons hadj₀ Walk.nil
  have hp₀_path : p₀.IsPath := by
    rw [Walk.isPath_def]
    simp [p₀, G.ne_of_adj hadj₀]
  have hp₀_supp : ∀ x ∈ p₀.support, x ∈ S := by
    intro x hx
    simp only [p₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  exact extend (Fintype.card V - p₀.length) p₀ hp₀_path (by simp [p₀]) hp₀_supp rfl

/-- Universal Forest Percolation Theorem: For any `r ≥ 1`, every finite acyclic simple graph
with no vertex of degree exactly `r` `r`-bootstrap percolates completely from `{v | deg(v) < r}`. -/
theorem acyclic_leafSet_percolates_of_no_degree_eq {r : ℕ} (hr : 1 ≤ r)
    (hAcyc : G.IsAcyclic) (hnodeg : ∀ v : V, G.degree v ≠ r) :
    bootClosure G r (leafSet G r) = Finset.univ := by
  rw [bootClosure_eq_univ_iff_no_obstruction]
  rintro ⟨S, hS, hdisj, hobs⟩
  refine acyclic_no_min_induced_degree_two G hAcyc ⟨S, hS, ?_⟩
  intro u hu
  have hnotleaf : u ∉ leafSet G r := Finset.disjoint_left.mp hdisj hu
  simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotleaf
  have hgt : r + 1 ≤ G.degree u := by
    have hne := hnodeg u
    omega
  have hind := (obstruction_induced_degree_ge G hr hdisj hobs hu).1
  omega

/-- Series-Reduced Tree Leaf Percolation Theorem (`r = 2`, OEIS A000014 ⊆ `OEIS-02122-A33D2E-1`):
Every finite tree `G` (`G.IsTree`) with no degree-2 vertex (`∀ v, G.degree v ≠ 2`)
2-bootstrap percolates completely from its leaves alone (`leaves G = {v | deg(v) ≤ 1}`). -/
theorem tree_leaves_2percolate_of_no_degree_two
    (hTree : G.IsTree) (hno2 : ∀ v : V, G.degree v ≠ 2) :
    bootClosure G 2 (leaves G) = Finset.univ :=
  acyclic_leafSet_percolates_of_no_degree_eq G (by decide : 1 ≤ 2) hTree.isAcyclic hno2

end GeneralGraph

/-- Path graph `P_4` on `Fin 4`: edges `{0,1}`, `{1,2}`, `{2,3}`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel path4Graph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

/-- Sharpness witness (`n = 4`): `P_4` (which has two internal vertices `1, 2` of degree `2`)
does NOT 2-bootstrap percolate from its leaves `{0, 3}`, witnessing `a(4) = 1 < 2 = A000055(4)`. -/
theorem p4_leaves_do_not_2percolate :
    bootClosure path4Graph 2 (leaves path4Graph) ≠ Finset.univ := by
  rw [ne_eq, bootClosure_eq_univ_iff_no_obstruction]
  intro hno
  exact hno ⟨({1, 2} : Finset (Fin 4)), ⟨1, by decide⟩, by decide, by decide⟩

end AlpLab.BootstrapPercolation

end
