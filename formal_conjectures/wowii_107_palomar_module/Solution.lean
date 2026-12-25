module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Written on the Wall II - Conjecture 107 (Complete Counterexample Proof)

*What IS proved:*
The negation of WOWII Conjecture 107 (`WrittenOnTheWallII.GraphConjecture107.conjecture107`),
showing that the 10-vertex, 15-edge connected graph `G107` on `Fin 10` satisfies:
1. `G107.Connected` and `G107.dist u v = d107 u v` for all `u, v : Fin 10`.
2. `G107.ediam = 3` and `G107.maxEccentricityVertices = {0, 1, 2, 3, 4, 5, 7, 8}`.
3. `|PB| = 72`, `∑ p ∈ PB, d107 p.1 p.2 = 144`, so `avgB = 2` and `⌈avgB / 2⌉ = 1`.
4. `G107.distEven v = 5` for every `v : Fin 10`, hence
   `Finset.univ.sup (fun v => G107.distEven v) = 5`.
5. `6 ≤ G107.indepNum` via the independent set `{0, 1, 2, 3, 4, 5}`.
6. Contradiction `6 ≤ 5 * 1 = 5`.
Zero `sorry`, zero `native_decide`, standard axioms only.

*What is NOT proved:*
Minimality of `n = 10` among all counterexamples, or classification of all counterexamples.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

private def g107AdjBool (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 6) || (a == 1 && b == 6) ||
  (2 <= a && a <= 4 && 7 <= b && b <= 9) ||
  (a == 5 && b == 9) ||
  (a == 6 && 7 <= b && b <= 9)

private def G107 : SimpleGraph (Fin 10) where
  Adj u v := g107AdjBool u v = true
  symm := ⟨by
    intro u v h
    simpa [g107AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨by
    intro u h
    simp only [g107AdjBool, min_self, max_self, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    omega⟩

private instance : DecidableRel G107.Adj :=
  fun u v => inferInstanceAs (Decidable (g107AdjBool u v = true))

private def d107Row : Fin 10 → List ℕ
  | 0 => [0, 2, 3, 3, 3, 3, 1, 2, 2, 2]
  | 1 => [2, 0, 3, 3, 3, 3, 1, 2, 2, 2]
  | 2 => [3, 3, 0, 2, 2, 2, 2, 1, 1, 1]
  | 3 => [3, 3, 2, 0, 2, 2, 2, 1, 1, 1]
  | 4 => [3, 3, 2, 2, 0, 2, 2, 1, 1, 1]
  | 5 => [3, 3, 2, 2, 2, 0, 2, 3, 3, 1]
  | 6 => [1, 1, 2, 2, 2, 2, 0, 1, 1, 1]
  | 7 => [2, 2, 1, 1, 1, 3, 1, 0, 2, 2]
  | 8 => [2, 2, 1, 1, 1, 3, 1, 2, 0, 2]
  | 9 => [2, 2, 1, 1, 1, 1, 1, 2, 2, 0]

private def d107 (u v : Fin 10) : ℕ := (d107Row u).getD v.val 0

private lemma d107_zero : ∀ u v : Fin 10, d107 u v = 0 → u = v := by decide
private lemma d107_refl : ∀ u : Fin 10, d107 u u = 0 := by decide
private lemma d107_lipschitz : ∀ x y v : Fin 10, G107.Adj x y → d107 x v ≤ d107 y v + 1 := by
  decide
private lemma d107_step : ∀ u v : Fin 10, 0 < d107 u v →
    ∃ w : Fin 10, G107.Adj u w ∧ d107 w v + 1 = d107 u v := by decide

private lemma g107_exists_walk (k : ℕ) :
    ∀ u v : Fin 10, d107 u v = k → ∃ p : G107.Walk u v, p.length = k := by
  induction k with
  | zero =>
    intro u v h
    have heq := d107_zero u v h
    subst heq
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    obtain ⟨w, hadj, hw⟩ := d107_step u v (by omega)
    obtain ⟨p, hp⟩ := ih w v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private lemma d107_le_walk_length {u v : Fin 10} (p : G107.Walk u v) : d107 u v ≤ p.length := by
  induction p with
  | nil => simp [d107_refl]
  | @cons a b c hadj q ih =>
    have hlip := d107_lipschitz a b c hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma g107_connected : G107.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := g107_exists_walk (d107 u v) u v rfl
  exact ⟨p⟩

private lemma g107_dist_eq (u v : Fin 10) : G107.dist u v = d107 u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := g107_exists_walk (d107 u v) u v rfl
    calc G107.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = d107 u v := hp
  · obtain ⟨p, hp⟩ := (g107_connected.preconnected u v).exists_walk_length_eq_dist
    rw [← hp]
    exact d107_le_walk_length p

private lemma g107_edist_eq (u v : Fin 10) : G107.edist u v = (d107 u v : ℕ∞) := by
  rw [← (g107_connected.preconnected u v).coe_dist_eq_edist, g107_dist_eq]

private def ecc107 (v : Fin 10) : ℕ := if v.val == 6 || v.val == 9 then 2 else 3

private lemma d107_le_ecc107 : ∀ v w : Fin 10, d107 v w ≤ ecc107 v := by decide
private lemma ecc107_attained : ∀ v : Fin 10, ∃ w : Fin 10, d107 v w = ecc107 v := by decide

private lemma g107_eccent_eq (v : Fin 10) : G107.eccent v = (ecc107 v : ℕ∞) := by
  unfold SimpleGraph.eccent
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [g107_edist_eq]
    exact_mod_cast d107_le_ecc107 v w
  · obtain ⟨w, hw⟩ := ecc107_attained v
    rw [← hw, ← g107_edist_eq v w]
    exact le_iSup (fun x => G107.edist v x) w

private lemma d107_le_three : ∀ u v : Fin 10, d107 u v ≤ 3 := by decide

private lemma g107_ediam_eq : G107.ediam = (3 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [g107_edist_eq]
    exact_mod_cast d107_le_three u v
  · have h3 : G107.edist 0 2 = (3 : ℕ∞) := by
      rw [g107_edist_eq]; rfl
    rw [← h3]
    exact SimpleGraph.edist_le_ediam

private def B107 : Finset (Fin 10) := Finset.univ.filter (fun v => ecc107 v = 3)
private def PB107 : Finset (Fin 10 × Fin 10) :=
  (B107 ×ˢ Finset.univ).filter (fun p => 0 < d107 p.1 p.2)

private lemma pb107_card : PB107.card = 72 := by decide
private lemma pb107_sum : ∑ p ∈ PB107, d107 p.1 p.2 = 144 := by decide

private lemma distEven107_le : ∀ v : Fin 10,
    (Finset.univ.filter (fun w : Fin 10 => d107 v w % 2 = 0)).card ≤ 5 := by decide

private lemma g107_distEven_le (v : Fin 10) : G107.distEven v ≤ 5 := by
  unfold SimpleGraph.distEven
  have heq : (Finset.univ.filter fun w => Even (G107.dist v w)) =
      (Finset.univ.filter fun w : Fin 10 => d107 v w % 2 = 0) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g107_dist_eq, Nat.even_iff]
  rw [heq]
  exact distEven107_le v

private def I107 : Finset (Fin 10) := Finset.univ.filter (fun v => v.val < 6)
private lemma i107_card : I107.card = 6 := by decide
private lemma i107_indep : G107.IsIndepSet (I107 : Set (Fin 10)) := by
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, I107, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  change g107AdjBool u v = true at hadj
  simp only [g107AdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
  omega

private lemma g107_indepNum_ge : 6 ≤ G107.indepNum := by
  calc 6 = I107.card := i107_card.symm
    _ ≤ G107.indepNum := i107_indep.card_le_indepNum

open scoped Classical in
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := by
  intro h
  have h107 := h (Fin 10) G107 g107_connected
  dsimp only at h107
  have hB : Finset.univ.filter (fun v => v ∈ G107.maxEccentricityVertices) = B107 := by
    ext v
    simp only [B107, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.maxEccentricityVertices, Set.mem_ofPred_eq,
      g107_eccent_eq, g107_ediam_eq]
    exact_mod_cast Iff.rfl
  have hPB : ((Finset.univ.filter fun v => v ∈ G107.maxEccentricityVertices) ×ˢ Finset.univ).filter
      (fun p => 0 < G107.dist p.1 p.2) = PB107 := by
    rw [hB]
    ext p
    simp only [PB107, Finset.mem_filter, g107_dist_eq]
  rw [hPB] at h107
  have hsumB : (∑ p ∈ PB107, (G107.dist p.1 p.2 : ℝ)) = 144 := by
    have hsum_cast : ∀ (s : Finset (Fin 10 × Fin 10)) (f : Fin 10 × Fin 10 → ℕ),
        (∑ p ∈ s, (f p : ℝ)) = ((∑ p ∈ s, f p : ℕ) : ℝ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have h1 : (∑ p ∈ PB107, (G107.dist p.1 p.2 : ℝ)) = ((∑ p ∈ PB107, d107 p.1 p.2 : ℕ) : ℝ) := by
      rw [← hsum_cast]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [g107_dist_eq]
    rw [h1, pb107_sum]; norm_num
  have hsup : Finset.univ.sup (fun v => G107.distEven v) ≤ 5 := by
    exact Finset.sup_le fun v _ => g107_distEven_le v
  rw [hsumB, pb107_card] at h107
  have hceil : ⌈((144 : ℝ) / (72 : ℕ)) / 2⌉ = (1 : ℤ) := by
    norm_num
  rw [hceil, mul_one] at h107
  have hind : (6 : ℤ) ≤ (G107.indepNum : ℤ) := by exact_mod_cast g107_indepNum_ge
  have hsupz : ((Finset.univ.sup (fun v => G107.distEven v) : ℕ) : ℤ) ≤ 5 := by exact_mod_cast hsup
  omega

end WrittenOnTheWallII.GraphConjecture107
