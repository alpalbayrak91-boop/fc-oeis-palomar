module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Written on the Wall II - Conjecture 22 (Complete Counterexample Proof)

*What IS proved:*
The negation of WOWII Conjecture 22 (`WrittenOnTheWallII.GraphConjecture22.conjecture22`),
showing that the 42-vertex, 80-edge connected graph `G22` on `Fin 42` satisfies:
1. `G22.Connected` and `G22.dist u v = d22 u v` for all `u, v : Fin 42`, proved via
   explicit step-down `step22` and 17-class quotient reduction (`cls22 : Fin 42 → Fin 17`).
2. `G22.ediam = 4` and `G22.maxEccentricityVertices = {0, 1}`.
3. `avgB = 168 / 82 = 84 / 41`, so `2 * avgB = 168 / 41 ≤ 5` and `⌈2 * avgB⌉ ≤ 5`.
4. `G22.averageDistance = 4308 / 1722 = 718 / 287`, so `2 * G22.averageDistance > 5`
   and `⌈2 * G22.averageDistance⌉ ≥ 6`.
Zero `sorry`, zero `native_decide`, standard axioms only.

*What is NOT proved:*
Minimality of `n = 42` among all counterexamples, or classification of all counterexamples.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

private def g22AdjBool (u v : Fin 42) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  a != b &&
    ((a == 0 && 2 <= b && b < 7) ||
     (a == 1 && 7 <= b && b < 12) ||
     (2 <= a && a < 7 && 2 <= b && b < 7) ||
     (2 <= a && a < 7 && 12 <= b && (b - 12) % 5 == a - 2) ||
     (7 <= a && a < 12 && 12 <= b && (b - 12) % 5 == a - 7))

private def G22 : SimpleGraph (Fin 42) where
  Adj u v := g22AdjBool u v = true
  symm := ⟨by
    intro u v h
    simpa [g22AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨by
    intro u h
    simp [g22AdjBool] at h⟩

private instance : DecidableRel G22.Adj :=
  fun u v => inferInstanceAs (Decidable (g22AdjBool u v = true))

private def d22Nat (u v : ℕ) : ℕ :=
  if u == v then 0
  else
    let a := min u v
    let b := max u v
    if a == 0 then
      if b == 1 then 4 else if b < 7 then 1 else if b < 12 then 3 else 2
    else if a == 1 then
      if b < 7 then 3 else if b < 12 then 1 else 2
    else if a < 7 then
      if b < 7 then 1
      else if b < 12 then (if a - 2 == b - 7 then 2 else 3)
      else (if (b - 12) % 5 == a - 2 then 1 else 2)
    else if a < 12 then
      if b < 12 then 2
      else (if (b - 12) % 5 == a - 7 then 1 else 3)
    else
      if (a - 12) % 5 == (b - 12) % 5 then 2 else 3

private def d22 (u v : Fin 42) : ℕ := d22Nat u.val v.val

private lemma d22_zero : ∀ u v : Fin 42, d22 u v = 0 → u = v := by decide
private lemma d22_refl (u : Fin 42) : d22 u u = 0 := by simp [d22, d22Nat]

private def step22 (u v : Fin 42) : Fin 42 :=
  if u.val = 0 then
    if v.val = 1 then ⟨2, by omega⟩
    else if v.val < 7 then v
    else if hv12 : v.val < 12 then ⟨2 + (v.val - 7), by omega⟩
    else ⟨2 + (v.val - 12) % 5, by omega⟩
  else if u.val = 1 then
    if v.val = 0 then ⟨7, by omega⟩
    else if hv7 : v.val < 7 then ⟨7 + (v.val - 2), by omega⟩
    else if v.val < 12 then v
    else ⟨7 + (v.val - 12) % 5, by omega⟩
  else if hu7 : u.val < 7 then
    if v.val = 0 then ⟨0, by omega⟩
    else if v.val = 1 then ⟨12 + (u.val - 2), by omega⟩
    else if v.val < 7 then v
    else if hv12 : v.val < 12 then
      if u.val - 2 = v.val - 7 then ⟨12 + (u.val - 2), by omega⟩
      else ⟨2 + (v.val - 7), by omega⟩
    else
      if (v.val - 12) % 5 = u.val - 2 then v
      else ⟨2 + (v.val - 12) % 5, by omega⟩
  else if hu12 : u.val < 12 then
    if v.val = 1 then ⟨1, by omega⟩
    else if v.val < 7 then ⟨12 + (u.val - 7), by omega⟩
    else if v.val < 12 then ⟨1, by omega⟩
    else
      if (v.val - 12) % 5 = u.val - 7 then v
      else ⟨1, by omega⟩
  else
    if v.val = 0 then ⟨2 + (u.val - 12) % 5, by omega⟩
    else if v.val = 1 then ⟨7 + (u.val - 12) % 5, by omega⟩
    else if v.val < 7 then ⟨2 + (u.val - 12) % 5, by omega⟩
    else if v.val < 12 then ⟨7 + (u.val - 12) % 5, by omega⟩
    else ⟨2 + (u.val - 12) % 5, by omega⟩

private lemma d22_step : ∀ u v : Fin 42, 0 < d22 u v →
    G22.Adj u (step22 u v) ∧ d22 (step22 u v) v + 1 = d22 u v := by decide

private lemma g22_exists_walk (k : ℕ) :
    ∀ u v : Fin 42, d22 u v = k → ∃ p : G22.Walk u v, p.length = k := by
  induction k with
  | zero =>
    intro u v h
    have heq := d22_zero u v h
    subst heq
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    obtain ⟨hadj, hw⟩ := d22_step u v (by omega)
    obtain ⟨p, hp⟩ := ih (step22 u v) v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private def cls22 (u : Fin 42) : Fin 17 :=
  if h : u.val < 12 then ⟨u.val, by omega⟩ else ⟨12 + (u.val - 12) % 5, by omega⟩

private def d22ClsNe (a b : Fin 17) : ℕ :=
  if a.val < 12 ∧ a = b then 0
  else if a = b then 2
  else d22Nat a.val b.val

private def adjCls22 (a b : Fin 17) : Bool :=
  g22AdjBool ⟨a.val, by omega⟩ ⟨b.val, by omega⟩

private lemma d22_eq_clsNe : ∀ u v : Fin 42, u ≠ v →
    d22 u v = d22ClsNe (cls22 u) (cls22 v) := by decide

private lemma g22_adj_cls : ∀ x y : Fin 42, G22.Adj x y →
    adjCls22 (cls22 x) (cls22 y) = true := by decide

private lemma d22_of_adj : ∀ x y : Fin 42, G22.Adj x y → d22 x y = 1 := by decide

private lemma d22ClsNe_lip : ∀ a b c : Fin 17, adjCls22 a b = true →
    d22ClsNe a c ≤ d22ClsNe b c + 1 := by decide

private lemma d22_lipschitz (x y v : Fin 42) (hadj : G22.Adj x y) : d22 x v ≤ d22 y v + 1 := by
  by_cases hxv : x = v
  · subst hxv; simp [d22_refl]
  · by_cases hyv : y = v
    · subst hyv
      rw [d22_of_adj x y hadj, d22_refl]
    · rw [d22_eq_clsNe x v hxv, d22_eq_clsNe y v hyv]
      exact d22ClsNe_lip (cls22 x) (cls22 y) (cls22 v) (g22_adj_cls x y hadj)

private lemma d22_le_walk_length {u v : Fin 42} (p : G22.Walk u v) : d22 u v ≤ p.length := by
  induction p with
  | nil => simp [d22_refl]
  | @cons a b c hadj q ih =>
    have hlip := d22_lipschitz a b c hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma g22_connected : G22.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := g22_exists_walk (d22 u v) u v rfl
  exact ⟨p⟩

private lemma g22_dist_eq (u v : Fin 42) : G22.dist u v = d22 u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := g22_exists_walk (d22 u v) u v rfl
    calc G22.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = d22 u v := hp
  · obtain ⟨p, hp⟩ := (g22_connected.preconnected u v).exists_walk_length_eq_dist
    rw [← hp]
    exact d22_le_walk_length p

private lemma g22_edist_eq (u v : Fin 42) : G22.edist u v = (d22 u v : ℕ∞) := by
  rw [← (g22_connected.preconnected u v).coe_dist_eq_edist, g22_dist_eq]

private def ecc22 (v : Fin 42) : ℕ := if v.val < 2 then 4 else 3

private lemma d22_le_ecc22 : ∀ v w : Fin 42, d22 v w ≤ ecc22 v := by decide

private def eccWitness (v : Fin 42) : Fin 42 :=
  if v.val == 0 then ⟨1, by omega⟩
  else if v.val == 1 then ⟨0, by omega⟩
  else if v.val < 7 then ⟨1, by omega⟩
  else if v.val < 12 then ⟨0, by omega⟩
  else if (v.val - 12) % 5 == 0 then ⟨13, by omega⟩
  else ⟨12, by omega⟩

private lemma ecc22_attained : ∀ v : Fin 42, d22 v (eccWitness v) = ecc22 v := by decide

private lemma g22_eccent_eq (v : Fin 42) : G22.eccent v = (ecc22 v : ℕ∞) := by
  unfold SimpleGraph.eccent
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [g22_edist_eq]
    exact_mod_cast d22_le_ecc22 v w
  · rw [← ecc22_attained v, ← g22_edist_eq v (eccWitness v)]
    exact le_iSup (fun x => G22.edist v x) (eccWitness v)

private lemma d22_le_four : ∀ u v : Fin 42, d22 u v ≤ 4 := by decide

private lemma g22_ediam_eq : G22.ediam = (4 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [g22_edist_eq]
    exact_mod_cast d22_le_four u v
  · have h4 : G22.edist 0 1 = (4 : ℕ∞) := by
      rw [g22_edist_eq]; rfl
    rw [← h4]
    exact SimpleGraph.edist_le_ediam

private def B22 : Finset (Fin 42) := {0, 1}
private def PB22 : Finset (Fin 42 × Fin 42) :=
  (B22 ×ˢ Finset.univ).filter (fun p => 0 < d22 p.1 p.2)

private lemma pb22_card : PB22.card = 82 := by decide
private lemma pb22_sum : ∑ p ∈ PB22, d22 p.1 p.2 = 168 := by decide
private lemma tot22_sum : ∑ u : Fin 42, ∑ v : Fin 42, d22 u v = 4308 := by decide

private lemma sum_nat_cast {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℝ)) = ((∑ i ∈ s, f i : ℕ) : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

open scoped Classical in
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  intro h
  have h22 := h (Fin 42) G22 g22_connected
  dsimp only at h22
  have hB : Finset.univ.filter (fun v => v ∈ G22.maxEccentricityVertices) = B22 := by
    ext v
    simp only [B22, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.maxEccentricityVertices, Set.mem_ofPred_eq,
      g22_eccent_eq, g22_ediam_eq, ecc22]
    constructor
    · intro heq
      have heq' : (if v.val < 2 then 4 else 3) = 4 := by exact_mod_cast heq
      have hlt : v.val < 2 := by
        by_contra hge
        simp [hge] at heq'
      have hcases : v.val = 0 ∨ v.val = 1 := by omega
      rcases hcases with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    · rintro (rfl | rfl) <;> norm_num
  have hPB : ((Finset.univ.filter fun v => v ∈ G22.maxEccentricityVertices) ×ˢ Finset.univ).filter
      (fun p => 0 < G22.dist p.1 p.2) = PB22 := by
    rw [hB]
    ext p
    simp only [PB22, Finset.mem_filter, g22_dist_eq]
  rw [hPB] at h22
  have hsumB : (∑ p ∈ PB22, (G22.dist p.1 p.2 : ℝ)) = 168 := by
    rw [sum_nat_cast PB22 (fun p => G22.dist p.1 p.2)]
    have h1 : (∑ p ∈ PB22, G22.dist p.1 p.2) = 168 := by
      rw [Finset.sum_congr rfl (fun p _ => g22_dist_eq p.1 p.2), pb22_sum]
    rw [h1]; norm_num
  have havgD : G22.averageDistance = (4308 : ℝ) / ((42 : ℝ) * ((42 : ℝ) - 1)) := by
    unfold SimpleGraph.averageDistance
    have hcard : Fintype.card (Fin 42) = 42 := Fintype.card_fin 42
    rw [hcard]
    simp only [gt_iff_lt, Nat.one_lt_ofNat, ↓reduceIte, Nat.cast_ofNat]
    have h1 : (∑ u : Fin 42, ∑ v : Fin 42, (G22.dist u v : ℝ)) = (4308 : ℝ) := by
      have h2 : (∑ u : Fin 42, ∑ v : Fin 42, (G22.dist u v : ℝ)) =
          ((∑ u : Fin 42, ∑ v : Fin 42, G22.dist u v : ℕ) : ℝ) := by
        calc (∑ u : Fin 42, ∑ v : Fin 42, (G22.dist u v : ℝ))
            = ∑ u : Fin 42, ((∑ v : Fin 42, G22.dist u v : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun u _ =>
                sum_nat_cast Finset.univ (fun v => G22.dist u v)
          _ = ((∑ u : Fin 42, ∑ v : Fin 42, G22.dist u v : ℕ) : ℝ) :=
              sum_nat_cast Finset.univ (fun u => ∑ v : Fin 42, G22.dist u v)
      have h3 : (∑ u : Fin 42, ∑ v : Fin 42, G22.dist u v) = 4308 := by
        rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => g22_dist_eq u v)),
          tot22_sum]
      rw [h2, h3]; norm_num
    rw [h1]
  rw [hsumB, pb22_card, havgD] at h22
  have hgt5 : (5 : ℝ) < 2 * ((4308 : ℝ) / ((42 : ℝ) * ((42 : ℝ) - 1))) := by norm_num
  have hle5 : 2 * ((168 : ℝ) / (82 : ℕ)) ≤ (5 : ℝ) := by norm_num
  have hceilL : (5 : ℤ) < ⌈2 * ((4308 : ℝ) / ((42 : ℝ) * ((42 : ℝ) - 1)))⌉ := by
    exact Int.lt_ceil.mpr (by exact_mod_cast hgt5)
  have hceilR : ⌈2 * ((168 : ℝ) / (82 : ℕ))⌉ ≤ (5 : ℤ) := by
    exact Int.ceil_le.mpr (by exact_mod_cast hle5)
  omega

end WrittenOnTheWallII.GraphConjecture22
