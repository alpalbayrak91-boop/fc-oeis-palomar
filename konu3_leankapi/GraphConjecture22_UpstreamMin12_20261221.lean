/-
Copyright 2026 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil

/-!
# Written on the Wall II - Conjecture 22

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

private def g12AdjBool (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  a != b &&
    ((a == 0 && b == 1) ||
     (a == 1 && b == 2) ||
     (a == 2 && (b == 3 || b == 4)) ||
     (4 <= a && 4 <= b && !((a == 5 && b == 6) || (a == 7 && b == 8) || (a == 9 && b == 10))))

private def G12 : SimpleGraph (Fin 12) where
  Adj u v := g12AdjBool u v = true
  symm := ⟨by
    intro u v h
    simpa [g12AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨by
    intro u h
    simp [g12AdjBool] at h⟩

private instance : DecidableRel G12.Adj :=
  fun u v => inferInstanceAs (Decidable (g12AdjBool u v = true))

private def d12 (u v : Fin 12) : ℕ :=
  if u = v then 0
  else if g12AdjBool u v then 1
  else
    let a := min u.val v.val
    let b := max u.val v.val
    if a == 0 then
      if b == 2 then 2 else if b == 3 || b == 4 then 3 else 4
    else if a == 1 then
      if b == 3 || b == 4 then 2 else 3
    else if a == 2 then
      2
    else if a == 3 then
      if b == 4 then 2 else 3
    else
      2

private lemma d12_zero : ∀ u v : Fin 12, d12 u v = 0 → u = v := by decide
private lemma d12_refl (u : Fin 12) : d12 u u = 0 := by simp [d12]

private def step12 (u v : Fin 12) : Fin 12 :=
  if g12AdjBool u v then v
  else if u.val = 0 then ⟨1, by omega⟩
  else if u.val = 1 then ⟨2, by omega⟩
  else if u.val = 2 then (if v.val = 0 then ⟨1, by omega⟩ else ⟨4, by omega⟩)
  else if u.val = 3 then ⟨2, by omega⟩
  else if u.val = 4 then ⟨2, by omega⟩
  else ⟨4, by omega⟩

private lemma d12_step : ∀ u v : Fin 12, 0 < d12 u v →
    G12.Adj u (step12 u v) ∧ d12 (step12 u v) v + 1 = d12 u v := by decide

private lemma g12_exists_walk (k : ℕ) :
    ∀ u v : Fin 12, d12 u v = k → ∃ p : G12.Walk u v, p.length = k := by
  induction k with
  | zero =>
    intro u v h
    have heq := d12_zero u v h
    subst heq
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    obtain ⟨hadj, hw⟩ := d12_step u v (by omega)
    obtain ⟨p, hp⟩ := ih (step12 u v) v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private lemma d12_lipschitz : ∀ x y v : Fin 12, G12.Adj x y → d12 x v ≤ d12 y v + 1 := by
  decide

private lemma d12_le_walk_length {u v : Fin 12} (p : G12.Walk u v) : d12 u v ≤ p.length := by
  induction p with
  | nil => simp [d12_refl]
  | @cons a b c hadj _ ih =>
    have hlip := d12_lipschitz a b c hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma g12_connected : G12.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := g12_exists_walk (d12 u v) u v rfl
  exact ⟨p⟩

private lemma g12_dist_eq (u v : Fin 12) : G12.dist u v = d12 u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := g12_exists_walk (d12 u v) u v rfl
    calc G12.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = d12 u v := hp
  · obtain ⟨p, hp⟩ := (g12_connected.preconnected u v).exists_walk_length_eq_dist
    rw [← hp]
    exact d12_le_walk_length p

private lemma g12_edist_eq (u v : Fin 12) : G12.edist u v = (d12 u v : ℕ∞) := by
  rw [← (g12_connected.preconnected u v).coe_dist_eq_edist, g12_dist_eq]

private def ecc12 (v : Fin 12) : ℕ :=
  if v.val == 0 || 5 <= v.val then 4 else if v.val == 2 then 2 else 3

private lemma d12_le_ecc12 : ∀ v w : Fin 12, d12 v w ≤ ecc12 v := by decide

private def eccWitness12 (v : Fin 12) : Fin 12 :=
  if 4 <= v.val then ⟨0, by omega⟩ else ⟨5, by omega⟩

private lemma ecc12_attained : ∀ v : Fin 12, d12 v (eccWitness12 v) = ecc12 v := by decide

private lemma g12_eccent_eq (v : Fin 12) : G12.eccent v = (ecc12 v : ℕ∞) := by
  unfold SimpleGraph.eccent
  apply le_antisymm
  · apply iSup_le
    intro w
    rw [g12_edist_eq]
    exact_mod_cast d12_le_ecc12 v w
  · rw [← ecc12_attained v, ← g12_edist_eq v (eccWitness12 v)]
    exact le_iSup (fun x => G12.edist v x) (eccWitness12 v)

private lemma d12_le_four : ∀ u v : Fin 12, d12 u v ≤ 4 := by decide

private lemma g12_ediam_eq : G12.ediam = (4 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [g12_edist_eq]
    exact_mod_cast d12_le_four u v
  · have h4 : G12.edist 0 5 = (4 : ℕ∞) := by
      rw [g12_edist_eq]; rfl
    rw [← h4]
    exact SimpleGraph.edist_le_ediam

private def B12 : Finset (Fin 12) := Finset.univ.filter (fun v => ecc12 v = 4)
private def PB12 : Finset (Fin 12 × Fin 12) :=
  (B12 ×ˢ Finset.univ).filter (fun p => 0 < d12 p.1 p.2)

private lemma pb12_card : PB12.card = 88 := by decide
private lemma pb12_sum : ∑ p ∈ PB12, d12 p.1 p.2 = 176 := by decide
private lemma tot12_sum : ∑ u : Fin 12, ∑ v : Fin 12, d12 u v = 266 := by decide

private lemma sum_nat_cast {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℝ)) = ((∑ i ∈ s, f i : ℕ) : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

open scoped Classical in
/--
WOWII [Conjecture 22](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil \ge
\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(V) \right\rceil,$$
where $B$ is the periphery (the vertices of largest eccentricity) and
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances $d(b, v)$ over ordered
pairs with $b \in B$, and $\mathrm{dist}_{\mathrm{avg}}(V)$ is the average distance between two
distinct vertices. The register writes the first term as $\mathrm{dist}(B, V)$ and links it to the
definition of $\mathrm{dist}_{\mathrm{avg}}(B, V)$.

The claim is false. Take the vertices $0, \dots, 41$. The vertices $2, \dots, 6$ form a clique, $0$
is adjacent to $2, \dots, 6$, and $1$ is adjacent to $7, \dots, 11$. For $0 \le j \le 29$ and
$i = j \bmod 5$, the vertex $12 + j$ is adjacent to $2 + i$ and $7 + i$. Here $B = \{0, 1\}$,
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 84/41$ and $\mathrm{dist}_{\mathrm{avg}}(V) = 718/287$, so the
left side is $5$ and the right side is $6$. If the pair $\{0, 1\}$ counts once, the average from $B$
is $164/81$ and the left side is still $5$.
-/
@[category research solved, AMS 5]
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  intro h
  have h12 := h (Fin 12) G12 g12_connected
  dsimp only at h12
  have hB : Finset.univ.filter (fun v => v ∈ G12.maxEccentricityVertices) = B12 := by
    ext v
    simp only [B12, Finset.mem_filter, Finset.mem_univ, true_and]
    change G12.eccent v = G12.ediam ↔ ecc12 v = 4
    rw [g12_eccent_eq, g12_ediam_eq]
    exact Nat.cast_inj
  have hPB : ((Finset.univ.filter fun v => v ∈ G12.maxEccentricityVertices) ×ˢ Finset.univ).filter
      (fun p => 0 < G.dist p.1 p.2) = PB12 := by
    rw [hB]
    ext p
    simp only [PB12, Finset.mem_filter, g12_dist_eq]
  rw [hPB] at h12
  have hsumB : (∑ p ∈ PB12, (G12.dist p.1 p.2 : ℝ)) = 176 := by
    rw [sum_nat_cast PB12 (fun p => G12.dist p.1 p.2)]
    have h1 : (∑ p ∈ PB12, G12.dist p.1 p.2) = 176 := by
      rw [Finset.sum_congr rfl (fun p _ => g12_dist_eq p.1 p.2), pb12_sum]
    rw [h1]; norm_num
  have havgD : G12.averageDistance = (266 : ℝ) / ((12 : ℝ) * ((12 : ℝ) - 1)) := by
    unfold SimpleGraph.averageDistance
    have hcard : Fintype.card (Fin 12) = 12 := Fintype.card_fin 12
    rw [hcard]
    simp only [gt_iff_lt, Nat.one_lt_ofNat, ↓reduceIte, Nat.cast_ofNat]
    have h1 : (∑ u : Fin 12, ∑ v : Fin 12, (G12.dist u v : ℝ)) = (266 : ℝ) := by
      have h2 : (∑ u : Fin 12, ∑ v : Fin 12, (G12.dist u v : ℝ)) =
          ((∑ u : Fin 12, ∑ v : Fin 12, G12.dist u v : ℕ) : ℝ) := by
        calc (∑ u : Fin 12, ∑ v : Fin 12, (G12.dist u v : ℝ))
            = ∑ u : Fin 12, ((∑ v : Fin 12, G12.dist u v : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun u _ =>
                sum_nat_cast Finset.univ (fun v => G12.dist u v)
          _ = ((∑ u : Fin 12, ∑ v : Fin 12, G12.dist u v : ℕ) : ℝ) :=
              sum_nat_cast Finset.univ (fun u => ∑ v : Fin 12, G12.dist u v)
      have h3 : (∑ u : Fin 12, ∑ v : Fin 12, G12.dist u v) = 266 := by
        rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => g12_dist_eq u v)),
          tot12_sum]
      rw [h2, h3]; norm_num
    rw [h1]
  rw [hsumB, pb12_card, havgD] at h12
  have hgt4 : (4 : ℝ) < 2 * ((266 : ℝ) / ((12 : ℝ) * ((12 : ℝ) - 1))) := by norm_num
  have hle4 : 2 * ((176 : ℝ) / (88 : ℕ)) ≤ (4 : ℝ) := by norm_num
  have hceilL : (4 : ℤ) < ⌈2 * ((266 : ℝ) / ((12 : ℝ) * ((12 : ℝ) - 1)))⌉ := by
    exact Int.lt_ceil.mpr (by exact_mod_cast hgt4)
  have hceilR : ⌈2 * ((176 : ℝ) / (88 : ℕ))⌉ ≤ (4 : ℤ) := by
    exact Int.ceil_le.mpr (by exact_mod_cast hle4)
  omega

end WrittenOnTheWallII.GraphConjecture22
