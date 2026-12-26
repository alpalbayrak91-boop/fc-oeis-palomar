/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

CayleySumMultiLayerWalkBridge20261226.lean
AlpLab U206 (OT-HAVUZ-2612221942-7e57, Turn 6) — Pure-Init Lean 4 Unified Multi-Layer D5 & Lemma-A Walk Architecture:
1. Master Arbitrary-L Alternating-Walk Matching Theorem & Exact L = 4 Two-Way Structural Equivalence:
   - `active_involutive_mate_of_layer_family`: polymorphic arbitrary-L involutive 1-factor constructor over any active vertex subset `Act`,
   - `d5_four_regular_of_multi_layer_walks` (`B = empty` arbitrary-L `D_5` theorem) and `valid_b_support_of_multi_layer_walks` / `b_support_four_regular_of_multi_layer_walks` (`B != empty` arbitrary-L Lemma-A theorem),
   - `sub_d5_involutive_mate_iff_four_layer_walks`, `d5_involutive_mate_iff_four_layer_walks`, and `active_involutive_mate_iff_four_layer_walks`: exact two-way (`iff`) equivalence between 1-factors on `D_5` (or `A(B)`) and 4-layer decompositions `(P 0, P 1, P 2, P 3)` over any base generator `s0`.
2. General-K Alternating-Walk & Cross-Generator Bridge Engine (`walkLayerPred`) Unifying `4K2_M2`, `4DIVN_S5_ODD1_AND_ODD2`, and Non-Twin / 4-Defect `4K2_M4`:
   - `iterBaseGenWalk` and `walkLayerPred` (`K`-step `(M_g, M_{s0})` alternating walks on `Z_n` without `+m`-twin invariance),
   - `single_d4_walk_has_four_regular`, `two_disjoint_d4_walks_has_four_regular` (covering both same-fiber and non-twin cross-fiber 2-defect `4K2_M4` walks on `Z_{2m}` as well as `4DIVN_S5_ODD1_AND_ODD2` / `4K2_M2`),
   - `two_walks_and_two_bridges_four_defects_has_four_regular` (arbitrary `(K1, K2)` walk-plus-bridge engine for `4K2_M2` and `4DIVN_S5_ODD1_AND_ODD2`),
   - `four_disjoint_d4_walks_eight_defects_has_four_regular` (`L = 4` `8`-endpoint cascade engine for 4-defect `4K2_M4` on `Z_{2m}`),
   - Concrete unconditional infinite-family closures: `div4_half_period_evens_two_odds_has_four_regular` (`4DIVN_S5_ODD2` `r1 + r2 in {k, 3k}`), `div4_half_period_evens_antipodal_one_odd_has_four_regular` (`4DIVN_S5_ODD1` `[0, 2*r1, 2*r2, 2*k, o1]` with `r1 + r2 in {k, 3k}`), `mod4_2_m2_sporadic_n14_has_four_regular` (the sole non-`span4` orbit in `4K2_M2`), and `mod4_2_m4_m19_nontwin_cross_fiber_has_four_regular` (explicit non-twin cross-fiber `Z_38` `4K2_M4` closure).
3. `4K2_M3` Pure Lemma-A / `B`-Support Closures (Zero 6-to-5 Selection Claim):
   - `odd_order_m3_general_two_cosets_mod3_valid_b_support` and `mod4_2_m3_general_two_cosets_mod3_has_four_regular`: closes `[0, 2*d, 4*d, 2*r, 2*d + 2*r, 4*d + 2*r]` on `Z_{6d}` for EVERY odd `d = 2*q + 1 >= 3` and EVERY `1 <= r < d` (coprime or non-coprime `gcd(r, d)`) via `|B| = 1` (`B = {halfModOdd (3*d) (d + r)}`) and `L = 0` Lemma A,
   - `isolated_d5_no_d5_involutive_mate` and `isolated_d5_valid_b_support_hits_neighbor`: formalizes why doubling-invariant isolated-`D_5` orbits admit zero `D_5` 1-factors and require `|B| >= 1` in Lemma A,
   - `odd_order_m21_doubling_five_has_four_regular` and `mod4_2_m3_n42_doubling_six_has_four_regular`: closes the doubling-invariant `m = 21` (`n = 42`) non-`span4` orbit via `B = {11}`, `s0 = 16`, `L = 1`.
-/
module

@[expose] public section

namespace CayleySumMultiLayerWalkBridge

theorem if_true_eq {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

theorem if_false_eq {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  split
  · rename_i hpc; exact False.elim (hc hpc)
  · rfl

private theorem classical_ite_true {α : Sort _} (c : Prop) (hc : c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = t :=
  @if_true_eq α c (Classical.propDecidable c) hc t e

private theorem classical_ite_false {α : Sort _} (c : Prop) (hc : ¬ c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = e :=
  @if_false_eq α c (Classical.propDecidable c) hc t e

def CayleyPlusAdj (n : Nat) (S : List Nat) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ u ≠ v ∧ ((u + v) % n) ∈ S

def HasFourRegularWitness (n : Nat) (S : List Nat) : Prop :=
  ∃ (P : Nat → Prop) (H : Nat → Nat → Prop),
    (∃ u, P u) ∧
    (∀ u, P u → u < n) ∧
    (∀ u v, H u v → P u ∧ P v ∧ CayleyPlusAdj n S u v) ∧
    (∀ u v, H u v → H v u) ∧
    (∀ u, P u → ∃ v1 v2 v3 v4,
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      H u v1 ∧ H u v2 ∧ H u v3 ∧ H u v4 ∧
      (∀ w, H u w → w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4))

theorem add_mod_eq_iff (n u v s : Nat) (hu : u < n) (hv : v < n) (hs : s < n) :
    (u + v) % n = s ↔ (u + v = s ∨ u + v = s + n) := by
  by_cases hlt : u + v < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hge : u + v ≥ n := by omega
    have hsub : u + v - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]; omega

def modMate (n s u : Nat) : Nat :=
  if u ≤ s then s - u else s + n - u

theorem modMate_lt (n s u : Nat) (hu : u < n) (hs : s < n) :
    modMate n s u < n := by
  unfold modMate; split <;> omega

theorem modMate_sum (n s u : Nat) (hu : u < n) (hs : s < n) :
    (u + modMate n s u) % n = s := by
  have hm : modMate n s u < n := modMate_lt n s u hu hs
  rw [add_mod_eq_iff n u (modMate n s u) s hu hm hs]
  unfold modMate; split <;> omega

theorem eq_modMate_iff (n s u w : Nat) (hu : u < n) (hw : w < n) (hs : s < n) :
    (u + w) % n = s ↔ w = modMate n s u := by
  rw [add_mod_eq_iff n u w s hu hw hs]
  unfold modMate; split <;> omega

theorem modMate_ne_of_ne (n s1 s2 u : Nat) (hu : u < n) (hs1 : s1 < n) (hs2 : s2 < n)
    (hne : s1 ≠ s2) :
    modMate n s1 u ≠ modMate n s2 u := by
  unfold modMate; split <;> split <;> omega

theorem modMate_invol (n s u : Nat) (hu : u < n) (_hs : s < n) :
    modMate n s (modMate n s u) = u := by
  unfold modMate; split <;> split <;> omega

theorem modMate_eq_self_iff (n s u : Nat) (hu : u < n) (hs : s < n) :
    modMate n s u = u ↔ (2 * u) % n = s := by
  have h := eq_modMate_iff n s u u hu hu hs
  have h2u : u + u = 2 * u := by omega
  rw [h2u] at h
  exact ⟨fun h1 => h.mpr h1.symm, fun h2 => (h.mp h2).symm⟩

def isSelfLoopVertex (n : Nat) (S : List Nat) (u : Nat) : Prop :=
  u < n ∧ (2 * u) % n ∈ S

def isDeg5Vertex (n : Nat) (S : List Nat) (u : Nat) : Prop :=
  u < n ∧ ¬ isSelfLoopVertex n S u

def activeDeg5 (n : Nat) (S : List Nat) (B : Nat → Prop) (u : Nat) : Prop :=
  isDeg5Vertex n S u ∧ ¬ B u ∧ ∀ v, B v → ¬ CayleyPlusAdj n S u v

def IsValidBSupport (n : Nat) (S : List Nat) (B : Nat → Prop) : Prop :=
  (∀ u, B u → u < n) ∧
  (∃ u0, u0 < n ∧ ¬ B u0) ∧
  (∀ u, isSelfLoopVertex n S u → ¬ B u → ∀ v, B v → ¬ CayleyPlusAdj n S u v) ∧
  (∀ u, isDeg5Vertex n S u → ¬ B u →
    ∀ v1 v2, B v1 → B v2 →
      CayleyPlusAdj n S u v1 → CayleyPlusAdj n S u v2 → v1 = v2) ∧
  (∃ (M : Nat → Nat → Prop),
    (∀ u v, M u v → activeDeg5 n S B u ∧ activeDeg5 n S B v ∧ CayleyPlusAdj n S u v) ∧
    (∀ u v, M u v → M v u) ∧
    (∀ u, activeDeg5 n S B u → ∃ w, M u w ∧ ∀ w', M u w' → w' = w))

theorem HasFourRegularWitness_mono {n : Nat} {S S' : List Nat}
    (hsub : ∀ s, s ∈ S → s ∈ S')
    (hw : HasFourRegularWitness n S) :
    HasFourRegularWitness n S' := by
  rcases hw with ⟨P, H, hne, hlt, hHsub, hsym, hdeg⟩
  refine ⟨P, H, hne, hlt, ?_, hsym, hdeg⟩
  intro u v huv
  rcases hHsub u v huv with ⟨hpu, hpv, hu, hv, hne_uv, hmem⟩
  exact ⟨hpu, hpv, hu, hv, hne_uv, hsub _ hmem⟩

theorem even_dilation_even_coset_lift
    (m : Nat) (T : List Nat)
    (hwit : HasFourRegularWitness m T) :
    HasFourRegularWitness (2 * m) (T.map (fun t => 2 * t)) := by
  rcases hwit with ⟨P, H, ⟨u0, hu0⟩, hPlt, hHsub, hHsymm, hHdeg⟩
  let P2 : Nat → Prop := fun x => x % 2 = 0 ∧ P (x / 2)
  let H2 : Nat → Nat → Prop := fun x y => x % 2 = 0 ∧ y % 2 = 0 ∧ H (x / 2) (y / 2)
  have hP2_u0 : P2 (2 * u0) := by
    dsimp [P2]; refine ⟨by omega, ?_⟩
    simpa [show 2 * u0 / 2 = u0 by omega] using hu0
  refine ⟨P2, H2, ⟨2 * u0, hP2_u0⟩, ?_, ?_, ?_, ?_⟩
  · intro x ⟨_, hPx⟩
    have := hPlt (x / 2) hPx; omega
  · intro x y ⟨hxe, hye, hHxy⟩
    rcases hHsub (x / 2) (y / 2) hHxy with ⟨hPx, hPy, _, _, _, hmem⟩
    refine ⟨⟨hxe, hPx⟩, ⟨hye, hPy⟩, by omega, by omega, by omega, ?_⟩
    rw [show x + y = 2 * (x / 2 + y / 2) by omega, Nat.mul_mod_mul_left]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro x y ⟨hxe, hye, hHxy⟩
    exact ⟨hye, hxe, hHsymm (x / 2) (y / 2) hHxy⟩
  · intro x ⟨hxe, hPx⟩
    rcases hHdeg (x / 2) hPx with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34,
      hv1, hv2, hv3, hv4, huniq⟩
    refine ⟨2 * v1, 2 * v2, 2 * v3, 2 * v4,
      by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [H2]; refine ⟨hxe, by omega, ?_⟩; simpa [show 2 * v1 / 2 = v1 by omega] using hv1
    · dsimp [H2]; refine ⟨hxe, by omega, ?_⟩; simpa [show 2 * v2 / 2 = v2 by omega] using hv2
    · dsimp [H2]; refine ⟨hxe, by omega, ?_⟩; simpa [show 2 * v3 / 2 = v3 by omega] using hv3
    · dsimp [H2]; refine ⟨hxe, by omega, ?_⟩; simpa [show 2 * v4 / 2 = v4 by omega] using hv4
    · intro w ⟨_, hwe, hHxw⟩
      rcases huniq (w / 2) hHxw with h1 | h2 | h3 | h4
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem five_drop_one_witness
    {H_u : Nat → Prop} {m1 m2 m3 m4 m5 : Nat}
    (hd12 : m1 ≠ m2) (hd13 : m1 ≠ m3) (hd14 : m1 ≠ m4) (hd15 : m1 ≠ m5)
    (hd23 : m2 ≠ m3) (hd24 : m2 ≠ m4) (hd25 : m2 ≠ m5)
    (hd34 : m3 ≠ m4) (hd35 : m3 ≠ m5) (hd45 : m4 ≠ m5)
    (hiff : ∀ w, H_u w ↔
      (w = m1 ∧ H_u m1) ∨ (w = m2 ∧ H_u m2) ∨ (w = m3 ∧ H_u m3) ∨
      (w = m4 ∧ H_u m4) ∨ (w = m5 ∧ H_u m5))
    (hexact :
      (¬ H_u m1 ∧ H_u m2 ∧ H_u m3 ∧ H_u m4 ∧ H_u m5) ∨
      (H_u m1 ∧ ¬ H_u m2 ∧ H_u m3 ∧ H_u m4 ∧ H_u m5) ∨
      (H_u m1 ∧ H_u m2 ∧ ¬ H_u m3 ∧ H_u m4 ∧ H_u m5) ∨
      (H_u m1 ∧ H_u m2 ∧ H_u m3 ∧ ¬ H_u m4 ∧ H_u m5) ∨
      (H_u m1 ∧ H_u m2 ∧ H_u m3 ∧ H_u m4 ∧ ¬ H_u m5)) :
    ∃ v1 v2 v3 v4,
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      H_u v1 ∧ H_u v2 ∧ H_u v3 ∧ H_u v4 ∧
      (∀ w, H_u w → w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4) := by
  rcases hexact with
    ⟨hn1, h2, h3, h4, h5⟩ | ⟨h1, hn2, h3, h4, h5⟩ | ⟨h1, h2, hn3, h4, h5⟩ |
    ⟨h1, h2, h3, hn4, h5⟩ | ⟨h1, h2, h3, h4, hn5⟩
  · refine ⟨m2, m3, m4, m5, hd23, hd24, hd25, hd34, hd35, hd45, h2, h3, h4, h5, ?_⟩
    intro w hw; rw [hiff w] at hw
    rcases hw with ⟨_, c⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact False.elim (hn1 c)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · refine ⟨m1, m3, m4, m5, hd13, hd14, hd15, hd34, hd35, hd45, h1, h3, h4, h5, ?_⟩
    intro w hw; rw [hiff w] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨_, c⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact False.elim (hn2 c)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · refine ⟨m1, m2, m4, m5, hd12, hd14, hd15, hd24, hd25, hd45, h1, h2, h4, h5, ?_⟩
    intro w hw; rw [hiff w] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, c⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (hn3 c)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · refine ⟨m1, m2, m3, m5, hd12, hd13, hd15, hd23, hd25, hd35, h1, h2, h3, h5, ?_⟩
    intro w hw; rw [hiff w] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, c⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim (hn4 c)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · refine ⟨m1, m2, m3, m4, hd12, hd13, hd14, hd23, hd24, hd34, h1, h2, h3, h4, ?_⟩
    intro w hw; rw [hiff w] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, c⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact False.elim (hn5 c)

theorem adj_iff_exists_modMate (n s1 s2 s3 s4 s5 u v : Nat)
    (h1 : s1 < n) (h2 : s2 < n) (h3 : s3 < n) (h4 : s4 < n) (h5 : s5 < n)
    (hu : u < n) :
    CayleyPlusAdj n [s1, s2, s3, s4, s5] u v ↔
      v ≠ u ∧
      (v = modMate n s1 u ∨ v = modMate n s2 u ∨ v = modMate n s3 u ∨
       v = modMate n s4 u ∨ v = modMate n s5 u) := by
  unfold CayleyPlusAdj
  constructor
  · rintro ⟨_, hv, hne, hmem⟩
    refine ⟨hne.symm, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hs | hs | hs | hs | hs
    · exact Or.inl ((eq_modMate_iff n s1 u v hu hv h1).mp hs)
    · exact Or.inr (Or.inl ((eq_modMate_iff n s2 u v hu hv h2).mp hs))
    · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s3 u v hu hv h3).mp hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s4 u v hu hv h4).mp hs))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((eq_modMate_iff n s5 u v hu hv h5).mp hs))))
  · rintro ⟨hne, hv_eq⟩
    rcases hv_eq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨hu, modMate_lt n s1 u hu h1, hne.symm, ?_⟩; rw [modMate_sum n s1 u hu h1]; simp
    · refine ⟨hu, modMate_lt n s2 u hu h2, hne.symm, ?_⟩; rw [modMate_sum n s2 u hu h2]; simp
    · refine ⟨hu, modMate_lt n s3 u hu h3, hne.symm, ?_⟩; rw [modMate_sum n s3 u hu h3]; simp
    · refine ⟨hu, modMate_lt n s4 u hu h4, hne.symm, ?_⟩; rw [modMate_sum n s4 u hu h4]; simp
    · refine ⟨hu, modMate_lt n s5 u hu h5, hne.symm, ?_⟩; rw [modMate_sum n s5 u hu h5]; simp

theorem hasFourRegularWitness_of_valid_b_support
    (n s1 s2 s3 s4 s5 : Nat)
    (h1 : s1 < n) (h2 : s2 < n) (h3 : s3 < n) (h4 : s4 < n) (h5 : s5 < n)
    (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d14 : s1 ≠ s4) (d15 : s1 ≠ s5)
    (d23 : s2 ≠ s3) (d24 : s2 ≠ s4) (d25 : s2 ≠ s5)
    (d34 : s3 ≠ s4) (d35 : s3 ≠ s5) (d45 : s4 ≠ s5)
    (B : Nat → Prop)
    (hB : IsValidBSupport n [s1, s2, s3, s4, s5] B) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] := by
  let S := [s1, s2, s3, s4, s5]
  rcases hB with ⟨_hB_lt, ⟨u0, hu0_lt, hu0_nB⟩, hd4_noB, hd5_le1B, M, hM_sub, hM_sym, hM_perf⟩
  let P : Nat → Prop := fun u => u < n ∧ ¬ B u
  let H : Nat → Nat → Prop := fun u v =>
    P u ∧ P v ∧ CayleyPlusAdj n S u v ∧ ¬ M u v
  refine ⟨P, H, ⟨u0, hu0_lt, hu0_nB⟩, (fun _ hu => hu.1),
    (fun _ _ ⟨hu, hv, huv, _⟩ => ⟨hu, hv, huv⟩), ?_, ?_⟩
  · intro u v ⟨hu, hv, huv, hnM⟩
    exact ⟨hv, hu,
      ⟨hv.1, hu.1, huv.2.2.1.symm, by rw [Nat.add_comm]; exact huv.2.2.2⟩,
      fun hMvu => hnM (hM_sym v u hMvu)⟩
  · intro u hPu
    have hu_lt := hPu.1
    have hnuB := hPu.2
    let m1 := modMate n s1 u
    let m2 := modMate n s2 u
    let m3 := modMate n s3 u
    let m4 := modMate n s4 u
    let m5 := modMate n s5 u
    have hm12 := modMate_ne_of_ne n s1 s2 u hu_lt h1 h2 d12
    have hm13 := modMate_ne_of_ne n s1 s3 u hu_lt h1 h3 d13
    have hm14 := modMate_ne_of_ne n s1 s4 u hu_lt h1 h4 d14
    have hm15 := modMate_ne_of_ne n s1 s5 u hu_lt h1 h5 d15
    have hm23 := modMate_ne_of_ne n s2 s3 u hu_lt h2 h3 d23
    have hm24 := modMate_ne_of_ne n s2 s4 u hu_lt h2 h4 d24
    have hm25 := modMate_ne_of_ne n s2 s5 u hu_lt h2 h5 d25
    have hm34 := modMate_ne_of_ne n s3 s4 u hu_lt h3 h4 d34
    have hm35 := modMate_ne_of_ne n s3 s5 u hu_lt h3 h5 d35
    have hm45 := modMate_ne_of_ne n s4 s5 u hu_lt h4 h5 d45
    have hiff : ∀ w, H u w ↔
        (w = m1 ∧ H u m1) ∨ (w = m2 ∧ H u m2) ∨ (w = m3 ∧ H u m3) ∨
        (w = m4 ∧ H u m4) ∨ (w = m5 ∧ H u m5) := by
      intro w
      constructor
      · intro hwH
        rcases ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w h1 h2 h3 h4 h5 hu_lt).mp hwH.2.2.1).2
          with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hwH⟩
        · exact Or.inr (Or.inl ⟨rfl, hwH⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hwH⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hwH⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hwH⟩)))
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
    have hadj_of_ne : ∀ (x : Nat),
        (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x ≠ u → CayleyPlusAdj n S u x :=
      fun x hx hne => (adj_iff_exists_modMate n s1 s2 s3 s4 s5 u x h1 h2 h3 h4 h5 hu_lt).mpr ⟨hne, hx⟩
    have hlt_of_in5 : ∀ (x : Nat),
        (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x < n := by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact modMate_lt n s1 u hu_lt h1
      · exact modMate_lt n s2 u hu_lt h2
      · exact modMate_lt n s3 u hu_lt h3
      · exact modMate_lt n s4 u hu_lt h4
      · exact modMate_lt n s5 u hu_lt h5
    have hi1 : m1 = m1 ∨ m1 = m2 ∨ m1 = m3 ∨ m1 = m4 ∨ m1 = m5 := Or.inl rfl
    have hi2 : m2 = m1 ∨ m2 = m2 ∨ m2 = m3 ∨ m2 = m4 ∨ m2 = m5 := Or.inr (Or.inl rfl)
    have hi3 : m3 = m1 ∨ m3 = m2 ∨ m3 = m3 ∨ m3 = m4 ∨ m3 = m5 := Or.inr (Or.inr (Or.inl rfl))
    have hi4 : m4 = m1 ∨ m4 = m2 ∨ m4 = m3 ∨ m4 = m4 ∨ m4 = m5 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hi5 : m5 = m1 ∨ m5 = m2 ∨ m5 = m3 ∨ m5 = m4 ∨ m5 = m5 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    refine five_drop_one_witness hm12 hm13 hm14 hm15 hm23 hm24 hm25 hm34 hm35 hm45 hiff ?_
    by_cases hd4 : isSelfLoopVertex n S u
    · have hnM_all : ∀ w, ¬ M u w := fun w hmw => (hM_sub u w hmw).1.1.2 hd4
      have hH_of_ne : ∀ x, (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x ≠ u → H u x := by
        intro x hx hne
        have hadj := hadj_of_ne x hx hne
        exact ⟨hPu, ⟨hlt_of_in5 x hx, fun hBx => hd4_noB u hd4 hnuB x hBx hadj⟩, hadj, hnM_all x⟩
      have hloop := hd4.2
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hloop
      rcases hloop with hs | hs | hs | hs | hs
      · have heq : modMate n s1 u = u := (modMate_eq_self_iff n s1 u hu_lt h1).mpr hs
        exact Or.inl ⟨by change ¬ H u (modMate n s1 u); rw [heq]; exact fun hh => hh.2.2.1.2.2.1 rfl,
          hH_of_ne m2 hi2 (fun h => hm12 (heq.trans h.symm)),
          hH_of_ne m3 hi3 (fun h => hm13 (heq.trans h.symm)),
          hH_of_ne m4 hi4 (fun h => hm14 (heq.trans h.symm)),
          hH_of_ne m5 hi5 (fun h => hm15 (heq.trans h.symm))⟩
      · have heq : modMate n s2 u = u := (modMate_eq_self_iff n s2 u hu_lt h2).mpr hs
        exact Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm12 (h.trans heq.symm)),
          by change ¬ H u (modMate n s2 u); rw [heq]; exact fun hh => hh.2.2.1.2.2.1 rfl,
          hH_of_ne m3 hi3 (fun h => hm23 (heq.trans h.symm)),
          hH_of_ne m4 hi4 (fun h => hm24 (heq.trans h.symm)),
          hH_of_ne m5 hi5 (fun h => hm25 (heq.trans h.symm))⟩)
      · have heq : modMate n s3 u = u := (modMate_eq_self_iff n s3 u hu_lt h3).mpr hs
        exact Or.inr (Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm13 (h.trans heq.symm)),
          hH_of_ne m2 hi2 (fun h => hm23 (h.trans heq.symm)),
          by change ¬ H u (modMate n s3 u); rw [heq]; exact fun hh => hh.2.2.1.2.2.1 rfl,
          hH_of_ne m4 hi4 (fun h => hm34 (heq.trans h.symm)),
          hH_of_ne m5 hi5 (fun h => hm35 (heq.trans h.symm))⟩))
      · have heq : modMate n s4 u = u := (modMate_eq_self_iff n s4 u hu_lt h4).mpr hs
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm14 (h.trans heq.symm)),
          hH_of_ne m2 hi2 (fun h => hm24 (h.trans heq.symm)),
          hH_of_ne m3 hi3 (fun h => hm34 (h.trans heq.symm)),
          by change ¬ H u (modMate n s4 u); rw [heq]; exact fun hh => hh.2.2.1.2.2.1 rfl,
          hH_of_ne m5 hi5 (fun h => hm45 (heq.trans h.symm))⟩)))
      · have heq : modMate n s5 u = u := (modMate_eq_self_iff n s5 u hu_lt h5).mpr hs
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hH_of_ne m1 hi1 (fun h => hm15 (h.trans heq.symm)),
          hH_of_ne m2 hi2 (fun h => hm25 (h.trans heq.symm)),
          hH_of_ne m3 hi3 (fun h => hm35 (h.trans heq.symm)),
          hH_of_ne m4 hi4 (fun h => hm45 (h.trans heq.symm)),
          by change ¬ H u (modMate n s5 u); rw [heq]; exact fun hh => hh.2.2.1.2.2.1 rfl⟩)))
    · have hu_d5 : isDeg5Vertex n S u := ⟨hu_lt, hd4⟩
      have hne_u : ∀ x, (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x ≠ u := by
        rintro x (hx | hx | hx | hx | hx) heq
        · exact hd4 ⟨hu_lt, by rw [(modMate_eq_self_iff n s1 u hu_lt h1).mp (hx.symm.trans heq)]; simp [S]⟩
        · exact hd4 ⟨hu_lt, by rw [(modMate_eq_self_iff n s2 u hu_lt h2).mp (hx.symm.trans heq)]; simp [S]⟩
        · exact hd4 ⟨hu_lt, by rw [(modMate_eq_self_iff n s3 u hu_lt h3).mp (hx.symm.trans heq)]; simp [S]⟩
        · exact hd4 ⟨hu_lt, by rw [(modMate_eq_self_iff n s4 u hu_lt h4).mp (hx.symm.trans heq)]; simp [S]⟩
        · exact hd4 ⟨hu_lt, by rw [(modMate_eq_self_iff n s5 u hu_lt h5).mp (hx.symm.trans heq)]; simp [S]⟩
      by_cases hexB : ∃ v, B v ∧ CayleyPlusAdj n S u v
      · rcases hexB with ⟨vB, hvB, huvB⟩
        have hnM_all : ∀ w, ¬ M u w := fun w hmw => (hM_sub u w hmw).1.2.2 vB hvB huvB
        have hvB_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u vB h1 h2 h3 h4 h5 hu_lt).mp huvB).2
        have hnH_vB : ¬ H u vB := fun hh => hh.2.1.2 hvB
        have hH_other : ∀ x, (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x ≠ vB → H u x := by
          intro x hx hne_vB
          have hadj := hadj_of_ne x hx (hne_u x hx)
          refine ⟨hPu, ⟨hlt_of_in5 x hx, fun hBx => hne_vB (hd5_le1B u hu_d5 hnuB x vB hBx hvB hadj huvB)⟩,
            hadj, hnM_all x⟩
        rcases hvB_in5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hnH_vB, hH_other m2 hi2 hm12.symm, hH_other m3 hi3 hm13.symm,
            hH_other m4 hi4 hm14.symm, hH_other m5 hi5 hm15.symm⟩
        · exact Or.inr (Or.inl ⟨hH_other m1 hi1 hm12, hnH_vB, hH_other m3 hi3 hm23.symm,
            hH_other m4 hi4 hm24.symm, hH_other m5 hi5 hm25.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH_other m1 hi1 hm13, hH_other m2 hi2 hm23,
            hnH_vB, hH_other m4 hi4 hm34.symm, hH_other m5 hi5 hm35.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH_other m1 hi1 hm14, hH_other m2 hi2 hm24,
            hH_other m3 hi3 hm34, hnH_vB, hH_other m5 hi5 hm45.symm⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hH_other m1 hi1 hm15, hH_other m2 hi2 hm25,
            hH_other m3 hi3 hm35, hH_other m4 hi4 hm45, hnH_vB⟩)))
      · have hu_act : activeDeg5 n S B u :=
          ⟨hu_d5, hnuB, fun v hvB huv => hexB ⟨v, hvB, huv⟩⟩
        rcases hM_perf u hu_act with ⟨w, hMuw, hw_uniq⟩
        have huw_adj := (hM_sub u w hMuw).2.2
        have hw_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w h1 h2 h3 h4 h5 hu_lt).mp huw_adj).2
        have hnH_w : ¬ H u w := fun hh => hh.2.2.2 hMuw
        have hH_other : ∀ x, (x = m1 ∨ x = m2 ∨ x = m3 ∨ x = m4 ∨ x = m5) → x ≠ w → H u x := by
          intro x hx hne_w
          have hadj := hadj_of_ne x hx (hne_u x hx)
          refine ⟨hPu, ⟨hlt_of_in5 x hx, fun hBx => hexB ⟨x, hBx, hadj⟩⟩,
            hadj, fun hMux => hne_w (hw_uniq x hMux)⟩
        rcases hw_in5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hnH_w, hH_other m2 hi2 hm12.symm, hH_other m3 hi3 hm13.symm,
            hH_other m4 hi4 hm14.symm, hH_other m5 hi5 hm15.symm⟩
        · exact Or.inr (Or.inl ⟨hH_other m1 hi1 hm12, hnH_w, hH_other m3 hi3 hm23.symm,
            hH_other m4 hi4 hm24.symm, hH_other m5 hi5 hm25.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH_other m1 hi1 hm13, hH_other m2 hi2 hm23,
            hnH_w, hH_other m4 hi4 hm34.symm, hH_other m5 hi5 hm35.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH_other m1 hi1 hm14, hH_other m2 hi2 hm24,
            hH_other m3 hi3 hm34, hnH_w, hH_other m5 hi5 hm45.symm⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hH_other m1 hi1 hm15, hH_other m2 hi2 hm25,
            hH_other m3 hi3 hm35, hH_other m4 hi4 hm45, hnH_w⟩)))

theorem four_regular_of_d5_involutive_mate
    (n s1 s2 s3 s4 s5 : Nat)
    (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4) (hd15 : s1 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (d5Mate : Nat → Nat)
    (hMem : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u →
      isDeg5Vertex n [s1, s2, s3, s4, s5] (d5Mate u))
    (hNe : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → d5Mate u ≠ u)
    (hInv : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → d5Mate (d5Mate u) = u)
    (hEdge : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u →
      ((u + d5Mate u) % n) ∈ [s1, s2, s3, s4, s5]) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] := by
  let S := [s1, s2, s3, s4, s5]
  let B : Nat → Prop := fun _ => False
  have hact_iff : ∀ u, activeDeg5 n S B u ↔ isDeg5Vertex n S u := by
    intro u; unfold activeDeg5
    exact ⟨fun h => h.1, fun h => ⟨h, id, fun _ hv => False.elim hv⟩⟩
  apply hasFourRegularWitness_of_valid_b_support n s1 s2 s3 s4 s5
    hs1 hs2 hs3 hs4 hs5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 B
  refine ⟨fun _ h => False.elim h, ⟨0, by omega, id⟩,
    fun _ _ _ _ hv => False.elim hv,
    fun _ _ _ _ _ hv1 => False.elim hv1, ?_⟩
  let M : Nat → Nat → Prop := fun u v => isDeg5Vertex n S u ∧ v = d5Mate u
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro u v ⟨hu5, rfl⟩
    have hv5 := hMem u hu5
    exact ⟨(hact_iff u).mpr hu5, (hact_iff _).mpr hv5,
      hu5.1, hv5.1, (hNe u hu5).symm, hEdge u hu5⟩
  · rintro u v ⟨hu5, rfl⟩
    exact ⟨hMem u hu5, (hInv u hu5).symm⟩
  · intro u hu_act
    have hu5 := (hact_iff u).mp hu_act
    exact ⟨d5Mate u, ⟨hu5, rfl⟩, fun _ ⟨_, hw⟩ => hw⟩

/-! ### Section 1. Master Arbitrary-`L` Multi-Layer Alternating-Walk Theorem & Exact `L = 4` Two-Way Equivalence -/

/-- Recursive `L`-layer involutive mate selector over base generator `s0` and layer family `(g, P)`. -/
noncomputable def mateMultiLayer
    (n s0 : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop) : Nat → Nat → Nat
  | 0, u => modMate n s0 u
  | l + 1, u =>
      @ite Nat (P l u) (Classical.propDecidable (P l u))
        (modMate n (g l) u)
        (mateMultiLayer n s0 g P l u)

theorem mateMultiLayer_eq_base
    (n s0 : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop) (L u : Nat)
    (hnone : ∀ i < L, ¬ P i u) :
    mateMultiLayer n s0 g P L u = modMate n s0 u := by
  induction L with
  | zero => rfl
  | succ l ih =>
      unfold mateMultiLayer
      rw [classical_ite_false (P l u) (hnone l (Nat.lt_succ_self l))]
      exact ih (fun i hi => hnone i (Nat.lt_succ_of_lt hi))

theorem mateMultiLayer_eq_of_mem
    (n s0 : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop) (L i u : Nat)
    (hi : i < L) (hPi : P i u)
    (hdisj : ∀ j < L, j ≠ i → ¬ P j u) :
    mateMultiLayer n s0 g P L u = modMate n (g i) u := by
  induction L with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ l ih =>
      unfold mateMultiLayer
      by_cases hil : i = l
      · subst hil
        exact classical_ite_true (P i u) hPi _ _
      · rw [classical_ite_false (P l u) (hdisj l (Nat.lt_succ_self l) (Ne.symm hil))]
        have hi_lt_l : i < l := by omega
        exact ih hi_lt_l (fun j hj hji => hdisj j (Nat.lt_succ_of_lt hj) hji)

/-- **Master Polymorphic Arbitrary-`L` Multi-Layer Alternating-Walk Theorem
    (`active_involutive_mate_of_layer_family`)**:
    Over ANY active vertex subset `Act` (including `D_5` when `B = empty` and `activeDeg5` when `B != empty`),
    a family of `L` pairwise-disjoint `modMate n (g i)`-closed layers `P i subset Act` absorbing all
    `M_{s0}`-defects on `Act` and guarding `M_{s0}`-exits yields a fixed-point-free involutive 1-factor. -/
theorem active_involutive_mate_of_layer_family
    (n : Nat) (S : List Nat) (Act : Nat → Prop)
    (hAct_lt : ∀ u, Act u → u < n)
    (hNoSelf : ∀ s ∈ S, ∀ u, Act u → modMate n s u ≠ u)
    (hs_lt : ∀ s ∈ S, s < n)
    (s0 : Nat) (hs0_mem : s0 ∈ S)
    (L : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop)
    (hg_mem : ∀ i < L, g i ∈ S)
    (hP_sub : ∀ i < L, ∀ u, P i u → Act u)
    (hP_disj : ∀ i < L, ∀ j < L, i ≠ j → ∀ u, P i u → ¬ P j u)
    (hP_closed : ∀ i < L, ∀ u, P i u → P i (modMate n (g i) u))
    (hDefect_absorb : ∀ u, Act u → ¬ Act (modMate n s0 u) → ∃ i < L, P i u)
    (hExit_guard : ∀ i < L, ∀ u, P i u → Act (modMate n s0 u) → ∃ j < L, P j (modMate n s0 u)) :
    let mate := mateMultiLayer n s0 g P L
    (∀ u, Act u → Act (mate u)) ∧
    (∀ u, Act u → mate u ≠ u) ∧
    (∀ u, Act u → mate (mate u) = u) ∧
    (∀ u, Act u → ((u + mate u) % n) ∈ S) := by
  dsimp only
  have hmate_layer : ∀ i < L, ∀ u, P i u →
      mateMultiLayer n s0 g P L u = modMate n (g i) u :=
    fun i hi u hPiu => mateMultiLayer_eq_of_mem n s0 g P L i u hi hPiu
      (fun j hj hji hPju => hP_disj i hi j hj (Ne.symm hji) u hPiu hPju)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Classical.em (∃ i < L, P i u) with ⟨i, hi, hPiu⟩ | hnone
    · rw [hmate_layer i hi u hPiu]
      exact hP_sub i hi _ (hP_closed i hi u hPiu)
    · rw [mateMultiLayer_eq_base n s0 g P L u (fun i hi hP => hnone ⟨i, hi, hP⟩)]
      exact Classical.byContradiction (fun hnAv => hnone (hDefect_absorb u hu hnAv))
  · intro u hu
    rcases Classical.em (∃ i < L, P i u) with ⟨i, hi, hPiu⟩ | hnone
    · rw [hmate_layer i hi u hPiu]
      exact hNoSelf (g i) (hg_mem i hi) u hu
    · rw [mateMultiLayer_eq_base n s0 g P L u (fun i hi hP => hnone ⟨i, hi, hP⟩)]
      exact hNoSelf s0 hs0_mem u hu
  · intro u hu
    rcases Classical.em (∃ i < L, P i u) with ⟨i, hi, hPiu⟩ | hnone
    · have hm1 := hmate_layer i hi u hPiu
      have hPv := hP_closed i hi u hPiu
      have hm2 := hmate_layer i hi (modMate n (g i) u) hPv
      rw [hm1, hm2]
      exact modMate_invol n (g i) u (hAct_lt u hu) (hs_lt (g i) (hg_mem i hi))
    · have hnone_all : ∀ i < L, ¬ P i u := fun i hi hP => hnone ⟨i, hi, hP⟩
      have hm1 := mateMultiLayer_eq_base n s0 g P L u hnone_all
      let v := modMate n s0 u
      have hv_invol : modMate n s0 v = u :=
        modMate_invol n s0 u (hAct_lt u hu) (hs_lt s0 hs0_mem)
      have hv_none : ∀ j < L, ¬ P j v := by
        intro j hj hPjv
        have hex := hExit_guard j hj v hPjv (by rwa [hv_invol])
        rw [hv_invol] at hex
        exact hnone hex
      rw [hm1, mateMultiLayer_eq_base n s0 g P L v hv_none]
      exact hv_invol
  · intro u hu
    rcases Classical.em (∃ i < L, P i u) with ⟨i, hi, hPiu⟩ | hnone
    · rw [hmate_layer i hi u hPiu,
          modMate_sum n (g i) u (hAct_lt u hu) (hs_lt (g i) (hg_mem i hi))]
      exact hg_mem i hi
    · rw [mateMultiLayer_eq_base n s0 g P L u (fun i hi hP => hnone ⟨i, hi, hP⟩),
          modMate_sum n s0 u (hAct_lt u hu) (hs_lt s0 hs0_mem)]
      exact hs0_mem

private theorem deg5_modMate_ne_self
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (s : Nat) (hs : s ∈ S) (u : Nat) (hu : isDeg5Vertex n S u) :
    modMate n s u ≠ u := by
  intro heq
  have h2u := (modMate_eq_self_iff n s u hu.1 (hs_lt s hs)).mp heq
  exact hu.2 ⟨hu.1, by rw [h2u]; exact hs⟩

/-- **Unified Multi-Layer `D_5` Alternating-Walk Theorem (`d5_four_regular_of_multi_layer_walks`)**:
    Single arbitrary-`L` `D_5` 4-regular witness engine unifying `4K2_M2`, `4DIVN_S5_ODD1_AND_ODD2`,
    and non-twin 2-defect / 4-defect `4K2_M4` without case-by-case duplication. -/
theorem d5_four_regular_of_multi_layer_walks
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (L : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop)
    (hg_mem : ∀ i < L, g i ∈ [s0, s2, s3, s4, s5])
    (hP_sub : ∀ i < L, ∀ u, P i u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hP_disj : ∀ i < L, ∀ j < L, i ≠ j → ∀ u, P i u → ¬ P j u)
    (hP_closed : ∀ i < L, ∀ u, P i u → P i (modMate n (g i) u))
    (hDefect_absorb : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) → ∃ i < L, P i u)
    (hExit_guard : ∀ i < L, ∀ u, P i u →
      isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) →
      ∃ j < L, P j (modMate n s0 u)) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmate := active_involutive_mate_of_layer_family n S (isDeg5Vertex n S)
    (fun _ h => h.1) (deg5_modMate_ne_self n S hs_lt) hs_lt
    s0 (by simp [S]) L g P hg_mem hP_sub hP_disj hP_closed hDefect_absorb hExit_guard
  exact four_regular_of_d5_involutive_mate n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45
    (mateMultiLayer n s0 g P L) hmate.1 hmate.2.1 hmate.2.2.1 hmate.2.2.2

/-- **Unified Multi-Layer Lemma-A `B`-Support Theorem (`valid_b_support_of_multi_layer_walks`)**:
    Arbitrary-`L` alternating-walk constructor on `activeDeg5 n S B` (`A(B)`), unifying `L = 0`
    (`3 | m` general-`r` two-coset M3) and `L >= 1` (`m = 21` doubling M3, `A_3`, `B_3`). -/
theorem valid_b_support_of_multi_layer_walks
    (n : Nat) (S : List Nat) (B : Nat → Prop)
    (hB_lt : ∀ u, B u → u < n)
    (hB_nonfull : ∃ u0, u0 < n ∧ ¬ B u0)
    (hd4_noB : ∀ u, isSelfLoopVertex n S u → ¬ B u → ∀ v, B v → ¬ CayleyPlusAdj n S u v)
    (hd5_le1B : ∀ u, isDeg5Vertex n S u → ¬ B u →
      ∀ v1 v2, B v1 → B v2 → CayleyPlusAdj n S u v1 → CayleyPlusAdj n S u v2 → v1 = v2)
    (hs_lt : ∀ s ∈ S, s < n)
    (s0 : Nat) (hs0_mem : s0 ∈ S)
    (L : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop)
    (hg_mem : ∀ i < L, g i ∈ S)
    (hP_sub : ∀ i < L, ∀ u, P i u → activeDeg5 n S B u)
    (hP_disj : ∀ i < L, ∀ j < L, i ≠ j → ∀ u, P i u → ¬ P j u)
    (hP_closed : ∀ i < L, ∀ u, P i u → P i (modMate n (g i) u))
    (hDefect_absorb : ∀ u, activeDeg5 n S B u →
      ¬ activeDeg5 n S B (modMate n s0 u) → ∃ i < L, P i u)
    (hExit_guard : ∀ i < L, ∀ u, P i u →
      activeDeg5 n S B (modMate n s0 u) → ∃ j < L, P j (modMate n s0 u)) :
    IsValidBSupport n S B := by
  have hmate := active_involutive_mate_of_layer_family n S (activeDeg5 n S B)
    (fun _ h => h.1.1) (fun s hs u hu => deg5_modMate_ne_self n S hs_lt s hs u hu.1) hs_lt
    s0 hs0_mem L g P hg_mem hP_sub hP_disj hP_closed hDefect_absorb hExit_guard
  refine ⟨hB_lt, hB_nonfull, hd4_noB, hd5_le1B, ?_⟩
  let mate := mateMultiLayer n s0 g P L
  let M : Nat → Nat → Prop := fun u v => activeDeg5 n S B u ∧ v = mate u
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro u v ⟨hu, rfl⟩
    have hv := hmate.1 u hu
    exact ⟨hu, hv, hu.1.1, hv.1.1, (hmate.2.1 u hu).symm, hmate.2.2.2 u hu⟩
  · rintro u v ⟨hu, rfl⟩
    exact ⟨hmate.1 u hu, (hmate.2.2.1 u hu).symm⟩
  · intro u hu
    exact ⟨mate u, ⟨hu, rfl⟩, fun _ ⟨_, hw⟩ => hw⟩

theorem b_support_four_regular_of_multi_layer_walks
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (B : Nat → Prop)
    (hB_lt : ∀ u, B u → u < n)
    (hB_nonfull : ∃ u0, u0 < n ∧ ¬ B u0)
    (hd4_noB : ∀ u, isSelfLoopVertex n [s0, s2, s3, s4, s5] u → ¬ B u →
      ∀ v, B v → ¬ CayleyPlusAdj n [s0, s2, s3, s4, s5] u v)
    (hd5_le1B : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u → ¬ B u →
      ∀ v1 v2, B v1 → B v2 →
        CayleyPlusAdj n [s0, s2, s3, s4, s5] u v1 →
        CayleyPlusAdj n [s0, s2, s3, s4, s5] u v2 → v1 = v2)
    (L : Nat) (g : Nat → Nat) (P : Nat → Nat → Prop)
    (hg_mem : ∀ i < L, g i ∈ [s0, s2, s3, s4, s5])
    (hP_sub : ∀ i < L, ∀ u, P i u → activeDeg5 n [s0, s2, s3, s4, s5] B u)
    (hP_disj : ∀ i < L, ∀ j < L, i ≠ j → ∀ u, P i u → ¬ P j u)
    (hP_closed : ∀ i < L, ∀ u, P i u → P i (modMate n (g i) u))
    (hDefect_absorb : ∀ u, activeDeg5 n [s0, s2, s3, s4, s5] B u →
      ¬ activeDeg5 n [s0, s2, s3, s4, s5] B (modMate n s0 u) → ∃ i < L, P i u)
    (hExit_guard : ∀ i < L, ∀ u, P i u →
      activeDeg5 n [s0, s2, s3, s4, s5] B (modMate n s0 u) →
      ∃ j < L, P j (modMate n s0 u)) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  apply hasFourRegularWitness_of_valid_b_support n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45 B
  exact valid_b_support_of_multi_layer_walks n S B hB_lt hB_nonfull hd4_noB hd5_le1B
    hs_lt s0 (by simp [S]) L g P hg_mem hP_sub hP_disj hP_closed hDefect_absorb hExit_guard

/-- Canonical 4-generator indexing `[g0, g1, g2, g3]` complementary to base generator `s0`. -/
def layerGen4 (s0 g0 g1 g2 g3 : Nat) : Nat → Nat
  | 0 => g0
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | _ => s0

private theorem layerGen4_props
    (n s0 g0 g1 g2 g3 : Nat)
    (_hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3) :
    let g := layerGen4 s0 g0 g1 g2 g3
    (∀ i < 4, g i ∈ [s0, g0, g1, g2, g3]) ∧
    (∀ i < 4, g i < n) ∧
    (∀ i < 4, g i ≠ s0) ∧
    (∀ i < 4, ∀ j < 4, i ≠ j → g i ≠ g j) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => simp [layerGen4]
    | 1 => simp [layerGen4]
    | 2 => simp [layerGen4]
    | 3 => simp [layerGen4]
    | _ + 4 => omega
  · intro i hi
    match i with
    | 0 => exact hg0
    | 1 => exact hg1
    | 2 => exact hg2
    | 3 => exact hg3
    | _ + 4 => omega
  · intro i hi
    match i with
    | 0 => exact hd0_0.symm
    | 1 => exact hd0_1.symm
    | 2 => exact hd0_2.symm
    | 3 => exact hd0_3.symm
    | _ + 4 => omega
  · intro i hi j hj hij
    match i, j with
    | 0, 0 => exact False.elim (hij rfl)
    | 0, 1 => exact hd01
    | 0, 2 => exact hd02
    | 0, 3 => exact hd03
    | 1, 0 => exact hd01.symm
    | 1, 1 => exact False.elim (hij rfl)
    | 1, 2 => exact hd12
    | 1, 3 => exact hd13
    | 2, 0 => exact hd02.symm
    | 2, 1 => exact hd12.symm
    | 2, 2 => exact False.elim (hij rfl)
    | 2, 3 => exact hd23
    | 3, 0 => exact hd03.symm
    | 3, 1 => exact hd13.symm
    | 3, 2 => exact hd23.symm
    | 3, 3 => exact False.elim (hij rfl)
    | _ + 4, _ => omega
    | _, _ + 4 => omega

/-- **Exact Two-Way `L = 4` Multi-Layer Equivalence (`sub_d5_involutive_mate_iff_four_layer_walks`)**:
    Over ANY subset `Act subset D_5` (simultaneously covering `Act = D_5` and `Act = activeDeg5 n S B`),
    an involutive fixed-point-free 1-factor exists if and only if there exist `L = 4` pairwise-disjoint
    `modMate n (g i)`-closed layers `(P 0, P 1, P 2, P 3)` over base `s0`. -/
theorem sub_d5_involutive_mate_iff_four_layer_walks
    (n s0 g0 g1 g2 g3 : Nat)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3)
    (Act : Nat → Prop)
    (hAct_d5 : ∀ u, Act u → isDeg5Vertex n [s0, g0, g1, g2, g3] u) :
    let S := [s0, g0, g1, g2, g3]
    let g := layerGen4 s0 g0 g1 g2 g3
    (∃ mate : Nat → Nat,
      (∀ u, Act u → Act (mate u)) ∧
      (∀ u, Act u → mate u ≠ u) ∧
      (∀ u, Act u → mate (mate u) = u) ∧
      (∀ u, Act u → ((u + mate u) % n) ∈ S)) ↔
    (∃ P : Nat → Nat → Prop,
      (∀ i < 4, ∀ u, P i u → Act u) ∧
      (∀ i < 4, ∀ j < 4, i ≠ j → ∀ u, P i u → ¬ P j u) ∧
      (∀ i < 4, ∀ u, P i u → P i (modMate n (g i) u)) ∧
      (∀ u, Act u → ¬ Act (modMate n s0 u) → ∃ i < 4, P i u) ∧
      (∀ i < 4, ∀ u, P i u → Act (modMate n s0 u) → ∃ j < 4, P j (modMate n s0 u))) := by
  dsimp only
  let S := [s0, g0, g1, g2, g3]
  let g := layerGen4 s0 g0 g1 g2 g3
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases layerGen4_props n s0 g0 g1 g2 g3 hs0 hg0 hg1 hg2 hg3
    hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23 with
    ⟨hg_mem, hg_lt, hg_ne_s0, hg_ne⟩
  constructor
  · rintro ⟨mate, hMem, _hNe, hInv, hEdge⟩
    let P : Nat → Nat → Prop := fun i u =>
      i < 4 ∧ Act u ∧ mate u = modMate n (g i) u
    have hmate_cases : ∀ u, Act u →
        mate u = modMate n s0 u ∨ (∃ j < 4, mate u = modMate n (g j) u) := by
      intro u hu
      have hu_lt := (hAct_d5 u hu).1
      have hm_lt := (hAct_d5 (mate u) (hMem u hu)).1
      have hmem := hEdge u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · exact Or.inl ((eq_modMate_iff n s0 u (mate u) hu_lt hm_lt hs0).mp h)
      · exact Or.inr ⟨0, by omega, (eq_modMate_iff n g0 u (mate u) hu_lt hm_lt hg0).mp h⟩
      · exact Or.inr ⟨1, by omega, (eq_modMate_iff n g1 u (mate u) hu_lt hm_lt hg1).mp h⟩
      · exact Or.inr ⟨2, by omega, (eq_modMate_iff n g2 u (mate u) hu_lt hm_lt hg2).mp h⟩
      · exact Or.inr ⟨3, by omega, (eq_modMate_iff n g3 u (mate u) hu_lt hm_lt hg3).mp h⟩
    refine ⟨P, (fun _ _ _ h => h.2.1), ?_, ?_, ?_, ?_⟩
    · intro i hi j hj hij u ⟨_, hu, hmi⟩ ⟨_, _, hmj⟩
      exact modMate_ne_of_ne n (g i) (g j) u (hAct_d5 u hu).1
        (hg_lt i hi) (hg_lt j hj) (hg_ne i hi j hj hij) (hmi.symm.trans hmj)
    · intro i hi u ⟨_, hu, hmi⟩
      have hv_act : Act (modMate n (g i) u) := by rw [← hmi]; exact hMem u hu
      refine ⟨hi, hv_act, ?_⟩
      calc mate (modMate n (g i) u)
        _ = mate (mate u) := by rw [hmi]
        _ = u := hInv u hu
        _ = modMate n (g i) (modMate n (g i) u) :=
            (modMate_invol n (g i) u (hAct_d5 u hu).1 (hg_lt i hi)).symm
    · intro u hu hnAct_s0
      rcases hmate_cases u hu with hs0_eq | ⟨j, hj, hgj_eq⟩
      · exact False.elim (hnAct_s0 (hs0_eq ▸ hMem u hu))
      · exact ⟨j, hj, hj, hu, hgj_eq⟩
    · intro i hi u ⟨_, hu, hmi⟩ hv_act
      let v := modMate n s0 u
      rcases hmate_cases v hv_act with hs0_v | ⟨j, hj, hgj_v⟩
      · exfalso
        have hv_s0 : modMate n s0 v = u :=
          modMate_invol n s0 u (hAct_d5 u hu).1 hs0
        have hmv_u : mate v = u := hs0_v.trans hv_s0
        have hmu_v : mate u = v := by
          calc mate u = mate (mate v) := by rw [hmv_u]
            _ = v := hInv v hv_act
        exact modMate_ne_of_ne n (g i) s0 u (hAct_d5 u hu).1 (hg_lt i hi) hs0
          (hg_ne_s0 i hi) (hmi.symm.trans hmu_v)
      · exact ⟨j, hj, hj, hv_act, hgj_v⟩
  · rintro ⟨P, hP_sub, hP_disj, hP_closed, hDefect_absorb, hExit_guard⟩
    have hm := active_involutive_mate_of_layer_family n S Act
      (fun u hu => (hAct_d5 u hu).1)
      (fun s hs u hu => deg5_modMate_ne_self n S hs_lt s hs u (hAct_d5 u hu))
      hs_lt s0 (by simp [S]) 4 g P hg_mem hP_sub hP_disj hP_closed hDefect_absorb hExit_guard
    exact ⟨mateMultiLayer n s0 g P 4, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩

/-- Exact two-way equivalence on `D_5` (`B = empty`). -/
theorem d5_involutive_mate_iff_four_layer_walks
    (n s0 g0 g1 g2 g3 : Nat)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3) :
    let S := [s0, g0, g1, g2, g3]
    let g := layerGen4 s0 g0 g1 g2 g3
    (∃ mate : Nat → Nat,
      (∀ u, isDeg5Vertex n S u → isDeg5Vertex n S (mate u)) ∧
      (∀ u, isDeg5Vertex n S u → mate u ≠ u) ∧
      (∀ u, isDeg5Vertex n S u → mate (mate u) = u) ∧
      (∀ u, isDeg5Vertex n S u → ((u + mate u) % n) ∈ S)) ↔
    (∃ P : Nat → Nat → Prop,
      (∀ i < 4, ∀ u, P i u → isDeg5Vertex n S u) ∧
      (∀ i < 4, ∀ j < 4, i ≠ j → ∀ u, P i u → ¬ P j u) ∧
      (∀ i < 4, ∀ u, P i u → P i (modMate n (g i) u)) ∧
      (∀ u, isDeg5Vertex n S u → ¬ isDeg5Vertex n S (modMate n s0 u) → ∃ i < 4, P i u) ∧
      (∀ i < 4, ∀ u, P i u → isDeg5Vertex n S (modMate n s0 u) → ∃ j < 4, P j (modMate n s0 u))) :=
  sub_d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3
    hs0 hg0 hg1 hg2 hg3 hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23
    (isDeg5Vertex n [s0, g0, g1, g2, g3]) (fun _ h => h)

/-- Exact two-way equivalence on `activeDeg5 n S B` (`A(B)` in Lemma A). -/
theorem active_involutive_mate_iff_four_layer_walks
    (n s0 g0 g1 g2 g3 : Nat) (B : Nat → Prop)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3) :
    let S := [s0, g0, g1, g2, g3]
    let g := layerGen4 s0 g0 g1 g2 g3
    (∃ mate : Nat → Nat,
      (∀ u, activeDeg5 n S B u → activeDeg5 n S B (mate u)) ∧
      (∀ u, activeDeg5 n S B u → mate u ≠ u) ∧
      (∀ u, activeDeg5 n S B u → mate (mate u) = u) ∧
      (∀ u, activeDeg5 n S B u → ((u + mate u) % n) ∈ S)) ↔
    (∃ P : Nat → Nat → Prop,
      (∀ i < 4, ∀ u, P i u → activeDeg5 n S B u) ∧
      (∀ i < 4, ∀ j < 4, i ≠ j → ∀ u, P i u → ¬ P j u) ∧
      (∀ i < 4, ∀ u, P i u → P i (modMate n (g i) u)) ∧
      (∀ u, activeDeg5 n S B u → ¬ activeDeg5 n S B (modMate n s0 u) → ∃ i < 4, P i u) ∧
      (∀ i < 4, ∀ u, P i u → activeDeg5 n S B (modMate n s0 u) → ∃ j < 4, P j (modMate n s0 u))) :=
  sub_d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3
    hs0 hg0 hg1 hg2 hg3 hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23
    (activeDeg5 n [s0, g0, g1, g2, g3] B) (fun _ h => h.1)

/-! ### Section 2. General-`K` Alternating-Walk & Bridge Engine (`walkLayerPred`) Unifying `4K2_M2`, `4DIVN_S5_ODD1_AND_ODD2`, and Non-Twin / 4-Defect `4K2_M4` -/

/-- `j`-th left endpoint of an alternating `(M_g, M_{s0})` walk starting at `d0` on `Z_n`
    (with ZERO `+m`-twin invariance assumption). -/
def iterBaseGenWalk (n s0 g d0 : Nat) : Nat → Nat
  | 0 => d0
  | j + 1 => modMate n s0 (modMate n g (iterBaseGenWalk n s0 g d0 j))

/-- `K`-step `(M_g, M_{s0})` alternating-walk layer predicate (`K = 0` gives the empty layer). -/
def walkLayerPred (n s0 g d0 K u : Nat) : Prop :=
  ∃ j < K,
    u = iterBaseGenWalk n s0 g d0 j ∨
    u = modMate n g (iterBaseGenWalk n s0 g d0 j)

/-- 2-vertex bridge layer predicate `{e1, e2}` on generator `g_br`. -/
def bridgePairLayer (e1 e2 u : Nat) : Prop :=
  u = e1 ∨ u = e2

theorem iterBaseGenWalk_lt (n s0 g d0 j : Nat)
    (hs0 : s0 < n) (hg : g < n) (hd0 : d0 < n) :
    iterBaseGenWalk n s0 g d0 j < n := by
  induction j with
  | zero => exact hd0
  | succ j ih => exact modMate_lt n s0 _ (modMate_lt n g _ ih hg) hs0

theorem walkLayerPred_closed (n s0 g d0 K u : Nat)
    (hs0 : s0 < n) (hg : g < n) (hd0 : d0 < n)
    (hw : walkLayerPred n s0 g d0 K u) :
    walkLayerPred n s0 g d0 K (modMate n g u) := by
  rcases hw with ⟨j, hjK, rfl | rfl⟩
  · exact ⟨j, hjK, Or.inr rfl⟩
  · refine ⟨j, hjK, Or.inl ?_⟩
    exact modMate_invol n g _ (iterBaseGenWalk_lt n s0 g d0 j hs0 hg hd0) hg

theorem walkLayerPred_start (n s0 g d0 K : Nat) (hK : 1 ≤ K) :
    walkLayerPred n s0 g d0 K d0 :=
  ⟨0, hK, Or.inl rfl⟩

theorem walkLayerPred_end_mem (n s0 g d0 m : Nat) :
    walkLayerPred n s0 g d0 (m + 1) (modMate n g (iterBaseGenWalk n s0 g d0 m)) :=
  ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩

theorem walkLayerPred_exit_step (n s0 g d0 K u : Nat) (Act : Nat → Prop)
    (hs0 : s0 < n) (hg : g < n) (hd0 : d0 < n)
    (hdef0 : ¬ Act (modMate n s0 d0))
    (hw : walkLayerPred n s0 g d0 K u)
    (hAct_mate : Act (modMate n s0 u)) :
    walkLayerPred n s0 g d0 K (modMate n s0 u) ∨
    modMate n s0 u = iterBaseGenWalk n s0 g d0 K := by
  rcases hw with ⟨j, hjK, hu_eq | hu_eq⟩
  · cases j with
    | zero =>
        rw [hu_eq] at hAct_mate
        exact False.elim (hdef0 hAct_mate)
    | succ j' =>
        left
        refine ⟨j', Nat.lt_of_succ_lt hjK, Or.inr ?_⟩
        rw [hu_eq]
        change modMate n s0 (modMate n s0 (modMate n g (iterBaseGenWalk n s0 g d0 j'))) = _
        exact modMate_invol n s0 _ (modMate_lt n g _ (iterBaseGenWalk_lt n s0 g d0 j' hs0 hg hd0) hg) hs0
  · have hstep : modMate n s0 u = iterBaseGenWalk n s0 g d0 (j + 1) := by
      rw [hu_eq]; rfl
    by_cases hlt : j + 1 < K
    · exact Or.inl ⟨j + 1, hlt, Or.inl hstep⟩
    · have heqK : j + 1 = K := Nat.le_antisymm hjK (Nat.not_lt.mp hlt)
      exact Or.inr (heqK ▸ hstep)

theorem bridgePairLayer_closed (n g_br e1 e2 u : Nat)
    (hg : g_br < n) (he1 : e1 < n) (he2 : e2 < n)
    (hsum : (e1 + e2) % n = g_br)
    (hb : bridgePairLayer e1 e2 u) :
    bridgePairLayer e1 e2 (modMate n g_br u) := by
  rcases hb with hu1 | hu2
  · rw [hu1]
    exact Or.inr ((eq_modMate_iff n g_br e1 e2 he1 he2 hg).mp hsum).symm
  · rw [hu2]
    have hsum_symm : (e2 + e1) % n = g_br := by rw [Nat.add_comm]; exact hsum
    exact Or.inl ((eq_modMate_iff n g_br e2 e1 he2 he1 hg).mp hsum_symm).symm

theorem walkExit_s0_mate_mem_or_nonact
    (n s0 g d0 K : Nat) (Act : Nat → Prop)
    (hs0 : s0 < n) (hg : g < n) (hd0 : d0 < n)
    (hdef0 : ¬ Act (modMate n s0 d0)) :
    let e := iterBaseGenWalk n s0 g d0 K
    Act (modMate n s0 e) → walkLayerPred n s0 g d0 K (modMate n s0 e) := by
  dsimp only
  cases K with
  | zero =>
      intro hAct_s0
      exact False.elim (hdef0 hAct_s0)
  | succ m =>
      intro _hAct_s0
      refine ⟨m, Nat.lt_succ_self m, Or.inr ?_⟩
      change modMate n s0 (modMate n s0 (modMate n g (iterBaseGenWalk n s0 g d0 m))) = _
      exact modMate_invol n s0 _ (modMate_lt n g _ (iterBaseGenWalk_lt n s0 g d0 m hs0 hg hd0) hg) hs0

/-- **Single-Walk 2-Defect `D_4`-Absorbing Theorem (`single_d4_walk_has_four_regular`)**:
    When a single `(m1 + 1)`-step `(M_{g1}, M_{s0})` walk from defect `d1` exits into `D_4`
    and absorbs all `M_{s0}`-defects on `D_5`, `Cay+(Z_n, [s0, s2, s3, s4, s5])` has a 4-regular subgraph. -/
theorem single_d4_walk_has_four_regular
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (g1 d1 m1 : Nat)
    (hg1_mem : g1 ∈ [s0, s2, s3, s4, s5])
    (hd1_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d1)
    (hd1_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d1))
    (hW1_d5 : ∀ u, walkLayerPred n s0 g1 d1 (m1 + 1) u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hExit1 : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 g1 d1 (m1 + 1)))
    (hAllDefects : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) →
      u = d1 ∨ u = modMate n g1 (iterBaseGenWalk n s0 g1 d1 m1)) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  apply d5_four_regular_of_multi_layer_walks n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45
    1 (fun _ => g1) (fun _ u => walkLayerPred n s0 g1 d1 (m1 + 1) u)
    (fun _ _ => hg1_mem)
    (fun _ _ u hPu => hW1_d5 u hPu)
    (fun i hi j hj hij => by omega)
  · intro _ _ u hPu
    exact walkLayerPred_closed n s0 g1 d1 (m1 + 1) u hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hPu
  · intro u hu hndef
    rcases hAllDefects u hu hndef with hu_eq | hu_eq <;> rw [hu_eq]
    · exact ⟨0, by omega, walkLayerPred_start n s0 g1 d1 (m1 + 1) (by omega)⟩
    · exact ⟨0, by omega, walkLayerPred_end_mem n s0 g1 d1 m1⟩
  · intro _ _ u hPu hAct_s0
    rcases walkLayerPred_exit_step n s0 g1 d1 (m1 + 1) u (isDeg5Vertex n S)
      hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hd1_def hPu hAct_s0 with hmem | hexit
    · exact ⟨0, by omega, hmem⟩
    · exact False.elim (hExit1 (hexit ▸ hAct_s0))

/-- **Two-Disjoint-Walk 4-Defect Theorem (`two_disjoint_d4_walks_has_four_regular`)**:
    Covers BOTH `4DIVN_S5_ODD1_AND_ODD2` / `4K2_M2` two-walk absorptions (`s0 in S_even`) AND
    non-twin `cross_fiber` + `same_fiber` 2-defect `4K2_M4` walks (`s0 = m` on `Z_{2m}`, 4 defects). -/
theorem two_disjoint_d4_walks_has_four_regular
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (g1 g2 d1 d2 m1 m2 : Nat)
    (hg1_mem : g1 ∈ [s0, s2, s3, s4, s5])
    (hg2_mem : g2 ∈ [s0, s2, s3, s4, s5])
    (hd1_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d1)
    (hd2_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d2)
    (hd1_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d1))
    (hd2_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d2))
    (hW1_d5 : ∀ u, walkLayerPred n s0 g1 d1 (m1 + 1) u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hW2_d5 : ∀ u, walkLayerPred n s0 g2 d2 (m2 + 1) u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hDisj12 : ∀ u, walkLayerPred n s0 g1 d1 (m1 + 1) u → ¬ walkLayerPred n s0 g2 d2 (m2 + 1) u)
    (hExit1 : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 g1 d1 (m1 + 1)))
    (hExit2 : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 g2 d2 (m2 + 1)))
    (hAllDefects : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) →
      u = d1 ∨ u = modMate n g1 (iterBaseGenWalk n s0 g1 d1 m1) ∨
      u = d2 ∨ u = modMate n g2 (iterBaseGenWalk n s0 g2 d2 m2)) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  let g : Nat → Nat := fun i => if i = 0 then g1 else g2
  let P : Nat → Nat → Prop := fun i u =>
    if i = 0 then walkLayerPred n s0 g1 d1 (m1 + 1) u
    else walkLayerPred n s0 g2 d2 (m2 + 1) u
  apply d5_four_regular_of_multi_layer_walks n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45
    2 g P
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact hg1_mem
    · simp only [g, if_false_eq hi0]; exact hg2_mem
  · intro i hi u hPu
    by_cases hi0 : i = 0
    · subst hi0; exact hW1_d5 u hPu
    · simp only [P, if_false_eq hi0] at hPu; exact hW2_d5 u hPu
  · intro i hi j hj hij u hPi hPj
    by_cases hi0 : i = 0
    · have hj1 : j ≠ 0 := by omega
      subst hi0; simp only [P, if_true_eq rfl, if_false_eq hj1] at hPi hPj
      exact hDisj12 u hPi hPj
    · have hj0 : j = 0 := by omega
      subst hj0; simp only [P, if_false_eq hi0, if_true_eq rfl] at hPi hPj
      exact hDisj12 u hPj hPi
  · intro i hi u hPu
    by_cases hi0 : i = 0
    · subst hi0
      exact walkLayerPred_closed n s0 g1 d1 (m1 + 1) u hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hPu
    · simp only [P, g, if_false_eq hi0] at hPu ⊢
      exact walkLayerPred_closed n s0 g2 d2 (m2 + 1) u hs0 (hs_lt g2 hg2_mem) hd2_d5.1 hPu
  · intro u hu hndef
    rcases hAllDefects u hu hndef with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
    · exact ⟨0, by omega, walkLayerPred_start n s0 g1 d1 (m1 + 1) (by omega)⟩
    · exact ⟨0, by omega, walkLayerPred_end_mem n s0 g1 d1 m1⟩
    · exact ⟨1, by omega, walkLayerPred_start n s0 g2 d2 (m2 + 1) (by omega)⟩
    · exact ⟨1, by omega, walkLayerPred_end_mem n s0 g2 d2 m2⟩
  · intro i hi u hPu hAct_s0
    by_cases hi0 : i = 0
    · subst hi0
      rcases walkLayerPred_exit_step n s0 g1 d1 (m1 + 1) u (isDeg5Vertex n S)
        hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hd1_def hPu hAct_s0 with hmem | hexit
      · exact ⟨0, by omega, hmem⟩
      · exact False.elim (hExit1 (hexit ▸ hAct_s0))
    · simp only [P, if_false_eq hi0] at hPu
      rcases walkLayerPred_exit_step n s0 g2 d2 (m2 + 1) u (isDeg5Vertex n S)
        hs0 (hs_lt g2 hg2_mem) hd2_d5.1 hd2_def hPu hAct_s0 with hmem | hexit
      · exact ⟨1, by omega, hmem⟩
      · exact False.elim (hExit2 (hexit ▸ hAct_s0))

/-- **General-`(K1, K2)` Two-Walk + Two-Bridge `D_5` Theorem
    (`two_walks_and_two_bridges_four_defects_has_four_regular`)**:
    Unifies `4K2_M2`, `4DIVN_S5_ODD1_AND_ODD2`, and bridged non-twin `4K2_M4` for arbitrary
    walk lengths `K1, K2 >= 0` (including `K1 = 0` or `K2 = 0`). -/
theorem two_walks_and_two_bridges_four_defects_has_four_regular
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (g1 g2 gbr1 gbr2 d1 d2 d3 d4 K1 K2 : Nat)
    (hg1_mem : g1 ∈ [s0, s2, s3, s4, s5])
    (hg2_mem : g2 ∈ [s0, s2, s3, s4, s5])
    (hgbr1_mem : gbr1 ∈ [s0, s2, s3, s4, s5])
    (hgbr2_mem : gbr2 ∈ [s0, s2, s3, s4, s5])
    (hd1_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d1)
    (hd2_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d2)
    (hd3_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d3)
    (hd4_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] d4)
    (hd1_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d1))
    (hd2_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d2))
    (hd3_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d3))
    (hd4_def : ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 d4))
    (hW1_d5 : ∀ u, walkLayerPred n s0 g1 d1 K1 u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hW2_d5 : ∀ u, walkLayerPred n s0 g2 d2 K2 u → isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (he1_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 g1 d1 K1))
    (he2_d5 : isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 g2 d2 K2))
    (hbr1_sum : (iterBaseGenWalk n s0 g1 d1 K1 + iterBaseGenWalk n s0 g2 d2 K2) % n = gbr1)
    (hbr2_sum : (d3 + d4) % n = gbr2)
    (hDisj_W1_W2 : ∀ u, walkLayerPred n s0 g1 d1 K1 u → ¬ walkLayerPred n s0 g2 d2 K2 u)
    (hDisj_W1_B1 : ∀ u, walkLayerPred n s0 g1 d1 K1 u →
      ¬ bridgePairLayer (iterBaseGenWalk n s0 g1 d1 K1) (iterBaseGenWalk n s0 g2 d2 K2) u)
    (hDisj_W1_B2 : ∀ u, walkLayerPred n s0 g1 d1 K1 u → ¬ bridgePairLayer d3 d4 u)
    (hDisj_W2_B1 : ∀ u, walkLayerPred n s0 g2 d2 K2 u →
      ¬ bridgePairLayer (iterBaseGenWalk n s0 g1 d1 K1) (iterBaseGenWalk n s0 g2 d2 K2) u)
    (hDisj_W2_B2 : ∀ u, walkLayerPred n s0 g2 d2 K2 u → ¬ bridgePairLayer d3 d4 u)
    (hDisj_B1_B2 : ∀ u,
      bridgePairLayer (iterBaseGenWalk n s0 g1 d1 K1) (iterBaseGenWalk n s0 g2 d2 K2) u →
      ¬ bridgePairLayer d3 d4 u)
    (hAllDefects : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) →
      u = d1 ∨ u = d2 ∨ u = d3 ∨ u = d4) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  let e1 := iterBaseGenWalk n s0 g1 d1 K1
  let e2 := iterBaseGenWalk n s0 g2 d2 K2
  let g := layerGen4 s0 g1 g2 gbr1 gbr2
  let P : Nat → Nat → Prop
    | 0 => walkLayerPred n s0 g1 d1 K1
    | 1 => walkLayerPred n s0 g2 d2 K2
    | 2 => bridgePairLayer e1 e2
    | 3 => bridgePairLayer d3 d4
    | _ => fun _ => False
  apply d5_four_regular_of_multi_layer_walks n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45
    4 g P
  · intro i hi
    match i with
    | 0 => exact hg1_mem
    | 1 => exact hg2_mem
    | 2 => exact hgbr1_mem
    | 3 => exact hgbr2_mem
    | _ + 4 => omega
  · intro i hi u hPu
    match i with
    | 0 => exact hW1_d5 u hPu
    | 1 => exact hW2_d5 u hPu
    | 2 => rcases hPu with rfl | rfl; exact he1_d5; exact he2_d5
    | 3 => rcases hPu with rfl | rfl; exact hd3_d5; exact hd4_d5
    | _ + 4 => omega
  · intro i hi j hj hij u hPi hPj
    match i, j with
    | 0, 0 => exact False.elim (hij rfl)
    | 0, 1 => exact hDisj_W1_W2 u hPi hPj
    | 0, 2 => exact hDisj_W1_B1 u hPi hPj
    | 0, 3 => exact hDisj_W1_B2 u hPi hPj
    | 1, 0 => exact hDisj_W1_W2 u hPj hPi
    | 1, 1 => exact False.elim (hij rfl)
    | 1, 2 => exact hDisj_W2_B1 u hPi hPj
    | 1, 3 => exact hDisj_W2_B2 u hPi hPj
    | 2, 0 => exact hDisj_W1_B1 u hPj hPi
    | 2, 1 => exact hDisj_W2_B1 u hPj hPi
    | 2, 2 => exact False.elim (hij rfl)
    | 2, 3 => exact hDisj_B1_B2 u hPi hPj
    | 3, 0 => exact hDisj_W1_B2 u hPj hPi
    | 3, 1 => exact hDisj_W2_B2 u hPj hPi
    | 3, 2 => exact hDisj_B1_B2 u hPj hPi
    | 3, 3 => exact False.elim (hij rfl)
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  · intro i hi u hPu
    match i with
    | 0 => exact walkLayerPred_closed n s0 g1 d1 K1 u hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hPu
    | 1 => exact walkLayerPred_closed n s0 g2 d2 K2 u hs0 (hs_lt g2 hg2_mem) hd2_d5.1 hPu
    | 2 => exact bridgePairLayer_closed n gbr1 e1 e2 u (hs_lt gbr1 hgbr1_mem) he1_d5.1 he2_d5.1 hbr1_sum hPu
    | 3 => exact bridgePairLayer_closed n gbr2 d3 d4 u (hs_lt gbr2 hgbr2_mem) hd3_d5.1 hd4_d5.1 hbr2_sum hPu
    | _ + 4 => omega
  · intro u hu hndef
    rcases hAllDefects u hu hndef with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
    · cases K1 with
      | zero => exact ⟨2, by omega, Or.inl rfl⟩
      | succ m1 => exact ⟨0, by omega, walkLayerPred_start n s0 g1 d1 (m1 + 1) (by omega)⟩
    · cases K2 with
      | zero => exact ⟨2, by omega, Or.inr rfl⟩
      | succ m2 => exact ⟨1, by omega, walkLayerPred_start n s0 g2 d2 (m2 + 1) (by omega)⟩
    · exact ⟨3, by omega, Or.inl rfl⟩
    · exact ⟨3, by omega, Or.inr rfl⟩
  · intro i hi u hPu hAct_s0
    match i with
    | 0 =>
        rcases walkLayerPred_exit_step n s0 g1 d1 K1 u (isDeg5Vertex n S)
          hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hd1_def hPu hAct_s0 with hmem | hexit
        · exact ⟨0, by omega, hmem⟩
        · exact ⟨2, by omega, Or.inl hexit⟩
    | 1 =>
        rcases walkLayerPred_exit_step n s0 g2 d2 K2 u (isDeg5Vertex n S)
          hs0 (hs_lt g2 hg2_mem) hd2_d5.1 hd2_def hPu hAct_s0 with hmem | hexit
        · exact ⟨1, by omega, hmem⟩
        · exact ⟨2, by omega, Or.inr hexit⟩
    | 2 =>
        rcases hPu with rfl | rfl
        · exact ⟨0, by omega, walkExit_s0_mate_mem_or_nonact n s0 g1 d1 K1 (isDeg5Vertex n S)
            hs0 (hs_lt g1 hg1_mem) hd1_d5.1 hd1_def hAct_s0⟩
        · exact ⟨1, by omega, walkExit_s0_mate_mem_or_nonact n s0 g2 d2 K2 (isDeg5Vertex n S)
            hs0 (hs_lt g2 hg2_mem) hd2_d5.1 hd2_def hAct_s0⟩
    | 3 =>
        rcases hPu with rfl | rfl
        · exact False.elim (hd3_def hAct_s0)
        · exact False.elim (hd4_def hAct_s0)
    | _ + 4 => omega

/-- **4-Defect `8`-Endpoint Cascade Engine (`four_disjoint_d4_walks_eight_defects_has_four_regular`)**:
    Formalizes the `L = 4` `Z_{2m}` non-twin alternating-walk cascade absorbing all `8` `M_{s0}`-defects
    (such as `s0 = m` in 4-defect `4K2_M4`, which empirically closes `814 / 814 = 100.0%` of non-`B_3`
    4-defect sets across `m = 9..23`). -/
theorem four_disjoint_d4_walks_eight_defects_has_four_regular
    (n s0 s2 s3 s4 s5 : Nat)
    (hs0 : s0 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd02 : s0 ≠ s2) (hd03 : s0 ≠ s3) (hd04 : s0 ≠ s4) (hd05 : s0 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (g : Nat → Nat) (d : Nat → Nat) (m : Nat → Nat)
    (hg_mem : ∀ i < 4, g i ∈ [s0, s2, s3, s4, s5])
    (hd_d5 : ∀ i < 4, isDeg5Vertex n [s0, s2, s3, s4, s5] (d i))
    (hd_def : ∀ i < 4, ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 (d i)))
    (hW_d5 : ∀ i < 4, ∀ u, walkLayerPred n s0 (g i) (d i) (m i + 1) u →
      isDeg5Vertex n [s0, s2, s3, s4, s5] u)
    (hW_disj : ∀ i < 4, ∀ j < 4, i ≠ j → ∀ u,
      walkLayerPred n s0 (g i) (d i) (m i + 1) u →
      ¬ walkLayerPred n s0 (g j) (d j) (m j + 1) u)
    (hW_exit : ∀ i < 4,
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (iterBaseGenWalk n s0 (g i) (d i) (m i + 1)))
    (hAllDefects : ∀ u, isDeg5Vertex n [s0, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s0, s2, s3, s4, s5] (modMate n s0 u) →
      ∃ i < 4, u = d i ∨ u = modMate n (g i) (iterBaseGenWalk n s0 (g i) (d i) (m i))) :
    HasFourRegularWitness n [s0, s2, s3, s4, s5] := by
  let S := [s0, s2, s3, s4, s5]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  let P : Nat → Nat → Prop := fun i u => walkLayerPred n s0 (g i) (d i) (m i + 1) u
  apply d5_four_regular_of_multi_layer_walks n s0 s2 s3 s4 s5
    hs0 hs2 hs3 hs4 hs5 hd02 hd03 hd04 hd05 hd23 hd24 hd25 hd34 hd35 hd45
    4 g P hg_mem hW_d5 hW_disj
  · intro i hi u hPu
    exact walkLayerPred_closed n s0 (g i) (d i) (m i + 1) u
      hs0 (hs_lt (g i) (hg_mem i hi)) (hd_d5 i hi).1 hPu
  · intro u hu hndef
    rcases hAllDefects u hu hndef with ⟨i, hi, rfl | rfl⟩
    · exact ⟨i, hi, walkLayerPred_start n s0 (g i) (d i) (m i + 1) (by omega)⟩
    · exact ⟨i, hi, walkLayerPred_end_mem n s0 (g i) (d i) (m i)⟩
  · intro i hi u hPu hAct_s0
    rcases walkLayerPred_exit_step n s0 (g i) (d i) (m i + 1) u (isDeg5Vertex n S)
      hs0 (hs_lt (g i) (hg_mem i hi)) (hd_d5 i hi).1 (hd_def i hi) hPu hAct_s0 with hmem | hexit
    · exact ⟨i, hi, hmem⟩
    · exact False.elim (hW_exit i hi (hexit ▸ hAct_s0))

/-! #### Concrete Unconditional Family & Sporadic Closures via Section 2 Walk Engine -/

private theorem div4_half_period_d4_iff
    (k r1 r2 g4 g5 u : Nat)
    (_hk : 2 ≤ k) (hr1_pos : 0 < r1) (hr1_lt : r1 < 2 * k)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 2 * k)
    (hg4_lt : g4 < 4 * k) (hg5_lt : g5 < 4 * k)
    (hg5_odd : g5 % 2 = 1)
    (hg4_case : g4 % 2 = 1 ∨ g4 = 2 * k)
    (hu : u < 4 * k) :
    isSelfLoopVertex (4 * k) [0, 2 * r1, 2 * r2, g4, g5] u ↔
      (u = 0 ∨ u = 2 * k ∨ u = r1 ∨ u = r1 + 2 * k ∨ u = r2 ∨ u = r2 + 2 * k ∨
       (g4 = 2 * k ∧ (u = k ∨ u = 3 * k))) := by
  unfold isSelfLoopVertex
  have h2u_iff : ∀ s < 4 * k, (2 * u) % (4 * k) = s ↔ (2 * u = s ∨ 2 * u = s + 4 * k) := by
    intro s hs
    have h := add_mod_eq_iff (4 * k) u u s hu hu hs
    rw [show u + u = 2 * u by omega] at h; exact h
  constructor
  · rintro ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h
    · rw [h2u_iff 0 (by omega)] at h; omega
    · rw [h2u_iff (2 * r1) (by omega)] at h; omega
    · rw [h2u_iff (2 * r2) (by omega)] at h; omega
    · rw [h2u_iff g4 hg4_lt] at h
      rcases hg4_case with hodd | heq2k
      · omega
      · subst heq2k; omega
    · rw [h2u_iff g5 hg5_lt] at h; omega
  · intro hcases
    refine ⟨hu, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | ⟨hg4_eq, hu_eq | hu_eq⟩
    · rw [hu_eq]; left; simp
    · rw [hu_eq]; left; rw [show 2 * (2 * k) = 4 * k by omega, Nat.mod_self]
    · rw [hu_eq]; right; left; exact Nat.mod_eq_of_lt (by omega)
    · rw [hu_eq]; right; left
      rw [show 2 * (r1 + 2 * k) = 2 * r1 + 4 * k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hu_eq]; right; right; left; exact Nat.mod_eq_of_lt (by omega)
    · rw [hu_eq]; right; right; left
      rw [show 2 * (r2 + 2 * k) = 2 * r2 + 4 * k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hu_eq, hg4_eq]; right; right; right; left
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hu_eq, hg4_eq]; right; right; right; left
      rw [show 2 * (3 * k) = 2 * k + 4 * k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)

/-- **Unified Infinite-`k` Half-Period Even-Pair Closure Across `4DIVN_S5_ODD2` & `4DIVN_S5_ODD1`
    (`div4_half_period_evens_unified_has_four_regular`)**:
    For ALL `k >= 2`, ALL `0 < r1 != r2 < 2*k` with `r1 + r2 = k` or `r1 + r2 = 3*k`, ANY odd `o2 < 4*k`,
    and ANY `g4 < 4*k` (`g4 != o2`) that is EITHER odd (`4DIVN_S5_ODD2`) OR `2*k` (`4DIVN_S5_ODD1`!),
    `two_disjoint_d4_walks_has_four_regular` (`m1 = 0, m2 = 0`, two `1`-step `D_4`-absorbing walks)
    yields a 4-regular subgraph for all `k`. -/
theorem div4_half_period_evens_unified_has_four_regular
    (k r1 r2 g4 o2 : Nat)
    (hk : 2 ≤ k)
    (hr1_pos : 0 < r1) (hr1_lt : r1 < 2 * k)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 2 * k)
    (hr_ne : r1 ≠ r2)
    (hr_sum : r1 + r2 = k ∨ r1 + r2 = 3 * k)
    (hg4_lt : g4 < 4 * k) (ho2_lt : o2 < 4 * k)
    (ho2_odd : o2 % 2 = 1)
    (hg4_ne_o2 : g4 ≠ o2)
    (hg4_case : g4 % 2 = 1 ∨ g4 = 2 * k) :
    HasFourRegularWitness (4 * k) [0, 2 * r1, 2 * r2, g4, o2] := by
  let n := 4 * k
  let S := [0, 2 * r1, 2 * r2, g4, o2]
  have hr1_ne_k : r1 ≠ k := by omega
  have hr2_ne_k : r2 ≠ k := by omega
  have hd5_iff : ∀ u < n, isDeg5Vertex n S u ↔
      (u ≠ 0 ∧ u ≠ 2 * k ∧ u ≠ r1 ∧ u ≠ r1 + 2 * k ∧ u ≠ r2 ∧ u ≠ r2 + 2 * k ∧
       ¬ (g4 = 2 * k ∧ (u = k ∨ u = 3 * k))) := by
    intro u hu
    unfold isDeg5Vertex
    rw [div4_half_period_d4_iff k r1 r2 g4 o2 u hk hr1_pos hr1_lt hr2_pos hr2_lt
      hg4_lt ho2_lt ho2_odd hg4_case hu]
    exact ⟨fun ⟨_, hn⟩ => by omega, fun h => ⟨hu, by omega⟩⟩

  have hm_g1 : modMate n (2 * r1) (2 * k - r2) = 4 * k - r2 := by
    apply ((eq_modMate_iff n (2 * r1) (2 * k - r2) (4 * k - r2)
      (by omega) (by omega) (by omega)).mp ?_).symm
    rw [add_mod_eq_iff n (2 * k - r2) (4 * k - r2) (2 * r1) (by omega) (by omega) (by omega)]
    omega
  have hm_g2 : modMate n (2 * r2) (2 * k - r1) = 4 * k - r1 := by
    apply ((eq_modMate_iff n (2 * r2) (2 * k - r1) (4 * k - r1)
      (by omega) (by omega) (by omega)).mp ?_).symm
    rw [add_mod_eq_iff n (2 * k - r1) (4 * k - r1) (2 * r2) (by omega) (by omega) (by omega)]
    omega
  have hm0_pos : ∀ u, 0 < u → u < n → modMate n 0 u = n - u := by
    intro u hu0 hun; unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
  have hexit1 : iterBaseGenWalk n 0 (2 * r1) (2 * k - r2) 1 = r2 := by
    change modMate n 0 (modMate n (2 * r1) (2 * k - r2)) = r2
    rw [hm_g1, hm0_pos (4 * k - r2) (by omega) (by omega)]; dsimp [n]; omega
  have hexit2 : iterBaseGenWalk n 0 (2 * r2) (2 * k - r1) 1 = r1 := by
    change modMate n 0 (modMate n (2 * r2) (2 * k - r1)) = r1
    rw [hm_g2, hm0_pos (4 * k - r1) (by omega) (by omega)]; dsimp [n]; omega
  have hw1_iff : ∀ u, walkLayerPred n 0 (2 * r1) (2 * k - r2) 1 u ↔
      (u = 2 * k - r2 ∨ u = 4 * k - r2) := by
    intro u; unfold walkLayerPred
    constructor
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0; change u = 2 * k - r2 ∨ u = modMate n (2 * r1) (2 * k - r2) at h
      rw [hm_g1] at h; exact h
    · intro h
      refine ⟨0, by omega, ?_⟩
      change u = 2 * k - r2 ∨ u = modMate n (2 * r1) (2 * k - r2)
      rw [hm_g1]; exact h
  have hw2_iff : ∀ u, walkLayerPred n 0 (2 * r2) (2 * k - r1) 1 u ↔
      (u = 2 * k - r1 ∨ u = 4 * k - r1) := by
    intro u; unfold walkLayerPred
    constructor
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0; change u = 2 * k - r1 ∨ u = modMate n (2 * r2) (2 * k - r1) at h
      rw [hm_g2] at h; exact h
    · intro h
      refine ⟨0, by omega, ?_⟩
      change u = 2 * k - r1 ∨ u = modMate n (2 * r2) (2 * k - r1)
      rw [hm_g2]; exact h
  apply two_disjoint_d4_walks_has_four_regular n 0 (2 * r1) (2 * r2) g4 o2
    (by omega) (by omega) (by omega) hg4_lt ho2_lt
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) hg4_ne_o2
    (2 * r1) (2 * r2) (2 * k - r2) (2 * k - r1) 0 0
    (by simp) (by simp)
  · rw [hd5_iff (2 * k - r2) (by omega)]; omega
  · rw [hd5_iff (2 * k - r1) (by omega)]; omega
  · rw [hm0_pos (2 * k - r2) (by omega) (by omega), show n - (2 * k - r2) = r2 + 2 * k by omega]
    intro hc; have h := (hd5_iff (r2 + 2 * k) (by omega)).mp hc; omega
  · rw [hm0_pos (2 * k - r1) (by omega) (by omega), show n - (2 * k - r1) = r1 + 2 * k by omega]
    intro hc; have h := (hd5_iff (r1 + 2 * k) (by omega)).mp hc; omega
  · intro u hwu; rw [hw1_iff] at hwu
    rcases hwu with rfl | rfl <;> (rw [hd5_iff _ (by omega)]; omega)
  · intro u hwu; rw [hw2_iff] at hwu
    rcases hwu with rfl | rfl <;> (rw [hd5_iff _ (by omega)]; omega)
  · intro u hw1 hw2; rw [hw1_iff] at hw1; rw [hw2_iff] at hw2; omega
  · rw [hexit1]; intro hc; have h := (hd5_iff r2 (by omega)).mp hc; omega
  · rw [hexit2]; intro hc; have h := (hd5_iff r1 (by omega)).mp hc; omega
  · intro u hu hndef
    rcases (hd5_iff u hu.1).mp hu with ⟨hu_ne0, hu_ne2k, _hu_r1, _hu_r1k, _hu_r2, _hu_r2k, hu_ng4⟩
    have hu_lt4k : u < 4 * k := hu.1
    have hm0_u : modMate n 0 u = 4 * k - u := hm0_pos u (by omega) hu.1
    rw [hm0_u] at hndef
    change u = 2 * k - r2 ∨ u = modMate n (2 * r1) (2 * k - r2) ∨
      u = 2 * k - r1 ∨ u = modMate n (2 * r2) (2 * k - r1)
    rw [hm_g1, hm_g2]
    by_cases hc1 : 4 * k - u = r1
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · by_cases hc2 : 4 * k - u = r1 + 2 * k
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · by_cases hc3 : 4 * k - u = r2
        · exact Or.inr (Or.inl (by omega))
        · by_cases hc4 : 4 * k - u = r2 + 2 * k
          · exact Or.inl (by omega)
          · exfalso; apply hndef
            rw [hd5_iff (4 * k - u) (by omega)]
            refine ⟨by omega, by omega, hc1, hc2, hc3, hc4, ?_⟩
            rintro ⟨hg4_eq, hk1 | hk3⟩
            · exact hu_ng4 ⟨hg4_eq, Or.inr (by omega)⟩
            · exact hu_ng4 ⟨hg4_eq, Or.inl (by omega)⟩

theorem div4_half_period_evens_two_odds_has_four_regular
    (k r1 r2 o1 o2 : Nat) (hk : 2 ≤ k)
    (hr1_pos : 0 < r1) (hr1_lt : r1 < 2 * k)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 2 * k)
    (hr_ne : r1 ≠ r2) (hr_sum : r1 + r2 = k ∨ r1 + r2 = 3 * k)
    (ho1_lt : o1 < 4 * k) (ho2_lt : o2 < 4 * k)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho_ne : o1 ≠ o2) :
    HasFourRegularWitness (4 * k) [0, 2 * r1, 2 * r2, o1, o2] :=
  div4_half_period_evens_unified_has_four_regular k r1 r2 o1 o2 hk
    hr1_pos hr1_lt hr2_pos hr2_lt hr_ne hr_sum ho1_lt ho2_lt ho2_odd ho_ne (Or.inl ho1_odd)

theorem div4_half_period_evens_antipodal_one_odd_has_four_regular
    (k r1 r2 o1 : Nat) (hk : 2 ≤ k)
    (hr1_pos : 0 < r1) (hr1_lt : r1 < 2 * k)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 2 * k)
    (hr_ne : r1 ≠ r2) (hr_sum : r1 + r2 = k ∨ r1 + r2 = 3 * k)
    (ho1_lt : o1 < 4 * k) (ho1_odd : o1 % 2 = 1) :
    HasFourRegularWitness (4 * k) [0, 2 * r1, 2 * r2, 2 * k, o1] :=
  div4_half_period_evens_unified_has_four_regular k r1 r2 (2 * k) o1 hk
    hr1_pos hr1_lt hr2_pos hr2_lt hr_ne hr_sum (by omega) ho1_lt ho1_odd (by omega) (Or.inr rfl)

/-- **Closure of the Sole Non-`span4` Orbit in `4K2_M2` (`mod4_2_m2_sporadic_n14_has_four_regular`)**:
    In `Cay+(Z_14, [0, 1, 3, 8, 10])`, vertices `3, 10 in D_5` are isolated in `G[D_5]`; deleting
    `B = {0}` leaves `A(B) = {2, 6, 9, 13}`, where `s0 = 8` (`L = 0` layers!) is an exact 1-factor. -/
theorem mod4_2_m2_sporadic_n14_has_four_regular :
    HasFourRegularWitness 14 [8, 0, 1, 3, 10] := by
  let S := [8, 0, 1, 3, 10]
  let B : Nat → Prop := fun u => u = 0
  have hd4_iff : ∀ u < 14, isSelfLoopVertex 14 S u ↔
      (u = 0 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 11 ∨ u = 12) := by
    intro u hu; unfold isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hadj0_iff : ∀ u < 14, CayleyPlusAdj 14 S u 0 ↔
      (u = 1 ∨ u = 3 ∨ u = 8 ∨ u = 10) := by
    intro u hu; unfold CayleyPlusAdj
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hact_iff : ∀ u, activeDeg5 14 S B u ↔ (u = 2 ∨ u = 6 ∨ u = 9 ∨ u = 13) := by
    intro u; unfold activeDeg5 isDeg5Vertex B
    by_cases hu : u < 14
    · rw [hd4_iff u hu]
      constructor
      · rintro ⟨⟨_, hnd4⟩, hnu0, hnadj⟩
        have hna : ¬ (u = 1 ∨ u = 3 ∨ u = 8 ∨ u = 10) :=
          fun c => hnadj 0 rfl ((hadj0_iff u hu).mpr c)
        by_cases h7 : u < 7 <;> omega
      · intro h; refine ⟨⟨hu, by omega⟩, by omega, ?_⟩
        intro v hv hadj; subst hv
        have hc := (hadj0_iff u hu).mp hadj; omega
    · exact ⟨fun h => False.elim (hu h.1.1), fun h => by omega⟩
  apply b_support_four_regular_of_multi_layer_walks 14 8 0 1 3 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    B (fun u hu => by dsimp [B] at hu; omega) ⟨1, by omega, by dsimp [B]; omega⟩
    (fun u hd4 hnb v hv hadj => by
      dsimp [B] at hv hnb; subst hv
      have c1 := (hd4_iff u hd4.1).mp hd4
      have c2 := (hadj0_iff u hd4.1).mp hadj; omega)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by dsimp [B] at hv1 hv2; omega)
    0 (fun _ => 8) (fun _ _ => False)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  · intro u hact hnact
    have hc := (hact_iff u).mp hact
    exfalso; apply hnact
    rw [hact_iff]; unfold modMate; split <;> omega
  · intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)

/-- **Explicit Non-Twin Cross-Fiber `Z_{38}` `4K2_M4` Closure
    (`mod4_2_m4_m19_nontwin_cross_fiber_has_four_regular`)**:
    For `m = 19, n = 38`, `T' = [5, 8, 11, 13]` (`S = [19, 10, 16, 22, 26]`), `|(-T') \ T'| = 2`
    with quotient defects `x_b = 6, x_c = 14`, NO single-generator twin `Z_19` walk exists, yet
    `two_disjoint_d4_walks_has_four_regular` (`s0 = 19, g1 = g2 = 10`, `K1 = K2 = 2`) pairs
    `6 <-> 33 = 14 + 19` (`(6 -> 4; 15 -> 33)`) and `25 = 6 + 19 <-> 14` (`(25 -> 23; 34 -> 14)`)
    across `+19` fibers without `decide`. -/
theorem mod4_2_m4_m19_nontwin_cross_fiber_has_four_regular :
    HasFourRegularWitness 38 [19, 10, 16, 22, 26] := by
  let S := [19, 10, 16, 22, 26]
  have hd5_iff : ∀ u, isDeg5Vertex 38 S u ↔
      (u < 38 ∧ u ≠ 5 ∧ u ≠ 8 ∧ u ≠ 11 ∧ u ≠ 13 ∧ u ≠ 24 ∧ u ≠ 27 ∧ u ≠ 30 ∧ u ≠ 32) := by
    intro u; unfold isDeg5Vertex isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h19 : u < 19 <;> omega
  have hc1_0 : iterBaseGenWalk 38 19 10 6 0 = 6 := rfl
  have hc1_m0 : modMate 38 10 (iterBaseGenWalk 38 19 10 6 0) = 4 := rfl
  have hc1_1 : iterBaseGenWalk 38 19 10 6 1 = 15 := rfl
  have hc1_m1 : modMate 38 10 (iterBaseGenWalk 38 19 10 6 1) = 33 := rfl
  have hc1_2 : iterBaseGenWalk 38 19 10 6 2 = 24 := rfl
  have hc2_0 : iterBaseGenWalk 38 19 10 25 0 = 25 := rfl
  have hc2_m0 : modMate 38 10 (iterBaseGenWalk 38 19 10 25 0) = 23 := rfl
  have hc2_1 : iterBaseGenWalk 38 19 10 25 1 = 34 := rfl
  have hc2_m1 : modMate 38 10 (iterBaseGenWalk 38 19 10 25 1) = 14 := rfl
  have hc2_2 : iterBaseGenWalk 38 19 10 25 2 = 5 := rfl
  have hd1_s0 : modMate 38 19 6 = 13 := rfl
  have hd2_s0 : modMate 38 19 25 = 32 := rfl
  have hw1_iff : ∀ u, walkLayerPred 38 19 10 6 2 u ↔ (u = 6 ∨ u = 4 ∨ u = 15 ∨ u = 33) := by
    intro u; unfold walkLayerPred
    constructor
    · rintro ⟨j, hj, h⟩
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · rw [hc1_m0, hc1_0] at h; omega
      · rw [hc1_m1, hc1_1] at h; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, Or.inl hc1_0.symm⟩
      · exact ⟨0, by omega, Or.inr hc1_m0.symm⟩
      · exact ⟨1, by omega, Or.inl hc1_1.symm⟩
      · exact ⟨1, by omega, Or.inr hc1_m1.symm⟩
  have hw2_iff : ∀ u, walkLayerPred 38 19 10 25 2 u ↔ (u = 25 ∨ u = 23 ∨ u = 34 ∨ u = 14) := by
    intro u; unfold walkLayerPred
    constructor
    · rintro ⟨j, hj, h⟩
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · rw [hc2_m0, hc2_0] at h; omega
      · rw [hc2_m1, hc2_1] at h; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, Or.inl hc2_0.symm⟩
      · exact ⟨0, by omega, Or.inr hc2_m0.symm⟩
      · exact ⟨1, by omega, Or.inl hc2_1.symm⟩
      · exact ⟨1, by omega, Or.inr hc2_m1.symm⟩
  apply two_disjoint_d4_walks_has_four_regular 38 19 10 16 22 26
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    10 10 6 25 1 1 (by simp) (by simp)
  · rw [hd5_iff]; omega
  · rw [hd5_iff]; omega
  · rw [hd1_s0, hd5_iff]; omega
  · rw [hd2_s0, hd5_iff]; omega
  · intro u hw; rw [hw1_iff] at hw; rw [hd5_iff]; omega
  · intro u hw; rw [hw2_iff] at hw; rw [hd5_iff]; omega
  · intro u hw1 hw2; rw [hw1_iff] at hw1; rw [hw2_iff] at hw2; omega
  · rw [hc1_2, hd5_iff]; omega
  · rw [hc2_2, hd5_iff]; omega
  · intro u hu hndef
    rcases (hd5_iff u).mp hu with ⟨hu_lt, h5, h8, h11, h13, h24, h27, h30, h32⟩
    rw [hc1_m1, hc2_m1]
    have hmu_lt : modMate 38 19 u < 38 := modMate_lt 38 19 u hu_lt (by omega)
    by_cases c1 : u = 6
    · exact Or.inl c1
    · by_cases c2 : u = 33
      · exact Or.inr (Or.inl c2)
      · by_cases c3 : u = 25
        · exact Or.inr (Or.inr (Or.inl c3))
        · by_cases c4 : u = 14
          · exact Or.inr (Or.inr (Or.inr c4))
          · exfalso; apply hndef
            rw [hd5_iff]
            have hne_mu : ∀ a b, a < 38 → a + b = 19 ∨ a + b = 57 → u ≠ a → modMate 38 19 u ≠ b := by
              intro a b halt hab hnea; unfold modMate; split <;> omega
            exact ⟨hmu_lt,
              hne_mu 14 5 (by omega) (Or.inl rfl) c4,
              hne_mu 11 8 (by omega) (Or.inl rfl) h11,
              hne_mu 8 11 (by omega) (Or.inl rfl) h8,
              hne_mu 6 13 (by omega) (Or.inl rfl) c1,
              hne_mu 33 24 (by omega) (Or.inr rfl) c2,
              hne_mu 30 27 (by omega) (Or.inr rfl) h30,
              hne_mu 27 30 (by omega) (Or.inr rfl) h27,
              hne_mu 25 32 (by omega) (Or.inr rfl) c3⟩

/-! ### Section 3. `4K2_M3` Pure Lemma-A / `B`-Support Closures (Zero 6-to-5 Selection Claim) -/

/-- Exact linear-arithmetic inverse of `2` modulo an odd modulus `m`: `(2 * halfModOdd m x) % m = x`. -/
def halfModOdd (m x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (x + m) / 2

theorem halfModOdd_lt (m x : Nat) (hm : m % 2 = 1) (hx : x < m) :
    halfModOdd m x < m := by
  unfold halfModOdd; split <;> omega

theorem eq_halfModOdd_iff (m x u : Nat) (hm : m % 2 = 1) (hx : x < m) (hu : u < m) :
    (2 * u) % m = x ↔ u = halfModOdd m x := by
  have h := add_mod_eq_iff m u u x hu hu hx
  rw [show u + u = 2 * u by omega] at h
  rw [h]
  unfold halfModOdd; split <;> omega

/-- **Generalized `3 | m` Two-Coset `|B| = 1` Lemma-A Support Theorem
    (`odd_order_m3_general_two_cosets_mod3_valid_b_support`)**:
    For EVERY odd `d = 2 * q + 1 >= 3` (`q >= 1`) and EVERY `1 <= r < d` (coprime OR non-coprime
    `gcd(r, d)`!), `T' = [0, d, 2*d, r, d + r]` on `Z_{3d}` closes via `|B| = 1`
    (`B = {halfModOdd (3*d) (d + r)}`) and `L = 0` layers (`modMate (3*d) 0`) in Lemma A. -/
theorem odd_order_m3_general_two_cosets_mod3_valid_b_support
    (q r : Nat) (hq : 1 ≤ q) (hr_pos : 1 ≤ r) (hr_lt : r < 2 * q + 1) :
    let d := 2 * q + 1
    let m := 3 * d
    IsValidBSupport m [0, d, 2 * d, r, d + r]
      (fun u => u = halfModOdd m (d + r)) := by
  dsimp only
  let d := 2 * q + 1
  let m := 3 * d
  let S := [0, d, 2 * d, r, d + r]
  let ur := halfModOdd m r
  let b0 := halfModOdd m (d + r)
  let B : Nat → Prop := fun u => u = b0
  have hm_odd : m % 2 = 1 := by dsimp [m, d]; omega
  have hb0_lt : b0 < m := halfModOdd_lt m (d + r) hm_odd (by dsimp [m, d]; omega)
  have hur_lt : ur < m := halfModOdd_lt m r hm_odd (by dsimp [m, d]; omega)
  have hd4_iff : ∀ u < m, isSelfLoopVertex m S u ↔
      (u = 0 ∨ u = d ∨ u = 2 * d ∨ u = ur ∨ u = b0) := by
    intro u hu
    unfold isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    rw [eq_halfModOdd_iff m 0 u hm_odd (by dsimp [m, d]; omega) hu,
        eq_halfModOdd_iff m d u hm_odd (by dsimp [m, d]; omega) hu,
        eq_halfModOdd_iff m (2 * d) u hm_odd (by dsimp [m, d]; omega) hu,
        eq_halfModOdd_iff m r u hm_odd (by dsimp [m, d]; omega) hu,
        eq_halfModOdd_iff m (d + r) u hm_odd (by dsimp [m, d]; omega) hu]
    have h0 : halfModOdd m 0 = 0 := by unfold halfModOdd; simp
    have hd_h : halfModOdd m d = 2 * d := by unfold halfModOdd; dsimp [m, d]; split <;> omega
    have h2d_h : halfModOdd m (2 * d) = d := by unfold halfModOdd; dsimp [m, d]; split <;> omega
    rw [h0, hd_h, h2d_h]
    exact ⟨fun ⟨_, h⟩ => by dsimp [ur, b0]; omega, fun h => ⟨hu, by dsimp [ur, b0] at h; omega⟩⟩
  have hadj_b0_iff : ∀ u < m, CayleyPlusAdj m S u b0 ↔
      (u = modMate m 0 b0 ∨ u = modMate m d b0 ∨
       u = modMate m (2 * d) b0 ∨ u = modMate m r b0) := by
    intro u hu
    have hsym : CayleyPlusAdj m S u b0 ↔ CayleyPlusAdj m S b0 u := by
      unfold CayleyPlusAdj
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, by rw [Nat.add_comm]; exact h4⟩,
             fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, by rw [Nat.add_comm]; exact h4⟩⟩
    rw [hsym, adj_iff_exists_modMate m 0 d (2 * d) r (d + r) b0 u
      (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)
      (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) hb0_lt]
    have hb0_self : modMate m (d + r) b0 = b0 :=
      (modMate_eq_self_iff m (d + r) b0 hb0_lt (by dsimp [m, d]; omega)).mpr
        ((eq_halfModOdd_iff m (d + r) b0 hm_odd (by dsimp [m, d]; omega) hb0_lt).mpr rfl)
    have hne0 := modMate_ne_of_ne m 0 (d + r) b0 hb0_lt (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by dsimp [d]; omega)
    have hned := modMate_ne_of_ne m d (d + r) b0 hb0_lt (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by omega)
    have hne2d := modMate_ne_of_ne m (2 * d) (d + r) b0 hb0_lt (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by dsimp [d]; omega)
    have hner := modMate_ne_of_ne m r (d + r) b0 hb0_lt (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by dsimp [d]; omega)
    rw [hb0_self] at hne0 hned hne2d hner ⊢
    constructor
    · rintro ⟨hne, h1 | h2 | h3 | h4 | h5⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
      · exact False.elim (hne h5)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hne0, Or.inl rfl⟩
      · exact ⟨hned, Or.inr (Or.inl rfl)⟩
      · exact ⟨hne2d, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hner, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hact_iff : ∀ u, activeDeg5 m S B u ↔
      (u < m ∧ u ≠ 0 ∧ u ≠ d ∧ u ≠ 2 * d ∧ u ≠ ur ∧ u ≠ b0 ∧
       u ≠ modMate m 0 b0 ∧ u ≠ modMate m d b0 ∧
       u ≠ modMate m (2 * d) b0 ∧ u ≠ modMate m r b0) := by
    intro u; unfold activeDeg5 isDeg5Vertex B
    by_cases hu : u < m
    · rw [hd4_iff u hu]
      constructor
      · rintro ⟨⟨_, hnd4⟩, hnb0, hnadj⟩
        have hna := fun c => hnadj b0 rfl ((hadj_b0_iff u hu).mpr c)
        exact ⟨hu, by omega, by omega, by omega, by omega, hnb0,
          fun h => hna (Or.inl h), fun h => hna (Or.inr (Or.inl h)),
          fun h => hna (Or.inr (Or.inr (Or.inl h))),
          fun h => hna (Or.inr (Or.inr (Or.inr h)))⟩
      · rintro ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨⟨hu, by omega⟩, h5, ?_⟩
        intro v hv hadj; subst hv
        rcases (hadj_b0_iff u hu).mp hadj with c | c | c | c <;> contradiction
    · exact ⟨fun h => False.elim (hu h.1.1), fun h => False.elim (hu h.1)⟩
  have hb0_mates :
      (r % 2 = 0 →
        ur = r / 2 ∧ b0 = 2 * d + r / 2 ∧
        modMate m 0 b0 = d - r / 2 ∧ modMate m d b0 = 2 * d - r / 2 ∧
        modMate m (2 * d) b0 = 3 * d - r / 2 ∧ modMate m r b0 = d + r / 2) ∧
      (r % 2 ≠ 0 →
        b0 = (d + r) / 2 ∧ ur = d + (d + r) / 2 ∧
        modMate m 0 b0 = 3 * d - (d + r) / 2 ∧ modMate m d b0 = d - (d + r) / 2 ∧
        modMate m (2 * d) b0 = 2 * d - (d + r) / 2 ∧ modMate m r b0 = 2 * d + (d + r) / 2) := by
    constructor
    · intro hre
      have hur_eq : ur = r / 2 := by dsimp [ur]; unfold halfModOdd; rw [if_true_eq hre]
      have hb0_eq : b0 = 2 * d + r / 2 := by
        dsimp [b0]; unfold halfModOdd
        rw [if_false_eq (by dsimp [d]; omega)]; dsimp [m, d]; omega
      refine ⟨hur_eq, hb0_eq, ?_, ?_, ?_, ?_⟩ <;>
        (rw [hb0_eq]; unfold modMate; split <;> (dsimp [m, d] at *; omega))
    · intro hro
      have hb0_eq : b0 = (d + r) / 2 := by
        dsimp [b0]; unfold halfModOdd
        rw [if_true_eq (by dsimp [d]; omega)]
      have hur_eq : ur = d + (d + r) / 2 := by
        dsimp [ur]; unfold halfModOdd
        rw [if_false_eq hro]; dsimp [m, d]; omega
      have h0m : modMate m 0 b0 = 3 * d - (d + r) / 2 := by
        rw [hb0_eq]; unfold modMate; rw [if_false_eq (by dsimp [d]; omega)]; simp [m]
      have hdm : modMate m d b0 = d - (d + r) / 2 := by
        rw [hb0_eq]; unfold modMate; rw [if_true_eq (by dsimp [d]; omega)]
      have h2dm : modMate m (2 * d) b0 = 2 * d - (d + r) / 2 := by
        rw [hb0_eq]; unfold modMate; rw [if_true_eq (by dsimp [d]; omega)]
      have hrm : modMate m r b0 = 2 * d + (d + r) / 2 := by
        rw [hb0_eq]; unfold modMate; rw [if_false_eq (by dsimp [d]; omega)]; dsimp [m, d] at *; omega
      exact ⟨hb0_eq, hur_eq, h0m, hdm, h2dm, hrm⟩
  have hsub_ne : ∀ (u a b : Nat), u < m → a + b = m → u ≠ a → m - u ≠ b := by
    intro u a b hult hsum hnea; omega
  apply valid_b_support_of_multi_layer_walks m S B
    (fun u hu => by dsimp [B] at hu; subst hu; exact hb0_lt)
    ⟨0, by dsimp [m, d]; omega, by dsimp [B, b0]; unfold halfModOdd; dsimp [m, d]; split <;> omega⟩
    (fun u hd4 hnb v hv hadj => by
      dsimp [B] at hv hnb; subst hv
      have hc1 := (hd4_iff u hd4.1).mp hd4
      have hc2 := (hadj_b0_iff u hd4.1).mp hadj
      by_cases hre : r % 2 = 0
      · rcases hb0_mates.1 hre with ⟨e1, e2, e3, e4, e5, e6⟩
        rw [e1, e2] at hc1; rw [e2] at hnb; rw [e3, e4, e5, e6] at hc2
        rcases hc1 with hu1 | hu2 | hu3 | hu4 | hfalse
        · rw [hu1] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu2] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu3] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu4] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · exact hnb hfalse
      · rcases hb0_mates.2 hre with ⟨e1, e2, e3, e4, e5, e6⟩
        rw [e1, e2] at hc1; rw [e1] at hnb; rw [e3, e4, e5, e6] at hc2
        rcases hc1 with hu1 | hu2 | hu3 | hu4 | hfalse
        · rw [hu1] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu2] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu3] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · rw [hu4] at hc2; rcases hc2 with c | c | c | c <;> (dsimp [m, d] at *; omega)
        · exact hnb hfalse)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by dsimp [B] at hv1 hv2; omega)
    (fun s hs => by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> (dsimp [m, d]; omega))
    0 (by simp [S]) 0 (fun _ => 0) (fun _ _ => False)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  · intro u hact hnact
    rcases (hact_iff u).mp hact with ⟨hu_lt, hn0, hnd, hn2d, hnur, hnb0, hnm0, hnmd, hnm2d, hnmr⟩
    have hm0_u : modMate m 0 u = m - u := by
      unfold modMate; rw [if_false_eq (by omega)]; simp
    exfalso; apply hnact
    rw [hact_iff, hm0_u]
    by_cases hre : r % 2 = 0
    · rcases hb0_mates.1 hre with ⟨e1, e2, e3, e4, e5, e6⟩
      rw [e3] at hnm0; rw [e4] at hnmd; rw [e5] at hnm2d; rw [e6] at hnmr; rw [e1] at hnur; rw [e2] at hnb0
      rw [e3, e4, e5, e6, e1, e2]
      refine ⟨by omega, by omega,
        hsub_ne u (2 * d) d hu_lt (by dsimp [m]; omega) hn2d,
        hsub_ne u d (2 * d) hu_lt (by dsimp [m]; omega) hnd,
        hsub_ne u (3 * d - r / 2) (r / 2) hu_lt (by dsimp [m, d]; omega) hnm2d,
        hsub_ne u (d - r / 2) (2 * d + r / 2) hu_lt (by dsimp [m, d]; omega) hnm0,
        hsub_ne u (2 * d + r / 2) (d - r / 2) hu_lt (by dsimp [m, d]; omega) hnb0,
        hsub_ne u (d + r / 2) (2 * d - r / 2) hu_lt (by dsimp [m, d]; omega) hnmr,
        hsub_ne u (r / 2) (3 * d - r / 2) hu_lt (by dsimp [m, d]; omega) hnur,
        hsub_ne u (2 * d - r / 2) (d + r / 2) hu_lt (by dsimp [m, d]; omega) hnmd⟩
    · rcases hb0_mates.2 hre with ⟨e1, e2, e3, e4, e5, e6⟩
      rw [e3] at hnm0; rw [e4] at hnmd; rw [e5] at hnm2d; rw [e6] at hnmr; rw [e1] at hnb0; rw [e2] at hnur
      rw [e3, e4, e5, e6, e1, e2]
      refine ⟨by omega, by omega,
        hsub_ne u (2 * d) d hu_lt (by dsimp [m]; omega) hn2d,
        hsub_ne u d (2 * d) hu_lt (by dsimp [m]; omega) hnd,
        hsub_ne u (2 * d - (d + r) / 2) (d + (d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnm2d,
        hsub_ne u (3 * d - (d + r) / 2) ((d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnm0,
        hsub_ne u ((d + r) / 2) (3 * d - (d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnb0,
        hsub_ne u (2 * d + (d + r) / 2) (d - (d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnmr,
        hsub_ne u (d + (d + r) / 2) (2 * d - (d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnur,
        hsub_ne u (d - (d + r) / 2) (2 * d + (d + r) / 2) hu_lt (by dsimp [m, d]; omega) hnmd⟩
  · intro _ hi; exact False.elim (Nat.not_lt_zero _ hi)

theorem odd_order_m3_general_two_cosets_mod3_has_four_regular
    (q r : Nat) (hq : 1 ≤ q) (hr_pos : 1 ≤ r) (hr_lt : r < 2 * q + 1) :
    let d := 2 * q + 1
    HasFourRegularWitness (3 * d) [0, d, 2 * d, r, d + r] := by
  dsimp only
  exact hasFourRegularWitness_of_valid_b_support (3 * (2 * q + 1))
    0 (2 * q + 1) (2 * (2 * q + 1)) r ((2 * q + 1) + r)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun u => u = halfModOdd (3 * (2 * q + 1)) ((2 * q + 1) + r))
    (odd_order_m3_general_two_cosets_mod3_valid_b_support q r hq hr_pos hr_lt)

/-- **Full Generalized `3 | m` Two-Coset `4K2_M3` Closure (`mod4_2_m3_general_two_cosets_mod3_has_four_regular`)**:
    Closes `Cay+(Z_{6d}, [0, 2*d, 4*d, 2*r, 2*d + 2*r, 4*d + 2*r])` for ALL odd `d = 2*q + 1 >= 3`
    and ALL `1 <= r < d` (coprime or non-coprime, strictly generalizing Turn 5's `r = 1`). -/
theorem mod4_2_m3_general_two_cosets_mod3_has_four_regular
    (q r : Nat) (hq : 1 ≤ q) (hr_pos : 1 ≤ r) (hr_lt : r < 2 * q + 1) :
    let d := 2 * q + 1
    HasFourRegularWitness (6 * d)
      [0, 2 * d, 4 * d, 2 * r, 2 * d + 2 * r, 4 * d + 2 * r] := by
  dsimp only
  have hw5 := odd_order_m3_general_two_cosets_mod3_has_four_regular q r hq hr_pos hr_lt
  have hw_ev := even_dilation_even_coset_lift (3 * (2 * q + 1))
    [0, 2 * q + 1, 2 * (2 * q + 1), r, (2 * q + 1) + r] hw5
  rw [show 2 * (3 * (2 * q + 1)) = 6 * (2 * q + 1) by omega] at hw_ev
  refine HasFourRegularWitness_mono ?_ hw_ev
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

/-- **Doubling-Invariant / Isolated-`D_5` Obstruction & Mandatory `|B| >= 1` Lemma-A Theorem
    (`isolated_d5_no_d5_involutive_mate` & `isolated_d5_valid_b_support_hits_neighbor`)**:
    Whenever `v0 in D_5` has all 5 `modMate` neighbors in `D_4` (as in `2*T' - c == T' mod m` at
    `m = 21: [0,1,4,14,16]` and `m = 31: [1,2,4,8,16]`), `G[D_5]` has NO 1-factor (`B = empty`
    is impossible) and every valid `B`-support must include `v0` or one of its `D_4` neighbors. -/
theorem isolated_d5_no_d5_involutive_mate
    (n s1 s2 s3 s4 s5 v0 : Nat)
    (h1 : s1 < n) (h2 : s2 < n) (h3 : s3 < n) (h4 : s4 < n) (h5 : s5 < n)
    (hv0 : isDeg5Vertex n [s1, s2, s3, s4, s5] v0)
    (hN1 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s1 v0))
    (hN2 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s2 v0))
    (hN3 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s3 v0))
    (hN4 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s4 v0))
    (hN5 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s5 v0)) :
    ¬ ∃ mate : Nat → Nat,
      (∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → isDeg5Vertex n [s1, s2, s3, s4, s5] (mate u)) ∧
      (∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → ((u + mate u) % n) ∈ [s1, s2, s3, s4, s5]) := by
  rintro ⟨mate, hMem, hEdge⟩
  have hm_d5 := hMem v0 hv0
  have hmem := hEdge v0 hv0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · rw [(eq_modMate_iff n s1 v0 (mate v0) hv0.1 hm_d5.1 h1).mp h] at hm_d5; exact hm_d5.2 hN1
  · rw [(eq_modMate_iff n s2 v0 (mate v0) hv0.1 hm_d5.1 h2).mp h] at hm_d5; exact hm_d5.2 hN2
  · rw [(eq_modMate_iff n s3 v0 (mate v0) hv0.1 hm_d5.1 h3).mp h] at hm_d5; exact hm_d5.2 hN3
  · rw [(eq_modMate_iff n s4 v0 (mate v0) hv0.1 hm_d5.1 h4).mp h] at hm_d5; exact hm_d5.2 hN4
  · rw [(eq_modMate_iff n s5 v0 (mate v0) hv0.1 hm_d5.1 h5).mp h] at hm_d5; exact hm_d5.2 hN5

theorem isolated_d5_valid_b_support_hits_neighbor
    (n s1 s2 s3 s4 s5 v0 : Nat) (B : Nat → Prop)
    (h1 : s1 < n) (h2 : s2 < n) (h3 : s3 < n) (h4 : s4 < n) (h5 : s5 < n)
    (hv0 : isDeg5Vertex n [s1, s2, s3, s4, s5] v0)
    (hN1 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s1 v0))
    (hN2 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s2 v0))
    (hN3 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s3 v0))
    (hN4 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s4 v0))
    (hN5 : isSelfLoopVertex n [s1, s2, s3, s4, s5] (modMate n s5 v0))
    (hValid : IsValidBSupport n [s1, s2, s3, s4, s5] B) :
    B v0 ∨ ∃ b, B b ∧ isSelfLoopVertex n [s1, s2, s3, s4, s5] b ∧
      CayleyPlusAdj n [s1, s2, s3, s4, s5] v0 b := by
  let S := [s1, s2, s3, s4, s5]
  rcases Classical.em (B v0) with hBv0 | hnBv0
  · exact Or.inl hBv0
  · right
    rcases Classical.em (∃ b, B b ∧ CayleyPlusAdj n S v0 b) with ⟨b, hBb, hadj⟩ | hnone
    · refine ⟨b, hBb, ?_, hadj⟩
      rcases ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 v0 b h1 h2 h3 h4 h5 hv0.1).mp hadj).2
        with rfl | rfl | rfl | rfl | rfl <;> assumption
    · exfalso
      have hv0_act : activeDeg5 n S B v0 := ⟨hv0, hnBv0, fun v hv hadj => hnone ⟨v, hv, hadj⟩⟩
      rcases hValid.2.2.2.2 with ⟨M, hM_sub, _, hM_perf⟩
      rcases hM_perf v0 hv0_act with ⟨w, hMvw, _⟩
      rcases hM_sub v0 w hMvw with ⟨_, hw_act, hvw_adj⟩
      rcases ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 v0 w h1 h2 h3 h4 h5 hv0.1).mp hvw_adj).2
        with rfl | rfl | rfl | rfl | rfl
      · exact hw_act.1.2 hN1
      · exact hw_act.1.2 hN2
      · exact hw_act.1.2 hN3
      · exact hw_act.1.2 hN4
      · exact hw_act.1.2 hN5

/-- **Closure of the Doubling-Invariant `m = 21` (`n = 42`) Non-`span4` M3 Orbit
    (`odd_order_m21_doubling_five_has_four_regular` & `mod4_2_m3_n42_doubling_six_has_four_regular`)**:
    In `Cay+(Z_21, [16, 0, 1, 4, 14])`, vertex `14 in D_5` has all 5 neighbors `{0, 2, 7, 8, 11}` in `D_4`.
    Deleting `B = {11}` repairs `14` and leaves `A(B) = {1,4,6,9,12,13,15,16,17,18,19,20}`, closed by
    `b_support_four_regular_of_multi_layer_walks` (`s0 = 16`, `L = 1`, `g 0 = 1`, `P 0 = {6, 16, 9, 13}`). -/
theorem odd_order_m21_doubling_five_has_four_regular :
    HasFourRegularWitness 21 [16, 0, 1, 4, 14] := by
  let S := [16, 0, 1, 4, 14]
  let B : Nat → Prop := fun u => u = 11
  have hd4_iff : ∀ u < 21, isSelfLoopVertex 21 S u ↔
      (u = 0 ∨ u = 2 ∨ u = 7 ∨ u = 8 ∨ u = 11) := by
    intro u hu; unfold isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hadj11_iff : ∀ u < 21, CayleyPlusAdj 21 S u 11 ↔
      (u = 3 ∨ u = 5 ∨ u = 10 ∨ u = 14) := by
    intro u hu; unfold CayleyPlusAdj
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hact_iff : ∀ u, activeDeg5 21 S B u ↔
      (u = 1 ∨ u = 4 ∨ u = 6 ∨ u = 9 ∨ u = 12 ∨ u = 13 ∨
       u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20) := by
    intro u; unfold activeDeg5 isDeg5Vertex B
    by_cases hu : u < 21
    · rw [hd4_iff u hu]
      constructor
      · rintro ⟨⟨_, hnd4⟩, hn11, hnadj⟩
        have hna : ¬ (u = 3 ∨ u = 5 ∨ u = 10 ∨ u = 14) :=
          fun c => hnadj 11 rfl ((hadj11_iff u hu).mpr c)
        by_cases h7 : u < 7
        · omega
        · by_cases h14 : u < 14 <;> omega
      · intro h; refine ⟨⟨hu, by omega⟩, by omega, ?_⟩
        intro v hv hadj; subst hv
        have hc := (hadj11_iff u hu).mp hadj; omega
    · exact ⟨fun h => False.elim (hu h.1.1), fun h => by omega⟩
  let P : Nat → Nat → Prop := fun i u => i = 0 ∧ (u = 6 ∨ u = 16 ∨ u = 9 ∨ u = 13)
  apply b_support_four_regular_of_multi_layer_walks 21 16 0 1 4 14
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    B (fun u hu => by dsimp [B] at hu; omega) ⟨0, by omega, by dsimp [B]; omega⟩
    (fun u hd4 hnb v hv hadj => by
      dsimp [B] at hv hnb; subst hv
      have c1 := (hd4_iff u hd4.1).mp hd4
      have c2 := (hadj11_iff u hd4.1).mp hadj; omega)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by dsimp [B] at hv1 hv2; omega)
    1 (fun _ => 1) P
    (fun _ _ => by simp)
    (fun _ _ u hPu => by rw [hact_iff]; dsimp [P] at hPu; omega)
    (fun i hi j hj hij => by omega)
  · intro i hi u hPu
    rcases hPu with ⟨rfl, rfl | rfl | rfl | rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro u hact hnact
    rw [hact_iff] at hact
    refine ⟨0, by omega, rfl, ?_⟩
    rcases hact with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show modMate 21 16 1 = 15 from rfl, hact_iff] at hnact; omega
    · rw [show modMate 21 16 4 = 12 from rfl, hact_iff] at hnact; omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [show modMate 21 16 12 = 4 from rfl, hact_iff] at hnact; omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [show modMate 21 16 15 = 1 from rfl, hact_iff] at hnact; omega
    · exact Or.inr (Or.inl rfl)
    · rw [show modMate 21 16 17 = 20 from rfl, hact_iff] at hnact; omega
    · rw [show modMate 21 16 18 = 19 from rfl, hact_iff] at hnact; omega
    · rw [show modMate 21 16 19 = 18 from rfl, hact_iff] at hnact; omega
    · rw [show modMate 21 16 20 = 17 from rfl, hact_iff] at hnact; omega
  · intro i hi u hPu hact_s0
    rcases hPu with ⟨_, rfl | rfl | rfl | rfl⟩
    · rw [show modMate 21 16 6 = 10 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 21 16 16 = 0 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 21 16 9 = 7 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 21 16 13 = 3 from rfl, hact_iff] at hact_s0; omega

theorem mod4_2_m3_n42_doubling_six_has_four_regular (g6 : Nat) :
    HasFourRegularWitness 42 [0, 2, 8, 28, 32, g6] := by
  have hw_ev := even_dilation_even_coset_lift 21 [16, 0, 1, 4, 14]
    odd_order_m21_doubling_five_has_four_regular
  refine HasFourRegularWitness_mono ?_ hw_ev
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega

end CayleySumMultiLayerWalkBridge

end

#print axioms CayleySumMultiLayerWalkBridge.active_involutive_mate_of_layer_family
#print axioms CayleySumMultiLayerWalkBridge.d5_four_regular_of_multi_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.valid_b_support_of_multi_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.b_support_four_regular_of_multi_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.sub_d5_involutive_mate_iff_four_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.d5_involutive_mate_iff_four_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.active_involutive_mate_iff_four_layer_walks
#print axioms CayleySumMultiLayerWalkBridge.walkLayerPred_closed
#print axioms CayleySumMultiLayerWalkBridge.walkLayerPred_exit_step
#print axioms CayleySumMultiLayerWalkBridge.single_d4_walk_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.two_disjoint_d4_walks_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.two_walks_and_two_bridges_four_defects_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.four_disjoint_d4_walks_eight_defects_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.div4_half_period_evens_unified_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.div4_half_period_evens_two_odds_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.div4_half_period_evens_antipodal_one_odd_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.mod4_2_m2_sporadic_n14_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.mod4_2_m4_m19_nontwin_cross_fiber_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.odd_order_m3_general_two_cosets_mod3_valid_b_support
#print axioms CayleySumMultiLayerWalkBridge.mod4_2_m3_general_two_cosets_mod3_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.isolated_d5_no_d5_involutive_mate
#print axioms CayleySumMultiLayerWalkBridge.isolated_d5_valid_b_support_hits_neighbor
#print axioms CayleySumMultiLayerWalkBridge.odd_order_m21_doubling_five_has_four_regular
#print axioms CayleySumMultiLayerWalkBridge.mod4_2_m3_n42_doubling_six_has_four_regular
