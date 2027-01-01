module

@[expose] public section

/-
OEIS-70136 Turn 9: Berge-Tutte Barrier Sumset/Kneser Bounds, Defect-Anchored Cycle-Stripping
Equivalence, Even-Order Isolated-D5 Master Classification, and Sporadic n=24 / n=28 Lifts
Target toolchain: Pure-Init Lean 4.37.1 (zero Mathlib imports, zero tactic evaluation shortcuts).
-/


namespace CayleySumTurn9BarrierAndKneserBridge

attribute [local instance] Classical.propDecidable

private theorem if_true_eq {α : Sort _} {c : Prop} [Decidable c] {t e : α} (hc : c) :
    (if c then t else e) = t := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

private theorem if_false_eq {α : Sort _} {c : Prop} [Decidable c] {t e : α} (hc : ¬ c) :
    (if c then t else e) = e := by
  split
  · rename_i hpc; exact False.elim (hc hpc)
  · rfl

private theorem dif_true_eq {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (hc : c) :
    (if h : c then t h else e h) = t hc := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

/-! ## Section 1: Core Cayley-Sum Definitions, `countPred`, and Turn 6/8 Bridge Interfaces -/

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

theorem HasFourRegularWitness_mono (n : Nat) (S1 S2 : List Nat)
    (hsub : ∀ s, s ∈ S1 → s ∈ S2) (hw : HasFourRegularWitness n S1) :
    HasFourRegularWitness n S2 := by
  rcases hw with ⟨P, H, hne, hlt, hadj, hsym, hdeg⟩
  refine ⟨P, H, hne, hlt, ?_, hsym, hdeg⟩
  intro u v huv
  rcases hadj u v huv with ⟨hpu, hpv, hu, hv, hne_uv, hmem⟩
  exact ⟨hpu, hpv, hu, hv, hne_uv, hsub _ hmem⟩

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

def isDeg4Vertex (n : Nat) (S : List Nat) (u : Nat) : Prop :=
  u < n ∧ ((2 * u) % n) ∈ S

def isDeg5Vertex (n : Nat) (S : List Nat) (u : Nat) : Prop :=
  u < n ∧ ((2 * u) % n) ∉ S

def isM0Defect (n : Nat) (S : List Nat) (s0 u : Nat) : Prop :=
  isDeg5Vertex n S u ∧ ¬ isDeg5Vertex n S (modMate n s0 u)

def distinct5 (a b c d e : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

def allLt5 (n a b c d e : Nat) : Prop :=
  a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n

def layerGen4 (g0 g1 g2 g3 i : Nat) : Nat :=
  match i with
  | 0 => g0
  | 1 => g1
  | 2 => g2
  | _ => g3

def IsD5InvolutiveMate (n : Nat) (S : List Nat) (mate : Nat → Nat) : Prop :=
  (∀ u, isDeg5Vertex n S u → isDeg5Vertex n S (mate u)) ∧
  (∀ u, isDeg5Vertex n S u → mate u ≠ u) ∧
  (∀ u, isDeg5Vertex n S u → mate (mate u) = u) ∧
  (∀ u, isDeg5Vertex n S u → ((u + mate u) % n) ∈ S)

def IsValidFourLayerFamily (n s0 g0 g1 g2 g3 : Nat) (P : Nat → Nat → Prop) : Prop :=
  let S := [s0, g0, g1, g2, g3]
  (∀ i, i < 4 → ∀ u, P i u → isDeg5Vertex n S u) ∧
  (∀ i j, i < 4 → j < 4 → i ≠ j → ∀ u, P i u → ¬ P j u) ∧
  (∀ i, i < 4 → ∀ u, P i u → P i (modMate n (layerGen4 g0 g1 g2 g3 i) u)) ∧
  (∀ u, isM0Defect n S s0 u → ∃ i, i < 4 ∧ P i u) ∧
  (∀ u, isDeg5Vertex n S u → isDeg5Vertex n S (modMate n s0 u) →
    ((∃ i, i < 4 ∧ P i u) ↔ (∃ i, i < 4 ∧ P i (modMate n s0 u))))

theorem modMate_ne_self_of_deg5 (n : Nat) (S : List Nat) (s u : Nat)
    (hs_mem : s ∈ S) (hs_lt : s < n) (hu5 : isDeg5Vertex n S u) :
    modMate n s u ≠ u := by
  intro heq
  have h2u : (2 * u) % n = s := (modMate_eq_self_iff n s u hu5.1 hs_lt).mp heq
  exact hu5.2 (h2u ▸ hs_mem)

private theorem four_distinct_after_drop (x a b c d e : Nat)
    (hdist : distinct5 a b c d e)
    (hmem : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) :
    ∃ s1 s2 s3 s4,
      distinct5 x s1 s2 s3 s4 ∧
      (∀ s, (s = a ∨ s = b ∨ s = c ∨ s = d ∨ s = e) ↔
        (s = x ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4)) := by
  rcases hdist with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · refine ⟨b, c, d, e, ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩, ?_⟩
    intro s; constructor <;> intro h <;> omega
  · refine ⟨a, c, d, e, ⟨hab.symm, hbc, hbd, hbe, hac, had, hae, hcd, hce, hde⟩, ?_⟩
    intro s; constructor <;> intro h <;> omega
  · refine ⟨a, b, d, e, ⟨hac.symm, hbc.symm, hcd, hce, hab, had, hae, hbd, hbe, hde⟩, ?_⟩
    intro s; constructor <;> intro h <;> omega
  · refine ⟨a, b, c, e, ⟨had.symm, hbd.symm, hcd.symm, hde, hab, hac, hae, hbc, hbe, hce⟩, ?_⟩
    intro s; constructor <;> intro h <;> omega
  · refine ⟨a, b, c, d, ⟨hae.symm, hbe.symm, hce.symm, hde.symm, hab, hac, had, hbc, hbd, hcd⟩, ?_⟩
    intro s; constructor <;> intro h <;> omega

theorem d5_involutive_mate_has_four_regular
    (n s0 g0 g1 g2 g3 : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (mate : Nat → Nat)
    (hmate : IsD5InvolutiveMate n [s0, g0, g1, g2, g3] mate) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  let S := [s0, g0, g1, g2, g3]
  rcases hlt with ⟨hs0, hg0, hg1, hg2, hg3⟩
  rcases hmate with ⟨hclosed, _hirr, hinv, hadj⟩
  let H : Nat → Nat → Prop := fun u v =>
    CayleyPlusAdj n S u v ∧ ¬ (isDeg5Vertex n S u ∧ isDeg5Vertex n S v ∧ v = mate u)
  refine ⟨fun u => u < n, H, ⟨0, hn⟩, fun _ hu => hu, ?_, ?_, ?_⟩
  · intro u v huv
    exact ⟨huv.1.1, huv.1.2.1, huv.1⟩
  · intro u v huv
    rcases huv with ⟨⟨hu, hv, hne, hsum⟩, hnot⟩
    have hsum' : ((v + u) % n) ∈ S := by rw [Nat.add_comm]; exact hsum
    refine ⟨⟨hv, hu, hne.symm, hsum'⟩, ?_⟩
    rintro ⟨hv5, hu5, rfl⟩
    exact hnot ⟨hu5, hv5, (hinv v hv5).symm⟩
  · intro u hu
    have hs_lt : ∀ s ∈ S, s < n := by
      intro s hs; simp [S] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases hu5 : ((2 * u) % n) ∈ S
    · have hmem5 : (2 * u) % n = s0 ∨ (2 * u) % n = g0 ∨ (2 * u) % n = g1 ∨
          (2 * u) % n = g2 ∨ (2 * u) % n = g3 := by
        simpa [S] using hu5
      rcases four_distinct_after_drop ((2 * u) % n) s0 g0 g1 g2 g3 hdist hmem5 with
        ⟨s1, s2, s3, s4, hd5, heqv⟩
      have hs1_mem : s1 ∈ S := by simp [S]; exact (heqv s1).mpr (Or.inr (Or.inl rfl))
      have hs2_mem : s2 ∈ S := by simp [S]; exact (heqv s2).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hs3_mem : s3 ∈ S := by simp [S]; exact (heqv s3).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hs4_mem : s4 ∈ S := by simp [S]; exact (heqv s4).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hs1_lt := hs_lt s1 hs1_mem
      have hs2_lt := hs_lt s2 hs2_mem
      have hs3_lt := hs_lt s3 hs3_mem
      have hs4_lt := hs_lt s4 hs4_mem
      let v1 := modMate n s1 u
      let v2 := modMate n s2 u
      let v3 := modMate n s3 u
      let v4 := modMate n s4 u
      rcases hd5 with ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩
      have hnot_u5 : ¬ isDeg5Vertex n S u := fun h => h.2 hu5
      have mkH : ∀ s (hsm : s ∈ S) (hslt : s < n) (hne_x : (2 * u) % n ≠ s),
          H u (modMate n s u) := by
        intro s hsm hslt hne_x
        refine ⟨⟨hu, modMate_lt n s u hu hslt, ?_, ?_⟩, fun h => hnot_u5 h.1⟩
        · intro heq
          exact hne_x ((modMate_eq_self_iff n s u hu hslt).mp heq.symm)
        · rw [modMate_sum n s u hu hslt]; exact hsm
      refine ⟨v1, v2, v3, v4,
        modMate_ne_of_ne n s1 s2 u hu hs1_lt hs2_lt h12,
        modMate_ne_of_ne n s1 s3 u hu hs1_lt hs3_lt h13,
        modMate_ne_of_ne n s1 s4 u hu hs1_lt hs4_lt h14,
        modMate_ne_of_ne n s2 s3 u hu hs2_lt hs3_lt h23,
        modMate_ne_of_ne n s2 s4 u hu hs2_lt hs4_lt h24,
        modMate_ne_of_ne n s3 s4 u hu hs3_lt hs4_lt h34,
        mkH s1 hs1_mem hs1_lt hx1,
        mkH s2 hs2_mem hs2_lt hx2,
        mkH s3 hs3_mem hs3_lt hx3,
        mkH s4 hs4_mem hs4_lt hx4, ?_⟩
      intro w ⟨⟨_, hw_lt, hne_uw, hw_sum⟩, _⟩
      have hsum_or : (u + w) % n = s0 ∨ (u + w) % n = g0 ∨ (u + w) % n = g1 ∨
          (u + w) % n = g2 ∨ (u + w) % n = g3 := by
        simpa [S] using hw_sum
      have h5 := (heqv ((u + w) % n)).mp hsum_or
      rcases h5 with hself | rfl_s | rfl_s | rfl_s | rfl_s
      · exfalso
        have hself_lt : (2 * u) % n < n := Nat.mod_lt _ hn
        have hw_eq := (eq_modMate_iff n ((2 * u) % n) u w hu hw_lt hself_lt).mp hself
        have hu_eq := (modMate_eq_self_iff n ((2 * u) % n) u hu hself_lt).mpr rfl
        exact hne_uw (hw_eq.trans hu_eq).symm
      · exact Or.inl ((eq_modMate_iff n s1 u w hu hw_lt hs1_lt).mp rfl_s)
      · exact Or.inr (Or.inl ((eq_modMate_iff n s2 u w hu hw_lt hs2_lt).mp rfl_s))
      · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s3 u w hu hw_lt hs3_lt).mp rfl_s)))
      · exact Or.inr (Or.inr (Or.inr ((eq_modMate_iff n s4 u w hu hw_lt hs4_lt).mp rfl_s)))
    · have hu_d5 : isDeg5Vertex n S u := ⟨hu, hu5⟩
      have hmate_d5 : isDeg5Vertex n S (mate u) := hclosed u hu_d5
      have hsum_mate : (u + mate u) % n ∈ S := hadj u hu_d5
      have hmem5 : (u + mate u) % n = s0 ∨ (u + mate u) % n = g0 ∨ (u + mate u) % n = g1 ∨
          (u + mate u) % n = g2 ∨ (u + mate u) % n = g3 := by
        simpa [S] using hsum_mate
      rcases four_distinct_after_drop ((u + mate u) % n) s0 g0 g1 g2 g3 hdist hmem5 with
        ⟨s1, s2, s3, s4, hd5, heqv⟩
      have hs1_mem : s1 ∈ S := by simp [S]; exact (heqv s1).mpr (Or.inr (Or.inl rfl))
      have hs2_mem : s2 ∈ S := by simp [S]; exact (heqv s2).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hs3_mem : s3 ∈ S := by simp [S]; exact (heqv s3).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hs4_mem : s4 ∈ S := by simp [S]; exact (heqv s4).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hs1_lt := hs_lt s1 hs1_mem
      have hs2_lt := hs_lt s2 hs2_mem
      have hs3_lt := hs_lt s3 hs3_mem
      have hs4_lt := hs_lt s4 hs4_mem
      have hsm_lt : (u + mate u) % n < n := Nat.mod_lt _ hn
      have hmate_eq : mate u = modMate n ((u + mate u) % n) u :=
        (eq_modMate_iff n ((u + mate u) % n) u (mate u) hu hmate_d5.1 hsm_lt).mp rfl
      let v1 := modMate n s1 u
      let v2 := modMate n s2 u
      let v3 := modMate n s3 u
      let v4 := modMate n s4 u
      rcases hd5 with ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩
      have mkH5 : ∀ s (hsm : s ∈ S) (hslt : s < n) (hne_x : (u + mate u) % n ≠ s),
          H u (modMate n s u) := by
        intro s hsm hslt hne_x
        refine ⟨⟨hu, modMate_lt n s u hu hslt, (modMate_ne_self_of_deg5 n S s u hsm hslt hu_d5).symm, ?_⟩, ?_⟩
        · rw [modMate_sum n s u hu hslt]; exact hsm
        · rintro ⟨_, _, heq⟩
          have hne_mm := modMate_ne_of_ne n ((u + mate u) % n) s u hu hsm_lt hslt hne_x
          exact hne_mm (hmate_eq.symm.trans heq.symm)
      refine ⟨v1, v2, v3, v4,
        modMate_ne_of_ne n s1 s2 u hu hs1_lt hs2_lt h12,
        modMate_ne_of_ne n s1 s3 u hu hs1_lt hs3_lt h13,
        modMate_ne_of_ne n s1 s4 u hu hs1_lt hs4_lt h14,
        modMate_ne_of_ne n s2 s3 u hu hs2_lt hs3_lt h23,
        modMate_ne_of_ne n s2 s4 u hu hs2_lt hs4_lt h24,
        modMate_ne_of_ne n s3 s4 u hu hs3_lt hs4_lt h34,
        mkH5 s1 hs1_mem hs1_lt hx1,
        mkH5 s2 hs2_mem hs2_lt hx2,
        mkH5 s3 hs3_mem hs3_lt hx3,
        mkH5 s4 hs4_mem hs4_lt hx4, ?_⟩
      intro w ⟨⟨_, hw_lt, _, hw_sum⟩, hnot_mate⟩
      have hsum_or : (u + w) % n = s0 ∨ (u + w) % n = g0 ∨ (u + w) % n = g1 ∨
          (u + w) % n = g2 ∨ (u + w) % n = g3 := by
        simpa [S] using hw_sum
      have h5 := (heqv ((u + w) % n)).mp hsum_or
      rcases h5 with hmate_s | rfl_s | rfl_s | rfl_s | rfl_s
      · exfalso
        have hw_eq := (eq_modMate_iff n ((u + mate u) % n) u w hu hw_lt hsm_lt).mp hmate_s
        have hw_mate : w = mate u := hw_eq.trans hmate_eq.symm
        exact hnot_mate ⟨hu_d5, hw_mate ▸ hmate_d5, hw_mate⟩
      · exact Or.inl ((eq_modMate_iff n s1 u w hu hw_lt hs1_lt).mp rfl_s)
      · exact Or.inr (Or.inl ((eq_modMate_iff n s2 u w hu hw_lt hs2_lt).mp rfl_s))
      · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s3 u w hu hw_lt hs3_lt).mp rfl_s)))
      · exact Or.inr (Or.inr (Or.inr ((eq_modMate_iff n s4 u w hu hw_lt hs4_lt).mp rfl_s)))

theorem d5_involutive_mate_iff_four_layer_walks
    (n s0 g0 g1 g2 g3 : Nat)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3) :
    (∃ mate : Nat → Nat, IsD5InvolutiveMate n [s0, g0, g1, g2, g3] mate) ↔
    (∃ P : Nat → Nat → Prop, IsValidFourLayerFamily n s0 g0 g1 g2 g3 P) := by
  let S := [s0, g0, g1, g2, g3]
  rcases hlt with ⟨hs0, hg0, hg1, hg2, hg3⟩
  rcases hdist with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  have hgen_lt : ∀ i < 4, layerGen4 g0 g1 g2 g3 i < n := by
    intro i _hi
    match i with
    | 0 => exact hg0
    | 1 => exact hg1
    | 2 => exact hg2
    | 3 => exact hg3
  constructor
  · rintro ⟨mate, hclosed, _hirr, hinv, hadj⟩
    let P : Nat → Nat → Prop := fun i u =>
      i < 4 ∧ isDeg5Vertex n S u ∧ mate u = modMate n (layerGen4 g0 g1 g2 g3 i) u
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ u hpi; exact hpi.2.1
    · intro i j hi hj hne u hpi hpj
      have heq : modMate n (layerGen4 g0 g1 g2 g3 i) u = modMate n (layerGen4 g0 g1 g2 g3 j) u :=
        hpi.2.2.symm.trans hpj.2.2
      have hgi_ne : layerGen4 g0 g1 g2 g3 i ≠ layerGen4 g0 g1 g2 g3 j := by
        match i, j with
        | 0, 1 => exact h12
        | 0, 2 => exact h13
        | 0, 3 => exact h14
        | 1, 0 => exact h12.symm
        | 1, 2 => exact h23
        | 1, 3 => exact h24
        | 2, 0 => exact h13.symm
        | 2, 1 => exact h23.symm
        | 2, 3 => exact h34
        | 3, 0 => exact h14.symm
        | 3, 1 => exact h24.symm
        | 3, 2 => exact h34.symm
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hne rfl)
      exact modMate_ne_of_ne n _ _ u hpi.2.1.1 (hgen_lt i hi) (hgen_lt j hj) hgi_ne heq
    · intro i hi u ⟨_, hu5, hmu⟩
      have hm_d5 : isDeg5Vertex n S (modMate n (layerGen4 g0 g1 g2 g3 i) u) := hmu ▸ hclosed u hu5
      refine ⟨hi, hm_d5, ?_⟩
      calc mate (modMate n (layerGen4 g0 g1 g2 g3 i) u)
        _ = mate (mate u) := by rw [← hmu]
        _ = u := hinv u hu5
        _ = modMate n (layerGen4 g0 g1 g2 g3 i) (modMate n (layerGen4 g0 g1 g2 g3 i) u) :=
            (modMate_invol n _ u hu5.1 (hgen_lt i hi)).symm
    · intro u ⟨hu5, hnot_m0⟩
      have hsum := hadj u hu5
      have hm_lt := (hclosed u hu5).1
      simp at hsum
      rcases hsum with hs0_eq | hg0_eq | hg1_eq | hg2_eq | hg3_eq
      · exfalso
        have hmu_eq : mate u = modMate n s0 u :=
          (eq_modMate_iff n s0 u (mate u) hu5.1 hm_lt hs0).mp hs0_eq
        exact hnot_m0 (hmu_eq ▸ hclosed u hu5)
      · exact ⟨0, by omega, by omega, hu5, (eq_modMate_iff n g0 u (mate u) hu5.1 hm_lt hg0).mp hg0_eq⟩
      · exact ⟨1, by omega, by omega, hu5, (eq_modMate_iff n g1 u (mate u) hu5.1 hm_lt hg1).mp hg1_eq⟩
      · exact ⟨2, by omega, by omega, hu5, (eq_modMate_iff n g2 u (mate u) hu5.1 hm_lt hg2).mp hg2_eq⟩
      · exact ⟨3, by omega, by omega, hu5, (eq_modMate_iff n g3 u (mate u) hu5.1 hm_lt hg3).mp hg3_eq⟩
    · intro u hu5 hm0_d5
      have hiff_not : (¬ ∃ i, i < 4 ∧ P i u) ↔ mate u = modMate n s0 u := by
        constructor
        · intro hno
          have hsum := hadj u hu5
          have hm_lt := (hclosed u hu5).1
          simp at hsum
          rcases hsum with hs0_eq | hg0_eq | hg1_eq | hg2_eq | hg3_eq
          · exact (eq_modMate_iff n s0 u (mate u) hu5.1 hm_lt hs0).mp hs0_eq
          · exact False.elim (hno ⟨0, by omega, by omega, hu5, (eq_modMate_iff n g0 u (mate u) hu5.1 hm_lt hg0).mp hg0_eq⟩)
          · exact False.elim (hno ⟨1, by omega, by omega, hu5, (eq_modMate_iff n g1 u (mate u) hu5.1 hm_lt hg1).mp hg1_eq⟩)
          · exact False.elim (hno ⟨2, by omega, by omega, hu5, (eq_modMate_iff n g2 u (mate u) hu5.1 hm_lt hg2).mp hg2_eq⟩)
          · exact False.elim (hno ⟨3, by omega, by omega, hu5, (eq_modMate_iff n g3 u (mate u) hu5.1 hm_lt hg3).mp hg3_eq⟩)
        · rintro hmu ⟨i, hi, _, _, hpi_eq⟩
          have hgi_ne : s0 ≠ layerGen4 g0 g1 g2 g3 i := by
            match i with
            | 0 => exact h01
            | 1 => exact h02
            | 2 => exact h03
            | 3 => exact h04
          exact modMate_ne_of_ne n s0 _ u hu5.1 hs0 (hgen_lt i hi) hgi_ne (hmu.symm.trans hpi_eq)
      have hiff_not2 : (¬ ∃ i, i < 4 ∧ P i (modMate n s0 u)) ↔
          mate (modMate n s0 u) = modMate n s0 (modMate n s0 u) := by
        constructor
        · intro hno
          have hsum := hadj (modMate n s0 u) hm0_d5
          have hm_lt := (hclosed (modMate n s0 u) hm0_d5).1
          simp at hsum
          rcases hsum with hs0_eq | hg0_eq | hg1_eq | hg2_eq | hg3_eq
          · exact (eq_modMate_iff n s0 _ _ hm0_d5.1 hm_lt hs0).mp hs0_eq
          · exact False.elim (hno ⟨0, by omega, by omega, hm0_d5, (eq_modMate_iff n g0 _ _ hm0_d5.1 hm_lt hg0).mp hg0_eq⟩)
          · exact False.elim (hno ⟨1, by omega, by omega, hm0_d5, (eq_modMate_iff n g1 _ _ hm0_d5.1 hm_lt hg1).mp hg1_eq⟩)
          · exact False.elim (hno ⟨2, by omega, by omega, hm0_d5, (eq_modMate_iff n g2 _ _ hm0_d5.1 hm_lt hg2).mp hg2_eq⟩)
          · exact False.elim (hno ⟨3, by omega, by omega, hm0_d5, (eq_modMate_iff n g3 _ _ hm0_d5.1 hm_lt hg3).mp hg3_eq⟩)
        · rintro hmu ⟨i, hi, _, _, hpi_eq⟩
          have hgi_ne : s0 ≠ layerGen4 g0 g1 g2 g3 i := by
            match i with
            | 0 => exact h01
            | 1 => exact h02
            | 2 => exact h03
            | 3 => exact h04
          exact modMate_ne_of_ne n s0 _ _ hm0_d5.1 hs0 (hgen_lt i hi) hgi_ne (hmu.symm.trans hpi_eq)
      by_cases h1 : ∃ i, i < 4 ∧ P i u
      · constructor
        · intro _
          apply Classical.byContradiction; intro hno2
          have hm2 := (hiff_not2.mp hno2).trans (modMate_invol n s0 u hu5.1 hs0)
          have hm1 : mate u = modMate n s0 u := by
            calc mate u = mate (mate (modMate n s0 u)) := by rw [hm2]
              _ = modMate n s0 u := hinv (modMate n s0 u) hm0_d5
          exact hiff_not.mpr hm1 h1
        · intro _; exact h1
      · have hm1 : mate u = modMate n s0 u := hiff_not.mp h1
        have hm2 : mate (modMate n s0 u) = modMate n s0 (modMate n s0 u) := by
          calc mate (modMate n s0 u) = mate (mate u) := by rw [← hm1]
            _ = u := hinv u hu5
            _ = modMate n s0 (modMate n s0 u) := (modMate_invol n s0 u hu5.1 hs0).symm
        have hno2 := hiff_not2.mpr hm2
        exact ⟨fun h => False.elim (h1 h), fun h => False.elim (hno2 h)⟩
  · rintro ⟨P, hP_d5, hP_disj, hP_closed, hP_def, hP_m0⟩
    let mate : Nat → Nat := fun u =>
      if P 0 u then modMate n g0 u
      else if P 1 u then modMate n g1 u
      else if P 2 u then modMate n g2 u
      else if P 3 u then modMate n g3 u
      else modMate n s0 u
    refine ⟨mate, ?_, ?_, ?_, ?_⟩
    · intro u hu5
      dsimp only [mate]
      split
      · rename_i h0; exact hP_d5 0 (by omega) _ (hP_closed 0 (by omega) u h0)
      · split
        · rename_i _ h1; exact hP_d5 1 (by omega) _ (hP_closed 1 (by omega) u h1)
        · split
          · rename_i _ _ h2; exact hP_d5 2 (by omega) _ (hP_closed 2 (by omega) u h2)
          · split
            · rename_i _ _ _ h3; exact hP_d5 3 (by omega) _ (hP_closed 3 (by omega) u h3)
            · rename_i hn0 hn1 hn2 hn3
              apply Classical.byContradiction; intro hnot_d5
              rcases hP_def u ⟨hu5, hnot_d5⟩ with ⟨i, _hi, hpi⟩
              match i with
              | 0 => exact hn0 hpi
              | 1 => exact hn1 hpi
              | 2 => exact hn2 hpi
              | 3 => exact hn3 hpi
    · intro u hu5
      dsimp only [mate]
      split
      · exact modMate_ne_self_of_deg5 n S g0 u (by simp [S]) hg0 hu5
      · split
        · exact modMate_ne_self_of_deg5 n S g1 u (by simp [S]) hg1 hu5
        · split
          · exact modMate_ne_self_of_deg5 n S g2 u (by simp [S]) hg2 hu5
          · split
            · exact modMate_ne_self_of_deg5 n S g3 u (by simp [S]) hg3 hu5
            · exact modMate_ne_self_of_deg5 n S s0 u (by simp [S]) hs0 hu5
    · intro u hu5
      by_cases h0 : P 0 u
      · have hw0 : P 0 (modMate n g0 u) := hP_closed 0 (by omega) u h0
        have hmu : mate u = modMate n g0 u := by simp [mate, h0]
        rw [hmu]; simp [mate, hw0]; exact modMate_invol n g0 u hu5.1 hg0
      · by_cases h1 : P 1 u
        · have hw1 : P 1 (modMate n g1 u) := hP_closed 1 (by omega) u h1
          have hnw0 : ¬ P 0 (modMate n g1 u) := hP_disj 1 0 (by omega) (by omega) (by omega) _ hw1
          have hmu : mate u = modMate n g1 u := by simp [mate, h0, h1]
          rw [hmu]; simp [mate, hnw0, hw1]; exact modMate_invol n g1 u hu5.1 hg1
        · by_cases h2 : P 2 u
          · have hw2 : P 2 (modMate n g2 u) := hP_closed 2 (by omega) u h2
            have hnw0 : ¬ P 0 (modMate n g2 u) := hP_disj 2 0 (by omega) (by omega) (by omega) _ hw2
            have hnw1 : ¬ P 1 (modMate n g2 u) := hP_disj 2 1 (by omega) (by omega) (by omega) _ hw2
            have hmu : mate u = modMate n g2 u := by simp [mate, h0, h1, h2]
            rw [hmu]; simp [mate, hnw0, hnw1, hw2]; exact modMate_invol n g2 u hu5.1 hg2
          · by_cases h3 : P 3 u
            · have hw3 : P 3 (modMate n g3 u) := hP_closed 3 (by omega) u h3
              have hnw0 : ¬ P 0 (modMate n g3 u) := hP_disj 3 0 (by omega) (by omega) (by omega) _ hw3
              have hnw1 : ¬ P 1 (modMate n g3 u) := hP_disj 3 1 (by omega) (by omega) (by omega) _ hw3
              have hnw2 : ¬ P 2 (modMate n g3 u) := hP_disj 3 2 (by omega) (by omega) (by omega) _ hw3
              have hmu : mate u = modMate n g3 u := by simp [mate, h0, h1, h2, h3]
              rw [hmu]; simp [mate, hnw0, hnw1, hnw2, hw3]; exact modMate_invol n g3 u hu5.1 hg3
            · have hno_u : ¬ ∃ i, i < 4 ∧ P i u := by
                rintro ⟨i, _hi, hpi⟩
                match i with
                | 0 => exact h0 hpi
                | 1 => exact h1 hpi
                | 2 => exact h2 hpi
                | 3 => exact h3 hpi
              have hm0_d5 : isDeg5Vertex n S (modMate n s0 u) := by
                apply Classical.byContradiction; intro hnot
                exact hno_u (hP_def u ⟨hu5, hnot⟩)
              have hno_w : ¬ ∃ i, i < 4 ∧ P i (modMate n s0 u) :=
                fun hw => hno_u ((hP_m0 u hu5 hm0_d5).mpr hw)
              have hnw0 : ¬ P 0 (modMate n s0 u) := fun h => hno_w ⟨0, by omega, h⟩
              have hnw1 : ¬ P 1 (modMate n s0 u) := fun h => hno_w ⟨1, by omega, h⟩
              have hnw2 : ¬ P 2 (modMate n s0 u) := fun h => hno_w ⟨2, by omega, h⟩
              have hnw3 : ¬ P 3 (modMate n s0 u) := fun h => hno_w ⟨3, by omega, h⟩
              have hmu : mate u = modMate n s0 u := by simp [mate, h0, h1, h2, h3]
              rw [hmu]; simp [mate, hnw0, hnw1, hnw2, hnw3]
              exact modMate_invol n s0 u hu5.1 hs0
    · intro u hu5
      dsimp only [mate]
      split
      · rw [modMate_sum n g0 u hu5.1 hg0]; simp
      · split
        · rw [modMate_sum n g1 u hu5.1 hg1]; simp
        · split
          · rw [modMate_sum n g2 u hu5.1 hg2]; simp
          · split
            · rw [modMate_sum n g3 u hu5.1 hg3]; simp
            · rw [modMate_sum n s0 u hu5.1 hs0]; simp

/-! ## Section 2 (Arm 3): Polychromatic Walk Bridge, Cycle-Stripping Converse Equivalence, and `W = 0, 1` Reductions -/

def polyWalkVertex (n s0 g0 g1 g2 g3 : Nat) (d0 : Nat → Nat)
    (stepIdx : Nat → Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => d0 w
  | j + 1 =>
      let prev := polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w j
      let gStep := modMate n (layerGen4 g0 g1 g2 g3 (stepIdx w j)) prev
      modMate n s0 gStep

def polyStepPair (n s0 g0 g1 g2 g3 : Nat) (d0 : Nat → Nat)
    (stepIdx : Nat → Nat → Nat) (w j u : Nat) : Prop :=
  let x := polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w j
  let y := modMate n (layerGen4 g0 g1 g2 g3 (stepIdx w j)) x
  u = x ∨ u = y

def polyLayer4 (n s0 g0 g1 g2 g3 W : Nat) (m d0 : Nat → Nat)
    (stepIdx : Nat → Nat → Nat) (i u : Nat) : Prop :=
  i < 4 ∧ ∃ w, w < W ∧ ∃ j, j < m w + 1 ∧ stepIdx w j = i ∧
    polyStepPair n s0 g0 g1 g2 g3 d0 stepIdx w j u

theorem polychromatic_disjoint_walks_has_four_regular
    (n s0 g0 g1 g2 g3 W : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (m d0 : Nat → Nat) (stepIdx : Nat → Nat → Nat)
    (hstep_lt : ∀ w j, w < W → j < m w + 1 → stepIdx w j < 4)
    (hd5_steps : ∀ w j u, w < W → j < m w + 1 →
      polyStepPair n s0 g0 g1 g2 g3 d0 stepIdx w j u →
      isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hstart_exit : ∀ w, w < W →
      ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 (d0 w)))
    (hend_exit : ∀ w, w < W →
      ¬ isDeg5Vertex n [s0, g0, g1, g2, g3]
        (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w (m w + 1)))
    (hpair_disj : ∀ w1 j1 w2 j2 u,
      w1 < W → j1 < m w1 + 1 → w2 < W → j2 < m w2 + 1 →
      (w1 ≠ w2 ∨ j1 ≠ j2) →
      polyStepPair n s0 g0 g1 g2 g3 d0 stepIdx w1 j1 u →
      ¬ polyStepPair n s0 g0 g1 g2 g3 d0 stepIdx w2 j2 u)
    (hcover_def : ∀ u, isM0Defect n [s0, g0, g1, g2, g3] s0 u →
      ∃ w, w < W ∧
        (u = d0 w ∨
         u = modMate n (layerGen4 g0 g1 g2 g3 (stepIdx w (m w)))
               (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w (m w)))) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  let S := [s0, g0, g1, g2, g3]
  let P := polyLayer4 n s0 g0 g1 g2 g3 W m d0 stepIdx
  have hgen_lt : ∀ i < 4, layerGen4 g0 g1 g2 g3 i < n := by
    intro i _hi
    rcases hlt with ⟨_, hg0, hg1, hg2, hg3⟩
    match i with
    | 0 => exact hg0
    | 1 => exact hg1
    | 2 => exact hg2
    | 3 => exact hg3
  have hvalid : IsValidFourLayerFamily n s0 g0 g1 g2 g3 P := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _ u ⟨_, w, hw, j, hj, _, hpair⟩
      exact hd5_steps w j u hw hj hpair
    · intro i1 i2 _ _ hne u ⟨_, w1, hw1, j1, hj1, hs1, hp1⟩ ⟨_, w2, hw2, j2, hj2, hs2, hp2⟩
      by_cases hsame : w1 = w2 ∧ j1 = j2
      · rcases hsame with ⟨rfl, rfl⟩; exact hne (hs1.symm.trans hs2)
      · have hdiff : w1 ≠ w2 ∨ j1 ≠ j2 := by
          by_cases hw_eq : w1 = w2
          · exact Or.inr (fun hj_eq => hsame ⟨hw_eq, hj_eq⟩)
          · exact Or.inl hw_eq
        exact hpair_disj w1 j1 w2 j2 u hw1 hj1 hw2 hj2 hdiff hp1 hp2
    · intro i hi u ⟨_, w, hw, j, hj, hsi, hpair⟩
      refine ⟨hi, w, hw, j, hj, hsi, ?_⟩
      rcases hpair with rfl | rfl
      · rw [← hsi]; exact Or.inr rfl
      · have hx_lt : (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w j) < n :=
          (hd5_steps w j _ hw hj (Or.inl rfl)).1
        rw [← hsi, modMate_invol n _ _ hx_lt (hgen_lt _ (hsi ▸ hi))]
        exact Or.inl rfl
    · intro u hdef
      rcases hcover_def u hdef with ⟨w, hw, rfl | rfl⟩
      · exact ⟨stepIdx w 0, hstep_lt w 0 hw (by omega),
          hstep_lt w 0 hw (by omega), w, hw, 0, by omega, rfl, Or.inl rfl⟩
      · exact ⟨stepIdx w (m w), hstep_lt w (m w) hw (by omega),
          hstep_lt w (m w) hw (by omega), w, hw, m w, by omega, rfl, Or.inr rfl⟩
    · intro u hu5 hm0_d5
      have hfwd : ∀ v, isDeg5Vertex n S v → isDeg5Vertex n S (modMate n s0 v) →
          (∃ i, i < 4 ∧ P i v) → (∃ i, i < 4 ∧ P i (modMate n s0 v)) := by
        rintro v _ hv_m0 ⟨_i, _, _, w, hw, j, hj, _, hpair⟩
        rcases hpair with rfl | rfl
        · cases j with
          | zero =>
              exact False.elim (hstart_exit w hw hv_m0)
          | succ k =>
              have hk : k < m w + 1 := by omega
              have hgStep_lt : modMate n (layerGen4 g0 g1 g2 g3 (stepIdx w k))
                  (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w k) < n :=
                (hd5_steps w k _ hw hk (Or.inr rfl)).1
              have heq_prev : modMate n s0 (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w (k + 1)) =
                  modMate n (layerGen4 g0 g1 g2 g3 (stepIdx w k))
                    (polyWalkVertex n s0 g0 g1 g2 g3 d0 stepIdx w k) := by
                simp [polyWalkVertex, modMate_invol n s0 _ hgStep_lt hlt.1]
              rw [heq_prev]
              exact ⟨stepIdx w k, hstep_lt w k hw hk, hstep_lt w k hw hk,
                w, hw, k, hk, rfl, Or.inr rfl⟩
        · by_cases hjm : j = m w
          · subst hjm
            exact False.elim (hend_exit w hw hv_m0)
          · have hj1 : j + 1 < m w + 1 := by omega
            exact ⟨stepIdx w (j + 1), hstep_lt w (j + 1) hw hj1, hstep_lt w (j + 1) hw hj1,
              w, hw, j + 1, hj1, rfl, Or.inl rfl⟩
      exact ⟨hfwd u hu5 hm0_d5, fun h => by
        have hback := hfwd (modMate n s0 u) hm0_d5 (by rw [modMate_invol n s0 u hu5.1 hlt.1]; exact hu5) h
        rw [modMate_invol n s0 u hu5.1 hlt.1] at hback
        exact hback⟩
  rcases (d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3 hdist hlt).mpr ⟨P, hvalid⟩ with
    ⟨mate, hmate⟩
  exact d5_involutive_mate_has_four_regular n s0 g0 g1 g2 g3 hn hdist hlt mate hmate

/-! ### Cycle-Stripping Converse Bridge (`mate ↔ defect-anchored polychromatic walks`) -/

inductive altWalkReach (n : Nat) (S : List Nat) (s0 : Nat) (mate : Nat → Nat) :
    Nat → Nat → Prop
  | base {d : Nat} : isM0Defect n S s0 d → altWalkReach n S s0 mate d d
  | step_mate {d u : Nat} : altWalkReach n S s0 mate d u → isDeg5Vertex n S u →
      altWalkReach n S s0 mate d (mate u)
  | step_m0 {d u : Nat} : altWalkReach n S s0 mate d u → isDeg5Vertex n S u →
      isDeg5Vertex n S (modMate n s0 u) → altWalkReach n S s0 mate d (modMate n s0 u)

def inDefectOrbit (n : Nat) (S : List Nat) (s0 : Nat) (mate : Nat → Nat) (u : Nat) : Prop :=
  ∃ d, isM0Defect n S s0 d ∧ altWalkReach n S s0 mate d u

noncomputable def stripCyclesMate (n : Nat) (S : List Nat) (s0 : Nat)
    (mate : Nat → Nat) (u : Nat) : Nat :=
  if inDefectOrbit n S s0 mate u then mate u else modMate n s0 u

theorem inDefectOrbit_mate_iff (n : Nat) (S : List Nat) (s0 : Nat) (mate : Nat → Nat)
    (hmate : IsD5InvolutiveMate n S mate) (u : Nat) (hu5 : isDeg5Vertex n S u) :
    inDefectOrbit n S s0 mate u ↔ inDefectOrbit n S s0 mate (mate u) := by
  constructor
  · rintro ⟨d, hd, hr⟩
    exact ⟨d, hd, altWalkReach.step_mate hr hu5⟩
  · rintro ⟨d, hd, hr⟩
    have hmu5 : isDeg5Vertex n S (mate u) := hmate.1 u hu5
    have hr' := altWalkReach.step_mate hr hmu5
    rw [hmate.2.2.1 u hu5] at hr'
    exact ⟨d, hd, hr'⟩

theorem inDefectOrbit_m0_iff (n : Nat) (S : List Nat) (s0 : Nat) (hs0 : s0 < n)
    (mate : Nat → Nat) (u : Nat)
    (hu5 : isDeg5Vertex n S u) (hm0_5 : isDeg5Vertex n S (modMate n s0 u)) :
    inDefectOrbit n S s0 mate u ↔ inDefectOrbit n S s0 mate (modMate n s0 u) := by
  constructor
  · rintro ⟨d, hd, hr⟩
    exact ⟨d, hd, altWalkReach.step_m0 hr hu5 hm0_5⟩
  · rintro ⟨d, hd, hr⟩
    have hm0_m0 : isDeg5Vertex n S (modMate n s0 (modMate n s0 u)) := by
      rw [modMate_invol n s0 u hu5.1 hs0]; exact hu5
    have hr' := altWalkReach.step_m0 hr hm0_5 hm0_m0
    rw [modMate_invol n s0 u hu5.1 hs0] at hr'
    exact ⟨d, hd, hr'⟩

theorem altWalkReach_preserved_on_strip (n : Nat) (S : List Nat) (s0 : Nat)
    (mate : Nat → Nat) {d u : Nat} (hd : isM0Defect n S s0 d)
    (hr : altWalkReach n S s0 mate d u) :
    altWalkReach n S s0 (stripCyclesMate n S s0 mate) d u := by
  induction hr with
  | base hd0 => exact altWalkReach.base hd0
  | @step_mate v hv hu5 ih =>
      have horb : inDefectOrbit n S s0 mate v := ⟨d, hd, hv⟩
      have heq : stripCyclesMate n S s0 mate v = mate v := if_true_eq horb
      rw [← heq]
      exact altWalkReach.step_mate ih hu5
  | step_m0 _ hu5 hm0_5 ih =>
      exact altWalkReach.step_m0 ih hu5 hm0_5

theorem d5_mate_strip_even_cycles
    (n s0 g0 g1 g2 g3 : Nat)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (mate : Nat → Nat)
    (hmate : IsD5InvolutiveMate n [s0, g0, g1, g2, g3] mate) :
    IsD5InvolutiveMate n [s0, g0, g1, g2, g3] (stripCyclesMate n [s0, g0, g1, g2, g3] s0 mate) ∧
    (∀ u, isDeg5Vertex n [s0, g0, g1, g2, g3] u →
      stripCyclesMate n [s0, g0, g1, g2, g3] s0 mate u ≠ modMate n s0 u →
      inDefectOrbit n [s0, g0, g1, g2, g3] s0 (stripCyclesMate n [s0, g0, g1, g2, g3] s0 mate) u) := by
  let S := [s0, g0, g1, g2, g3]
  have hs0 : s0 < n := hlt.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu5
    by_cases horb : inDefectOrbit n S s0 mate u
    · rw [show stripCyclesMate n S s0 mate u = mate u from if_true_eq horb]; exact hmate.1 u hu5
    · rw [show stripCyclesMate n S s0 mate u = modMate n s0 u from if_false_eq horb]
      apply Classical.byContradiction; intro hnot5
      have hdef : isM0Defect n S s0 u := ⟨hu5, hnot5⟩
      exact horb ⟨u, hdef, altWalkReach.base hdef⟩
  · intro u hu5
    by_cases horb : inDefectOrbit n S s0 mate u
    · rw [show stripCyclesMate n S s0 mate u = mate u from if_true_eq horb]; exact hmate.2.1 u hu5
    · rw [show stripCyclesMate n S s0 mate u = modMate n s0 u from if_false_eq horb]; exact modMate_ne_self_of_deg5 n S s0 u (by simp [S]) hs0 hu5
  · intro u hu5
    by_cases horb : inDefectOrbit n S s0 mate u
    · have horb_m : inDefectOrbit n S s0 mate (mate u) :=
        (inDefectOrbit_mate_iff n S s0 mate hmate u hu5).mp horb
      have h1 : stripCyclesMate n S s0 mate u = mate u := if_true_eq horb
      have h2 : stripCyclesMate n S s0 mate (mate u) = mate (mate u) := if_true_eq horb_m
      rw [h1, h2]; exact hmate.2.2.1 u hu5
    · have hm0_5 : isDeg5Vertex n S (modMate n s0 u) := by
        apply Classical.byContradiction; intro hnot5
        have hdef : isM0Defect n S s0 u := ⟨hu5, hnot5⟩
        exact horb ⟨u, hdef, altWalkReach.base hdef⟩
      have hnorb_m : ¬ inDefectOrbit n S s0 mate (modMate n s0 u) :=
        fun hm => horb ((inDefectOrbit_m0_iff n S s0 hs0 mate u hu5 hm0_5).mpr hm)
      have h1 : stripCyclesMate n S s0 mate u = modMate n s0 u := if_false_eq horb
      have h2 : stripCyclesMate n S s0 mate (modMate n s0 u) = modMate n s0 (modMate n s0 u) := if_false_eq hnorb_m
      rw [h1, h2]; exact modMate_invol n s0 u hu5.1 hs0
  · intro u hu5
    by_cases horb : inDefectOrbit n S s0 mate u
    · rw [show stripCyclesMate n S s0 mate u = mate u from if_true_eq horb]; exact hmate.2.2.2 u hu5
    · rw [show stripCyclesMate n S s0 mate u = modMate n s0 u from if_false_eq horb, modMate_sum n s0 u hu5.1 hs0]; simp
  · intro u _hu5 hne
    by_cases horb : inDefectOrbit n S s0 mate u
    · rcases horb with ⟨d, hd, hr⟩
      exact ⟨d, hd, altWalkReach_preserved_on_strip n S s0 mate hd hr⟩
    · exfalso
      exact hne (if_false_eq horb)

theorem d5_four_layer_walks_iff_defect_anchored_mate
    (n s0 g0 g1 g2 g3 : Nat)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3) :
    let S := [s0, g0, g1, g2, g3]
    (∃ P : Nat → Nat → Prop, IsValidFourLayerFamily n s0 g0 g1 g2 g3 P) ↔
    (∃ mate' : Nat → Nat, IsD5InvolutiveMate n S mate' ∧
      (∀ u, isDeg5Vertex n S u → mate' u ≠ modMate n s0 u →
        inDefectOrbit n S s0 mate' u)) := by
  let S := [s0, g0, g1, g2, g3]
  constructor
  · intro hP
    rcases (d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3 hdist hlt).mpr hP with
      ⟨mate, hmate⟩
    exact ⟨stripCyclesMate n S s0 mate, d5_mate_strip_even_cycles n s0 g0 g1 g2 g3 hlt mate hmate⟩
  · rintro ⟨mate', hmate', _⟩
    exact (d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3 hdist hlt).mp ⟨mate', hmate'⟩

/-! ### `W = 0` (Zero-Defect) and `W = 1` (Single-Walk Two-Defect) Branch Closures + `Z_{2m}` M3 Lift -/

theorem d5_zero_defects_has_four_regular
    (n s0 g0 g1 g2 g3 : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (hno_def : ∀ u, ¬ isM0Defect n [s0, g0, g1, g2, g3] s0 u) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  let S := [s0, g0, g1, g2, g3]
  have hs0 : s0 < n := hlt.1
  have hmate : IsD5InvolutiveMate n S (modMate n s0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu5
      apply Classical.byContradiction; intro hnot5
      exact hno_def u ⟨hu5, hnot5⟩
    · intro u hu5
      exact modMate_ne_self_of_deg5 n S s0 u (by simp [S]) hs0 hu5
    · intro u hu5
      exact modMate_invol n s0 u hu5.1 hs0
    · intro u hu5
      rw [modMate_sum n s0 u hu5.1 hs0]; simp [S]
  exact d5_involutive_mate_has_four_regular n s0 g0 g1 g2 g3 hn hdist hlt (modMate n s0) hmate

theorem d5_single_polychromatic_walk_two_defects_has_four_regular
    (n s0 g0 g1 g2 g3 len dStart : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (step1 : Nat → Nat)
    (hstep_lt : ∀ j, j < len + 1 → step1 j < 4)
    (hd5_steps : ∀ j u, j < len + 1 →
      polyStepPair n s0 g0 g1 g2 g3 (fun _ => dStart) (fun _ j => step1 j) 0 j u →
      isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hstart_exit : ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 dStart))
    (hend_exit : ¬ isDeg5Vertex n [s0, g0, g1, g2, g3]
      (polyWalkVertex n s0 g0 g1 g2 g3 (fun _ => dStart) (fun _ j => step1 j) 0 (len + 1)))
    (hsimple : ∀ j1 j2 u, j1 < len + 1 → j2 < len + 1 → j1 ≠ j2 →
      polyStepPair n s0 g0 g1 g2 g3 (fun _ => dStart) (fun _ j => step1 j) 0 j1 u →
      ¬ polyStepPair n s0 g0 g1 g2 g3 (fun _ => dStart) (fun _ j => step1 j) 0 j2 u)
    (hcover2 : ∀ u, isM0Defect n [s0, g0, g1, g2, g3] s0 u →
      u = dStart ∨
      u = modMate n (layerGen4 g0 g1 g2 g3 (step1 len))
            (polyWalkVertex n s0 g0 g1 g2 g3 (fun _ => dStart) (fun _ j => step1 j) 0 len)) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  refine polychromatic_disjoint_walks_has_four_regular
    n s0 g0 g1 g2 g3 1 hn hdist hlt (fun _ => len) (fun _ => dStart) (fun _ j => step1 j)
    (fun _ j _ hj => hstep_lt j hj)
    (fun w j u hw hj hp => by
      have hw0 : w = 0 := by omega
      subst hw0; exact hd5_steps j u hj hp)
    (fun w hw => by
      have hw0 : w = 0 := by omega
      subst hw0; exact hstart_exit)
    (fun w hw => by
      have hw0 : w = 0 := by omega
      subst hw0; exact hend_exit)
    (fun w1 j1 w2 j2 u hw1 hj1 hw2 hj2 hdiff hp1 => by
      have hw10 : w1 = 0 := by omega
      have hw20 : w2 = 0 := by omega
      subst hw10; subst hw20
      rcases hdiff with hne_w | hne_j
      · exact False.elim (hne_w rfl)
      · exact hsimple j1 j2 u hj1 hj2 hne_j hp1)
    (fun u hdef => ⟨0, by omega, hcover2 u hdef⟩)

theorem double_even_subgraph_lift (m : Nat) (T : List Nat)
    (hw : HasFourRegularWitness m T) :
    HasFourRegularWitness (2 * m) (T.map (fun t => 2 * t)) := by
  rcases hw with ⟨P, H, ⟨u0, hu0⟩, hlt, hadj, hsym, hdeg⟩
  let P2 : Nat → Prop := fun x => x % 2 = 0 ∧ P (x / 2)
  let H2 : Nat → Nat → Prop := fun x y => x % 2 = 0 ∧ y % 2 = 0 ∧ H (x / 2) (y / 2)
  have h2u0 : P2 (2 * u0) := by
    dsimp [P2]
    refine ⟨by omega, ?_⟩
    rw [show (2 * u0) / 2 = u0 by omega]
    exact hu0
  refine ⟨P2, H2, ⟨2 * u0, h2u0⟩, ?_, ?_, ?_, ?_⟩
  · intro x ⟨heven, hpx⟩
    have hx2 := hlt (x / 2) hpx
    omega
  · intro x y ⟨hx_ev, hy_ev, hxy⟩
    rcases hadj (x / 2) (y / 2) hxy with ⟨hpx, hpy, hx_lt, hy_lt, hne, hsum⟩
    refine ⟨⟨hx_ev, hpx⟩, ⟨hy_ev, hpy⟩, by omega, by omega, by omega, ?_⟩
    have hxy_eq : x + y = 2 * (x / 2 + y / 2) := by omega
    have hmod2 : (2 * (x / 2 + y / 2)) % (2 * m) = 2 * ((x / 2 + y / 2) % m) :=
      Nat.mul_mod_mul_left 2 (x / 2 + y / 2) m
    rw [hxy_eq, hmod2]
    exact List.mem_map_of_mem hsum
  · intro x y ⟨hx_ev, hy_ev, hxy⟩
    exact ⟨hy_ev, hx_ev, hsym (x / 2) (y / 2) hxy⟩
  · intro x ⟨hx_ev, hpx⟩
    rcases hdeg (x / 2) hpx with
      ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4, hall⟩
    refine ⟨2 * v1, 2 * v2, 2 * v3, 2 * v4,
      by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨hx_ev, by omega, by simpa [show (2 * v1) / 2 = v1 by omega] using hv1⟩,
      ⟨hx_ev, by omega, by simpa [show (2 * v2) / 2 = v2 by omega] using hv2⟩,
      ⟨hx_ev, by omega, by simpa [show (2 * v3) / 2 = v3 by omega] using hv3⟩,
      ⟨hx_ev, by omega, by simpa [show (2 * v4) / 2 = v4 by omega] using hv4⟩, ?_⟩
    intro w ⟨_, hw_ev, hxw⟩
    rcases hall (w / 2) hxw with h1 | h2 | h3 | h4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-! ## Section 3 (Arm 2): `countPred`, `d5_four_layer_tutte_barrier_inequality`, and Independent Sumset / Master Kneser Cut-Expansion Lemmas -/

noncomputable def countPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      countPred P k + (if P k then 1 else 0)

theorem countPred_le_of_imp (P Q : Nat → Prop) (m : Nat) (himp : ∀ x, x < m → P x → Q x) :
    countPred P m ≤ countPred Q m := by
  induction m with
  | zero => simp [countPred]
  | succ k ih =>
      have ih' := ih (fun x hx => himp x (by omega))
      by_cases hpk : P k
      · have hqk : Q k := himp k (by omega) hpk
        simp [countPred, hpk, hqk]; omega
      · by_cases hqk : Q k
        · simp [countPred, hpk, hqk]; omega
        · simp [countPred, hpk, hqk]; exact ih'

theorem countPred_union_le (P Q : Nat → Prop) (m : Nat) :
    countPred (fun x => P x ∨ Q x) m ≤ countPred P m + countPred Q m := by
  induction m with
  | zero => simp [countPred]
  | succ k ih =>
      by_cases hp : P k <;> by_cases hq : Q k <;> simp [countPred, hp, hq] <;> omega

theorem countPred_triple_union_le (P Q R : Nat → Prop) (m : Nat) :
    countPred (fun x => P x ∨ Q x ∨ R x) m ≤ countPred P m + countPred Q m + countPred R m := by
  have h1 := countPred_union_le P (fun x => Q x ∨ R x) m
  have h2 := countPred_union_le Q R m
  omega

theorem countPred_eq_zero_of_empty (P : Nat → Prop) (m : Nat) (h : ∀ x < m, ¬ P x) :
    countPred P m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have hnk : ¬ P k := h k (by omega)
      have ih' := ih (fun x hx => h x (by omega))
      simp [countPred, hnk, ih']

theorem countPred_pos_iff (P : Nat → Prop) (m : Nat) :
    0 < countPred P m ↔ ∃ x < m, P x := by
  constructor
  · intro hpos
    apply Classical.byContradiction; intro hno
    have hemp : ∀ x < m, ¬ P x := fun x hx hpx => hno ⟨x, hx, hpx⟩
    have hz := countPred_eq_zero_of_empty P m hemp
    omega
  · rintro ⟨x, hx, hpx⟩
    induction m with
    | zero => omega
    | succ k ih =>
        by_cases hxk : x = k
        · subst hxk; simp [countPred, hpx]
        · have ih' := ih (by omega); by_cases hpk : P k
          · simp [countPred, hpk]
          · simp [countPred, hpk]; omega

theorem countPred_indexed_disjoint_le (q m : Nat) (U : Nat → Prop) (f : Nat → Nat)
    (hf_in_U : ∀ i < q, U (f i) ∧ f i < m)
    (hf_inj : ∀ i j, i < q → j < q → f i = f j → i = j)
    :
    q ≤ countPred U m := by
  induction q generalizing U with
  | zero => omega
  | succ r ih =>
      let u0 := f r
      have hu0 : U u0 ∧ u0 < m := hf_in_U r (by omega)
      let U' : Nat → Prop := fun x => U x ∧ x ≠ u0
      have hf'_in : ∀ i < r, U' (f i) ∧ f i < m := by
        intro i hi
        have h1 := hf_in_U i (by omega)
        refine ⟨⟨h1.1, ?_⟩, h1.2⟩
        intro heq
        have hij := hf_inj i r (by omega) (by omega) heq
        omega
      have hr_le : r ≤ countPred U' m :=
        ih U' (fun i hi => hf'_in i hi)
          (fun i j hi hj => hf_inj i j (by omega) (by omega))

      have hsplit : ∀ t, u0 < t → countPred U t = countPred U' t + 1 := by
        intro t ht
        induction t with
        | zero => omega
        | succ k ih_t =>
            by_cases huk : u0 = k
            · subst huk
              have heq_prefix : countPred U u0 = countPred U' u0 := by
                have h1 : countPred U u0 ≤ countPred U' u0 :=
                  countPred_le_of_imp U U' u0 (fun x hx hux => ⟨hux, by omega⟩)
                have h2 : countPred U' u0 ≤ countPred U u0 :=
                  countPred_le_of_imp U' U u0 (fun _ _ h => h.1)
                omega
              have hnu' : ¬ U' u0 := fun h => h.2 rfl
              simp [countPred, hu0.1, hnu', heq_prefix]
            · have ih_k := ih_t (by omega)
              have heqv_k : U k ↔ U' k := ⟨fun h => ⟨h, fun e => huk e.symm⟩, fun h => h.1⟩
              by_cases hk : U k
              · have hk' : U' k := heqv_k.mp hk
                simp [countPred, hk, hk', ih_k]
              · have hk' : ¬ U' k := fun h => hk (heqv_k.mpr h)
                simp [countPred, hk, hk', ih_k]
      have hm_eq := hsplit m hu0.2
      omega

private theorem countPred_swap_pair (P : Nat → Prop) (a b m : Nat)
    (hab : a < b) (hbm : b < m) (ha : P a) (hb : P b) :
    countPred P m = countPred (fun x => P x ∧ x ≠ a ∧ x ≠ b) m + 2 := by
  let P1 : Nat → Prop := fun x => P x ∧ x ≠ b
  let P2 : Nat → Prop := fun x => P x ∧ x ≠ a ∧ x ≠ b
  have hstep : ∀ (Q : Nat → Prop) (c t : Nat), c < t → Q c →
      countPred Q t = countPred (fun x => Q x ∧ x ≠ c) t + 1 := by
    intro Q c t hct hqc
    induction t with
    | zero => omega
    | succ k ih =>
        by_cases hck : c = k
        · subst hck
          have h1 : countPred Q c ≤ countPred (fun x => Q x ∧ x ≠ c) c :=
            countPred_le_of_imp Q (fun x => Q x ∧ x ≠ c) c (fun x hx hq => ⟨hq, by omega⟩)
          have h2 : countPred (fun x => Q x ∧ x ≠ c) c ≤ countPred Q c :=
            countPred_le_of_imp (fun x => Q x ∧ x ≠ c) Q c (fun _ _ h => h.1)
          have heq : countPred Q c = countPred (fun x => Q x ∧ x ≠ c) c := by omega
          simp [countPred, hqc, heq]
        · have ih' := ih (by omega)
          by_cases hqk : Q k
          · have hqk' : k ≠ c := fun e => hck e.symm
            simp [countPred, hqk, hqk', ih']
          · simp [countPred, hqk, ih']
  have h_b := hstep P b m hbm hb
  have ha1 : P1 a := ⟨ha, by omega⟩
  have h_a := hstep P1 a m (by omega) ha1
  have heq_p2 : countPred (fun x => P1 x ∧ x ≠ a) m = countPred P2 m := by
    have hle1 : countPred (fun x => P1 x ∧ x ≠ a) m ≤ countPred P2 m :=
      countPred_le_of_imp (fun x => P1 x ∧ x ≠ a) P2 m (fun _ _ h => ⟨h.1.1, h.2, h.1.2⟩)
    have hle2 : countPred P2 m ≤ countPred (fun x => P1 x ∧ x ≠ a) m :=
      countPred_le_of_imp P2 (fun x => P1 x ∧ x ≠ a) m (fun _ _ h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩)
    omega
  dsimp only [P1, P2] at h_a h_b heq_p2
  omega

theorem involution_even_count (m : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (h_lt : ∀ x, P x → x < m)
    (h_closed : ∀ x, P x → P (f x))
    (h_ne : ∀ x, P x → f x ≠ x)
    (h_inv : ∀ x, P x → f (f x) = x) :
    countPred P m % 2 = 0 := by
  suffices ∀ k, countPred P m = k → k % 2 = 0 from this _ rfl
  intro k
  induction k using Nat.strongRecOn generalizing P with
  | ind k ih =>
      intro hcnt
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have hpos : 0 < countPred P m := by omega
        rcases (countPred_pos_iff P m).mp hpos with ⟨u, hu_lt, hpu⟩
        let v := f u
        have hpv : P v := h_closed u hpu
        have hv_lt : v < m := h_lt v hpv
        have huv_ne : v ≠ u := h_ne u hpu
        let P' : Nat → Prop := fun x => P x ∧ x ≠ u ∧ x ≠ v
        have hswap : countPred P m = countPred P' m + 2 := by
          by_cases huv_lt : u < v
          · exact countPred_swap_pair P u v m huv_lt hv_lt hpu hpv
          · have hvu_lt : v < u := by omega
            have hs := countPred_swap_pair P v u m hvu_lt hu_lt hpv hpu
            have heq' : countPred (fun x => P x ∧ x ≠ v ∧ x ≠ u) m = countPred P' m := by
              have h1 := countPred_le_of_imp (fun x => P x ∧ x ≠ v ∧ x ≠ u) P' m
                (fun _ _ h => ⟨h.1, h.2.2, h.2.1⟩)
              have h2 := countPred_le_of_imp P' (fun x => P x ∧ x ≠ v ∧ x ≠ u) m
                (fun _ _ h => ⟨h.1, h.2.2, h.2.1⟩)
              omega
            omega
        have hk_ge2 : 2 ≤ k := by omega
        have hP'_closed : ∀ x, P' x → P' (f x) := by
          intro x ⟨hpx, hxu, hxv⟩
          refine ⟨h_closed x hpx, ?_, ?_⟩
          · intro hfx_u
            have : x = v := by calc x = f (f x) := (h_inv x hpx).symm
              _ = f u := by rw [hfx_u]
            exact hxv this
          · intro hfx_v
            have : x = u := by calc x = f (f x) := (h_inv x hpx).symm
              _ = f (f u) := by rw [hfx_v]
              _ = u := h_inv u hpu
            exact hxu this
        have hrem := ih (k - 2) (by omega) P'
          (fun x hx => h_lt x hx.1)
          hP'_closed
          (fun x hx => h_ne x hx.1)
          (fun x hx => h_inv x hx.1)
          (by omega)
        omega

theorem d5_four_layer_tutte_barrier_inequality
    (n s0 g0 g1 g2 g3 q : Nat)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (U : Nat → Prop) (C : Nat → Nat → Prop)
    (hU_sub : ∀ u, U u → u < n)
    (hC_d5 : ∀ i < q, ∀ u, C i u → isDeg5Vertex n [s0, g0, g1, g2, g3] u ∧ ¬ U u)
    (hC_disj : ∀ i j, i < q → j < q → i ≠ j → ∀ u, C i u → ¬ C j u)
    (hC_odd : ∀ i < q, countPred (C i) n % 2 = 1)
    (hC_bnd : ∀ i < q, ∀ u v, C i u → isDeg5Vertex n [s0, g0, g1, g2, g3] v →
      ((u + v) % n) ∈ [s0, g0, g1, g2, g3] → C i v ∨ U v)
    (hP : ∃ P : Nat → Nat → Prop, IsValidFourLayerFamily n s0 g0 g1 g2 g3 P) :
    q ≤ countPred U n := by
  let S := [s0, g0, g1, g2, g3]
  rcases (d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3 hdist hlt).mpr hP with
    ⟨mate, hclosed, hirr, hinv, hadj⟩
  have hex_exit : ∀ i < q, ∃ u, C i u ∧ U (mate u) := by
    intro i hi
    apply Classical.byContradiction; intro hno
    have hCi_closed : ∀ u, C i u → C i (mate u) := by
      intro u hcu
      have hu5 : isDeg5Vertex n S u := (hC_d5 i hi u hcu).1
      have hmu5 : isDeg5Vertex n S (mate u) := hclosed u hu5
      have hsum : ((u + mate u) % n) ∈ S := hadj u hu5
      rcases hC_bnd i hi u (mate u) hcu hmu5 hsum with hci_m | hu_m
      · exact hci_m
      · exact False.elim (hno ⟨u, hcu, hu_m⟩)
    have heven := involution_even_count n (C i) mate
      (fun x hx => (hC_d5 i hi x hx).1.1)
      hCi_closed
      (fun x hx => hirr x (hC_d5 i hi x hx).1)
      (fun x hx => hinv x (hC_d5 i hi x hx).1)
    have hodd := hC_odd i hi
    omega
  let f : Nat → Nat := fun i =>
    if hi : i < q then mate (Classical.choose (hex_exit i hi)) else 0
  have hf_in_U : ∀ i < q, U (f i) ∧ f i < n := by
    intro i hi
    have hch := Classical.choose_spec (hex_exit i hi)
    have hfi : f i = mate (Classical.choose (hex_exit i hi)) := dif_true_eq hi
    rw [hfi]
    exact ⟨hch.2, hU_sub _ hch.2⟩
  have hf_inj : ∀ i j, i < q → j < q → f i = f j → i = j := by
    intro i j hi hj heq
    apply Classical.byContradiction; intro hne
    have hchi := Classical.choose_spec (hex_exit i hi)
    have hchj := Classical.choose_spec (hex_exit j hj)
    have hfi : f i = mate (Classical.choose (hex_exit i hi)) := dif_true_eq hi
    have hfj : f j = mate (Classical.choose (hex_exit j hj)) := dif_true_eq hj
    have hmate_eq : mate (Classical.choose (hex_exit i hi)) =
        mate (Classical.choose (hex_exit j hj)) := by
      rw [← hfi, ← hfj]; exact heq
    have hui5 := (hC_d5 i hi _ hchi.1).1
    have huj5 := (hC_d5 j hj _ hchj.1).1
    have hu_eq : Classical.choose (hex_exit i hi) = Classical.choose (hex_exit j hj) := by
      calc Classical.choose (hex_exit i hi)
        _ = mate (mate (Classical.choose (hex_exit i hi))) := (hinv _ hui5).symm
        _ = mate (mate (Classical.choose (hex_exit j hj))) := by rw [hmate_eq]
        _ = Classical.choose (hex_exit j hj) := hinv _ huj5
    rw [hu_eq] at hchi
    exact hC_disj i j hi hj hne _ hchi.1 hchj.1
  exact countPred_indexed_disjoint_le q n U f hf_in_U hf_inj

/-! ### Independent Sumset & Master Kneser-Stabilizer Barrier Cut-Expansion Lemmas (Arm 2) -/

def inDiffSet (n : Nat) (S : List Nat) (W : Nat → Prop) (v : Nat) : Prop :=
  v < n ∧ ∃ s ∈ S, ∃ w < n, W w ∧ v = modMate n s w

theorem d5_barrier_singleton_diffset_subset_U_or_D4
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (U W_sing : Nat → Prop)
    (hW_d5 : ∀ w, W_sing w → isDeg5Vertex n S w ∧ ¬ U w)
    (hW_iso : ∀ w v, W_sing w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → U v) :
    ∀ v < n, inDiffSet n S W_sing v → U v ∨ isDeg4Vertex n S v := by
  intro v hv ⟨_, s, hs_mem, w, hw_lt, hw_in, hveq⟩
  subst hveq
  have hslt := hs_lt s hs_mem
  have hw5 : isDeg5Vertex n S w := (hW_d5 w hw_in).1
  by_cases hv_d4 : ((2 * modMate n s w) % n) ∈ S
  · exact Or.inr ⟨hv, hv_d4⟩
  · have hv5 : isDeg5Vertex n S (modMate n s w) := ⟨hv, hv_d4⟩
    have hne : w ≠ modMate n s w := (modMate_ne_self_of_deg5 n S s w hs_mem hslt hw5).symm
    have hadj : CayleyPlusAdj n S w (modMate n s w) :=
      ⟨hw_lt, hv, hne, by rw [modMate_sum n s w hw_lt hslt]; exact hs_mem⟩
    exact Or.inl (hW_iso w (modMate n s w) hw_in hv5 hadj)

theorem d5_barrier_singleton_sumset_upper_bound
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (U W_sing : Nat → Prop)
    (hW_d5 : ∀ w, W_sing w → isDeg5Vertex n S w ∧ ¬ U w)
    (hW_iso : ∀ w v, W_sing w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → U v) :
    countPred (inDiffSet n S W_sing) n ≤
      countPred U n + countPred (isDeg4Vertex n S) n := by
  have hsub := countPred_le_of_imp (inDiffSet n S W_sing) (fun v => U v ∨ isDeg4Vertex n S v)
    n (d5_barrier_singleton_diffset_subset_U_or_D4 n S hs_lt U W_sing hW_d5 hW_iso)
  have hunion := countPred_union_le U (isDeg4Vertex n S) n
  omega

theorem d5_barrier_general_diffset_subset
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (U W_sing W_ns : Nat → Prop)
    (hS_d5 : ∀ w, W_sing w → isDeg5Vertex n S w ∧ ¬ U w)
    (hN_d5 : ∀ w, W_ns w → isDeg5Vertex n S w ∧ ¬ U w)
    (hS_bnd : ∀ w v, W_sing w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → U v)
    (hN_bnd : ∀ w v, W_ns w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → W_ns v ∨ U v) :
    ∀ v < n, inDiffSet n S (fun w => W_sing w ∨ W_ns w) v →
      W_ns v ∨ U v ∨ isDeg4Vertex n S v := by
  intro v hv ⟨_, s, hs_mem, w, hw_lt, hw_in, hveq⟩
  subst hveq
  have hslt := hs_lt s hs_mem
  by_cases hv_d4 : ((2 * modMate n s w) % n) ∈ S
  · exact Or.inr (Or.inr ⟨hv, hv_d4⟩)
  · have hv5 : isDeg5Vertex n S (modMate n s w) := ⟨hv, hv_d4⟩
    rcases hw_in with hws | hwn
    · have hw5 := (hS_d5 w hws).1
      have hne := (modMate_ne_self_of_deg5 n S s w hs_mem hslt hw5).symm
      have hadj : CayleyPlusAdj n S w (modMate n s w) :=
        ⟨hw_lt, hv, hne, by rw [modMate_sum n s w hw_lt hslt]; exact hs_mem⟩
      exact Or.inr (Or.inl (hS_bnd w _ hws hv5 hadj))
    · have hw5 := (hN_d5 w hwn).1
      have hne := (modMate_ne_self_of_deg5 n S s w hs_mem hslt hw5).symm
      have hadj : CayleyPlusAdj n S w (modMate n s w) :=
        ⟨hw_lt, hv, hne, by rw [modMate_sum n s w hw_lt hslt]; exact hs_mem⟩
      rcases hN_bnd w _ hwn hv5 hadj with hns | hu
      · exact Or.inl hns
      · exact Or.inr (Or.inl hu)

theorem d5_barrier_general_sumset_upper_bound
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (U W_sing W_ns : Nat → Prop)
    (hS_d5 : ∀ w, W_sing w → isDeg5Vertex n S w ∧ ¬ U w)
    (hN_d5 : ∀ w, W_ns w → isDeg5Vertex n S w ∧ ¬ U w)
    (hS_bnd : ∀ w v, W_sing w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → U v)
    (hN_bnd : ∀ w v, W_ns w → isDeg5Vertex n S v → CayleyPlusAdj n S w v → W_ns v ∨ U v) :
    countPred (inDiffSet n S (fun w => W_sing w ∨ W_ns w)) n ≤
      countPred W_ns n + countPred U n + countPred (isDeg4Vertex n S) n := by
  have hsub := countPred_le_of_imp
    (inDiffSet n S (fun w => W_sing w ∨ W_ns w))
    (fun v => W_ns v ∨ U v ∨ isDeg4Vertex n S v)
    n
    (d5_barrier_general_diffset_subset n S hs_lt U W_sing W_ns hS_d5 hN_d5 hS_bnd hN_bnd)
  have htri := countPred_triple_union_le W_ns U (isDeg4Vertex n S) n
  omega

/-- Master Kneser-Stabilizer Barrier Inequality (Arm 2):
    On any even-`|D_5|` Berge-Tutte violation (`|U| + 2 <= q = s + r`, `|W| = s + |W_ns|`),
    combining the sumset upper bound `|S - W| <= |W_ns| + |U| + |D_4|` with Kneser's lower bound
    `(k_S - 1) * c + |W| + deficit_H <= |S - W|` yields `(k_S - 1) * c + deficit_H + 2 <= r + |D_4|`. -/
theorem d5_barrier_master_kneser_cut_inequality
    (cardDiff cardW cardWns cardU cardD4 q s r kS c deficitH : Nat)
    (hq_split : q = s + r)
    (hW_split : cardW = s + cardWns)
    (hviol : cardU + 2 ≤ q)
    (hupper : cardDiff ≤ cardWns + cardU + cardD4)
    (hkneser : (kS - 1) * c + cardW + deficitH ≤ cardDiff) :
    (kS - 1) * c + deficitH + 2 ≤ r + cardD4 := by
  omega

/-- Immediate Arm-2 Corollary for `4K2_M3` (`|D_4| = 5`):
    No all-singleton (`r = 0`) Berge-Tutte barrier can have aperiodic difference set
    (`c = 1, k_S = 5`, so Kneser gives `|S - W| >= |W| + 4`). -/
theorem d5_barrier_m3_aperiodic_no_singleton_barrier
    (cardDiff cardW cardU q : Nat)
    (hviol : cardU + 2 ≤ q)
    (hupper : cardDiff ≤ cardU + 5)
    (hkneser_aperiodic : 4 + cardW ≤ cardDiff)
    (hW_eq_q : cardW = q) :
    False := by
  have h := d5_barrier_master_kneser_cut_inequality
    cardDiff cardW 0 cardU 5 q q 0 5 1 0
    (by omega) (by omega) hviol (by omega) (by omega)
  omega

/-- Immediate Arm-2 Corollary for periodic `r = 0` barriers (`k_S >= 2`):
    The Kneser stabilizer size `c = |H|` is bounded above by `|D_4| - 2`
    (so `c <= 3` in M3, `c <= 4` in M2/ODD2, `c <= 6` in M4/ODD1). -/
theorem d5_barrier_periodic_stabilizer_upper_bound
    (cardDiff cardW cardU cardD4 q kS c deficitH : Nat)
    (hkS : 2 ≤ kS)
    (hviol : cardU + 2 ≤ q)
    (hW_eq_q : cardW = q)
    (hupper : cardDiff ≤ cardU + cardD4)
    (hkneser : (kS - 1) * c + cardW + deficitH ≤ cardDiff) :
    c + 2 ≤ cardD4 := by
  have h1 := d5_barrier_master_kneser_cut_inequality
    cardDiff cardW 0 cardU cardD4 q q 0 kS c deficitH
    (by omega) (by omega) hviol (by omega) hkneser
  have hmul : 1 * c ≤ (kS - 1) * c := Nat.mul_le_mul_right c (by omega)
  omega

/-- Degree-5 Pigeonhole Lemma for Single-Vertex (`|U| = 1`) Tutte Barriers (`q >= 3`):
    If deleting one `D_5` vertex `u0` (`deg <= 5`) creates `>= 3` odd components, each sending
    at least `1` edge to `u0` with `e1 + e2 + e3 <= 5`, at least one sends `<= 1` edge (exact bridge). -/
theorem d5_tutte_barrier_one_has_unit_cut_branch
    (e1 e2 e3 : Nat) (h1 : 1 ≤ e1) (h2 : 1 ≤ e2) (h3 : 1 ≤ e3)
    (hdeg5 : e1 + e2 + e3 ≤ 5) :
    e1 = 1 ∨ e2 = 1 ∨ e3 = 1 := by
  omega

theorem d5_kneser_violated_barrier_refutes_four_layer_walks
    (n s0 g0 g1 g2 g3 q : Nat)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (U : Nat → Prop) (C : Nat → Nat → Prop)
    (hU_sub : ∀ u, U u → u < n)
    (hC_d5 : ∀ i < q, ∀ u, C i u → isDeg5Vertex n [s0, g0, g1, g2, g3] u ∧ ¬ U u)
    (hC_disj : ∀ i j, i < q → j < q → i ≠ j → ∀ u, C i u → ¬ C j u)
    (hC_odd : ∀ i < q, countPred (C i) n % 2 = 1)
    (hC_bnd : ∀ i < q, ∀ u v, C i u → isDeg5Vertex n [s0, g0, g1, g2, g3] v →
      ((u + v) % n) ∈ [s0, g0, g1, g2, g3] → C i v ∨ U v)
    (hviol : countPred U n < q) :
    ¬ (∃ P : Nat → Nat → Prop, IsValidFourLayerFamily n s0 g0 g1 g2 g3 P) := by
  intro hP
  have hle := d5_four_layer_tutte_barrier_inequality
    n s0 g0 g1 g2 g3 q hdist hlt U C hU_sub hC_d5 hC_disj hC_odd hC_bnd hP
  omega

def HasCosetFourDivisorGe3 (n : Nat) (S : List Nat) : Prop :=
  ∃ d, 3 ≤ d ∧ d ∣ n ∧
    ∃ a b c e, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ e ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      a % d = b % d ∧ a % d = c % d ∧ a % d = e % d

theorem no_nonzero_doubling_fixed_point (n x : Nat) (hx0 : 0 < x) (hxn : x < n) :
    (2 * x) % n ≠ x := by
  by_cases hlt : 2 * x < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hge : 2 * x ≥ n := by omega
    have hsub : 2 * x - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]; omega

def shiftSub2u (n s u : Nat) : Nat :=
  (s + n - (2 * u) % n) % n

theorem shiftSub2u_lt (n s u : Nat) (hn : 0 < n) :
    shiftSub2u n s u < n := by
  unfold shiftSub2u; exact Nat.mod_lt _ hn

theorem shiftSub2u_add_back (n s u : Nat) (hs : s < n) (hn : 0 < n) :
    (shiftSub2u n s u + (2 * u) % n) % n = s := by
  unfold shiftSub2u
  have hc : (2 * u) % n < n := Nat.mod_lt _ hn
  by_cases hsc : s < (2 * u) % n
  · have hlt1 : s + n - (2 * u) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hge2 : s + n - (2 * u) % n + (2 * u) % n ≥ n := by omega
    have hlt2 : s + n - (2 * u) % n + (2 * u) % n - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]; omega
  · have hge1 : s + n - (2 * u) % n ≥ n := by omega
    have hlt1 : s + n - (2 * u) % n - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
    have hlt2 : s + n - (2 * u) % n - n + (2 * u) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt2]; omega

theorem shiftSub2u_inj (n s1 s2 u : Nat) (hs1 : s1 < n) (hs2 : s2 < n) (hn : 0 < n)
    (heq : shiftSub2u n s1 u = shiftSub2u n s2 u) :
    s1 = s2 := by
  have h1 := shiftSub2u_add_back n s1 u hs1 hn
  have h2 := shiftSub2u_add_back n s2 u hs2 hn
  rw [heq] at h1
  exact h1.symm.trans h2

theorem shiftSub2u_pos_of_ne (n s u : Nat) (hs : s < n) (hn : 0 < n)
    (hne : s ≠ (2 * u) % n) :
    0 < shiftSub2u n s u := by
  apply Classical.byContradiction; intro hle
  have hz : shiftSub2u n s u = 0 := by omega
  have hb := shiftSub2u_add_back n s u hs hn
  rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)] at hb
  exact hne hb.symm

private theorem add_mod_right_cancel (n y1 y2 r : Nat)
    (hy1 : y1 < n) (hy2 : y2 < n) (hr : r < n)
    (heq : (y1 + r) % n = (y2 + r) % n) :
    y1 = y2 := by
  by_cases h1 : y1 + r < n <;> by_cases h2 : y2 + r < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

theorem shiftSub2u_double_eq (n s u : Nat) (hs : s < n) (hu : u < n) :
    (2 * shiftSub2u n s u) % n = shiftSub2u n ((2 * modMate n s u) % n) u := by
  have hn : 0 < n := by omega
  let y1 := (2 * shiftSub2u n s u) % n
  let s' := (2 * modMate n s u) % n
  let y2 := shiftSub2u n s' u
  let r := (2 * ((2 * u) % n)) % n
  have hy1_lt : y1 < n := Nat.mod_lt _ hn
  have hs'_lt : s' < n := Nat.mod_lt _ hn
  have hy2_lt : y2 < n := shiftSub2u_lt n s' u hn
  have hr_lt : r < n := Nat.mod_lt _ hn
  apply add_mod_right_cancel n y1 y2 r hy1_lt hy2_lt hr_lt
  have hL : (y1 + r) % n = (2 * s) % n := by
    calc (y1 + r) % n
      _ = ((2 * shiftSub2u n s u) % n + (2 * ((2 * u) % n)) % n) % n := rfl
      _ = (2 * shiftSub2u n s u + 2 * ((2 * u) % n)) % n := (Nat.add_mod _ _ n).symm
      _ = (2 * (shiftSub2u n s u + (2 * u) % n)) % n := by rw [← Nat.mul_add]
      _ = ((2 % n) * ((shiftSub2u n s u + (2 * u) % n) % n)) % n := Nat.mul_mod 2 _ n
      _ = ((2 % n) * (s % n)) % n := by
          rw [shiftSub2u_add_back n s u hs hn, Nat.mod_eq_of_lt hs]
      _ = (2 * s) % n := (Nat.mul_mod 2 s n).symm
  have hw_sum : (u + modMate n s u) % n = s := modMate_sum n s u hu hs
  have h2w_sum : (2 * u + 2 * modMate n s u) % n = (2 * s) % n := by
    calc (2 * u + 2 * modMate n s u) % n
      _ = (2 * (u + modMate n s u)) % n := by rw [← Nat.mul_add]
      _ = ((2 % n) * ((u + modMate n s u) % n)) % n := Nat.mul_mod 2 _ n
      _ = ((2 % n) * (s % n)) % n := by rw [hw_sum, Nat.mod_eq_of_lt hs]
      _ = (2 * s) % n := (Nat.mul_mod 2 s n).symm
  have hr_eq : r = (2 * u) % n + (2 * u) % n - (if 2 * ((2 * u) % n) < n then 0 else n) := by
    dsimp [r]
    have hc : (2 * u) % n < n := Nat.mod_lt _ hn
    split
    · rename_i hlt_c
      rw [Nat.mod_eq_of_lt hlt_c]; omega
    · rename_i hge_c
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have _ := hr_eq
  have hR : (y2 + r) % n = (2 * s) % n := by
    calc (y2 + r) % n
      _ = (y2 + (2 * ((2 * u) % n)) % n) % n := rfl
      _ = (y2 % n + (2 * ((2 * u) % n)) % n) % n := by rw [Nat.mod_eq_of_lt hy2_lt]
      _ = (y2 + 2 * ((2 * u) % n)) % n := (Nat.add_mod y2 _ n).symm
      _ = ((y2 + (2 * u) % n) + (2 * u) % n) % n := by
          rw [show y2 + 2 * ((2 * u) % n) = (y2 + (2 * u) % n) + (2 * u) % n by omega]
      _ = (((y2 + (2 * u) % n) % n) + ((2 * u) % n) % n) % n := Nat.add_mod _ _ n
      _ = (s' + ((2 * u) % n) % n) % n := by rw [shiftSub2u_add_back n s' u hs'_lt hn]
      _ = (s' % n + ((2 * u) % n) % n) % n := by rw [Nat.mod_eq_of_lt hs'_lt]
      _ = (s' + (2 * u) % n) % n := (Nat.add_mod s' _ n).symm
      _ = ((2 * modMate n s u) % n + (2 * u) % n) % n := rfl
      _ = (2 * modMate n s u + 2 * u) % n := (Nat.add_mod _ _ n).symm
      _ = (2 * u + 2 * modMate n s u) % n := by rw [Nat.add_comm]
      _ = (2 * s) % n := h2w_sum
  exact hL.trans hR.symm

theorem isolated_d5_implies_shifted_doubling_closed_any_n
    (n : Nat) (S : List Nat) (u : Nat)
    (hs_lt : ∀ s ∈ S, s < n)
    (hu5 : isDeg5Vertex n S u)
    (hiso : ∀ s ∈ S, ¬ isDeg5Vertex n S (modMate n s u)) :
    ∀ s ∈ S,
      0 < shiftSub2u n s u ∧
      shiftSub2u n s u < n ∧
      ∃ s' ∈ S, (2 * shiftSub2u n s u) % n = shiftSub2u n s' u := by
  have hn : 0 < n := by have _ := hu5.1; omega
  intro s hs_mem
  have hslt := hs_lt s hs_mem
  have hne_c : s ≠ (2 * u) % n := fun heq => hu5.2 (heq ▸ hs_mem)
  refine ⟨shiftSub2u_pos_of_ne n s u hslt hn hne_c, shiftSub2u_lt n s u hn, ?_⟩
  have hnot5 := hiso s hs_mem
  have hw_lt : modMate n s u < n := modMate_lt n s u hu5.1 hslt
  have h2w_mem : ((2 * modMate n s u) % n) ∈ S := by
    apply Classical.byContradiction; intro hnot_mem
    exact hnot5 ⟨hw_lt, hnot_mem⟩
  exact ⟨(2 * modMate n s u) % n, h2w_mem, shiftSub2u_double_eq n s u hslt hu5.1⟩

private theorem mem_tail_of_mem_cons_ne {x a0 : Nat} {tl : List Nat}
    (hmem : x ∈ a0 :: tl) (hne : x ≠ a0) : x ∈ tl := by
  simp at hmem
  rcases hmem with rfl | h
  · exact False.elim (hne rfl)
  · exact h

private theorem drop_head_or2 {z a0 a1 a2 : Nat}
    (hz : z = a0 ∨ z = a1 ∨ z = a2) (hne : z ≠ a0) :
    z = a1 ∨ z = a2 := by
  rcases hz with h | h
  · exact False.elim (hne h)
  · exact h

private theorem drop_head_or3 {z a0 a1 a2 a3 : Nat}
    (hz : z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3) (hne : z ≠ a0) :
    z = a1 ∨ z = a2 ∨ z = a3 := by
  rcases hz with rfl | h
  · exact False.elim (hne rfl)
  · exact h

private theorem drop_head_or4 {z a0 a1 a2 a3 a4 : Nat}
    (hz : z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4) (hne : z ≠ a0) :
    z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 := by
  rcases hz with rfl | h
  · exact False.elim (hne rfl)
  · exact h

private theorem three_in_two_pigeonhole {x0 x1 x2 a0 a1 : Nat}
    (h0 : x0 = a0 ∨ x0 = a1) (h1 : x1 = a0 ∨ x1 = a1) (h2 : x2 = a0 ∨ x2 = a1) :
    x0 = x1 ∨ x0 = x2 ∨ x1 = x2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  all_goals omega

private theorem four_in_three_pigeonhole {x0 x1 x2 x3 a0 a1 a2 : Nat}
    (h0 : x0 = a0 ∨ x0 = a1 ∨ x0 = a2)
    (h1 : x1 = a0 ∨ x1 = a1 ∨ x1 = a2)
    (h2 : x2 = a0 ∨ x2 = a1 ∨ x2 = a2)
    (h3 : x3 = a0 ∨ x3 = a1 ∨ x3 = a2) :
    x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  by_cases h01 : x0 = x1; · exact Or.inl h01
  by_cases h02 : x0 = x2; · exact Or.inr (Or.inl h02)
  by_cases h03 : x0 = x3; · exact Or.inr (Or.inr (Or.inl h03))
  by_cases h12 : x1 = x2; · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
  by_cases h13 : x1 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  by_cases h23 : x2 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h23))))
  exfalso
  by_cases h0a : x0 = a0
  · subst h0a
    rcases three_in_two_pigeonhole
      (drop_head_or2 h1 (fun e => h01 e.symm))
      (drop_head_or2 h2 (fun e => h02 e.symm))
      (drop_head_or2 h3 (fun e => h03 e.symm)) with h | h | h
    · exact h12 h
    · exact h13 h
    · exact h23 h
  · have h0r := drop_head_or2 h0 h0a
    by_cases h1a : x1 = a0
    · subst h1a
      rcases three_in_two_pigeonhole h0r
        (drop_head_or2 h2 (fun e => h12 e.symm))
        (drop_head_or2 h3 (fun e => h13 e.symm)) with h | h | h
      · exact h02 h
      · exact h03 h
      · exact h23 h
    · have q1 := drop_head_or2 h1 h1a
      by_cases h2a : x2 = a0
      · subst h2a
        rcases three_in_two_pigeonhole h0r q1
          (drop_head_or2 h3 (fun e => h23 e.symm)) with h | h | h
        · exact h01 h
        · exact h03 h
        · exact h13 h
      · have q2 := drop_head_or2 h2 h2a
        rcases three_in_two_pigeonhole h0r q1 q2 with h | h | h
        · exact h01 h
        · exact h02 h
        · exact h12 h

private theorem five_in_four_pigeonhole {x0 x1 x2 x3 x4 a0 a1 a2 a3 : Nat}
    (h0 : x0 = a0 ∨ x0 = a1 ∨ x0 = a2 ∨ x0 = a3)
    (h1 : x1 = a0 ∨ x1 = a1 ∨ x1 = a2 ∨ x1 = a3)
    (h2 : x2 = a0 ∨ x2 = a1 ∨ x2 = a2 ∨ x2 = a3)
    (h3 : x3 = a0 ∨ x3 = a1 ∨ x3 = a2 ∨ x3 = a3)
    (h4 : x4 = a0 ∨ x4 = a1 ∨ x4 = a2 ∨ x4 = a3) :
    x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x0 = x4 ∨
    x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 ∨ x3 = x4 := by
  by_cases h01 : x0 = x1; · exact Or.inl h01
  by_cases h02 : x0 = x2; · exact Or.inr (Or.inl h02)
  by_cases h03 : x0 = x3; · exact Or.inr (Or.inr (Or.inl h03))
  by_cases h04 : x0 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inl h04)))
  by_cases h12 : x1 = x2; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
  by_cases h13 : x1 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))
  by_cases h14 : x1 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))
  by_cases h23 : x2 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))))
  by_cases h24 : x2 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))
  by_cases h34 : x3 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h34))))))))
  exfalso
  by_cases h0a : x0 = a0
  · subst h0a
    rcases four_in_three_pigeonhole
      (drop_head_or3 h1 (fun e => h01 e.symm))
      (drop_head_or3 h2 (fun e => h02 e.symm))
      (drop_head_or3 h3 (fun e => h03 e.symm))
      (drop_head_or3 h4 (fun e => h04 e.symm)) with h | h | h | h | h | h
    · exact h12 h
    · exact h13 h
    · exact h14 h
    · exact h23 h
    · exact h24 h
    · exact h34 h
  · have q0 := drop_head_or3 h0 h0a
    by_cases h1a : x1 = a0
    · subst h1a
      rcases four_in_three_pigeonhole q0
        (drop_head_or3 h2 (fun e => h12 e.symm))
        (drop_head_or3 h3 (fun e => h13 e.symm))
        (drop_head_or3 h4 (fun e => h14 e.symm)) with h | h | h | h | h | h
      · exact h02 h
      · exact h03 h
      · exact h04 h
      · exact h23 h
      · exact h24 h
      · exact h34 h
    · have q1 := drop_head_or3 h1 h1a
      by_cases h2a : x2 = a0
      · subst h2a
        rcases four_in_three_pigeonhole q0 q1
          (drop_head_or3 h3 (fun e => h23 e.symm))
          (drop_head_or3 h4 (fun e => h24 e.symm)) with h | h | h | h | h | h
        · exact h01 h
        · exact h03 h
        · exact h04 h
        · exact h13 h
        · exact h14 h
        · exact h34 h
      · have q2 := drop_head_or3 h2 h2a
        by_cases h3a : x3 = a0
        · subst h3a
          rcases four_in_three_pigeonhole q0 q1 q2
            (drop_head_or3 h4 (fun e => h34 e.symm)) with h | h | h | h | h | h
          · exact h01 h
          · exact h02 h
          · exact h04 h
          · exact h12 h
          · exact h14 h
          · exact h24 h
        · have q3 := drop_head_or3 h3 h3a
          rcases four_in_three_pigeonhole q0 q1 q2 q3 with h | h | h | h | h | h
          · exact h01 h
          · exact h02 h
          · exact h03 h
          · exact h12 h
          · exact h13 h
          · exact h23 h

private theorem six_in_five_pigeonhole {x0 x1 x2 x3 x4 x5 a0 a1 a2 a3 a4 : Nat}
    (h0 : x0 ∈ [a0, a1, a2, a3, a4])
    (h1 : x1 ∈ [a0, a1, a2, a3, a4])
    (h2 : x2 ∈ [a0, a1, a2, a3, a4])
    (h3 : x3 ∈ [a0, a1, a2, a3, a4])
    (h4 : x4 ∈ [a0, a1, a2, a3, a4])
    (h5 : x5 ∈ [a0, a1, a2, a3, a4]) :
    x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x0 = x4 ∨ x0 = x5 ∨
    x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x1 = x5 ∨
    x2 = x3 ∨ x2 = x4 ∨ x2 = x5 ∨
    x3 = x4 ∨ x3 = x5 ∨ x4 = x5 := by
  simp at h0 h1 h2 h3 h4 h5
  by_cases h01 : x0 = x1; · exact Or.inl h01
  by_cases h02 : x0 = x2; · exact Or.inr (Or.inl h02)
  by_cases h03 : x0 = x3; · exact Or.inr (Or.inr (Or.inl h03))
  by_cases h04 : x0 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inl h04)))
  by_cases h05 : x0 = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h05))))
  by_cases h12 : x1 = x2; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))
  by_cases h13 : x1 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))
  by_cases h14 : x1 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))
  by_cases h15 : x1 = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))
  by_cases h23 : x2 = x3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))))))
  by_cases h24 : x2 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))))
  by_cases h25 : x2 = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25)))))))))))
  by_cases h34 : x3 = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))))))))))
  by_cases h35 : x3 = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35)))))))))))))
  by_cases h45 : x4 = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h45)))))))))))))
  exfalso
  by_cases h0a : x0 = a0
  · subst h0a
    rcases five_in_four_pigeonhole
      (drop_head_or4 h1 (fun e => h01 e.symm))
      (drop_head_or4 h2 (fun e => h02 e.symm))
      (drop_head_or4 h3 (fun e => h03 e.symm))
      (drop_head_or4 h4 (fun e => h04 e.symm))
      (drop_head_or4 h5 (fun e => h05 e.symm)) with h | h | h | h | h | h | h | h | h | h
    · exact h12 h
    · exact h13 h
    · exact h14 h
    · exact h15 h
    · exact h23 h
    · exact h24 h
    · exact h25 h
    · exact h34 h
    · exact h35 h
    · exact h45 h
  · have q0 := drop_head_or4 h0 h0a
    by_cases h1a : x1 = a0
    · subst h1a
      rcases five_in_four_pigeonhole q0
        (drop_head_or4 h2 (fun e => h12 e.symm))
        (drop_head_or4 h3 (fun e => h13 e.symm))
        (drop_head_or4 h4 (fun e => h14 e.symm))
        (drop_head_or4 h5 (fun e => h15 e.symm)) with h | h | h | h | h | h | h | h | h | h
      · exact h02 h
      · exact h03 h
      · exact h04 h
      · exact h05 h
      · exact h23 h
      · exact h24 h
      · exact h25 h
      · exact h34 h
      · exact h35 h
      · exact h45 h
    · have q1 := drop_head_or4 h1 h1a
      by_cases h2a : x2 = a0
      · subst h2a
        rcases five_in_four_pigeonhole q0 q1
          (drop_head_or4 h3 (fun e => h23 e.symm))
          (drop_head_or4 h4 (fun e => h24 e.symm))
          (drop_head_or4 h5 (fun e => h25 e.symm)) with h | h | h | h | h | h | h | h | h | h
        · exact h01 h
        · exact h03 h
        · exact h04 h
        · exact h05 h
        · exact h13 h
        · exact h14 h
        · exact h15 h
        · exact h34 h
        · exact h35 h
        · exact h45 h
      · have q2 := drop_head_or4 h2 h2a
        by_cases h3a : x3 = a0
        · subst h3a
          rcases five_in_four_pigeonhole q0 q1 q2
            (drop_head_or4 h4 (fun e => h34 e.symm))
            (drop_head_or4 h5 (fun e => h35 e.symm)) with h | h | h | h | h | h | h | h | h | h
          · exact h01 h
          · exact h02 h
          · exact h04 h
          · exact h05 h
          · exact h12 h
          · exact h14 h
          · exact h15 h
          · exact h24 h
          · exact h25 h
          · exact h45 h
        · have q3 := drop_head_or4 h3 h3a
          by_cases h4a : x4 = a0
          · subst h4a
            rcases five_in_four_pigeonhole q0 q1 q2 q3
              (drop_head_or4 h5 (fun e => h45 e.symm)) with h | h | h | h | h | h | h | h | h | h
            · exact h01 h
            · exact h02 h
            · exact h03 h
            · exact h05 h
            · exact h12 h
            · exact h13 h
            · exact h15 h
            · exact h23 h
            · exact h25 h
            · exact h35 h
          · have q4 := drop_head_or4 h4 h4a
            rcases five_in_four_pigeonhole q0 q1 q2 q3 q4 with h | h | h | h | h | h | h | h | h | h
            · exact h01 h
            · exact h02 h
            · exact h03 h
            · exact h04 h
            · exact h12 h
            · exact h13 h
            · exact h14 h
            · exact h23 h
            · exact h24 h
            · exact h34 h

private theorem div_gcd_dvd_of_dvd_mul (n C a : Nat) (hn : 0 < n) (hdvd : n ∣ C * a) :
    (n / n.gcd a) ∣ C := by
  let d := n.gcd a
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n a
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_right n a
  have hd_pos : 0 < d := by
    apply Classical.byContradiction; intro hle
    have hz : d = 0 := by omega
    rcases hd_dvd_n with ⟨q, hq⟩
    rw [hz, Nat.zero_mul] at hq
    omega
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
  have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
  rcases hdvd with ⟨k, hk⟩
  have hmul : d * ((n / d) * k) = d * (C * (a / d)) := by
    have h1 : (d * (n / d)) * k = n * k := by rw [hn_eq]
    have h2 : C * (d * (a / d)) = C * a := by rw [ha_eq]
    calc d * ((n / d) * k)
      _ = (d * (n / d)) * k := (Nat.mul_assoc d (n / d) k).symm
      _ = n * k := h1
      _ = C * a := hk.symm
      _ = C * (d * (a / d)) := h2.symm
      _ = (C * d) * (a / d) := (Nat.mul_assoc C d (a / d)).symm
      _ = (d * C) * (a / d) := by rw [Nat.mul_comm C d]
      _ = d * (C * (a / d)) := Nat.mul_assoc d C (a / d)
  have hcancel : (n / d) * k = C * (a / d) := Nat.eq_of_mul_eq_mul_left hd_pos hmul
  have hdvd' : (n / d) ∣ C * (a / d) := ⟨k, hcancel.symm⟩
  exact (Nat.coprime_div_gcd_div_gcd hd_pos).dvd_of_dvd_mul_right hdvd'

private theorem dvd_sub_mul_of_mod_eq (n A B a : Nat) (hle : A ≤ B)
    (heq : (B * a) % n = (A * a) % n) :
    n ∣ (B - A) * a := by
  have hB := (Nat.div_add_mod (B * a) n).symm
  have hA := (Nat.div_add_mod (A * a) n).symm
  rw [heq] at hB
  have hge_mul : B * a ≥ A * a := Nat.mul_le_mul_right a hle
  have hsub_mul : (B - A) * a = B * a - A * a := Nat.sub_mul B A a
  refine ⟨(B * a) / n - (A * a) / n, ?_⟩
  rw [Nat.mul_sub_left_distrib, hsub_mul]
  omega

private theorem dvd_mod_of_dvd (n d x : Nat) (hdn : d ∣ n) (hdx : d ∣ x) :
    d ∣ x % n := by
  rcases hdn with ⟨qn, rfl⟩
  rcases hdx with ⟨qx, hqx⟩
  have hdiv := (Nat.div_add_mod x (d * qn)).symm
  refine ⟨qx - qn * (x / (d * qn)), ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have h1 : d * (qn * (x / (d * qn))) = (d * qn) * (x / (d * qn)) :=
    (Nat.mul_assoc d qn _).symm
  omega

private theorem odd_of_dvd_odd (d a : Nat) (hd : d ∣ a) (hodd : a % 2 = 1) :
    d % 2 = 1 := by
  rcases hd with ⟨q, hq⟩
  have hm := Nat.mul_mod d q 2
  rw [← hq, hodd] at hm
  by_cases hd0 : d % 2 = 0
  · rw [hd0] at hm; simp at hm
  · omega

private theorem mod2_of_mod_even (n X : Nat) (hn2 : n % 2 = 0) :
    (X % n) % 2 = X % 2 := by
  have hdn : 2 ∣ n := ⟨n / 2, by omega⟩
  exact Nat.mod_mod_of_dvd X hdn

private theorem mod4_of_mod_div4 (n X : Nat) (hn4 : n % 4 = 0) :
    (X % n) % 4 = X % 4 := by
  have hdn : 4 ∣ n := ⟨n / 4, by omega⟩
  exact Nat.mod_mod_of_dvd X hdn

private theorem coset4_from_shifted_four_multiples
    (n u d : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (hd_ge3 : 3 ≤ d) (hd_dvd : d ∣ n)
    (y1 y2 y3 y4 : Nat)
    (hm1 : ∃ s1 ∈ S, y1 = shiftSub2u n s1 u)
    (hm2 : ∃ s2 ∈ S, y2 = shiftSub2u n s2 u)
    (hm3 : ∃ s3 ∈ S, y3 = shiftSub2u n s3 u)
    (hm4 : ∃ s4 ∈ S, y4 = shiftSub2u n s4 u)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h14 : y1 ≠ y4)
    (h23 : y2 ≠ y3) (h24 : y2 ≠ y4) (h34 : y3 ≠ y4)
    (hd1 : d ∣ y1) (hd2 : d ∣ y2) (hd3 : d ∣ y3) (hd4 : d ∣ y4) :
    HasCosetFourDivisorGe3 n S := by
  have hn : 0 < n := by
    rcases hd_dvd with ⟨q, rfl⟩
    by_cases hq0 : q = 0
    · subst hq0; simp at hs_lt; cases S with
      | nil => exact False.elim (by rcases hm1 with ⟨_, h, _⟩; simp at h)
      | cons s0 _ => exact False.elim (by have h0 := hs_lt s0 (by simp); omega)
    · have : 1 * 1 ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
      omega
  rcases hm1 with ⟨s1, hs1, hy1⟩
  rcases hm2 with ⟨s2, hs2, hy2⟩
  rcases hm3 with ⟨s3, hs3, hy3⟩
  rcases hm4 with ⟨s4, hs4, hy4⟩
  have hmod_eq : ∀ s (hslt : s < n), d ∣ shiftSub2u n s u → s % d = ((2 * u) % n) % d := by
    intro s hslt hdy
    have hb := shiftSub2u_add_back n s u hslt hn
    rw [← hb, Nat.mod_mod_of_dvd _ hd_dvd]
    rcases hdy with ⟨k, hk⟩
    rw [hk, Nat.mul_add_mod_self_left]
  refine ⟨d, hd_ge3, hd_dvd, s1, s2, s3, s4, hs1, hs2, hs3, hs4,
    fun e => h12 (hy1.trans (e ▸ hy2.symm)),
    fun e => h13 (hy1.trans (e ▸ hy3.symm)),
    fun e => h14 (hy1.trans (e ▸ hy4.symm)),
    fun e => h23 (hy2.trans (e ▸ hy3.symm)),
    fun e => h24 (hy2.trans (e ▸ hy4.symm)),
    fun e => h34 (hy3.trans (e ▸ hy4.symm)), ?_, ?_, ?_⟩
  · rw [hmod_eq s1 (hs_lt s1 hs1) (hy1 ▸ hd1), hmod_eq s2 (hs_lt s2 hs2) (hy2 ▸ hd2)]
  · rw [hmod_eq s1 (hs_lt s1 hs1) (hy1 ▸ hd1), hmod_eq s3 (hs_lt s3 hs3) (hy3 ▸ hd3)]
  · rw [hmod_eq s1 (hs_lt s1 hs1) (hy1 ▸ hd1), hmod_eq s4 (hs_lt s4 hs4) (hy4 ▸ hd4)]

private theorem double_step_eq_pow (n a : Nat) :
    (2 * ((2 * a) % n)) % n = (4 * a) % n ∧
    (2 * ((2 * ((2 * a) % n)) % n)) % n = (8 * a) % n ∧
    (2 * ((2 * ((2 * ((2 * a) % n)) % n)) % n)) % n = (16 * a) % n ∧
    (2 * ((2 * ((2 * ((2 * ((2 * a) % n)) % n)) % n)) % n)) % n = (32 * a) % n := by
  have h2 : (2 * ((2 * a) % n)) % n = (4 * a) % n := by
    rw [Nat.mul_mod 2 ((2 * a) % n) n, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  have h3 : (2 * ((4 * a) % n)) % n = (8 * a) % n := by
    rw [Nat.mul_mod 2 ((4 * a) % n) n, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  have h4 : (2 * ((8 * a) % n)) % n = (16 * a) % n := by
    rw [Nat.mul_mod 2 ((8 * a) % n) n, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  have h5 : (2 * ((16 * a) % n)) % n = (32 * a) % n := by
    rw [Nat.mul_mod 2 ((16 * a) % n) n, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  exact ⟨h2, by rw [h2, h3], by rw [h2, h3, h4], by rw [h2, h3, h4, h5]⟩

theorem div4_isolated_d5_classification
    (n s0 s1 s2 s3 s4 u : Nat)
    (hn4 : n % 4 = 0) (hn8 : 8 ≤ n)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hs0_odd : s0 % 2 = 1)
    (hu5 : isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hiso : ∀ s ∈ [s0, s1, s2, s3, s4], ¬ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u)) :
    HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4] ∨ n = 12 ∨ n = 24 ∨ n = 28 := by
  let S := [s0, s1, s2, s3, s4]
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp [S] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    exact hlt.1; exact hlt.2.1; exact hlt.2.2.1; exact hlt.2.2.2.1; exact hlt.2.2.2.2
  have hsh := isolated_d5_implies_shifted_doubling_closed_any_n n S u hs_lt hu5 hiso
  let a0 := shiftSub2u n s0 u
  let a1 := shiftSub2u n s1 u
  let a2 := shiftSub2u n s2 u
  let a3 := shiftSub2u n s3 u
  let a4 := shiftSub2u n s4 u
  let A := [a0, a1, a2, a3, a4]
  have hA_one : ∀ s (hsm : s ∈ S),
      0 < shiftSub2u n s u ∧ shiftSub2u n s u < n ∧
      ((2 * shiftSub2u n s u) % n) ∈ A ∧ (∃ s' ∈ S, shiftSub2u n s u = shiftSub2u n s' u) := by
    intro s hsm
    rcases hsh s hsm with ⟨hp, hlt_y, s', hs'_mem, h2eq⟩
    refine ⟨hp, hlt_y, ?_, ⟨s, hsm, rfl⟩⟩
    rw [h2eq]; simp [S] at hs'_mem
    rcases hs'_mem with rfl | rfl | rfl | rfl | rfl <;> simp [A, a0, a1, a2, a3, a4]
  have hA_in : ∀ y ∈ A, 0 < y ∧ y < n ∧ ((2 * y) % n) ∈ A ∧ (∃ s ∈ S, y = shiftSub2u n s u) := by
    intro y hy; simp [A] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hA_one s0 (by simp [S])
    · exact hA_one s1 (by simp [S])
    · exact hA_one s2 (by simp [S])
    · exact hA_one s3 (by simp [S])
    · exact hA_one s4 (by simp [S])
  let x0 := a0
  let x1 := (2 * x0) % n
  let x2 := (2 * x1) % n
  let x3 := (2 * x2) % n
  let x4 := (2 * x3) % n
  let x5 := (2 * x4) % n
  have hx0_A : x0 ∈ A := by simp [x0, A]
  have hx1_A : x1 ∈ A := (hA_in x0 hx0_A).2.2.1
  have hx2_A : x2 ∈ A := (hA_in x1 hx1_A).2.2.1
  have hx3_A : x3 ∈ A := (hA_in x2 hx2_A).2.2.1
  have hx4_A : x4 ∈ A := (hA_in x3 hx3_A).2.2.1
  have hx5_A : x5 ∈ A := (hA_in x4 hx4_A).2.2.1
  have hx0_odd : x0 % 2 = 1 := by
    have hb := shiftSub2u_add_back n s0 u hlt.1 (by omega)
    have hm2 := mod2_of_mod_even n (x0 + (2 * u) % n) (by omega)
    rw [hb] at hm2
    have hc2 := mod2_of_mod_even n (2 * u) (by omega)
    omega
  have hx1_mod4 : x1 % 4 = 2 := by
    dsimp [x1]; rw [mod4_of_mod_div4 n (2 * x0) hn4]; omega
  have hmod4_zero : ∀ z, z % 2 = 0 → ((2 * z) % n) % 4 = 0 := by
    intro z hz; rw [mod4_of_mod_div4 n (2 * z) hn4]; omega
  have hx2_m4 : x2 % 4 = 0 := hmod4_zero x1 (by omega)
  have hx3_m4 : x3 % 4 = 0 := hmod4_zero x2 (by omega)
  have hx4_m4 : x4 % 4 = 0 := hmod4_zero x3 (by omega)
  have hx5_m4 : x5 % 4 = 0 := hmod4_zero x4 (by omega)
  have hx2_ne_x3 : x2 ≠ x3 :=
    (no_nonzero_doubling_fixed_point n x2 (hA_in x2 hx2_A).1 (hA_in x2 hx2_A).2.1).symm
  have hx3_ne_x4 : x3 ≠ x4 :=
    (no_nonzero_doubling_fixed_point n x3 (hA_in x3 hx3_A).1 (hA_in x3 hx3_A).2.1).symm
  have hx4_ne_x5 : x4 ≠ x5 :=
    (no_nonzero_doubling_fixed_point n x4 (hA_in x4 hx4_A).1 (hA_in x4 hx4_A).2.1).symm
  have hpig := six_in_five_pigeonhole hx0_A hx1_A hx2_A hx3_A hx4_A hx5_A
  have h3cases : x2 = x4 ∨ (x2 ≠ x4 ∧ x2 = x5) ∨ (x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 = x5) := by
    by_cases h24 : x2 = x4
    · exact Or.inl h24
    · by_cases h25 : x2 = x5
      · exact Or.inr (Or.inl ⟨h24, h25⟩)
      · refine Or.inr (Or.inr ⟨h24, h25, ?_⟩)
        rcases hpig with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  rcases double_step_eq_pow n x0 with ⟨hp2, hp3, hp4, hp5⟩
  let d := n.gcd x0
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n x0
  have hd_dvd_x0 : d ∣ x0 := Nat.gcd_dvd_right n x0
  have hd_odd : d % 2 = 1 := odd_of_dvd_odd d x0 hd_dvd_x0 hx0_odd
  have hd_x1 : d ∣ x1 := dvd_mod_of_dvd n d (2 * x0) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_dvd_x0 2)
  have hd_x2 : d ∣ x2 := dvd_mod_of_dvd n d (2 * x1) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_x1 2)
  have hd_x3 : d ∣ x3 := dvd_mod_of_dvd n d (2 * x2) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_x2 2)
  by_cases hd_ge3 : 3 ≤ d
  · exact Or.inl (coset4_from_shifted_four_multiples n u d S hs_lt hd_ge3 hd_dvd_n
      x0 x1 x2 x3 (hA_in x0 hx0_A).2.2.2 (hA_in x1 hx1_A).2.2.2
      (hA_in x2 hx2_A).2.2.2 (hA_in x3 hx3_A).2.2.2
      (by omega) (by omega) (by omega) (by omega) (by omega) hx2_ne_x3
      hd_dvd_x0 hd_x1 hd_x2 hd_x3)
  · have hd_eq1 : d = 1 := by omega
    rcases h3cases with h24 | ⟨_h24, h25⟩ | ⟨_h24, _h25, h35⟩
    · have heq_mod : (16 * x0) % n = (4 * x0) % n := by
        calc (16 * x0) % n = x4 := hp4.symm
          _ = x2 := h24.symm
          _ = (4 * x0) % n := hp2
      have hdvd12 : n ∣ 12 * x0 := dvd_sub_mul_of_mod_eq n 4 16 x0 (by omega) heq_mod
      have hn_dvd12 : (n / d) ∣ 12 := div_gcd_dvd_of_dvd_mul n 12 x0 (by omega) hdvd12
      rw [hd_eq1, Nat.div_one] at hn_dvd12
      have hn_le12 : n ≤ 12 := Nat.le_of_dvd (by omega) hn_dvd12
      have h8_or_12 : n = 8 ∨ n = 12 := by omega
      rcases h8_or_12 with rfl | rfl
      · rcases hn_dvd12 with ⟨q, hq⟩; omega
      · exact Or.inr (Or.inl rfl)
    · have heq_mod : (32 * x0) % n = (4 * x0) % n := by
        calc (32 * x0) % n = x5 := hp5.symm
          _ = x2 := h25.symm
          _ = (4 * x0) % n := hp2
      have hdvd28 : n ∣ 28 * x0 := dvd_sub_mul_of_mod_eq n 4 32 x0 (by omega) heq_mod
      have hn_dvd28 : (n / d) ∣ 28 := div_gcd_dvd_of_dvd_mul n 28 x0 (by omega) hdvd28
      rw [hd_eq1, Nat.div_one] at hn_dvd28
      have hn_le28 : n ≤ 28 := Nat.le_of_dvd (by omega) hn_dvd28
      have hcases28 : n = 8 ∨ n = 12 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 28 := by omega
      rcases hcases28 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hn_dvd28 with ⟨q, hq⟩; omega
      · rcases hn_dvd28 with ⟨q, hq⟩; omega
      · rcases hn_dvd28 with ⟨q, hq⟩; omega
      · rcases hn_dvd28 with ⟨q, hq⟩; omega
      · rcases hn_dvd28 with ⟨q, hq⟩; omega
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have heq_mod : (32 * x0) % n = (8 * x0) % n := by
        calc (32 * x0) % n = x5 := hp5.symm
          _ = x3 := h35.symm
          _ = (8 * x0) % n := hp3
      have hdvd24 : n ∣ 24 * x0 := dvd_sub_mul_of_mod_eq n 8 32 x0 (by omega) heq_mod
      have hn_dvd24 : (n / d) ∣ 24 := div_gcd_dvd_of_dvd_mul n 24 x0 (by omega) hdvd24
      rw [hd_eq1, Nat.div_one] at hn_dvd24
      have hn_le24 : n ≤ 24 := Nat.le_of_dvd (by omega) hn_dvd24
      have hcases24 : n = 8 ∨ n = 12 ∨ n = 16 ∨ n = 20 ∨ n = 24 := by omega
      rcases hcases24 with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hx3_zero : x3 = 0 := by
          calc x3 = (8 * x0) % 8 := hp3
            _ = 0 := Nat.mul_mod_right 8 x0
        have hx3_pos := (hA_in x3 hx3_A).1; omega
      · exact Or.inr (Or.inl rfl)
      · rcases hn_dvd24 with ⟨q, hq⟩; omega
      · rcases hn_dvd24 with ⟨q, hq⟩; omega
      · exact Or.inr (Or.inr (Or.inl rfl))

theorem div4_ge32_no_noncoset4_isolated_d5
    (n s0 s1 s2 s3 s4 : Nat)
    (hn4 : n % 4 = 0) (hn32 : 32 ≤ n)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hs0_odd : s0 % 2 = 1)
    (hnc : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4]) :
    ∀ u < n, isDeg5Vertex n [s0, s1, s2, s3, s4] u →
      ∃ s ∈ [s0, s1, s2, s3, s4], isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u) := by
  intro u _hu hu5
  apply Classical.byContradiction; intro hno
  have hiso : ∀ s ∈ [s0, s1, s2, s3, s4], ¬ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u) :=
    fun s hs hd5 => hno ⟨s, hs, hd5⟩
  rcases div4_isolated_d5_classification n s0 s1 s2 s3 s4 u hn4 (by omega) hlt hs0_odd hu5 hiso with
    hcos | rfl | rfl | rfl
  · exact hnc hcos
  all_goals omega

theorem mod4_2_even_doubling_injective (m x y : Nat) (hm_odd : m % 2 = 1)
    (hx_lt : x < 2 * m) (hy_lt : y < 2 * m)
    (hx_ev : x % 2 = 0) (hy_ev : y % 2 = 0)
    (heq : (2 * x) % (2 * m) = (2 * y) % (2 * m)) :
    x = y := by
  by_cases h1 : 2 * x < 2 * m <;> by_cases h2 : 2 * y < 2 * m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

private theorem odd_dvd_of_dvd_double_mod (n d z : Nat) (hd_odd : d % 2 = 1)
    (hd_n : d ∣ n) (hd_2z : d ∣ (2 * z) % n) :
    d ∣ z := by
  rcases hd_n with ⟨qn, rfl⟩
  rcases hd_2z with ⟨qz, hqz⟩
  have hdiv := (Nat.div_add_mod (2 * z) (d * qn)).symm
  have hd_mul : d ∣ 2 * z := ⟨qn * ((2 * z) / (d * qn)) + qz, by
    rw [Nat.mul_add]
    have ha : d * (qn * ((2 * z) / (d * qn))) = (d * qn) * ((2 * z) / (d * qn)) :=
      (Nat.mul_assoc d qn _).symm
    omega⟩
  have hcop : d.Coprime 2 := by
    unfold Nat.Coprime
    have hg_dvd2 : d.gcd 2 ∣ 2 := Nat.gcd_dvd_right d 2
    have hg_dvdd : d.gcd 2 ∣ d := Nat.gcd_dvd_left d 2
    have hgle2 : d.gcd 2 ≤ 2 := Nat.le_of_dvd (by omega) hg_dvd2
    have hg_odd : (d.gcd 2) % 2 = 1 := odd_of_dvd_odd (d.gcd 2) d hg_dvdd hd_odd
    omega
  exact hcop.dvd_of_dvd_mul_left hd_mul

private theorem two_remaining_outside_three_aux {p0 p1 p2 p3 : Nat}
    (hd : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3)
    (x1 x2 : Nat) :
    ∃ b c, (b = p0 ∨ b = p1 ∨ b = p2 ∨ b = p3) ∧ (c = p0 ∨ c = p1 ∨ c = p2 ∨ c = p3) ∧
      b ≠ c ∧ b ≠ x1 ∧ b ≠ x2 ∧ c ≠ x1 ∧ c ≠ x2 := by
  rcases hd with ⟨d01, d02, d03, d12, d13, d23⟩
  by_cases h0 : p0 ≠ x1 ∧ p0 ≠ x2
  · by_cases h1 : p1 ≠ x1 ∧ p1 ≠ x2
    · exact ⟨p0, p1, Or.inl rfl, Or.inr (Or.inl rfl), d01, h0.1, h0.2, h1.1, h1.2⟩
    · by_cases h2 : p2 ≠ x1 ∧ p2 ≠ x2
      · exact ⟨p0, p2, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), d02, h0.1, h0.2, h2.1, h2.2⟩
      · by_cases h3 : p3 ≠ x1 ∧ p3 ≠ x2
        · exact ⟨p0, p3, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl)), d03, h0.1, h0.2, h3.1, h3.2⟩
        · exfalso
          have q1 : p1 = x1 ∨ p1 = x2 := by omega
          have q2 : p2 = x1 ∨ p2 = x2 := by omega
          have q3 : p3 = x1 ∨ p3 = x2 := by omega
          have hp := three_in_two_pigeonhole q1 q2 q3; omega
  · have q0 : p0 = x1 ∨ p0 = x2 := by omega
    by_cases h1 : p1 ≠ x1 ∧ p1 ≠ x2
    · by_cases h2 : p2 ≠ x1 ∧ p2 ≠ x2
      · exact ⟨p1, p2, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), d12, h1.1, h1.2, h2.1, h2.2⟩
      · by_cases h3 : p3 ≠ x1 ∧ p3 ≠ x2
        · exact ⟨p1, p3, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), d13, h1.1, h1.2, h3.1, h3.2⟩
        · exfalso
          have q2 : p2 = x1 ∨ p2 = x2 := by omega
          have q3 : p3 = x1 ∨ p3 = x2 := by omega
          have hp := three_in_two_pigeonhole q0 q2 q3; omega
    · have q1 : p1 = x1 ∨ p1 = x2 := by omega
      have h23_ok : (p2 ≠ x1 ∧ p2 ≠ x2) ∧ (p3 ≠ x1 ∧ p3 ≠ x2) := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
      exact ⟨p2, p3, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)),
        d23, h23_ok.1.1, h23_ok.1.2, h23_ok.2.1, h23_ok.2.2⟩

private theorem list5_subset_cover (a0 a1 a2 a3 a4 x1 x2 x3 x4 : Nat)
    (hx1 : x1 ∈ [a1, a2, a3, a4])
    (hx2 : x2 ∈ [a1, a2, a3, a4])
    (hx3 : x3 ∈ [a1, a2, a3, a4])
    (hx4 : x4 ∈ [a1, a2, a3, a4])
    (hd : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4) :
    ∀ a ∈ [a0, a1, a2, a3, a4], a = a0 ∨ a = x1 ∨ a = x2 ∨ a = x3 ∨ a = x4 := by
  intro a ha
  rcases hd with ⟨d12, d13, d14, d23, d24, d34⟩
  have kill6 : ¬ (x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 ∨ x3 = x4) := by
    rintro (h | h | h | h | h | h)
    · exact d12 h
    · exact d13 h
    · exact d14 h
    · exact d23 h
    · exact d24 h
    · exact d34 h
  apply Classical.byContradiction; intro hnot
  have hna0 : a ≠ a0 := fun e => hnot (Or.inl e)
  have hnx1 : x1 ≠ a := fun e => hnot (Or.inr (Or.inl e.symm))
  have hnx2 : x2 ≠ a := fun e => hnot (Or.inr (Or.inr (Or.inl e.symm)))
  have hnx3 : x3 ≠ a := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))
  have hnx4 : x4 ≠ a := fun e => hnot (Or.inr (Or.inr (Or.inr (Or.inr e.symm))))
  simp at ha hx1 hx2 hx3 hx4
  rcases ha with h_eq | h_eq | h_eq | h_eq | h_eq
  · exact hna0 h_eq
  · rw [h_eq] at hnx1 hnx2 hnx3 hnx4
    exact kill6 (four_in_three_pigeonhole
      (drop_head_or3 hx1 hnx1) (drop_head_or3 hx2 hnx2)
      (drop_head_or3 hx3 hnx3) (drop_head_or3 hx4 hnx4))
  · rw [h_eq] at hnx1 hnx2 hnx3 hnx4
    have mk3 : ∀ {z}, (z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4) → z ≠ a2 → (z = a1 ∨ z = a3 ∨ z = a4) := by
      intro z hz hne; rcases hz with h | h | h
      · exact Or.inl h
      · exact False.elim (hne h)
      · exact Or.inr h
    exact kill6 (four_in_three_pigeonhole (mk3 hx1 hnx1) (mk3 hx2 hnx2) (mk3 hx3 hnx3) (mk3 hx4 hnx4))
  · rw [h_eq] at hnx1 hnx2 hnx3 hnx4
    have mk3 : ∀ {z}, (z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4) → z ≠ a3 → (z = a1 ∨ z = a2 ∨ z = a4) := by
      intro z hz hne; rcases hz with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact False.elim (hne h)
      · exact Or.inr (Or.inr h)
    exact kill6 (four_in_three_pigeonhole (mk3 hx1 hnx1) (mk3 hx2 hnx2) (mk3 hx3 hnx3) (mk3 hx4 hnx4))
  · rw [h_eq] at hnx1 hnx2 hnx3 hnx4
    have mk3 : ∀ {z}, (z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4) → z ≠ a4 → (z = a1 ∨ z = a2 ∨ z = a3) := by
      intro z hz hne; rcases hz with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hne h)
    exact kill6 (four_in_three_pigeonhole (mk3 hx1 hnx1) (mk3 hx2 hnx2) (mk3 hx3 hnx3) (mk3 hx4 hnx4))

theorem mod4_2_isolated_d5_master_classification
    (m s0 s1 s2 s3 s4 u : Nat)
    (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 (2 * m) s0 s1 s2 s3 s4)
    (hs0_odd : s0 % 2 = 1)
    (hu5 : isDeg5Vertex (2 * m) [s0, s1, s2, s3, s4] u)
    (hiso : ∀ s ∈ [s0, s1, s2, s3, s4], ¬ isDeg5Vertex (2 * m) [s0, s1, s2, s3, s4] (modMate (2 * m) s u)) :
    HasCosetFourDivisorGe3 (2 * m) [s0, s1, s2, s3, s4] ∨
    m = 7 ∨
    ((m = 5 ∨ m = 15) ∧ s1 % 2 = 0 ∧ s2 % 2 = 0 ∧ s3 % 2 = 0 ∧ s4 % 2 = 0 ∧
      ((s0 + m) % (2 * m)) ∈ [s0, s1, s2, s3, s4]) := by
  let n := 2 * m
  let S := [s0, s1, s2, s3, s4]
  have hn_pos : 0 < n := by omega
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp [S] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    exact hlt.1; exact hlt.2.1; exact hlt.2.2.1; exact hlt.2.2.2.1; exact hlt.2.2.2.2
  have hsh := isolated_d5_implies_shifted_doubling_closed_any_n n S u hs_lt hu5 hiso
  let a0 := shiftSub2u n s0 u
  let a1 := shiftSub2u n s1 u
  let a2 := shiftSub2u n s2 u
  let a3 := shiftSub2u n s3 u
  let a4 := shiftSub2u n s4 u
  let A := [a0, a1, a2, a3, a4]
  have hA_dist : distinct5 a0 a1 a2 a3 a4 := by
    rcases hdist with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    exact ⟨fun e => h01 (shiftSub2u_inj n s0 s1 u hlt.1 hlt.2.1 hn_pos e),
           fun e => h02 (shiftSub2u_inj n s0 s2 u hlt.1 hlt.2.2.1 hn_pos e),
           fun e => h03 (shiftSub2u_inj n s0 s3 u hlt.1 hlt.2.2.2.1 hn_pos e),
           fun e => h04 (shiftSub2u_inj n s0 s4 u hlt.1 hlt.2.2.2.2 hn_pos e),
           fun e => h12 (shiftSub2u_inj n s1 s2 u hlt.2.1 hlt.2.2.1 hn_pos e),
           fun e => h13 (shiftSub2u_inj n s1 s3 u hlt.2.1 hlt.2.2.2.1 hn_pos e),
           fun e => h14 (shiftSub2u_inj n s1 s4 u hlt.2.1 hlt.2.2.2.2 hn_pos e),
           fun e => h23 (shiftSub2u_inj n s2 s3 u hlt.2.2.1 hlt.2.2.2.1 hn_pos e),
           fun e => h24 (shiftSub2u_inj n s2 s4 u hlt.2.2.1 hlt.2.2.2.2 hn_pos e),
           fun e => h34 (shiftSub2u_inj n s3 s4 u hlt.2.2.2.1 hlt.2.2.2.2 hn_pos e)⟩
  have hA_one : ∀ s (hsm : s ∈ S),
      0 < shiftSub2u n s u ∧ shiftSub2u n s u < n ∧
      ((2 * shiftSub2u n s u) % n) ∈ A ∧ (∃ s' ∈ S, shiftSub2u n s u = shiftSub2u n s' u) := by
    intro s hsm
    rcases hsh s hsm with ⟨hp, hlt_y, s', hs'_mem, h2eq⟩
    refine ⟨hp, hlt_y, ?_, ⟨s, hsm, rfl⟩⟩
    rw [h2eq]; simp [S] at hs'_mem
    rcases hs'_mem with rfl | rfl | rfl | rfl | rfl <;> simp [A, a0, a1, a2, a3, a4]
  have hA_in : ∀ y ∈ A, 0 < y ∧ y < n ∧ ((2 * y) % n) ∈ A ∧ (∃ s ∈ S, y = shiftSub2u n s u) := by
    intro y hy; simp [A] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hA_one s0 (by simp [S])
    · exact hA_one s1 (by simp [S])
    · exact hA_one s2 (by simp [S])
    · exact hA_one s3 (by simp [S])
    · exact hA_one s4 (by simp [S])
  let x0 := a0
  let x1 := (2 * x0) % n
  let x2 := (2 * x1) % n
  let x3 := (2 * x2) % n
  let x4 := (2 * x3) % n
  let x5 := (2 * x4) % n
  have hx0_A : x0 ∈ A := by simp [x0, A]
  have hx1_A : x1 ∈ A := (hA_in x0 hx0_A).2.2.1
  have hx2_A : x2 ∈ A := (hA_in x1 hx1_A).2.2.1
  have hx3_A : x3 ∈ A := (hA_in x2 hx2_A).2.2.1
  have hx4_A : x4 ∈ A := (hA_in x3 hx3_A).2.2.1
  have hx5_A : x5 ∈ A := (hA_in x4 hx4_A).2.2.1
  have hn_even : n % 2 = 0 := by dsimp [n]; omega
  have hc_ev : ((2 * u) % n) % 2 = 0 := by
    rw [mod2_of_mod_even n (2 * u) hn_even]; omega
  have hparity_eq : ∀ s, s < n → (shiftSub2u n s u) % 2 = s % 2 := by
    intro s hslt
    have hb := shiftSub2u_add_back n s u hslt hn_pos
    have hm2 := mod2_of_mod_even n (shiftSub2u n s u + (2 * u) % n) hn_even
    rw [hb] at hm2; omega
  have hx0_odd : x0 % 2 = 1 := by
    dsimp only [x0, a0]; rw [hparity_eq s0 hlt.1]; exact hs0_odd
  have hev_of_2 : ∀ z, ((2 * z) % n) % 2 = 0 := by
    intro z; rw [mod2_of_mod_even n (2 * z) hn_even]; omega
  have hx1_ev : x1 % 2 = 0 := hev_of_2 x0
  have hx2_ev : x2 % 2 = 0 := hev_of_2 x1
  have hx3_ev : x3 % 2 = 0 := hev_of_2 x2
  have hx4_ev : x4 % 2 = 0 := hev_of_2 x3
  have hx5_ev : x5 % 2 = 0 := hev_of_2 x4
  have hx1_ne_x2 : x1 ≠ x2 :=
    (no_nonzero_doubling_fixed_point n x1 (hA_in x1 hx1_A).1 (hA_in x1 hx1_A).2.1).symm
  have hx2_ne_x3 : x2 ≠ x3 :=
    (no_nonzero_doubling_fixed_point n x2 (hA_in x2 hx2_A).1 (hA_in x2 hx2_A).2.1).symm
  have hx3_ne_x4 : x3 ≠ x4 :=
    (no_nonzero_doubling_fixed_point n x3 (hA_in x3 hx3_A).1 (hA_in x3 hx3_A).2.1).symm
  have hx4_ne_x5 : x4 ≠ x5 :=
    (no_nonzero_doubling_fixed_point n x4 (hA_in x4 hx4_A).1 (hA_in x4 hx4_A).2.1).symm
  have hinj : ∀ y z, y ∈ A → z ∈ A → y % 2 = 0 → z % 2 = 0 → (2 * y) % n = (2 * z) % n → y = z :=
    fun y z hy hz hy_ev hz_ev heq =>
      mod4_2_even_doubling_injective m y z hm_odd (hA_in y hy).2.1 (hA_in z hz).2.1 hy_ev hz_ev heq
  have hpig := six_in_five_pigeonhole hx0_A hx1_A hx2_A hx3_A hx4_A hx5_A
  have h1cases : x1 = x3 ∨ (x1 ≠ x3 ∧ x1 = x4) ∨ (x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 = x5) := by
    by_cases h13 : x1 = x3
    · exact Or.inl h13
    · by_cases h14 : x1 = x4
      · exact Or.inr (Or.inl ⟨h13, h14⟩)
      · refine Or.inr (Or.inr ⟨h13, h14, ?_⟩)
        rcases hpig with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact False.elim (hx1_ne_x2 h)
        · exact False.elim (h13 h)
        · exact False.elim (h14 h)
        · exact h
        · exact False.elim (hx2_ne_x3 h)
        · exact False.elim (h13 (hinj x1 x3 hx1_A hx3_A hx1_ev hx3_ev h))
        · exact False.elim (h14 (hinj x1 x4 hx1_A hx4_A hx1_ev hx4_ev h))
        · exact False.elim (hx3_ne_x4 h)
        · exact False.elim (h13 (hinj x1 x3 hx1_A hx3_A hx1_ev hx3_ev
            (hinj x2 x4 hx2_A hx4_A hx2_ev hx4_ev h)))
        · exact False.elim (hx4_ne_x5 h)
  rcases double_step_eq_pow n x0 with ⟨hp2, hp3, hp4, hp5⟩
  let d := m.gcd x0
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m x0
  have hd_dvd_n : d ∣ n := Nat.dvd_mul_left_of_dvd hd_dvd_m 2
  have hd_dvd_x0 : d ∣ x0 := Nat.gcd_dvd_right m x0
  have hd_odd : d % 2 = 1 := odd_of_dvd_odd d x0 hd_dvd_x0 hx0_odd
  have hd_pos : 0 < d := by omega
  have hd_x1 : d ∣ x1 := dvd_mod_of_dvd n d (2 * x0) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_dvd_x0 2)
  have hd_x2 : d ∣ x2 := dvd_mod_of_dvd n d (2 * x1) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_x1 2)
  have hd_x3 : d ∣ x3 := dvd_mod_of_dvd n d (2 * x2) hd_dvd_n (Nat.dvd_mul_left_of_dvd hd_x2 2)
  have hx1_pos : 0 < x1 := (hA_in x1 hx1_A).1
  have hm_not_dvd_x0 : ¬ m ∣ x0 := by
    rintro ⟨q, hq⟩
    have : x1 = 0 := by
      dsimp only [x1, n]; rw [hq]
      have hmul : 2 * (m * q) = (2 * m) * q := (Nat.mul_assoc 2 m q).symm
      rw [hmul, Nat.mul_mod_right]
    omega
  rcases h1cases with h13 | ⟨h13, h14⟩ | ⟨h13, h14, h15⟩
  · -- Case x1 = x3: n | 6 * x0 => m | 3 * x0 => m = 3 * d, d >= 3
    have heq_mod : (8 * x0) % n = (2 * x0) % n := by
      calc (8 * x0) % n = x3 := hp3.symm
        _ = x1 := h13.symm
    have hdvd6 : n ∣ 6 * x0 := dvd_sub_mul_of_mod_eq n 2 8 x0 (by omega) heq_mod
    have hm_dvd3 : m ∣ 3 * x0 := by
      rcases hdvd6 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h2 : 2 * (m * q) = 2 * (3 * x0) := by
        calc 2 * (m * q) = (2 * m) * q := (Nat.mul_assoc 2 m q).symm
          _ = 6 * x0 := hq.symm
          _ = 2 * (3 * x0) := by omega
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2).symm
    have hmd_dvd3 : (m / d) ∣ 3 := div_gcd_dvd_of_dvd_mul m 3 x0 (by omega) hm_dvd3
    have hmd_le3 : m / d ≤ 3 := Nat.le_of_dvd (by omega) hmd_dvd3
    have hmd_ne0 : m / d ≠ 0 := by
      intro hmz
      have hm_eq := Nat.mul_div_cancel' hd_dvd_m
      rw [hmz, Nat.mul_zero] at hm_eq; omega
    have hmd_ne1 : m / d ≠ 1 := by
      intro h1
      have hm_eq := Nat.mul_div_cancel' hd_dvd_m
      rw [h1, Nat.mul_one] at hm_eq
      exact hm_not_dvd_x0 (hm_eq ▸ hd_dvd_x0)
    have hmd_ne2 : m / d ≠ 2 := by
      intro h2; rcases hmd_dvd3 with ⟨q, hq⟩; rw [h2] at hq; omega
    have hmd_eq3 : m / d = 3 := by
      generalize m / d = q at hmd_le3 hmd_ne0 hmd_ne1 hmd_ne2
      omega
    have hm_eq_3d : m = 3 * d := by
      have hm_eq := Nat.mul_div_cancel' hd_dvd_m
      rw [hmd_eq3, Nat.mul_comm] at hm_eq
      exact hm_eq.symm
    have hd_ge3 : 3 ≤ d := by omega
    have ⟨_, _, _, _, h12_a, h13_a, h14_a, h23_a, h24_a, h34_a⟩ := hA_dist
    rcases two_remaining_outside_three_aux ⟨h12_a, h13_a, h14_a, h23_a, h24_a, h34_a⟩ x1 x2 with
      ⟨b, c, hb_4, hc_4, hbc_ne, hbx1, hbx2, hcx1, hcx2⟩
    have hb_A : b ∈ A := by simp [A]; exact Or.inr hb_4
    have hc_A : c ∈ A := by simp [A]; exact Or.inr hc_4
    have hbx0 : b ≠ x0 := by
      rcases hA_dist with ⟨ha01, ha02, ha03, ha04, _, _, _, _, _, _⟩
      rcases hb_4 with rfl | rfl | rfl | rfl
      · exact ha01.symm
      · exact ha02.symm
      · exact ha03.symm
      · exact ha04.symm
    have hcx0 : c ≠ x0 := by
      rcases hA_dist with ⟨ha01, ha02, ha03, ha04, _, _, _, _, _, _⟩
      rcases hc_4 with rfl | rfl | rfl | rfl
      · exact ha01.symm
      · exact ha02.symm
      · exact ha03.symm
      · exact ha04.symm
    by_cases hdb : d ∣ b
    · exact Or.inl (coset4_from_shifted_four_multiples n u d S hs_lt hd_ge3 hd_dvd_n
        x0 x1 x2 b (hA_in x0 hx0_A).2.2.2 (hA_in x1 hx1_A).2.2.2
        (hA_in x2 hx2_A).2.2.2 (hA_in b hb_A).2.2.2
        (by omega) (by omega) hbx0.symm hx1_ne_x2 hbx1.symm hbx2.symm
        hd_dvd_x0 hd_x1 hd_x2 hdb)
    · by_cases hdc : d ∣ c
      · exact Or.inl (coset4_from_shifted_four_multiples n u d S hs_lt hd_ge3 hd_dvd_n
          x0 x1 x2 c (hA_in x0 hx0_A).2.2.2 (hA_in x1 hx1_A).2.2.2
          (hA_in x2 hx2_A).2.2.2 (hA_in c hc_A).2.2.2
          (by omega) (by omega) hcx0.symm hx1_ne_x2 hcx1.symm hcx2.symm
          hd_dvd_x0 hd_x1 hd_x2 hdc)
      · exfalso
        have hx1_in4 : x1 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx1_A (by omega)
        have hx2_in4 : x2 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx2_A (by omega)
        have hcover5 := list5_subset_cover a0 a1 a2 a3 a4 x1 x2 b c
          hx1_in4 hx2_in4 (by simp; exact hb_4) (by simp; exact hc_4)
          ⟨hx1_ne_x2, hbx1.symm, hcx1.symm, hbx2.symm, hcx2.symm, hbc_ne⟩
        have h2b_A := (hA_in b hb_A).2.2.1
        have h2c_A := (hA_in c hc_A).2.2.1
        have h2b_ne_b := no_nonzero_doubling_fixed_point n b (hA_in b hb_A).1 (hA_in b hb_A).2.1
        have h2c_ne_c := no_nonzero_doubling_fixed_point n c (hA_in c hc_A).1 (hA_in c hc_A).2.1
        have h2b_eq_c : (2 * b) % n = c := by
          rcases hcover5 ((2 * b) % n) h2b_A with h | h | h | h | h
          · exact False.elim (hdb (odd_dvd_of_dvd_double_mod n d b hd_odd hd_dvd_n (h ▸ hd_dvd_x0)))
          · exact False.elim (hdb (odd_dvd_of_dvd_double_mod n d b hd_odd hd_dvd_n (h ▸ hd_x1)))
          · exact False.elim (hdb (odd_dvd_of_dvd_double_mod n d b hd_odd hd_dvd_n (h ▸ hd_x2)))
          · exact False.elim (h2b_ne_b h)
          · exact h
        have h2c_eq_b : (2 * c) % n = b := by
          rcases hcover5 ((2 * c) % n) h2c_A with h | h | h | h | h
          · exact False.elim (hdc (odd_dvd_of_dvd_double_mod n d c hd_odd hd_dvd_n (h ▸ hd_dvd_x0)))
          · exact False.elim (hdc (odd_dvd_of_dvd_double_mod n d c hd_odd hd_dvd_n (h ▸ hd_x1)))
          · exact False.elim (hdc (odd_dvd_of_dvd_double_mod n d c hd_odd hd_dvd_n (h ▸ hd_x2)))
          · exact h
          · exact False.elim (h2c_ne_c h)
        have h4b : (4 * b) % n = (1 * b) % n := by
          calc (4 * b) % n = (2 * ((2 * b) % n)) % n := (double_step_eq_pow n b).1.symm
            _ = (2 * c) % n := by rw [h2b_eq_c]
            _ = b := h2c_eq_b
            _ = (1 * b) % n := by rw [Nat.one_mul, Nat.mod_eq_of_lt (hA_in b hb_A).2.1]
        have hn_dvd_3b : n ∣ 3 * b := dvd_sub_mul_of_mod_eq n 1 4 b (by omega) h4b
        rcases hn_dvd_3b with ⟨q, hq⟩
        have h6d : 3 * b = 3 * (d * (2 * q)) := by
          calc 3 * b = n * q := hq
            _ = (2 * (3 * d)) * q := by dsimp [n]; rw [hm_eq_3d]
            _ = (3 * (2 * d)) * q := by rw [show 2 * (3 * d) = 3 * (2 * d) by omega]
            _ = 3 * ((2 * d) * q) := Nat.mul_assoc 3 (2 * d) q
            _ = 3 * ((d * 2) * q) := by rw [Nat.mul_comm 2 d]
            _ = 3 * (d * (2 * q)) := by rw [Nat.mul_assoc d 2 q]
        have hb_eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) h6d
        exact hdb ⟨2 * q, hb_eq⟩
  · -- Case x1 != x3, x1 = x4
    by_cases hd_ge3 : 3 ≤ d
    · exact Or.inl (coset4_from_shifted_four_multiples n u d S hs_lt hd_ge3 hd_dvd_n
        x0 x1 x2 x3 (hA_in x0 hx0_A).2.2.2 (hA_in x1 hx1_A).2.2.2
        (hA_in x2 hx2_A).2.2.2 (hA_in x3 hx3_A).2.2.2
        (by omega) (by omega) (by omega) hx1_ne_x2 h13 hx2_ne_x3
        hd_dvd_x0 hd_x1 hd_x2 hd_x3)
    · have hd_eq1 : d = 1 := by omega
      have heq_mod : (16 * x0) % n = (2 * x0) % n := by
        calc (16 * x0) % n = x4 := hp4.symm
          _ = x1 := h14.symm
      have hdvd14 : n ∣ 14 * x0 := dvd_sub_mul_of_mod_eq n 2 16 x0 (by omega) heq_mod
      have hm_dvd7 : m ∣ 7 * x0 := by
        rcases hdvd14 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h2 : 2 * (m * q) = 2 * (7 * x0) := by
          calc 2 * (m * q) = (2 * m) * q := (Nat.mul_assoc 2 m q).symm
            _ = 14 * x0 := hq.symm
            _ = 2 * (7 * x0) := by omega
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2).symm
      have hmd_dvd7 : (m / d) ∣ 7 := div_gcd_dvd_of_dvd_mul m 7 x0 (by omega) hm_dvd7
      rw [hd_eq1, Nat.div_one] at hmd_dvd7
      have hm_le7 : m ≤ 7 := Nat.le_of_dvd (by omega) hmd_dvd7
      have h5_or_7 : m = 5 ∨ m = 7 := by omega
      rcases h5_or_7 with rfl | rfl
      · rcases hmd_dvd7 with ⟨q, hq⟩; omega
      · exact Or.inr (Or.inl rfl)
  · -- Case x1 != x3, x1 != x4, x1 = x5
    have hx2_ne_x4 : x2 ≠ x4 := fun h => h13 (hinj x1 x3 hx1_A hx3_A hx1_ev hx3_ev h)
    by_cases hd_ge3 : 3 ≤ d
    · exact Or.inl (coset4_from_shifted_four_multiples n u d S hs_lt hd_ge3 hd_dvd_n
        x0 x1 x2 x3 (hA_in x0 hx0_A).2.2.2 (hA_in x1 hx1_A).2.2.2
        (hA_in x2 hx2_A).2.2.2 (hA_in x3 hx3_A).2.2.2
        (by omega) (by omega) (by omega) hx1_ne_x2 h13 hx2_ne_x3
        hd_dvd_x0 hd_x1 hd_x2 hd_x3)
    · have hd_eq1 : d = 1 := by omega
      have heq_mod : (32 * x0) % n = (2 * x0) % n := by
        calc (32 * x0) % n = x5 := hp5.symm
          _ = x1 := h15.symm
      have hdvd30 : n ∣ 30 * x0 := dvd_sub_mul_of_mod_eq n 2 32 x0 (by omega) heq_mod
      have hm_dvd15 : m ∣ 15 * x0 := by
        rcases hdvd30 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h2 : 2 * (m * q) = 2 * (15 * x0) := by
          calc 2 * (m * q) = (2 * m) * q := (Nat.mul_assoc 2 m q).symm
            _ = 30 * x0 := hq.symm
            _ = 2 * (15 * x0) := by omega
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2).symm
      have hmd_dvd15 : (m / d) ∣ 15 := div_gcd_dvd_of_dvd_mul m 15 x0 (by omega) hm_dvd15
      rw [hd_eq1, Nat.div_one] at hmd_dvd15
      have hm_le15 : m ≤ 15 := Nat.le_of_dvd (by omega) hmd_dvd15
      have hm_cases : m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
      have hm_5_15 : m = 5 ∨ m = 15 := by
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases hmd_dvd15 with ⟨q, hq⟩; omega
        · rcases hmd_dvd15 with ⟨q, hq⟩; omega
        · rcases hmd_dvd15 with ⟨q, hq⟩; omega
        · rcases hmd_dvd15 with ⟨q, hq⟩; omega
        · exact Or.inr rfl
      have hx1_in4 : x1 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx1_A (by omega)
      have hx2_in4 : x2 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx2_A (by omega)
      have hx3_in4 : x3 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx3_A (by omega)
      have hx4_in4 : x4 ∈ [a1, a2, a3, a4] := mem_tail_of_mem_cons_ne hx4_A (by omega)
      have hcov := list5_subset_cover a0 a1 a2 a3 a4 x1 x2 x3 x4
        hx1_in4 hx2_in4 hx3_in4 hx4_in4
        ⟨hx1_ne_x2, h13, h14, hx2_ne_x3, hx2_ne_x4, hx3_ne_x4⟩
      rcases hA_dist with ⟨ha01, ha02, ha03, ha04, _, _, _, _, _, _⟩
      have mk_ev : ∀ (s : Nat) (hslt : s < n),
          shiftSub2u n s u ∈ [a0, a1, a2, a3, a4] → shiftSub2u n s u ≠ a0 → s % 2 = 0 := by
        intro s hslt hmem hnea0
        rw [← hparity_eq s hslt]
        rcases hcov (shiftSub2u n s u) hmem with h | h | h | h | h
        · exact False.elim (hnea0 h)
        · rw [h]; exact hx1_ev
        · rw [h]; exact hx2_ev
        · rw [h]; exact hx3_ev
        · rw [h]; exact hx4_ev
      have ha1_ev : s1 % 2 = 0 := mk_ev s1 hlt.2.1 (by simp [a1]) ha01.symm
      have ha2_ev : s2 % 2 = 0 := mk_ev s2 hlt.2.2.1 (by simp [a2]) ha02.symm
      have ha3_ev : s3 % 2 = 0 := mk_ev s3 hlt.2.2.2.1 (by simp [a3]) ha03.symm
      have ha4_ev : s4 % 2 = 0 := mk_ev s4 hlt.2.2.2.2 (by simp [a4]) ha04.symm
      have hx4_eq_add_m : x4 = (x0 + m) % n := by
        have hx0_lt : x0 < n := (hA_in x0 hx0_A).2.1
        calc x4 = (16 * x0) % n := hp4
          _ = (x0 + m) % n := by
              rcases hm_5_15 with rfl | rfl
              · dsimp only [n] at hx0_lt ⊢; omega
              · dsimp only [n] at hx0_lt ⊢; omega
      rcases (hA_in x4 hx4_A).2.2.2 with ⟨sx, hsx_S, hsx_eq⟩
      have hsx_val : sx = (s0 + m) % n := by
        have hb_sx := shiftSub2u_add_back n sx u (hs_lt sx hsx_S) hn_pos
        have hb_s0 := shiftSub2u_add_back n s0 u hlt.1 hn_pos
        rw [← hsx_eq, hx4_eq_add_m] at hb_sx
        calc sx = ((x0 + m) % n + (2 * u) % n) % n := hb_sx.symm
          _ = ((x0 + m) % n + ((2 * u) % n) % n) % n := by
              rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hn_pos)]
          _ = ((x0 + m) + (2 * u) % n) % n := (Nat.add_mod _ _ n).symm
          _ = ((x0 + (2 * u) % n) + m) % n := by
              rw [show (x0 + m) + (2 * u) % n = (x0 + (2 * u) % n) + m by omega]
          _ = (((x0 + (2 * u) % n) % n) + (m % n)) % n := Nat.add_mod _ m n
          _ = (s0 + (m % n)) % n := by rw [hb_s0]
          _ = ((s0 % n) + (m % n)) % n := by rw [Nat.mod_eq_of_lt hlt.1]
          _ = (s0 + m) % n := (Nat.add_mod s0 m n).symm
      exact Or.inr (Or.inr ⟨hm_5_15, ha1_ev, ha2_ev, ha3_ev, ha4_ev, hsx_val ▸ hsx_S⟩)

theorem mod4_2_m2_ge18_no_noncoset4_isolated_d5
    (m s0 s1 s2 s3 s4 : Nat)
    (hm_odd : m % 2 = 1) (hm9 : 9 ≤ m)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 (2 * m) s0 s1 s2 s3 s4)
    (hs0_odd : s0 % 2 = 1) (hs1_odd : s1 % 2 = 1)
    (hnc : ¬ HasCosetFourDivisorGe3 (2 * m) [s0, s1, s2, s3, s4]) :
    ∀ u < 2 * m, isDeg5Vertex (2 * m) [s0, s1, s2, s3, s4] u →
      ∃ s ∈ [s0, s1, s2, s3, s4], isDeg5Vertex (2 * m) [s0, s1, s2, s3, s4] (modMate (2 * m) s u) := by
  intro u _hu hu5
  apply Classical.byContradiction; intro hno
  have hiso : ∀ s ∈ [s0, s1, s2, s3, s4], ¬ isDeg5Vertex (2 * m) [s0, s1, s2, s3, s4] (modMate (2 * m) s u) :=
    fun s hs hd5 => hno ⟨s, hs, hd5⟩
  rcases mod4_2_isolated_d5_master_classification m s0 s1 s2 s3 s4 u hm_odd (by omega) hdist hlt hs0_odd hu5 hiso with
    hcos | hm7 | ⟨_, hs1_ev, _, _, _, _⟩
  · exact hnc hcos
  · omega
  · omega

private theorem no_four_even_doubling_closed_mod14
    (a1 a2 a3 a4 : Nat)
    (hdist : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4)
    (hb1 : 0 < a1 ∧ a1 < 14 ∧ a1 % 2 = 0)
    (hb2 : 0 < a2 ∧ a2 < 14 ∧ a2 % 2 = 0)
    (hb3 : 0 < a3 ∧ a3 < 14 ∧ a3 % 2 = 0)
    (hb4 : 0 < a4 ∧ a4 < 14 ∧ a4 % 2 = 0)
    (hcl : ∀ y, y ∈ [a1, a2, a3, a4] → ((2 * y) % 14) ∈ [a1, a2, a3, a4]) :
    False := by
  let L := [a1, a2, a3, a4]
  rcases hdist with ⟨d12, d13, d14, d23, d24, d34⟩
  have kill6 : ¬ (a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a2 = a3 ∨ a2 = a4 ∨ a3 = a4) := by
    rintro (h | h | h | h | h | h)
    · exact d12 h
    · exact d13 h
    · exact d14 h
    · exact d23 h
    · exact d24 h
    · exact d34 h
  have hcyc1 : (2 ∈ L ∨ 4 ∈ L ∨ 8 ∈ L) → (2 ∈ L ∧ 4 ∈ L ∧ 8 ∈ L) := by
    intro h
    rcases h with h2 | h4 | h8
    · have h4 : 4 ∈ L := hcl 2 h2
      have h8 : 8 ∈ L := hcl 4 h4
      exact ⟨h2, h4, h8⟩
    · have h8 : 8 ∈ L := hcl 4 h4
      have h2 : 2 ∈ L := hcl 8 h8
      exact ⟨h2, h4, h8⟩
    · have h2 : 2 ∈ L := hcl 8 h8
      have h4 : 4 ∈ L := hcl 2 h2
      exact ⟨h2, h4, h8⟩
  have hcyc2 : (6 ∈ L ∨ 10 ∈ L ∨ 12 ∈ L) → (6 ∈ L ∧ 10 ∈ L ∧ 12 ∈ L) := by
    intro h
    rcases h with h6 | h10 | h12
    · have h12 : 12 ∈ L := hcl 6 h6
      have h10 : 10 ∈ L := hcl 12 h12
      exact ⟨h6, h10, h12⟩
    · have h6 : 6 ∈ L := hcl 10 h10
      have h12 : 12 ∈ L := hcl 6 h6
      exact ⟨h6, h10, h12⟩
    · have h10 : 10 ∈ L := hcl 12 h12
      have h6 : 6 ∈ L := hcl 10 h10
      exact ⟨h6, h10, h12⟩
  have hev6 : ∀ z, 0 < z ∧ z < 14 ∧ z % 2 = 0 → (z = 2 ∨ z = 4 ∨ z = 8) ∨ (z = 6 ∨ z = 10 ∨ z = 12) := by
    intro z hz; omega
  have hboth : (2 ∈ L ∧ 4 ∈ L ∧ 8 ∈ L) ∧ (6 ∈ L ∧ 10 ∈ L ∧ 12 ∈ L) := by
    by_cases hc1 : 2 ∈ L ∨ 4 ∈ L ∨ 8 ∈ L
    · have hall1 := hcyc1 hc1
      by_cases hc2 : 6 ∈ L ∨ 10 ∈ L ∨ 12 ∈ L
      · exact ⟨hall1, hcyc2 hc2⟩
      · exfalso
        have in1 : ∀ z, z ∈ L → 0 < z ∧ z < 14 ∧ z % 2 = 0 → (z = 2 ∨ z = 4 ∨ z = 8) := by
          intro z hzl hzb
          rcases hev6 z hzb with h | h
          · exact h
          · exfalso; rcases h with rfl | rfl | rfl
            · exact hc2 (Or.inl hzl)
            · exact hc2 (Or.inr (Or.inl hzl))
            · exact hc2 (Or.inr (Or.inr hzl))
        exact kill6 (four_in_three_pigeonhole
          (in1 a1 (by simp [L]) hb1) (in1 a2 (by simp [L]) hb2)
          (in1 a3 (by simp [L]) hb3) (in1 a4 (by simp [L]) hb4))
    · exfalso
      have in2 : ∀ z, z ∈ L → 0 < z ∧ z < 14 ∧ z % 2 = 0 → (z = 6 ∨ z = 10 ∨ z = 12) := by
        intro z hzl hzb
        rcases hev6 z hzb with h | h
        · exfalso; rcases h with rfl | rfl | rfl
          · exact hc1 (Or.inl hzl)
          · exact hc1 (Or.inr (Or.inl hzl))
          · exact hc1 (Or.inr (Or.inr hzl))
        · exact h
      exact kill6 (four_in_three_pigeonhole
        (in2 a1 (by simp [L]) hb1) (in2 a2 (by simp [L]) hb2)
        (in2 a3 (by simp [L]) hb3) (in2 a4 (by simp [L]) hb4))
  rcases hboth with ⟨⟨m2, m4, m8⟩, ⟨m6, m10, _⟩⟩
  simp [L] at m2 m4 m8 m6 m10
  rcases five_in_four_pigeonhole m2 m4 m8 m6 m10 with h | h | h | h | h | h | h | h | h | h <;> omega

theorem mod4_2_m4_all_no_noncoset4_isolated_d5
    (m s1 s2 s3 s4 : Nat)
    (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m)
    (hdist : distinct5 m s1 s2 s3 s4)
    (hlt : allLt5 (2 * m) m s1 s2 s3 s4)
    (hpos : 0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4)
    (hev : s1 % 2 = 0 ∧ s2 % 2 = 0 ∧ s3 % 2 = 0 ∧ s4 % 2 = 0)
    (hnc : ¬ HasCosetFourDivisorGe3 (2 * m) [m, s1, s2, s3, s4]) :
    ∀ u < 2 * m, isDeg5Vertex (2 * m) [m, s1, s2, s3, s4] u →
      ∃ s ∈ [m, s1, s2, s3, s4], isDeg5Vertex (2 * m) [m, s1, s2, s3, s4] (modMate (2 * m) s u) := by
  intro u _hu hu5
  apply Classical.byContradiction; intro hno
  have hiso : ∀ s ∈ [m, s1, s2, s3, s4], ¬ isDeg5Vertex (2 * m) [m, s1, s2, s3, s4] (modMate (2 * m) s u) :=
    fun s hs hd5 => hno ⟨s, hs, hd5⟩
  rcases mod4_2_isolated_d5_master_classification m m s1 s2 s3 s4 u hm_odd hm5 hdist hlt hm_odd hu5 hiso with
    hcos | hm7 | ⟨_, _, _, _, _, hzero_mem⟩
  · exact hnc hcos
  · subst hm7
    have hs_lt : ∀ s ∈ ([7, s1, s2, s3, s4] : List Nat), s < 14 := by
      intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
      omega; exact hlt.2.1; exact hlt.2.2.1; exact hlt.2.2.2.1; exact hlt.2.2.2.2
    have hsh := isolated_d5_implies_shifted_doubling_closed_any_n 14 [7, s1, s2, s3, s4] u hs_lt hu5 hiso
    let a1 := shiftSub2u 14 s1 u
    let a2 := shiftSub2u 14 s2 u
    let a3 := shiftSub2u 14 s3 u
    let a4 := shiftSub2u 14 s4 u
    have hpeq : ∀ s, s < 14 → (shiftSub2u 14 s u) % 2 = s % 2 := by
      intro s hsl; unfold shiftSub2u; omega
    rcases hdist with ⟨_, _, _, _, h12, h13, h14, h23, h24, h34⟩
    have d12 : a1 ≠ a2 := fun e => h12 (shiftSub2u_inj 14 s1 s2 u hlt.2.1 hlt.2.2.1 (by omega) e)
    have d13 : a1 ≠ a3 := fun e => h13 (shiftSub2u_inj 14 s1 s3 u hlt.2.1 hlt.2.2.2.1 (by omega) e)
    have d14 : a1 ≠ a4 := fun e => h14 (shiftSub2u_inj 14 s1 s4 u hlt.2.1 hlt.2.2.2.2 (by omega) e)
    have d23 : a2 ≠ a3 := fun e => h23 (shiftSub2u_inj 14 s2 s3 u hlt.2.2.1 hlt.2.2.2.1 (by omega) e)
    have d24 : a2 ≠ a4 := fun e => h24 (shiftSub2u_inj 14 s2 s4 u hlt.2.2.1 hlt.2.2.2.2 (by omega) e)
    have d34 : a3 ≠ a4 := fun e => h34 (shiftSub2u_inj 14 s3 s4 u hlt.2.2.2.1 hlt.2.2.2.2 (by omega) e)
    have hcl_ev : ∀ y, y ∈ [a1, a2, a3, a4] → ((2 * y) % 14) ∈ [a1, a2, a3, a4] := by
      intro y hy
      have hs_mem : ∃ s ∈ ([7, s1, s2, s3, s4] : List Nat), y = shiftSub2u 14 s u := by
        simp at hy; rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨s1, by simp, rfl⟩
        · exact ⟨s2, by simp, rfl⟩
        · exact ⟨s3, by simp, rfl⟩
        · exact ⟨s4, by simp, rfl⟩
      rcases hs_mem with ⟨s, hs, rfl⟩
      rcases (hsh s hs).2.2 with ⟨s', hs', h2eq⟩
      rw [h2eq]
      have h2ev : ((2 * shiftSub2u 14 s u) % 14) % 2 = 0 := by omega
      rw [h2eq] at h2ev
      simp at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl
      · have h7odd := hpeq 7 (by omega); omega
      · simp [a1]
      · simp [a2]
      · simp [a3]
      · simp [a4]
    exact no_four_even_doubling_closed_mod14 a1 a2 a3 a4
      ⟨d12, d13, d14, d23, d24, d34⟩
      ⟨(hsh s1 (by simp)).1, (hsh s1 (by simp)).2.1, (hpeq s1 hlt.2.1).trans hev.1⟩
      ⟨(hsh s2 (by simp)).1, (hsh s2 (by simp)).2.1, (hpeq s2 hlt.2.2.1).trans hev.2.1⟩
      ⟨(hsh s3 (by simp)).1, (hsh s3 (by simp)).2.1, (hpeq s3 hlt.2.2.2.1).trans hev.2.2.1⟩
      ⟨(hsh s4 (by simp)).1, (hsh s4 (by simp)).2.1, (hpeq s4 hlt.2.2.2.2).trans hev.2.2.2⟩
      hcl_ev
  · have hmm : (m + m) % (2 * m) = 0 := by
      rw [show m + m = 2 * m by omega, Nat.mod_self]
    rw [hmm] at hzero_mem
    simp at hzero_mem
    omega

private def w24_v1 : Nat → Nat
  | 1 => 3
  | 2 => 14
  | 3 => 1
  | 4 => 12
  | 5 => 11
  | 6 => 10
  | 7 => 9
  | 8 => 10
  | 9 => 7
  | 10 => 6
  | 11 => 5
  | 12 => 4
  | 13 => 3
  | 14 => 2
  | 15 => 1
  | 16 => 2
  | 17 => 1
  | 18 => 6
  | 19 => 5
  | 20 => 4
  | 21 => 3
  | 22 => 2
  | 23 => 1
  | _ => 0

private def w24_v2 : Nat → Nat
  | 1 => 15
  | 2 => 16
  | 3 => 13
  | 4 => 14
  | 5 => 13
  | 6 => 12
  | 7 => 11
  | 8 => 16
  | 9 => 15
  | 10 => 8
  | 11 => 7
  | 12 => 6
  | 13 => 5
  | 14 => 4
  | 15 => 3
  | 16 => 8
  | 17 => 8
  | 18 => 7
  | 19 => 9
  | 20 => 5
  | 21 => 4
  | 22 => 6
  | 23 => 2
  | _ => 0

private def w24_v3 : Nat → Nat
  | 1 => 17
  | 2 => 22
  | 3 => 15
  | 4 => 20
  | 5 => 19
  | 6 => 18
  | 7 => 18
  | 8 => 17
  | 9 => 16
  | 10 => 14
  | 11 => 14
  | 12 => 13
  | 13 => 12
  | 14 => 10
  | 15 => 9
  | 16 => 9
  | 17 => 11
  | 18 => 10
  | 19 => 21
  | 20 => 8
  | 21 => 7
  | 22 => 18
  | 23 => 17
  | _ => 0

private def w24_v4 : Nat → Nat
  | 1 => 23
  | 2 => 23
  | 3 => 21
  | 4 => 21
  | 5 => 20
  | 6 => 22
  | 7 => 21
  | 8 => 20
  | 9 => 19
  | 10 => 18
  | 11 => 17
  | 12 => 16
  | 13 => 15
  | 14 => 11
  | 15 => 13
  | 16 => 12
  | 17 => 23
  | 18 => 22
  | 19 => 23
  | 20 => 22
  | 21 => 19
  | 22 => 20
  | 23 => 19
  | _ => 0

private def H_wit24 (u v : Nat) : Prop :=
  1 ≤ u ∧ u < 24 ∧ (v = w24_v1 u ∨ v = w24_v2 u ∨ v = w24_v3 u ∨ v = w24_v4 u)

private theorem u_cases_24 (u : Nat) (h1 : 1 ≤ u) (h2 : u < 24) : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 ∨ u = 21 ∨ u = 22 ∨ u = 23 := by omega

theorem div4_n24_sporadic_isolated_d5_has_four_regular :
    HasFourRegularWitness 24 [0, 1, 4, 16, 18] := by
  refine ⟨fun u => 1 ≤ u ∧ u < 24, H_wit24, ⟨1, by omega, by omega⟩, fun _ hu => hu.2, ?_, ?_, ?_⟩
  · intro u v ⟨hu1, hu2, hv_or⟩
    rcases u_cases_24 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (rcases hv_or with rfl | rfl | rfl | rfl <;> simp [CayleyPlusAdj, w24_v1, w24_v2, w24_v3, w24_v4])
  · intro u v ⟨hu1, hu2, hv_or⟩
    rcases u_cases_24 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (rcases hv_or with rfl | rfl | rfl | rfl <;> simp [H_wit24, w24_v1, w24_v2, w24_v3, w24_v4])
  · intro u ⟨hu1, hu2⟩
    refine ⟨w24_v1 u, w24_v2 u, w24_v3 u, w24_v4 u, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hu1, hu2, Or.inl rfl⟩,
      ⟨hu1, hu2, Or.inr (Or.inl rfl)⟩,
      ⟨hu1, hu2, Or.inr (Or.inr (Or.inl rfl))⟩,
      ⟨hu1, hu2, Or.inr (Or.inr (Or.inr rfl))⟩,
      fun _ hw => hw.2.2⟩
    all_goals (rcases u_cases_24 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w24_v1, w24_v2, w24_v3, w24_v4])

private def w28_v1 : Nat → Nat
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 6
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 1
  | 10 => 14
  | 11 => 13
  | 12 => 16
  | 13 => 11
  | 14 => 10
  | 15 => 9
  | 16 => 8
  | 17 => 7
  | 18 => 6
  | 19 => 5
  | 20 => 4
  | 21 => 3
  | 22 => 2
  | 23 => 1
  | 24 => 4
  | 25 => 4
  | 26 => 2
  | 27 => 1
  | _ => 0

private def w28_v2 : Nat → Nat
  | 1 => 9
  | 2 => 8
  | 3 => 7
  | 4 => 20
  | 5 => 19
  | 6 => 4
  | 7 => 3
  | 8 => 16
  | 9 => 15
  | 10 => 18
  | 11 => 18
  | 12 => 17
  | 13 => 15
  | 14 => 15
  | 15 => 13
  | 16 => 12
  | 17 => 12
  | 18 => 10
  | 19 => 9
  | 20 => 8
  | 21 => 7
  | 22 => 6
  | 23 => 5
  | 24 => 5
  | 25 => 11
  | 26 => 3
  | 27 => 9
  | _ => 0

private def w28_v3 : Nat → Nat
  | 1 => 23
  | 2 => 22
  | 3 => 21
  | 4 => 24
  | 5 => 23
  | 6 => 18
  | 7 => 17
  | 8 => 20
  | 9 => 19
  | 10 => 19
  | 11 => 25
  | 12 => 24
  | 13 => 23
  | 14 => 22
  | 15 => 14
  | 16 => 20
  | 17 => 19
  | 18 => 11
  | 19 => 10
  | 20 => 16
  | 21 => 8
  | 22 => 14
  | 23 => 13
  | 24 => 12
  | 25 => 13
  | 26 => 10
  | 27 => 11
  | _ => 0

private def w28_v4 : Nat → Nat
  | 1 => 27
  | 2 => 26
  | 3 => 26
  | 4 => 25
  | 5 => 24
  | 6 => 22
  | 7 => 21
  | 8 => 21
  | 9 => 27
  | 10 => 26
  | 11 => 27
  | 12 => 26
  | 13 => 25
  | 14 => 24
  | 15 => 23
  | 16 => 22
  | 17 => 21
  | 18 => 20
  | 19 => 17
  | 20 => 18
  | 21 => 17
  | 22 => 16
  | 23 => 15
  | 24 => 14
  | 25 => 27
  | 26 => 12
  | 27 => 25
  | _ => 0

private def H_wit28 (u v : Nat) : Prop :=
  1 ≤ u ∧ u < 28 ∧ (v = w28_v1 u ∨ v = w28_v2 u ∨ v = w28_v3 u ∨ v = w28_v4 u)

private theorem u_cases_28 (u : Nat) (h1 : 1 ≤ u) (h2 : u < 28) : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 ∨ u = 21 ∨ u = 22 ∨ u = 23 ∨ u = 24 ∨ u = 25 ∨ u = 26 ∨ u = 27 := by omega

theorem div4_n28_sporadic_isolated_d5_has_four_regular :
    HasFourRegularWitness 28 [0, 1, 8, 10, 24] := by
  refine ⟨fun u => 1 ≤ u ∧ u < 28, H_wit28, ⟨1, by omega, by omega⟩, fun _ hu => hu.2, ?_, ?_, ?_⟩
  · intro u v ⟨hu1, hu2, hv_or⟩
    rcases u_cases_28 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (rcases hv_or with rfl | rfl | rfl | rfl <;> simp [CayleyPlusAdj, w28_v1, w28_v2, w28_v3, w28_v4])
  · intro u v ⟨hu1, hu2, hv_or⟩
    rcases u_cases_28 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (rcases hv_or with rfl | rfl | rfl | rfl <;> simp [H_wit28, w28_v1, w28_v2, w28_v3, w28_v4])
  · intro u ⟨hu1, hu2⟩
    refine ⟨w28_v1 u, w28_v2 u, w28_v3 u, w28_v4 u, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hu1, hu2, Or.inl rfl⟩,
      ⟨hu1, hu2, Or.inr (Or.inl rfl)⟩,
      ⟨hu1, hu2, Or.inr (Or.inr (Or.inl rfl))⟩,
      ⟨hu1, hu2, Or.inr (Or.inr (Or.inr rfl))⟩,
      fun _ hw => hw.2.2⟩
    all_goals (rcases u_cases_28 u hu1 hu2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w28_v1, w28_v2, w28_v3, w28_v4])

end CayleySumTurn9BarrierAndKneserBridge

#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_involutive_mate_iff_four_layer_walks
#print axioms CayleySumTurn9BarrierAndKneserBridge.polychromatic_disjoint_walks_has_four_regular
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_mate_strip_even_cycles
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_four_layer_walks_iff_defect_anchored_mate
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_zero_defects_has_four_regular
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_single_polychromatic_walk_two_defects_has_four_regular
#print axioms CayleySumTurn9BarrierAndKneserBridge.double_even_subgraph_lift
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_four_layer_tutte_barrier_inequality
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_singleton_diffset_subset_U_or_D4
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_singleton_sumset_upper_bound
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_general_diffset_subset
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_general_sumset_upper_bound
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_master_kneser_cut_inequality
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_m3_aperiodic_no_singleton_barrier
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_barrier_periodic_stabilizer_upper_bound
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_tutte_barrier_one_has_unit_cut_branch
#print axioms CayleySumTurn9BarrierAndKneserBridge.d5_kneser_violated_barrier_refutes_four_layer_walks
#print axioms CayleySumTurn9BarrierAndKneserBridge.isolated_d5_implies_shifted_doubling_closed_any_n
#print axioms CayleySumTurn9BarrierAndKneserBridge.div4_isolated_d5_classification
#print axioms CayleySumTurn9BarrierAndKneserBridge.div4_ge32_no_noncoset4_isolated_d5
#print axioms CayleySumTurn9BarrierAndKneserBridge.mod4_2_isolated_d5_master_classification
#print axioms CayleySumTurn9BarrierAndKneserBridge.mod4_2_m2_ge18_no_noncoset4_isolated_d5
#print axioms CayleySumTurn9BarrierAndKneserBridge.mod4_2_m4_all_no_noncoset4_isolated_d5
#print axioms CayleySumTurn9BarrierAndKneserBridge.div4_n24_sporadic_isolated_d5_has_four_regular
#print axioms CayleySumTurn9BarrierAndKneserBridge.div4_n28_sporadic_isolated_d5_has_four_regular
