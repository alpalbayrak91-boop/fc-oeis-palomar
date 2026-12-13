/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

CayleySum4DivNUpperBoundCarbon.lean
AlpLab KONU-4 — Universal 4 | n Structural Upper-Bound Reduction, Coset-4 Obstruction,
Even-Dilation Parity-Shift Lifts, and Complete Infinite Survivor Family Closure (n = 4k > 64)
Candidate: OEIS-70136-BAE92E-1 (Offset: 5,1)
-/
module

@[expose] public section

namespace CayleySum4DivNUpperBoundCarbon

/-- Simple undirected adjacency in the Cayley sum graph `Cay+(Z_n, S)`:
    vertices `u, v < n` with `u ≠ v` and `(u + v) % n ∈ S`. -/
def CayleyPlusAdj (n : Nat) (S : List Nat) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ u ≠ v ∧ ((u + v) % n) ∈ S

/-- A nonempty simple 4-regular subgraph witness `(P, H)` inside `Cay+(Z_n, S)`. -/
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

/-- Modular sum partner `v < n` solving `(u + v) % n = s` when `u < n` and `s < n`. -/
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

/-! ### 1. Universal Arithmetic Reduction of `c+(4k) <= 8k - 1` to `|S| = 5` -/

theorem card_le4_and_odd_le3_edge_upper_bound
    (k ke ko : Nat) (hk : 1 ≤ k) (hsum : ke + ko ≤ 4) (hko : ko ≤ 3) :
    ke * (2 * k - 1) + ko * (2 * k) ≤ 8 * k - 1 := by
  have h1 : ke * (2 * k - 1) = ke * (2 * k) - ke * 1 := Nat.mul_sub_left_distrib ke (2 * k) 1
  have h2 : ke ≤ ke * (2 * k) := by
    have := Nat.mul_le_mul_left ke (show 1 ≤ 2 * k by omega)
    omega
  have h3 : (ke + ko) * (2 * k) ≤ 4 * (2 * k) := Nat.mul_le_mul_right (2 * k) hsum
  have h4 : ke * (2 * k) + ko * (2 * k) = (ke + ko) * (2 * k) :=
    (Nat.add_mul ke ko (2 * k)).symm
  by_cases hke : ke = 0
  · subst hke
    have hko3 : ko * (2 * k) ≤ 3 * (2 * k) := Nat.mul_le_mul_right (2 * k) hko
    omega
  · omega

theorem card_ge5_strictly_exceeds_8k_minus_1
    (k ke ko : Nat) (hk : 3 ≤ k) (hsum : 5 ≤ ke + ko) :
    8 * k - 1 < ke * (2 * k - 1) + ko * (2 * k) := by
  have h1 : ko * (2 * k - 1) ≤ ko * (2 * k) := Nat.mul_le_mul_left ko (by omega)
  have h2 : 5 * (2 * k - 1) ≤ (ke + ko) * (2 * k - 1) :=
    Nat.mul_le_mul_right (2 * k - 1) hsum
  have h3 : (ke + ko) * (2 * k - 1) = ke * (2 * k - 1) + ko * (2 * k - 1) :=
    Nat.add_mul ke ko (2 * k - 1)
  omega

theorem unique_self_loop_generator
    (n u s1 s2 : Nat) (hu : u < n) (hs1 : s1 < n) (hs2 : s2 < n)
    (h1 : modMate n s1 u = u) (h2 : modMate n s2 u = u) :
    s1 = s2 := by
  unfold modMate at h1 h2
  split at h1 <;> split at h2 <;> omega

/-! ### 2. Universal Subgroup-Coset 4-Generator Obstruction (`d | n`, `d >= 2`) -/

private theorem mod_of_mul_mod (d q x : Nat) (_hd : 0 < d) :
    (x % (d * q)) % d = x % d := by
  have hdiv : d ∣ d * q := ⟨q, rfl⟩
  exact Nat.mod_mod_of_dvd x hdiv

theorem modMate_residue_mod_divisor
    (d q s u : Nat) (hd : 0 < d) (_hq : 0 < q)
    (hu : u < d * q) (hs : s < d * q) :
    (modMate (d * q) s u) % d = (s % d + d - u % d) % d := by
  have hsum : (u + modMate (d * q) s u) % (d * q) = s := modMate_sum (d * q) s u hu hs
  have hmod : ((u + modMate (d * q) s u) % (d * q)) % d = s % d := by rw [hsum]
  rw [mod_of_mul_mod d q (u + modMate (d * q) s u) hd] at hmod
  have hu_lt : u % d < d := Nat.mod_lt u hd
  have hm_lt : (modMate (d * q) s u) % d < d := Nat.mod_lt _ hd
  have hs_lt : s % d < d := Nat.mod_lt s hd
  have hadd : (u + modMate (d * q) s u) % d = (u % d + (modMate (d * q) s u) % d) % d :=
    Nat.add_mod u (modMate (d * q) s u) d
  rw [hadd] at hmod
  by_cases hwrap : u % d + (modMate (d * q) s u) % d < d
  · rw [Nat.mod_eq_of_lt hwrap] at hmod
    have htarget : s % d + d - u % d = (modMate (d * q) s u) % d + d := by omega
    rw [htarget, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  · have hge : u % d + (modMate (d * q) s u) % d ≥ d := by omega
    have hsub : u % d + (modMate (d * q) s u) % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hmod
    have htarget : s % d + d - u % d = (modMate (d * q) s u) % d := by omega
    rw [htarget, Nat.mod_eq_of_lt hm_lt]

/-- **Universal Coset-4 Obstruction Theorem** (zero `decide`):
    For any `n = d * q` (`d >= 2`, `q >= 1`), any residue `gamma < d`, and any coset residue
    `r < d` avoiding self-pairing (`(2 * r) % d ≠ gamma`), any 4 pairwise distinct elements
    `s1, s2, s3, s4 ∈ S` in residue class `gamma (mod d)` induce an explicit bipartite
    4-regular subgraph on the two disjoint cosets `C_r ∪ C_{(gamma + d - r) % d}`. -/
theorem coset_four_same_residue_has_four_regular
    (d q gamma r : Nat) (S : List Nat)
    (s1 s2 s3 s4 : Nat)
    (_hd : 2 ≤ d) (hq : 1 ≤ q)
    (hgamma : gamma < d) (hr : r < d)
    (hdisj : (2 * r) % d ≠ gamma)
    (hs1 : s1 < d * q) (hs2 : s2 < d * q) (hs3 : s3 < d * q) (hs4 : s4 < d * q)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd34 : s3 ≠ s4)
    (hr1 : s1 % d = gamma) (hr2 : s2 % d = gamma) (hr3 : s3 % d = gamma) (hr4 : s4 % d = gamma)
    (hm1 : s1 ∈ S) (hm2 : s2 ∈ S) (hm3 : s3 ∈ S) (hm4 : s4 ∈ S) :
    HasFourRegularWitness (d * q) S := by
  let r' := (gamma + d - r) % d
  have hrr'_ne : r ≠ r' := by
    by_cases hle : r ≤ gamma
    · have hr'_eq : r' = gamma - r := by
        dsimp [r']
        have h1 : gamma + d - r = (gamma - r) + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      intro heq
      have h2r : 2 * r = gamma := by omega
      rw [h2r, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
    · have hr'_eq : r' = gamma + d - r := by
        dsimp [r']
        exact Nat.mod_eq_of_lt (by omega)
      intro heq
      have h2r : 2 * r = gamma + d := by omega
      rw [h2r, Nat.add_mod_right, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
  have hflip_r : (gamma + d - r') % d = r := by
    by_cases hle : r ≤ gamma
    · have hr'_eq : r' = gamma - r := by
        dsimp [r']
        have h1 : gamma + d - r = (gamma - r) + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr'_eq]
      have h2 : gamma + d - (gamma - r) = r + d := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have hr'_eq : r' = gamma + d - r := by
        dsimp [r']
        exact Nat.mod_eq_of_lt (by omega)
      rw [hr'_eq]
      have h2 : gamma + d - (gamma + d - r) = r := by omega
      rw [h2, Nat.mod_eq_of_lt hr]
  let n := d * q
  let P : Nat → Prop := fun u => u < n ∧ (u % d = r ∨ u % d = r')
  let H : Nat → Nat → Prop := fun u v =>
    P u ∧ P v ∧
    ((u + v) % n = s1 ∨ (u + v) % n = s2 ∨ (u + v) % n = s3 ∨ (u + v) % n = s4)
  have hP_r : P r := by
    refine ⟨?_, Or.inl (Nat.mod_eq_of_lt hr)⟩
    have : d * 1 ≤ d * q := Nat.mul_le_mul_left d hq
    omega
  refine ⟨P, H, ⟨r, hP_r⟩, (fun _ hu => hu.1), ?_, ?_, ?_⟩
  · intro u v ⟨hPu, hPv, hsum⟩
    refine ⟨hPu, hPv, hPu.1, hPv.1, ?_, ?_⟩
    · intro rfl
      have hmate_eq : ∀ s < n, s % d = gamma → (u + u) % n = s → False := by
        intro s hsn hsd huu
        have hw : u = modMate n s u := (eq_modMate_iff n s u u hPu.1 hPu.1 hsn).mp huu
        have hres := modMate_residue_mod_divisor d q s u (by omega) (by omega) hPu.1 hsn
        rw [← hw, hsd] at hres
        rcases hPu.2 with hur | hur'
        · rw [hur] at hres; exact hrr'_ne hres
        · rw [hur', hflip_r] at hres; exact hrr'_ne hres.symm
      rcases hsum with h1 | h2 | h3 | h4
      · exact hmate_eq s1 hs1 hr1 h1
      · exact hmate_eq s2 hs2 hr2 h2
      · exact hmate_eq s3 hs3 hr3 h3
      · exact hmate_eq s4 hs4 hr4 h4
    · rcases hsum with h1 | h2 | h3 | h4
      · rw [h1]; exact hm1
      · rw [h2]; exact hm2
      · rw [h3]; exact hm3
      · rw [h4]; exact hm4
  · intro u v ⟨hPu, hPv, hsum⟩
    rw [Nat.add_comm u v] at hsum
    exact ⟨hPv, hPu, hsum⟩
  · intro u hPu
    let v1 := modMate n s1 u
    let v2 := modMate n s2 u
    let v3 := modMate n s3 u
    let v4 := modMate n s4 u
    have hPv_of : ∀ s < n, s % d = gamma → P (modMate n s u) := by
      intro s hsn hsd
      refine ⟨modMate_lt n s u hPu.1 hsn, ?_⟩
      have hres := modMate_residue_mod_divisor d q s u (by omega) (by omega) hPu.1 hsn
      rw [hsd] at hres
      rcases hPu.2 with hur | hur'
      · rw [hur] at hres; exact Or.inr hres
      · rw [hur', hflip_r] at hres; exact Or.inl hres
    refine ⟨v1, v2, v3, v4,
      modMate_ne_of_ne n s1 s2 u hPu.1 hs1 hs2 hd12,
      modMate_ne_of_ne n s1 s3 u hPu.1 hs1 hs3 hd13,
      modMate_ne_of_ne n s1 s4 u hPu.1 hs1 hs4 hd14,
      modMate_ne_of_ne n s2 s3 u hPu.1 hs2 hs3 hd23,
      modMate_ne_of_ne n s2 s4 u hPu.1 hs2 hs4 hd24,
      modMate_ne_of_ne n s3 s4 u hPu.1 hs3 hs4 hd34,
      ⟨hPu, hPv_of s1 hs1 hr1, Or.inl (modMate_sum n s1 u hPu.1 hs1)⟩,
      ⟨hPu, hPv_of s2 hs2 hr2, Or.inr (Or.inl (modMate_sum n s2 u hPu.1 hs2))⟩,
      ⟨hPu, hPv_of s3 hs3 hr3, Or.inr (Or.inr (Or.inl (modMate_sum n s3 u hPu.1 hs3)))⟩,
      ⟨hPu, hPv_of s4 hs4 hr4, Or.inr (Or.inr (Or.inr (modMate_sum n s4 u hPu.1 hs4)))⟩,
      ?_⟩
    intro w ⟨_, hPw, hsum⟩
    rcases hsum with h1 | h2 | h3 | h4
    · exact Or.inl ((eq_modMate_iff n s1 u w hPu.1 hPw.1 hs1).mp h1)
    · exact Or.inr (Or.inl ((eq_modMate_iff n s2 u w hPu.1 hPw.1 hs2).mp h2))
    · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s3 u w hPu.1 hPw.1 hs3).mp h3)))
    · exact Or.inr (Or.inr (Or.inr ((eq_modMate_iff n s4 u w hPu.1 hPw.1 hs4).mp h4)))

/-- Specialization `d = 4, gamma = 0, r = 1`: Any 4 generators `== 0 (mod 4)` in `Z_{4k}` (`k >= 1`)
    induce an exact 4-regular subgraph on `V_odd = C_1 ∪ C_3`. -/
theorem four_mod4_zero_generators_has_four_regular
    (k : Nat) (S : List Nat) (s1 s2 s3 s4 : Nat) (hk : 1 ≤ k)
    (hs1 : s1 < 4 * k) (hs2 : s2 < 4 * k) (hs3 : s3 < 4 * k) (hs4 : s4 < 4 * k)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd34 : s3 ≠ s4)
    (hr1 : s1 % 4 = 0) (hr2 : s2 % 4 = 0) (hr3 : s3 % 4 = 0) (hr4 : s4 % 4 = 0)
    (hm1 : s1 ∈ S) (hm2 : s2 ∈ S) (hm3 : s3 ∈ S) (hm4 : s4 ∈ S) :
    HasFourRegularWitness (4 * k) S :=
  coset_four_same_residue_has_four_regular 4 k 0 1 S s1 s2 s3 s4
    (by omega) hk (by omega) (by omega) (by omega)
    hs1 hs2 hs3 hs4 hd12 hd13 hd14 hd23 hd24 hd34 hr1 hr2 hr3 hr4 hm1 hm2 hm3 hm4

/-- Specialization `d = 4, gamma = 2, r = 0`: Any 4 generators `== 2 (mod 4)` in `Z_{4k}` (`k >= 1`)
    induce an exact 4-regular subgraph on `V_even = C_0 ∪ C_2`. -/
theorem four_mod4_two_generators_has_four_regular
    (k : Nat) (S : List Nat) (s1 s2 s3 s4 : Nat) (hk : 1 ≤ k)
    (hs1 : s1 < 4 * k) (hs2 : s2 < 4 * k) (hs3 : s3 < 4 * k) (hs4 : s4 < 4 * k)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd34 : s3 ≠ s4)
    (hr1 : s1 % 4 = 2) (hr2 : s2 % 4 = 2) (hr3 : s3 % 4 = 2) (hr4 : s4 % 4 = 2)
    (hm1 : s1 ∈ S) (hm2 : s2 ∈ S) (hm3 : s3 ∈ S) (hm4 : s4 ∈ S) :
    HasFourRegularWitness (4 * k) S :=
  coset_four_same_residue_has_four_regular 4 k 2 0 S s1 s2 s3 s4
    (by omega) hk (by omega) (by omega) (by omega)
    hs1 hs2 hs3 hs4 hd12 hd13 hd14 hd23 hd24 hd34 hr1 hr2 hr3 hr4 hm1 hm2 hm3 hm4

/-! ### 3. Universal Even-Dilation Doubling Lifts (`V_even` and Shifted `V_odd`) -/

private theorem two_mul_mod_two_mul (m x : Nat) :
    (2 * x) % (2 * m) = 2 * (x % m) :=
  Nat.mul_mod_mul_left 2 x m

private theorem mem_map_double_of_mem {T : List Nat} {x : Nat} (hx : x ∈ T) :
    (2 * x) ∈ T.map (fun t => 2 * t) :=
  List.mem_map.mpr ⟨x, hx, rfl⟩

/-- **Even-Coset Dilation Lift Theorem**:
    If `Cay+(Z_m, T)` has a 4-regular subgraph, then `Cay+(Z_{2m}, 2*T)` has an isomorphic
    4-regular subgraph supported on `V_even = {2u : u < m}`. -/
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
  · intro x ⟨hxe, hPx⟩
    have := hPlt (x / 2) hPx; omega
  · intro x y ⟨hxe, hye, hHxy⟩
    rcases hHsub (x / 2) (y / 2) hHxy with ⟨hPx, hPy, hxlt, hylt, hne, hmem⟩
    refine ⟨⟨hxe, hPx⟩, ⟨hye, hPy⟩, by omega, by omega, by omega, ?_⟩
    have hxy : x + y = 2 * (x / 2 + y / 2) := by omega
    rw [hxy, two_mul_mod_two_mul]
    exact mem_map_double_of_mem hmem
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

/-- **Odd-Coset Parity-Shift Dilation Lift Theorem**:
    If `Cay+(Z_m, (T - 1) mod m)` has a 4-regular subgraph (where shifting by `-1` flips
    every generator parity in `Z_m`), then `Cay+(Z_{2m}, 2*T)` has an isomorphic 4-regular
    subgraph supported on `V_odd = {2u + 1 : u < m}`. -/
theorem even_dilation_odd_coset_shift_lift
    (m : Nat) (T : List Nat) (hm : 1 ≤ m)
    (hTlt : ∀ t ∈ T, t < m)
    (hwit : HasFourRegularWitness m (T.map (fun t => (t + m - 1) % m))) :
    HasFourRegularWitness (2 * m) (T.map (fun t => 2 * t)) := by
  rcases hwit with ⟨P, H, ⟨u0, hu0⟩, hPlt, hHsub, hHsymm, hHdeg⟩
  let P2 : Nat → Prop := fun x => x % 2 = 1 ∧ P (x / 2)
  let H2 : Nat → Nat → Prop := fun x y => x % 2 = 1 ∧ y % 2 = 1 ∧ H (x / 2) (y / 2)
  have hP2_u0 : P2 (2 * u0 + 1) := by
    dsimp [P2]; refine ⟨by omega, ?_⟩
    simpa [show (2 * u0 + 1) / 2 = u0 by omega] using hu0
  refine ⟨P2, H2, ⟨2 * u0 + 1, hP2_u0⟩, ?_, ?_, ?_, ?_⟩
  · intro x ⟨hxo, hPx⟩
    have := hPlt (x / 2) hPx; omega
  · intro x y ⟨hxo, hyo, hHxy⟩
    rcases hHsub (x / 2) (y / 2) hHxy with ⟨hPx, hPy, hxlt, hylt, hne, hmem⟩
    refine ⟨⟨hxo, hPx⟩, ⟨hyo, hPy⟩, by omega, by omega, by omega, ?_⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨t, htT, ht_eq⟩
    have ht_lt : t < m := hTlt t htT
    have hxy : x + y = 2 * (x / 2 + y / 2 + 1) := by omega
    rw [hxy, two_mul_mod_two_mul]
    have ht_eq' : (x / 2 + y / 2) % m = (t + m - 1) % m := ht_eq.symm
    have hsum_mod : (x / 2 + y / 2 + 1) % m = t := by
      by_cases ht0 : t = 0
      · subst ht0
        rw [Nat.zero_add] at ht_eq'
        have hm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at ht_eq'
        rw [add_mod_eq_iff m (x / 2) (y / 2) (m - 1) hxlt hylt (by omega)] at ht_eq'
        rcases ht_eq' with h1 | h2
        · have h1' : x / 2 + y / 2 + 1 = m := by omega
          rw [h1', Nat.mod_self]
        · have h2' : x / 2 + y / 2 + 1 = 2 * m := by omega
          rw [h2', Nat.mul_mod_left]
      · have hm1 : (t + m - 1) % m = t - 1 := by
          have h1 : t + m - 1 = (t - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1] at ht_eq'
        rw [add_mod_eq_iff m (x / 2) (y / 2) (t - 1) hxlt hylt (by omega)] at ht_eq'
        rcases ht_eq' with h1 | h2
        · have h1' : x / 2 + y / 2 + 1 = t := by omega
          rw [h1', Nat.mod_eq_of_lt ht_lt]
        · have h2' : x / 2 + y / 2 + 1 = t + m := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
    rw [hsum_mod]
    exact mem_map_double_of_mem htT
  · intro x y ⟨hxo, hyo, hHxy⟩
    exact ⟨hyo, hxo, hHsymm (x / 2) (y / 2) hHxy⟩
  · intro x ⟨hxo, hPx⟩
    rcases hHdeg (x / 2) hPx with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34,
      hv1, hv2, hv3, hv4, huniq⟩
    refine ⟨2 * v1 + 1, 2 * v2 + 1, 2 * v3 + 1, 2 * v4 + 1,
      by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [H2]; refine ⟨hxo, by omega, ?_⟩; simpa [show (2 * v1 + 1) / 2 = v1 by omega] using hv1
    · dsimp [H2]; refine ⟨hxo, by omega, ?_⟩; simpa [show (2 * v2 + 1) / 2 = v2 by omega] using hv2
    · dsimp [H2]; refine ⟨hxo, by omega, ?_⟩; simpa [show (2 * v3 + 1) / 2 = v3 by omega] using hv3
    · dsimp [H2]; refine ⟨hxo, by omega, ?_⟩; simpa [show (2 * v4 + 1) / 2 = v4 by omega] using hv4
    · intro w ⟨_, hwo, hHxw⟩
      rcases huniq (w / 2) hHxw with h1 | h2 | h3 | h4
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

/-! ### 4. Master Involutive-Partner Deletion Lemma for 5-Element Generator Sets -/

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

theorem four_regular_of_involutive_mate
    (n s1 s2 s3 s4 s5 : Nat)
    (P : Nat → Prop) (mate : Nat → Option Nat)
    (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4) (hd15 : s1 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (hNonempty : ∃ u0, P u0)
    (hPlt : ∀ u, P u → u < n)
    (hSome : ∀ u w, P u → mate u = some w →
      P w ∧ w ≠ u ∧
      ((u + w) % n = s1 ∨ (u + w) % n = s2 ∨ (u + w) % n = s3 ∨
       (u + w) % n = s4 ∨ (u + w) % n = s5) ∧
      mate w = some u ∧
      (P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
      (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
      (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
      (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
      (P (modMate n s5 u) ∧ modMate n s5 u ≠ u))
    (hNone : ∀ u, P u → mate u = none →
      (¬ (P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
         (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
         (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
         (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
         (P (modMate n s5 u) ∧ modMate n s5 u ≠ u)) ∨
      ((P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
       ¬ (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
         (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
         (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
         (P (modMate n s5 u) ∧ modMate n s5 u ≠ u)) ∨
      ((P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
       (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
       ¬ (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
         (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
         (P (modMate n s5 u) ∧ modMate n s5 u ≠ u)) ∨
      ((P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
       (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
       (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
       ¬ (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
         (P (modMate n s5 u) ∧ modMate n s5 u ≠ u)) ∨
      ((P (modMate n s1 u) ∧ modMate n s1 u ≠ u) ∧
       (P (modMate n s2 u) ∧ modMate n s2 u ≠ u) ∧
       (P (modMate n s3 u) ∧ modMate n s3 u ≠ u) ∧
       (P (modMate n s4 u) ∧ modMate n s4 u ≠ u) ∧
       ¬ (P (modMate n s5 u) ∧ modMate n s5 u ≠ u))) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] := by
  let S := [s1, s2, s3, s4, s5]
  let H : Nat → Nat → Prop := fun u v =>
    P u ∧ P v ∧ v ≠ u ∧ ((u + v) % n ∈ S) ∧ mate u ≠ some v
  refine ⟨P, H, hNonempty, hPlt, ?_, ?_, ?_⟩
  · intro u v ⟨hPu, hPv, hne, hmem, _⟩
    exact ⟨hPu, hPv, hPlt u hPu, hPlt v hPv, hne.symm, hmem⟩
  · intro u v ⟨hPu, hPv, hne, hmem, hnotmate⟩
    refine ⟨hPv, hPu, hne.symm, ?_, ?_⟩
    · rw [Nat.add_comm v u]; exact hmem
    · intro hmv
      have hback := (hSome v u hPv hmv).2.2.2.1
      exact hnotmate hback
  · intro u hPu
    have hu : u < n := hPlt u hPu
    let m1 := modMate n s1 u
    let m2 := modMate n s2 u
    let m3 := modMate n s3 u
    let m4 := modMate n s4 u
    let m5 := modMate n s5 u
    have hm12 := modMate_ne_of_ne n s1 s2 u hu hs1 hs2 hd12
    have hm13 := modMate_ne_of_ne n s1 s3 u hu hs1 hs3 hd13
    have hm14 := modMate_ne_of_ne n s1 s4 u hu hs1 hs4 hd14
    have hm15 := modMate_ne_of_ne n s1 s5 u hu hs1 hs5 hd15
    have hm23 := modMate_ne_of_ne n s2 s3 u hu hs2 hs3 hd23
    have hm24 := modMate_ne_of_ne n s2 s4 u hu hs2 hs4 hd24
    have hm25 := modMate_ne_of_ne n s2 s5 u hu hs2 hs5 hd25
    have hm34 := modMate_ne_of_ne n s3 s4 u hu hs3 hs4 hd34
    have hm35 := modMate_ne_of_ne n s3 s5 u hu hs3 hs5 hd35
    have hm45 := modMate_ne_of_ne n s4 s5 u hu hs4 hs5 hd45
    have hiff : ∀ w, H u w ↔
        (w = m1 ∧ H u m1) ∨ (w = m2 ∧ H u m2) ∨ (w = m3 ∧ H u m3) ∨
        (w = m4 ∧ H u m4) ∨ (w = m5 ∧ H u m5) := by
      intro w
      constructor
      · intro hwH
        have hwlt : w < n := hPlt w hwH.2.1
        have hmem := hwH.2.2.2.1
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3 | h4 | h5
        · have rfl_w : w = m1 := (eq_modMate_iff n s1 u w hu hwlt hs1).mp h1
          subst rfl_w; exact Or.inl ⟨rfl, hwH⟩
        · have rfl_w : w = m2 := (eq_modMate_iff n s2 u w hu hwlt hs2).mp h2
          subst rfl_w; exact Or.inr (Or.inl ⟨rfl, hwH⟩)
        · have rfl_w : w = m3 := (eq_modMate_iff n s3 u w hu hwlt hs3).mp h3
          subst rfl_w; exact Or.inr (Or.inr (Or.inl ⟨rfl, hwH⟩))
        · have rfl_w : w = m4 := (eq_modMate_iff n s4 u w hu hwlt hs4).mp h4
          subst rfl_w; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hwH⟩)))
        · have rfl_w : w = m5 := (eq_modMate_iff n s5 u w hu hwlt hs5).mp h5
          subst rfl_w; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hwH⟩)))
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
    have hm1_sum : (u + m1) % n ∈ S := by
      simp only [S, List.mem_cons]; exact Or.inl (modMate_sum n s1 u hu hs1)
    have hm2_sum : (u + m2) % n ∈ S := by
      simp only [S, List.mem_cons]; exact Or.inr (Or.inl (modMate_sum n s2 u hu hs2))
    have hm3_sum : (u + m3) % n ∈ S := by
      simp only [S, List.mem_cons]; exact Or.inr (Or.inr (Or.inl (modMate_sum n s3 u hu hs3)))
    have hm4_sum : (u + m4) % n ∈ S := by
      simp only [S, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inl (modMate_sum n s4 u hu hs4))))
    have hm5_sum : (u + m5) % n ∈ S := by
      simp only [S, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (modMate_sum n s5 u hu hs5)))))
    cases hmu : mate u with
    | none =>
      have hN := hNone u hPu hmu
      have hEq1 : H u m1 ↔ (P m1 ∧ m1 ≠ u) := by
        dsimp [H]; rw [hmu]; constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro ⟨hp, hne⟩; exact ⟨hPu, hp, hne, hm1_sum, by simp⟩
      have hEq2 : H u m2 ↔ (P m2 ∧ m2 ≠ u) := by
        dsimp [H]; rw [hmu]; constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro ⟨hp, hne⟩; exact ⟨hPu, hp, hne, hm2_sum, by simp⟩
      have hEq3 : H u m3 ↔ (P m3 ∧ m3 ≠ u) := by
        dsimp [H]; rw [hmu]; constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro ⟨hp, hne⟩; exact ⟨hPu, hp, hne, hm3_sum, by simp⟩
      have hEq4 : H u m4 ↔ (P m4 ∧ m4 ≠ u) := by
        dsimp [H]; rw [hmu]; constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro ⟨hp, hne⟩; exact ⟨hPu, hp, hne, hm4_sum, by simp⟩
      have hEq5 : H u m5 ↔ (P m5 ∧ m5 ≠ u) := by
        dsimp [H]; rw [hmu]; constructor
        · intro h; exact ⟨h.2.1, h.2.2.1⟩
        · intro ⟨hp, hne⟩; exact ⟨hPu, hp, hne, hm5_sum, by simp⟩
      refine five_drop_one_witness hm12 hm13 hm14 hm15 hm23 hm24 hm25 hm34 hm35 hm45 hiff ?_
      rw [hEq1, hEq2, hEq3, hEq4, hEq5]
      exact hN
    | some w =>
      rcases hSome u w hPu hmu with
        ⟨hPw, _, hwsum, _, hv1, hv2, hv3, hv4, hv5⟩
      have hwlt : w < n := hPlt w hPw
      refine five_drop_one_witness hm12 hm13 hm14 hm15 hm23 hm24 hm25 hm34 hm35 hm45 hiff ?_
      rcases hwsum with hw1 | hw2 | hw3 | hw4 | hw5
      · have rfl_w : w = m1 := (eq_modMate_iff n s1 u w hu hwlt hs1).mp hw1
        subst rfl_w
        exact Or.inl ⟨fun h => h.2.2.2.2 hmu,
          ⟨hPu, hv2.1, hv2.2, hm2_sum, by rw [hmu]; intro h; exact hm12 (Option.some.inj h)⟩,
          ⟨hPu, hv3.1, hv3.2, hm3_sum, by rw [hmu]; intro h; exact hm13 (Option.some.inj h)⟩,
          ⟨hPu, hv4.1, hv4.2, hm4_sum, by rw [hmu]; intro h; exact hm14 (Option.some.inj h)⟩,
          ⟨hPu, hv5.1, hv5.2, hm5_sum, by rw [hmu]; intro h; exact hm15 (Option.some.inj h)⟩⟩
      · have rfl_w : w = m2 := (eq_modMate_iff n s2 u w hu hwlt hs2).mp hw2
        subst rfl_w
        exact Or.inr (Or.inl ⟨
          ⟨hPu, hv1.1, hv1.2, hm1_sum, by rw [hmu]; intro h; exact hm12.symm (Option.some.inj h)⟩,
          fun h => h.2.2.2.2 hmu,
          ⟨hPu, hv3.1, hv3.2, hm3_sum, by rw [hmu]; intro h; exact hm23 (Option.some.inj h)⟩,
          ⟨hPu, hv4.1, hv4.2, hm4_sum, by rw [hmu]; intro h; exact hm24 (Option.some.inj h)⟩,
          ⟨hPu, hv5.1, hv5.2, hm5_sum, by rw [hmu]; intro h; exact hm25 (Option.some.inj h)⟩⟩)
      · have rfl_w : w = m3 := (eq_modMate_iff n s3 u w hu hwlt hs3).mp hw3
        subst rfl_w
        exact Or.inr (Or.inr (Or.inl ⟨
          ⟨hPu, hv1.1, hv1.2, hm1_sum, by rw [hmu]; intro h; exact hm13.symm (Option.some.inj h)⟩,
          ⟨hPu, hv2.1, hv2.2, hm2_sum, by rw [hmu]; intro h; exact hm23.symm (Option.some.inj h)⟩,
          fun h => h.2.2.2.2 hmu,
          ⟨hPu, hv4.1, hv4.2, hm4_sum, by rw [hmu]; intro h; exact hm34 (Option.some.inj h)⟩,
          ⟨hPu, hv5.1, hv5.2, hm5_sum, by rw [hmu]; intro h; exact hm35 (Option.some.inj h)⟩⟩))
      · have rfl_w : w = m4 := (eq_modMate_iff n s4 u w hu hwlt hs4).mp hw4
        subst rfl_w
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨
          ⟨hPu, hv1.1, hv1.2, hm1_sum, by rw [hmu]; intro h; exact hm14.symm (Option.some.inj h)⟩,
          ⟨hPu, hv2.1, hv2.2, hm2_sum, by rw [hmu]; intro h; exact hm24.symm (Option.some.inj h)⟩,
          ⟨hPu, hv3.1, hv3.2, hm3_sum, by rw [hmu]; intro h; exact hm34.symm (Option.some.inj h)⟩,
          fun h => h.2.2.2.2 hmu,
          ⟨hPu, hv5.1, hv5.2, hm5_sum, by rw [hmu]; intro h; exact hm45 (Option.some.inj h)⟩⟩)))
      · have rfl_w : w = m5 := (eq_modMate_iff n s5 u w hu hwlt hs5).mp hw5
        subst rfl_w
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨
          ⟨hPu, hv1.1, hv1.2, hm1_sum, by rw [hmu]; intro h; exact hm15.symm (Option.some.inj h)⟩,
          ⟨hPu, hv2.1, hv2.2, hm2_sum, by rw [hmu]; intro h; exact hm25.symm (Option.some.inj h)⟩,
          ⟨hPu, hv3.1, hv3.2, hm3_sum, by rw [hmu]; intro h; exact hm35.symm (Option.some.inj h)⟩,
          ⟨hPu, hv4.1, hv4.2, hm4_sum, by rw [hmu]; intro h; exact hm45.symm (Option.some.inj h)⟩,
          fun h => h.2.2.2.2 hmu⟩)))

/-! ### 5. Universal Spanning 4-Factor for Antipodal Even Pair + Any 3 Odd Generators -/

def antipodalMate (k : Nat) (u : Nat) : Option Nat :=
  if u = 0 ∨ u = k ∨ u = 2 * k ∨ u = 3 * k then none
  else some (4 * k - u)

/-- **Universal Antipodal Even-Pair Theorem** (zero `decide`, all `k >= 2`):
    In `Z_{4k}`, `S = [0, 2k, o1, o2, o3]` (for ANY 3 distinct odd generators `o1, o2, o3 < 4k`)
    has an explicit spanning 4-regular subgraph obtained by deleting `M_0` outside `{0, k, 2k, 3k}`. -/
theorem antipodal_even_pair_three_odds_has_four_regular
    (k o1 o2 o3 : Nat) (hk : 2 ≤ k)
    (ho1 : o1 < 4 * k) (ho2 : o2 < 4 * k) (ho3 : o3 < 4 * k)
    (hodd1 : o1 % 2 = 1) (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k) [0, 2 * k, o1, o2, o3] := by
  refine four_regular_of_involutive_mate (4 * k) 0 (2 * k) o1 o2 o3
    (fun u => u < 4 * k) (antipodalMate k)
    (by omega) (by omega) ho1 ho2 ho3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hd12 hd13 hd23
    ⟨0, by omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    unfold antipodalMate at hmu
    split at hmu
    · contradiction
    · have hw : w = 4 * k - u := (Option.some.inj hmu).symm
      subst hw
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · left; have : u + (4 * k - u) = 4 * k := by omega
        rw [this, Nat.mod_self]
      · unfold antipodalMate
        split
        · rename_i hp; rcases hp with h | h | h | h <;> omega
        · apply congrArg some; omega
      · unfold modMate; split <;> omega
      · unfold modMate; split <;> omega
      · unfold modMate; split <;> omega
      · unfold modMate; split <;> omega
      · unfold modMate; split <;> omega
  · intro u hu hmu
    unfold antipodalMate at hmu
    split at hmu
    · rename_i hD4
      rcases hD4 with rfl | rfl | rfl | rfl
      · left; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
    · contradiction

/-! ### 6. Complete Universal Closure of All Four Odd-`k` Non-4-Factor Survivor Families (`k = 2m + 1 >= 5`) -/

def mateF1 (m u : Nat) : Option Nat :=
  let n := 8 * m + 4
  let k := 2 * m + 1
  if u = 2 * m ∨ u = 0 ∨ u = 4 * m + 2 ∨ u = m + 1 ∨ u = 5 * m + 3 ∨
     u = 2 * m + 1 ∨ u = 6 * m + 3 ∨ u = 6 * m + 4 ∨ u = 6 * m + 5 ∨
     u = 1 ∨ u = 2 ∨ u = 2 * m + 2 then none
  else if u = 4 * m + 1 then some (4 * m + 3)
  else if u = 4 * m + 3 then some (4 * m + 1)
  else some (modMate n (k + 1) u)

/-- **Universal Closure of Family `F_1(k)`** (`S = [0, 1, k, k+1, 2k]`, all odd `k = 2m + 1 >= 5`):
    Explicit `(4k - 1)`-vertex 4-regular subgraph on `Z_{4k} \ {k - 1}`. -/
theorem F1_odd_k_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (8 * m + 4) [0, 1, 2 * m + 1, 2 * m + 2, 4 * m + 2] := by
  let n := 8 * m + 4
  let P : Nat → Prop := fun u => u < n ∧ u ≠ 2 * m
  refine four_regular_of_involutive_mate n 0 1 (2 * m + 1) (2 * m + 2) (4 * m + 2) P (mateF1 m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    ⟨0, by omega⟩ (fun _ hu => hu.1) ?_ ?_
  · intro u w ⟨hu, hne_z⟩ hmu
    unfold mateF1 at hmu
    split at hmu
    · contradiction
    · have h5 : (P (modMate n 0 u) ∧ modMate n 0 u ≠ u) ∧
          (P (modMate n 1 u) ∧ modMate n 1 u ≠ u) ∧
          (P (modMate n (2 * m + 1) u) ∧ modMate n (2 * m + 1) u ≠ u) ∧
          (P (modMate n (2 * m + 2) u) ∧ modMate n (2 * m + 2) u ≠ u) ∧
          (P (modMate n (4 * m + 2) u) ∧ modMate n (4 * m + 2) u ≠ u) := by
        dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      split at hmu
      · rename_i hu1
        have hw : w = 4 * m + 3 := (Option.some.inj hmu).symm
        subst hu1 hw
        refine ⟨⟨by omega, by omega⟩, by omega, Or.inl ?_, ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
        · have : (4 * m + 1) + (4 * m + 3) = 8 * m + 4 := by omega
          dsimp [n]; rw [this, Nat.mod_self]
        · unfold mateF1
          split
          · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          · split
            · omega
            · split
              · rfl
              · omega
      · split at hmu
        · rename_i _ hu2
          have hw : w = 4 * m + 1 := (Option.some.inj hmu).symm
          subst hu2 hw
          refine ⟨⟨by omega, by omega⟩, by omega, Or.inl ?_, ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · have : (4 * m + 3) + (4 * m + 1) = 8 * m + 4 := by omega
            dsimp [n]; rw [this, Nat.mod_self]
          · unfold mateF1
            split
            · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            · split
              · rfl
              · omega
        · have hw : w = modMate n (2 * m + 2) u := (Option.some.inj hmu).symm
          have hw_sum : (u + w) % n = 2 * m + 2 := by
            rw [hw]; exact modMate_sum n (2 * m + 2) u hu (by omega)
          have hw_cases : (u ≤ 2 * m + 2 ∧ w = 2 * m + 2 - u) ∨
              (2 * m + 2 < u ∧ w = (2 * m + 2) + (8 * m + 4) - u) := by
            rw [hw]; dsimp [n]; unfold modMate; split <;> omega
          refine ⟨?_, ?_, Or.inr (Or.inr (Or.inr (Or.inl hw_sum))),
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [P, n]; rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          · rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          · clear h5 hw hw_sum
            rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · unfold mateF1
              split
              · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
              · split
                · omega
                · split
                  · omega
                  · apply congrArg some; unfold modMate; split <;> omega
            · unfold mateF1
              split
              · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
              · split
                · omega
                · split
                  · omega
                  · apply congrArg some; unfold modMate; split <;> omega
  · intro u ⟨hu, hne_z⟩ hmu
    unfold mateF1 at hmu
    split at hmu
    · rename_i hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne_z rfl)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
    · split at hmu
      · contradiction
      · split at hmu <;> contradiction

def mateF3 (m u : Nat) : Option Nat :=
  let n := 8 * m + 4
  let k := 2 * m + 1
  if u = 2 * m ∨ u = 0 ∨ u = 4 * m + 2 ∨ u = m + 1 ∨ u = 5 * m + 3 ∨
     u = 2 * m + 1 ∨ u = 6 * m + 3 ∨ u = 6 * m + 4 ∨ u = 6 * m + 5 ∨
     u = 4 * m + 3 ∨ u = 2 ∨ u = 2 * m + 2 then none
  else if u = 1 then some (4 * m + 1)
  else if u = 4 * m + 1 then some 1
  else some (modMate n (k + 1) u)

/-- **Universal Closure of Family `F_3(k)`** (`S = [0, 1, k+1, 2k, 3k]`, all odd `k = 2m + 1 >= 5`):
    Explicit `(4k - 1)`-vertex 4-regular subgraph on `Z_{4k} \ {k - 1}`. -/
theorem F3_odd_k_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (8 * m + 4) [0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 3] := by
  let n := 8 * m + 4
  let P : Nat → Prop := fun u => u < n ∧ u ≠ 2 * m
  refine four_regular_of_involutive_mate n 0 1 (2 * m + 2) (4 * m + 2) (6 * m + 3) P (mateF3 m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    ⟨0, by omega⟩ (fun _ hu => hu.1) ?_ ?_
  · intro u w ⟨hu, hne_z⟩ hmu
    unfold mateF3 at hmu
    split at hmu
    · contradiction
    · have h5 : (P (modMate n 0 u) ∧ modMate n 0 u ≠ u) ∧
          (P (modMate n 1 u) ∧ modMate n 1 u ≠ u) ∧
          (P (modMate n (2 * m + 2) u) ∧ modMate n (2 * m + 2) u ≠ u) ∧
          (P (modMate n (4 * m + 2) u) ∧ modMate n (4 * m + 2) u ≠ u) ∧
          (P (modMate n (6 * m + 3) u) ∧ modMate n (6 * m + 3) u ≠ u) := by
        dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      split at hmu
      · rename_i hu1
        have hw : w = 4 * m + 1 := (Option.some.inj hmu).symm
        subst hu1 hw
        refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inr (Or.inl ?_))),
          ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
        · dsimp [n]; rw [show 1 + (4 * m + 1) = 4 * m + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        · unfold mateF3
          split
          · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          · split
            · omega
            · split
              · rfl
              · omega
      · split at hmu
        · rename_i _ hu2
          have hw : w = 1 := (Option.some.inj hmu).symm
          subst hu2 hw
          refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inr (Or.inl ?_))),
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [n]; rw [show (4 * m + 1) + 1 = 4 * m + 2 by omega, Nat.mod_eq_of_lt (by omega)]
          · unfold mateF3
            split
            · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            · split
              · rfl
              · omega
        · have hw : w = modMate n (2 * m + 2) u := (Option.some.inj hmu).symm
          have hw_sum : (u + w) % n = 2 * m + 2 := by
            rw [hw]; exact modMate_sum n (2 * m + 2) u hu (by omega)
          have hw_cases : (u ≤ 2 * m + 2 ∧ w = 2 * m + 2 - u) ∨
              (2 * m + 2 < u ∧ w = (2 * m + 2) + (8 * m + 4) - u) := by
            rw [hw]; dsimp [n]; unfold modMate; split <;> omega
          refine ⟨?_, ?_, Or.inr (Or.inr (Or.inl hw_sum)),
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [P, n]; rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          · rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          · clear h5 hw hw_sum
            rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · unfold mateF3
              split
              · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
              · split
                · omega
                · split
                  · omega
                  · apply congrArg some; unfold modMate; split <;> omega
            · unfold mateF3
              split
              · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
              · split
                · omega
                · split
                  · omega
                  · apply congrArg some; unfold modMate; split <;> omega
  · intro u ⟨hu, hne_z⟩ hmu
    unfold mateF3 at hmu
    split at hmu
    · rename_i hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne_z rfl)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
    · split at hmu
      · contradiction
      · split at hmu <;> contradiction

def mateF4 (m u : Nat) : Option Nat :=
  let n := 8 * m + 4
  if u = m + 2 ∨ u = 0 ∨ u = 4 * m + 2 ∨ u = m + 1 ∨ u = 5 * m + 3 ∨
     u = 2 * m + 1 ∨ u = 6 * m + 3 ∨ u = 3 * m + 2 ∨ u = 7 * m + 4 ∨
     u = 7 * m + 2 ∨ u = 7 * m + 3 ∨ u = m ∨ u = 3 * m ∨ u = 5 * m + 2 then none
  else if u = 3 * m + 1 then some (5 * m + 4)
  else if u = 5 * m + 4 then some (3 * m + 1)
  else some (modMate n 0 u)

/-- **Universal Closure of Family `F_4(k)`** (`S = [0, 1, k+1, 2k, 3k+1]`, all odd `k = 2m + 1 >= 5`):
    Explicit `(4k - 1)`-vertex 4-regular subgraph on `Z_{4k} \ {m + 2}`. -/
theorem F4_odd_k_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (8 * m + 4) [0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 4] := by
  let n := 8 * m + 4
  let P : Nat → Prop := fun u => u < n ∧ u ≠ m + 2
  refine four_regular_of_involutive_mate n 0 1 (2 * m + 2) (4 * m + 2) (6 * m + 4) P (mateF4 m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    ⟨0, by omega⟩ (fun _ hu => hu.1) ?_ ?_
  · intro u w ⟨hu, hne_z⟩ hmu
    unfold mateF4 at hmu
    split at hmu
    · contradiction
    · have h5 : (P (modMate n 0 u) ∧ modMate n 0 u ≠ u) ∧
          (P (modMate n 1 u) ∧ modMate n 1 u ≠ u) ∧
          (P (modMate n (2 * m + 2) u) ∧ modMate n (2 * m + 2) u ≠ u) ∧
          (P (modMate n (4 * m + 2) u) ∧ modMate n (4 * m + 2) u ≠ u) ∧
          (P (modMate n (6 * m + 4) u) ∧ modMate n (6 * m + 4) u ≠ u) := by
        dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      split at hmu
      · rename_i hu1
        have hw : w = 5 * m + 4 := (Option.some.inj hmu).symm
        subst hu1 hw
        refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inl ?_),
          ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
        · dsimp [n]; rw [show (3 * m + 1) + (5 * m + 4) = 1 + (8 * m + 4) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · unfold mateF4
          split
          · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          · split
            · omega
            · split
              · rfl
              · omega
      · split at hmu
        · rename_i _ hu2
          have hw : w = 3 * m + 1 := (Option.some.inj hmu).symm
          subst hu2 hw
          refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inl ?_),
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [n]; rw [show (5 * m + 4) + (3 * m + 1) = 1 + (8 * m + 4) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · unfold mateF4
            split
            · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            · split
              · rfl
              · omega
        · have hw : w = modMate n 0 u := (Option.some.inj hmu).symm
          have hw_sum : (u + w) % n = 0 := by
            rw [hw]; exact modMate_sum n 0 u hu (by omega)
          have hw_eq : w = (8 * m + 4) - u := by
            rw [hw]; dsimp [n]; unfold modMate; split <;> omega
          refine ⟨?_, ?_, Or.inl hw_sum,
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [P, n]; omega
          · omega
          · clear h5 hw hw_sum; subst hw_eq
            unfold mateF4
            split
            · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            · split
              · omega
              · split
                · omega
                · apply congrArg some; unfold modMate; split <;> omega
  · intro u ⟨hu, hne_z⟩ hmu
    unfold mateF4 at hmu
    split at hmu
    · rename_i hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne_z rfl)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
    · split at hmu
      · contradiction
      · split at hmu <;> contradiction

def mateF2 (m u : Nat) : Option Nat :=
  let n := 8 * m + 4
  if u = m + 2 ∨ u = 0 ∨ u = 4 * m + 2 ∨ u = m + 1 ∨ u = 5 * m + 3 ∨
     u = 2 * m + 1 ∨ u = 6 * m + 3 ∨ u = 7 * m + 2 ∨ u = 7 * m + 3 ∨
     u = m ∨ u = 3 * m ∨ u = 3 * m + 1 then none
  else if u = 5 * m + 4 then some (5 * m + 2)
  else if u = 5 * m + 2 then some (5 * m + 4)
  else if u = 3 * m + 2 then some (7 * m + 4)
  else if u = 7 * m + 4 then some (3 * m + 2)
  else some (modMate n 0 u)

/-- **Universal Closure of Family `F_2(k)`** (`S = [0, 1, k+1, 2k, 2k+1]`, all odd `k = 2m + 1 >= 5`):
    Explicit `(4k - 1)`-vertex 4-regular subgraph on `Z_{4k} \ {m + 2}` via 2-edge swap. -/
theorem F2_odd_k_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (8 * m + 4) [0, 1, 2 * m + 2, 4 * m + 2, 4 * m + 3] := by
  let n := 8 * m + 4
  let P : Nat → Prop := fun u => u < n ∧ u ≠ m + 2
  refine four_regular_of_involutive_mate n 0 1 (2 * m + 2) (4 * m + 2) (4 * m + 3) P (mateF2 m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    ⟨0, by omega⟩ (fun _ hu => hu.1) ?_ ?_
  · intro u w ⟨hu, hne_z⟩ hmu
    unfold mateF2 at hmu
    split at hmu
    · contradiction
    · have h5 : (P (modMate n 0 u) ∧ modMate n 0 u ≠ u) ∧
          (P (modMate n 1 u) ∧ modMate n 1 u ≠ u) ∧
          (P (modMate n (2 * m + 2) u) ∧ modMate n (2 * m + 2) u ≠ u) ∧
          (P (modMate n (4 * m + 2) u) ∧ modMate n (4 * m + 2) u ≠ u) ∧
          (P (modMate n (4 * m + 3) u) ∧ modMate n (4 * m + 3) u ≠ u) := by
        dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      split at hmu
      · rename_i hu1
        have hw : w = 5 * m + 2 := (Option.some.inj hmu).symm
        subst hu1 hw
        refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inl ?_)),
          ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
        · dsimp [n]; rw [show (5 * m + 4) + (5 * m + 2) = (2 * m + 2) + (8 * m + 4) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · unfold mateF2
          split
          · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          · split
            · omega
            · split
              · rfl
              · omega
      · split at hmu
        · rename_i _ hu2
          have hw : w = 5 * m + 4 := (Option.some.inj hmu).symm
          subst hu2 hw
          refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inl ?_)),
            ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
          · dsimp [n]; rw [show (5 * m + 2) + (5 * m + 4) = (2 * m + 2) + (8 * m + 4) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · unfold mateF2
            split
            · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            · split
              · rfl
              · omega
        · split at hmu
          · rename_i _ _ hu3
            have hw : w = 7 * m + 4 := (Option.some.inj hmu).symm
            subst hu3 hw
            refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inl ?_)),
              ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
            · dsimp [n]; rw [show (3 * m + 2) + (7 * m + 4) = (2 * m + 2) + (8 * m + 4) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · unfold mateF2
              split
              · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
              · split
                · omega
                · split
                  · omega
                  · split
                    · omega
                    · split
                      · rfl
                      · omega
          · split at hmu
            · rename_i _ _ _ hu4
              have hw : w = 3 * m + 2 := (Option.some.inj hmu).symm
              subst hu4 hw
              refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (Or.inr (Or.inl ?_)),
                ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
              · dsimp [n]; rw [show (7 * m + 4) + (3 * m + 2) = (2 * m + 2) + (8 * m + 4) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · unfold mateF2
                split
                · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
                · split
                  · omega
                  · split
                    · omega
                    · split
                      · rfl
                      · omega
            · have hw : w = modMate n 0 u := (Option.some.inj hmu).symm
              have hw_sum : (u + w) % n = 0 := by
                rw [hw]; exact modMate_sum n 0 u hu (by omega)
              have hw_eq : w = (8 * m + 4) - u := by
                rw [hw]; dsimp [n]; unfold modMate; split <;> omega
              refine ⟨?_, ?_, Or.inl hw_sum,
                ?_, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩
              · dsimp [P, n]; omega
              · omega
              · clear h5 hw hw_sum; subst hw_eq
                unfold mateF2
                split
                · rename_i hp; rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
                · split
                  · omega
                  · split
                    · omega
                    · split
                      · omega
                      · split
                        · omega
                        · apply congrArg some; unfold modMate; split <;> omega
  · intro u ⟨hu, hne_z⟩ hmu
    unfold mateF2 at hmu
    split at hmu
    · rename_i hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne_z rfl)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; left; dsimp [P, n]; unfold modMate; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; left; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
      · right; right; right; right; dsimp [P, n]; unfold modMate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> omega)
    · split at hmu
      · contradiction
      · split at hmu
        · contradiction
        · split at hmu
          · contradiction
          · split at hmu <;> contradiction

/-! ### 7. Universal Closure of Doubled `k == 2 (mod 4)` Survivor Families `E_1, E_2, E_3` (`k = 2q >= 10`) -/

theorem E1_doubled_odd_q_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (16 * m + 8) [0, 2, 4 * m + 2, 4 * m + 4, 8 * m + 4] := by
  have h := even_dilation_even_coset_lift (8 * m + 4)
    [0, 1, 2 * m + 1, 2 * m + 2, 4 * m + 2] (F1_odd_k_ge_5_has_four_regular m hm)
  have hlen : 2 * (8 * m + 4) = 16 * m + 8 := by omega
  have hlist : ([0, 1, 2 * m + 1, 2 * m + 2, 4 * m + 2].map (fun t => 2 * t)) =
      [0, 2, 4 * m + 2, 4 * m + 4, 8 * m + 4] := by
    simp only [List.map_cons, List.map_nil]
    refine congrArg (List.cons 0) (congrArg (List.cons 2) ?_)
    have h1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    have h2 : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have h3 : 2 * (4 * m + 2) = 8 * m + 4 := by omega
    rw [h1, h2, h3]
  rw [hlen, hlist] at h
  exact h

theorem E2_doubled_odd_q_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (16 * m + 8) [0, 2, 4 * m + 4, 8 * m + 4, 8 * m + 6] := by
  have h := even_dilation_even_coset_lift (8 * m + 4)
    [0, 1, 2 * m + 2, 4 * m + 2, 4 * m + 3] (F2_odd_k_ge_5_has_four_regular m hm)
  have hlen : 2 * (8 * m + 4) = 16 * m + 8 := by omega
  have hlist : ([0, 1, 2 * m + 2, 4 * m + 2, 4 * m + 3].map (fun t => 2 * t)) =
      [0, 2, 4 * m + 4, 8 * m + 4, 8 * m + 6] := by
    simp only [List.map_cons, List.map_nil]
    refine congrArg (List.cons 0) (congrArg (List.cons 2) ?_)
    have h1 : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have h2 : 2 * (4 * m + 2) = 8 * m + 4 := by omega
    have h3 : 2 * (4 * m + 3) = 8 * m + 6 := by omega
    rw [h1, h2, h3]
  rw [hlen, hlist] at h
  exact h

theorem E3_doubled_odd_q_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (16 * m + 8) [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 8] := by
  have h := even_dilation_even_coset_lift (8 * m + 4)
    [0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 4] (F4_odd_k_ge_5_has_four_regular m hm)
  have hlen : 2 * (8 * m + 4) = 16 * m + 8 := by omega
  have hlist : ([0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 4].map (fun t => 2 * t)) =
      [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 8] := by
    simp only [List.map_cons, List.map_nil]
    refine congrArg (List.cons 0) (congrArg (List.cons 2) ?_)
    have h1 : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have h2 : 2 * (4 * m + 2) = 8 * m + 4 := by omega
    have h3 : 2 * (6 * m + 4) = 12 * m + 8 := by omega
    rw [h1, h2, h3]
  rw [hlen, hlist] at h
  exact h

end CayleySum4DivNUpperBoundCarbon

end

#print axioms CayleySum4DivNUpperBoundCarbon.coset_four_same_residue_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.even_dilation_even_coset_lift
#print axioms CayleySum4DivNUpperBoundCarbon.even_dilation_odd_coset_shift_lift
#print axioms CayleySum4DivNUpperBoundCarbon.antipodal_even_pair_three_odds_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.F1_odd_k_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.F2_odd_k_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.F3_odd_k_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.F4_odd_k_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.E1_doubled_odd_q_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.E2_doubled_odd_q_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.E3_doubled_odd_q_ge_5_has_four_regular
