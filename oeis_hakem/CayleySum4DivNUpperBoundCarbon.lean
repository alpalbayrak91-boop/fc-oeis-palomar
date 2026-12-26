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


/-! ### 8. U206 (OT-HAVUZ-2612221942-7e57) Extension: True E3 = 2*F3 Closure, General B-Support
    Criterion Bridge, 2-Adic v_2(r) <= v_2(k) |S_odd|=3 Closure, and n = 4k+2 Theorems -/

/-- **Universal Closure of True Doubled Survivor Family `E3_true = 2 * F3`** (`k = 4m + 2 >= 10`):
    Lifts `F3_odd_k_ge_5_has_four_regular` (`[0, 1, 2m+2, 4m+2, 6m+3]`) to `V_even` in `Z_{16m+8}`,
    closing `[0, 2, 4m+4, 8m+4, 12m+6]` (`|S_0| = 3, |S_2| = 2`). -/
theorem E3_true_F3_doubled_odd_q_ge_5_has_four_regular (m : Nat) (hm : 2 ≤ m) :
    HasFourRegularWitness (16 * m + 8) [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 6] := by
  have h := even_dilation_even_coset_lift (8 * m + 4)
    [0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 3] (F3_odd_k_ge_5_has_four_regular m hm)
  have hlen : 2 * (8 * m + 4) = 16 * m + 8 := by omega
  have hlist : ([0, 1, 2 * m + 2, 4 * m + 2, 6 * m + 3].map (fun t => 2 * t)) =
      [0, 2, 4 * m + 4, 8 * m + 4, 12 * m + 6] := by
    simp only [List.map_cons, List.map_nil]
    refine congrArg (List.cons 0) (congrArg (List.cons 2) ?_)
    have h1 : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have h2 : 2 * (4 * m + 2) = 8 * m + 4 := by omega
    have h3 : 2 * (6 * m + 3) = 12 * m + 6 := by omega
    rw [h1, h2, h3]
  rw [hlen, hlist] at h
  exact h

private theorem if_true_eq {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

private theorem if_false_eq {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  split
  · rename_i hpc; exact False.elim (hc hpc)
  · rfl

theorem modMate_invol (n s u : Nat) (hu : u < n) (_hs : s < n) :
    modMate n s (modMate n s u) = u := by
  unfold modMate; split <;> split <;> omega

theorem modMate_eq_self_iff (n s u : Nat) (hu : u < n) (hs : s < n) :
    modMate n s u = u ↔ (2 * u) % n = s := by
  have h := eq_modMate_iff n s u u hu hu hs
  have h2u : u + u = 2 * u := by omega
  rw [h2u] at h
  exact ⟨fun h1 => h.mpr h1.symm, fun h2 => (h.mp h2).symm⟩

private theorem modMate_odd_valid (n s u : Nat) (hn_even : n % 2 = 0)
    (hu : u < n) (hs : s < n) (hs_odd : s % 2 = 1) :
    modMate n s u < n ∧ modMate n s u ≠ u := by
  refine ⟨modMate_lt n s u hu hs, ?_⟩
  unfold modMate; split <;> omega

/-! ### 1. Monotonicity, Even-Translation Invariance & Unconditional `d >= 3` Coset-4 Theorem -/

theorem HasFourRegularWitness_mono {n : Nat} {S S' : List Nat}
    (hsub : ∀ s, s ∈ S → s ∈ S')
    (hw : HasFourRegularWitness n S) :
    HasFourRegularWitness n S' := by
  rcases hw with ⟨P, H, hne, hlt, hHsub, hsym, hdeg⟩
  refine ⟨P, H, hne, hlt, ?_, hsym, hdeg⟩
  intro u v huv
  rcases hHsub u v huv with ⟨hpu, hpv, hu, hv, hne_uv, hmem⟩
  exact ⟨hpu, hpv, hu, hv, hne_uv, hsub _ hmem⟩

private def shiftBack (n b w : Nat) : Nat :=
  if b ≤ w then w - b else w + n - b

private theorem shiftBack_add_mod (n b u : Nat) (hb : b < n) (hu : u < n) :
    shiftBack n b ((u + b) % n) = u := by
  unfold shiftBack
  by_cases hlt : u + b < n
  · rw [Nat.mod_eq_of_lt hlt]; split <;> omega
  · have hmod : (u + b) % n = u + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; split <;> omega

private theorem add_shiftBack_mod (n b w : Nat) (hb : b < n) (hw : w < n) :
    (shiftBack n b w + b) % n = w := by
  unfold shiftBack
  split
  · have : w - b + b = w := by omega
    rw [this, Nat.mod_eq_of_lt hw]
  · have hge : n ≤ w + n - b + b := by omega
    have hsub : w + n - b + b - n = w := by omega
    rw [Nat.mod_eq_sub_mod hge, hsub, Nat.mod_eq_of_lt hw]

private theorem mod_add_twice_eq (n u v b : Nat) :
    (((u + b) % n) + ((v + b) % n)) % n = ((u + v) + 2 * b) % n := by
  rw [← Nat.add_mod (u + b) (v + b) n]
  congr 1; omega

theorem HasFourRegularWitness_translate_even {n b : Nat} {S : List Nat}
    (hb : b < n)
    (hw : HasFourRegularWitness n S) :
    HasFourRegularWitness n (S.map (fun s => (s + 2 * b) % n)) := by
  have hn : 0 < n := by omega
  rcases hw with ⟨P, H, ⟨u0, hu0⟩, hlt, hHsub, hsym, hdeg⟩
  let P' : Nat → Prop := fun w => w < n ∧ P (shiftBack n b w)
  let H' : Nat → Nat → Prop := fun w1 w2 =>
    w1 < n ∧ w2 < n ∧ H (shiftBack n b w1) (shiftBack n b w2)
  refine ⟨P', H', ?_, (fun _ hw' => hw'.1), ?_, ?_, ?_⟩
  · refine ⟨(u0 + b) % n, Nat.mod_lt _ hn, ?_⟩
    rw [shiftBack_add_mod n b u0 hb (hlt u0 hu0)]
    exact hu0
  · intro w1 w2 ⟨hw1, hw2, hh⟩
    rcases hHsub _ _ hh with ⟨hp1, hp2, _, _, hne_u, hmem⟩
    refine ⟨⟨hw1, hp1⟩, ⟨hw2, hp2⟩, hw1, hw2, ?_, ?_⟩
    · intro heq; apply hne_u; rw [heq]
    · have hsum : (w1 + w2) % n = ((shiftBack n b w1 + shiftBack n b w2) + 2 * b) % n := by
        calc (w1 + w2) % n
          _ = (((shiftBack n b w1 + b) % n) + ((shiftBack n b w2 + b) % n)) % n := by
              conv => lhs; rw [← add_shiftBack_mod n b w1 hb hw1, ← add_shiftBack_mod n b w2 hb hw2]
          _ = ((shiftBack n b w1 + shiftBack n b w2) + 2 * b) % n :=
              mod_add_twice_eq n (shiftBack n b w1) (shiftBack n b w2) b
      have hsplit : ((shiftBack n b w1 + shiftBack n b w2) + 2 * b) % n =
          (((shiftBack n b w1 + shiftBack n b w2) % n) + 2 * b) % n := by
        rw [Nat.add_mod ((shiftBack n b w1 + shiftBack n b w2) % n) (2 * b) n,
            Nat.mod_mod, ← Nat.add_mod]
      rw [hsum, hsplit]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro w1 w2 ⟨hw1, hw2, hh⟩
    exact ⟨hw2, hw1, hsym _ _ hh⟩
  · intro w ⟨hw_lt, hpw⟩
    rcases hdeg (shiftBack n b w) hpw with
      ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hh1, hh2, hh3, hh4, huniq⟩
    have hv1 : v1 < n := hlt v1 (hHsub _ _ hh1).2.1
    have hv2 : v2 < n := hlt v2 (hHsub _ _ hh2).2.1
    have hv3 : v3 < n := hlt v3 (hHsub _ _ hh3).2.1
    have hv4 : v4 < n := hlt v4 (hHsub _ _ hh4).2.1
    let f := fun v => (v + b) % n
    have hinj : ∀ x y, x < n → y < n → f x = f y → x = y := by
      intro x y hx hy hxy
      have hcon := congrArg (shiftBack n b) hxy
      rwa [shiftBack_add_mod n b x hb hx, shiftBack_add_mod n b y hb hy] at hcon
    refine ⟨f v1, f v2, f v3, f v4,
      (fun h => h12 (hinj _ _ hv1 hv2 h)),
      (fun h => h13 (hinj _ _ hv1 hv3 h)),
      (fun h => h14 (hinj _ _ hv1 hv4 h)),
      (fun h => h23 (hinj _ _ hv2 hv3 h)),
      (fun h => h24 (hinj _ _ hv2 hv4 h)),
      (fun h => h34 (hinj _ _ hv3 hv4 h)),
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [shiftBack_add_mod n b v1 hb hv1]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [shiftBack_add_mod n b v2 hb hv2]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [shiftBack_add_mod n b v3 hb hv3]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [shiftBack_add_mod n b v4 hb hv4]⟩, ?_⟩
    intro z ⟨_, hz_lt, hz_h⟩
    have hcases := huniq (shiftBack n b z) hz_h
    have hz_eq : f (shiftBack n b z) = z := add_shiftBack_mod n b z hb hz_lt
    rcases hcases with h | h | h | h
    · exact Or.inl (by rw [← hz_eq, h])
    · exact Or.inr (Or.inl (by rw [← hz_eq, h]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hz_eq, h])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← hz_eq, h])))

theorem exists_non_self_paired_residue (d gamma : Nat) (hd : 3 ≤ d) (_hg : gamma < d) :
    ∃ r, r < d ∧ (2 * r) % d ≠ gamma := by
  by_cases h0 : gamma = 0
  · refine ⟨1, by omega, ?_⟩
    subst h0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨0, by omega, ?_⟩
    rw [show 2 * 0 = 0 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Unconditional `d >= 3` Divisor Coset-4 Obstruction Theorem**:
    Whenever `d >= 3` divides `n = d * q` (`q >= 1`) and 4 distinct generators in `S` share any
    residue `gamma < d` modulo `d`, `Cay+(Z_{d*q}, S)` unconditionally has a `2q`-vertex bipartite
    4-regular subgraph. -/
theorem coset_four_any_divisor_ge3_has_four_regular
    (d q gamma : Nat) (S : List Nat)
    (s1 s2 s3 s4 : Nat)
    (hd : 3 ≤ d) (hq : 1 ≤ q) (hgamma : gamma < d)
    (hs1 : s1 < d * q) (hs2 : s2 < d * q) (hs3 : s3 < d * q) (hs4 : s4 < d * q)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd34 : s3 ≠ s4)
    (hr1 : s1 % d = gamma) (hr2 : s2 % d = gamma) (hr3 : s3 % d = gamma) (hr4 : s4 % d = gamma)
    (hm1 : s1 ∈ S) (hm2 : s2 ∈ S) (hm3 : s3 ∈ S) (hm4 : s4 ∈ S) :
    HasFourRegularWitness (d * q) S := by
  rcases exists_non_self_paired_residue d gamma hd hgamma with ⟨r, hr, hdisj⟩
  exact coset_four_same_residue_has_four_regular d q gamma r S s1 s2 s3 s4
    (by omega) hq hgamma hr hdisj hs1 hs2 hs3 hs4 hd12 hd13 hd14 hd23 hd24 hd34
    hr1 hr2 hr3 hr4 hm1 hm2 hm3 hm4

private theorem adj_iff_exists_modMate (n s1 s2 s3 s4 s5 u v : Nat)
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
    · refine ⟨hu, modMate_lt n s1 u hu h1, hne.symm, ?_⟩
      rw [modMate_sum n s1 u hu h1]; simp
    · refine ⟨hu, modMate_lt n s2 u hu h2, hne.symm, ?_⟩
      rw [modMate_sum n s2 u hu h2]; simp
    · refine ⟨hu, modMate_lt n s3 u hu h3, hne.symm, ?_⟩
      rw [modMate_sum n s3 u hu h3]; simp
    · refine ⟨hu, modMate_lt n s4 u hu h4, hne.symm, ?_⟩
      rw [modMate_sum n s4 u hu h4]; simp
    · refine ⟨hu, modMate_lt n s5 u hu h5, hne.symm, ?_⟩
      rw [modMate_sum n s5 u hu h5]; simp

private theorem drop_from_three {z a b c : Nat}
    (hz : z = a ∨ z = b ∨ z = c) (hna : z ≠ a) : z = b ∨ z = c := by
  rcases hz with rfl | h | h
  · exact False.elim (hna rfl)
  · exact Or.inl h
  · exact Or.inr h

private theorem drop_from_four {z a b c d : Nat}
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hna : z ≠ a) : z = b ∨ z = c ∨ z = d := by
  rcases hz with rfl | h | h | h
  · exact False.elim (hna rfl)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem not_three_in_two {x1 x2 x3 a b : Nat}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (h1 : x1 = a ∨ x1 = b) (h2 : x2 = a ∨ x2 = b) (h3 : x3 = a ∨ x3 = b) : False := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact h12 rfl
  · exact h12 rfl
  · exact h13 rfl
  · exact h23 rfl
  · exact h23 rfl
  · exact h13 rfl
  · exact h12 rfl
  · exact h12 rfl

private theorem not_four_in_three {x1 x2 x3 x4 a b c : Nat}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (h1 : x1 = a ∨ x1 = b ∨ x1 = c)
    (h2 : x2 = a ∨ x2 = b ∨ x2 = c)
    (h3 : x3 = a ∨ x3 = b ∨ x3 = c)
    (h4 : x4 = a ∨ x4 = b ∨ x4 = c) : False := by
  rcases h1 with rfl | rfl | rfl
  · exact not_three_in_two h23 h24 h34
      (drop_from_three h2 h12.symm) (drop_from_three h3 h13.symm) (drop_from_three h4 h14.symm)
  · exact not_three_in_two h23 h24 h34
      (by rcases h2 with h | rfl | h; exact Or.inl h; exact False.elim (h12 rfl); exact Or.inr h)
      (by rcases h3 with h | rfl | h; exact Or.inl h; exact False.elim (h13 rfl); exact Or.inr h)
      (by rcases h4 with h | rfl | h; exact Or.inl h; exact False.elim (h14 rfl); exact Or.inr h)
  · exact not_three_in_two h23 h24 h34
      (by rcases h2 with h | h | rfl; exact Or.inl h; exact Or.inr h; exact False.elim (h12 rfl))
      (by rcases h3 with h | h | rfl; exact Or.inl h; exact Or.inr h; exact False.elim (h13 rfl))
      (by rcases h4 with h | h | rfl; exact Or.inl h; exact Or.inr h; exact False.elim (h14 rfl))

private theorem not_five_in_four {a1 a2 a3 a4 a5 v1 v2 v3 v4 : Nat}
    (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d14 : a1 ≠ a4) (d15 : a1 ≠ a5)
    (d23 : a2 ≠ a3) (d24 : a2 ≠ a4) (d25 : a2 ≠ a5)
    (d34 : a3 ≠ a4) (d35 : a3 ≠ a5) (d45 : a4 ≠ a5)
    (h1 : a1 = v1 ∨ a1 = v2 ∨ a1 = v3 ∨ a1 = v4)
    (h2 : a2 = v1 ∨ a2 = v2 ∨ a2 = v3 ∨ a2 = v4)
    (h3 : a3 = v1 ∨ a3 = v2 ∨ a3 = v3 ∨ a3 = v4)
    (h4 : a4 = v1 ∨ a4 = v2 ∨ a4 = v3 ∨ a4 = v4)
    (h5 : a5 = v1 ∨ a5 = v2 ∨ a5 = v3 ∨ a5 = v4) : False := by
  rcases h1 with rfl | rfl | rfl | rfl
  · exact not_four_in_three d23 d24 d25 d34 d35 d45
      (drop_from_four h2 d12.symm) (drop_from_four h3 d13.symm)
      (drop_from_four h4 d14.symm) (drop_from_four h5 d15.symm)
  · exact not_four_in_three d23 d24 d25 d34 d35 d45
      (by rcases h2 with h | rfl | h | h; exact Or.inl h; exact False.elim (d12 rfl); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      (by rcases h3 with h | rfl | h | h; exact Or.inl h; exact False.elim (d13 rfl); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      (by rcases h4 with h | rfl | h | h; exact Or.inl h; exact False.elim (d14 rfl); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      (by rcases h5 with h | rfl | h | h; exact Or.inl h; exact False.elim (d15 rfl); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
  · exact not_four_in_three d23 d24 d25 d34 d35 d45
      (by rcases h2 with h | h | rfl | h; exact Or.inl h; exact Or.inr (Or.inl h); exact False.elim (d12 rfl); exact Or.inr (Or.inr h))
      (by rcases h3 with h | h | rfl | h; exact Or.inl h; exact Or.inr (Or.inl h); exact False.elim (d13 rfl); exact Or.inr (Or.inr h))
      (by rcases h4 with h | h | rfl | h; exact Or.inl h; exact Or.inr (Or.inl h); exact False.elim (d14 rfl); exact Or.inr (Or.inr h))
      (by rcases h5 with h | h | rfl | h; exact Or.inl h; exact Or.inr (Or.inl h); exact False.elim (d15 rfl); exact Or.inr (Or.inr h))
  · exact not_four_in_three d23 d24 d25 d34 d35 d45
      (by rcases h2 with h | h | h | rfl; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact False.elim (d12 rfl))
      (by rcases h3 with h | h | h | rfl; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact False.elim (d13 rfl))
      (by rcases h4 with h | h | h | rfl; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact False.elim (d14 rfl))
      (by rcases h5 with h | h | h | rfl; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact False.elim (d15 rfl))

private theorem eliminate_one_from_five {x a1 a2 a3 a4 a5 : Nat}
    (hx : x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5) :
    ∃ b1 b2 b3 b4, ∀ v,
      (v = a1 ∨ v = a2 ∨ v = a3 ∨ v = a4 ∨ v = a5) → v ≠ x →
      (v = b1 ∨ v = b2 ∨ v = b3 ∨ v = b4) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · refine ⟨a2, a3, a4, a5, fun v hv hvx => ?_⟩
    rcases hv with rfl | h | h | h | h
    · exact False.elim (hvx rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a1, a3, a4, a5, fun v hv hvx => ?_⟩
    rcases hv with h | rfl | h | h | h
    · exact Or.inl h
    · exact False.elim (hvx rfl)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a1, a2, a4, a5, fun v hv hvx => ?_⟩
    rcases hv with h | h | rfl | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (hvx rfl)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a1, a2, a3, a5, fun v hv hvx => ?_⟩
    rcases hv with h | h | h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact False.elim (hvx rfl)
    · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a1, a2, a3, a4, fun v hv hvx => ?_⟩
    rcases hv with h | h | h | h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact False.elim (hvx rfl)

private theorem eliminate_one_from_four {y b1 b2 b3 b4 : Nat}
    (hy : y = b1 ∨ y = b2 ∨ y = b3 ∨ y = b4) :
    ∃ c1 c2 c3, ∀ v,
      (v = b1 ∨ v = b2 ∨ v = b3 ∨ v = b4) → v ≠ y →
      (v = c1 ∨ v = c2 ∨ v = c3) := by
  rcases hy with rfl | rfl | rfl | rfl
  · refine ⟨b2, b3, b4, fun v hv hvy => ?_⟩
    rcases hv with rfl | h | h | h
    · exact False.elim (hvy rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · refine ⟨b1, b3, b4, fun v hv hvy => ?_⟩
    rcases hv with h | rfl | h | h
    · exact Or.inl h
    · exact False.elim (hvy rfl)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · refine ⟨b1, b2, b4, fun v hv hvy => ?_⟩
    rcases hv with h | h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (hvy rfl)
    · exact Or.inr (Or.inr h)
  · refine ⟨b1, b2, b3, fun v hv hvy => ?_⟩
    rcases hv with h | h | h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hvy rfl)

private theorem exists_unique_missing_of_five_dist {Q : Nat → Prop}
    {a1 a2 a3 a4 a5 : Nat}
    (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d14 : a1 ≠ a4) (d15 : a1 ≠ a5)
    (d23 : a2 ≠ a3) (d24 : a2 ≠ a4) (d25 : a2 ≠ a5)
    (d34 : a3 ≠ a4) (d35 : a3 ≠ a5) (d45 : a4 ≠ a5)
    (h4 : ∃ v1 v2 v3 v4,
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      Q v1 ∧ Q v2 ∧ Q v3 ∧ Q v4 ∧
      (∀ w, Q w → w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4))
    (hQ_sub : ∀ w, Q w → w = a1 ∨ w = a2 ∨ w = a3 ∨ w = a4 ∨ w = a5) :
    ∃ x, (x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5) ∧ ¬ Q x ∧
      (∀ y, (y = a1 ∨ y = a2 ∨ y = a3 ∨ y = a4 ∨ y = a5) → ¬ Q y → y = x) := by
  rcases h4 with ⟨v1, v2, v3, v4, hv12, hv13, hv14, hv23, hv24, hv34, hv1, hv2, hv3, hv4, huniq⟩
  have huniq_miss : ∀ x y,
      (x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5) → ¬ Q x →
      (y = a1 ∨ y = a2 ∨ y = a3 ∨ y = a4 ∨ y = a5) → ¬ Q y → y = x := by
    intro x y hx hnx hy hny
    by_cases hxy : y = x
    · exact hxy
    · exfalso
      rcases eliminate_one_from_five hx with ⟨b1, b2, b3, b4, hb⟩
      rcases eliminate_one_from_four (hb y hy hxy) with ⟨c1, c2, c3, hc⟩
      exact not_four_in_three hv12 hv13 hv14 hv23 hv24 hv34
        (hc v1 (hb v1 (hQ_sub v1 hv1) (fun h => hnx (h ▸ hv1))) (fun h => hny (h ▸ hv1)))
        (hc v2 (hb v2 (hQ_sub v2 hv2) (fun h => hnx (h ▸ hv2))) (fun h => hny (h ▸ hv2)))
        (hc v3 (hb v3 (hQ_sub v3 hv3) (fun h => hnx (h ▸ hv3))) (fun h => hny (h ▸ hv3)))
        (hc v4 (hb v4 (hQ_sub v4 hv4) (fun h => hnx (h ▸ hv4))) (fun h => hny (h ▸ hv4)))
  by_cases ha1 : Q a1
  · by_cases ha2 : Q a2
    · by_cases ha3 : Q a3
      · by_cases ha4 : Q a4
        · by_cases ha5 : Q a5
          · exfalso
            exact not_five_in_four d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
              (huniq a1 ha1) (huniq a2 ha2) (huniq a3 ha3) (huniq a4 ha4) (huniq a5 ha5)
          · exact ⟨a5, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ha5,
              fun y hy hny => huniq_miss a5 y (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ha5 hy hny⟩
        · exact ⟨a4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ha4,
            fun y hy hny => huniq_miss a4 y (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ha4 hy hny⟩
      · exact ⟨a3, Or.inr (Or.inr (Or.inl rfl)), ha3,
          fun y hy hny => huniq_miss a3 y (Or.inr (Or.inr (Or.inl rfl))) ha3 hy hny⟩
    · exact ⟨a2, Or.inr (Or.inl rfl), ha2,
        fun y hy hny => huniq_miss a2 y (Or.inr (Or.inl rfl)) ha2 hy hny⟩
  · exact ⟨a1, Or.inl rfl, ha1,
      fun y hy hny => huniq_miss a1 y (Or.inl rfl) ha1 hy hny⟩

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

theorem b_support_strict_d4_disjoint {n : Nat} {S : List Nat} {B : Nat → Prop}
    (_hd4_out : ∀ u, isSelfLoopVertex n S u → ¬ B u)
    (hd4_no_edge : ∀ u, isSelfLoopVertex n S u → ∀ v, B v → ¬ CayleyPlusAdj n S u v) :
    ∀ u, isSelfLoopVertex n S u → ¬ B u → ∀ v, B v → ¬ CayleyPlusAdj n S u v :=
  fun u hu _ v hv => hd4_no_edge u hu v hv

/-- **Exact Two-Way General `B`-Support Characterization Theorem (`Lemma A`)**:
    For any `n` and any 5 pairwise distinct generators `s1, s2, s3, s4, s5 < n`,
    `Cay+(Z_n, [s1,s2,s3,s4,s5])` contains a 4-regular subgraph iff there exists an uncovered
    set `B` (`V \ B` nonempty) such that `(D_4 \ B)` has no neighbor in `B`, every `(D_5 \ B)`
    vertex has at most one neighbor in `B`, and `A(B)` admits a perfect matching in `G[A(B)]`. -/
theorem hasFourRegularWitness_iff_exists_b_support
    (n s1 s2 s3 s4 s5 : Nat)
    (h1 : s1 < n) (h2 : s2 < n) (h3 : s3 < n) (h4 : s4 < n) (h5 : s5 < n)
    (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d14 : s1 ≠ s4) (d15 : s1 ≠ s5)
    (d23 : s2 ≠ s3) (d24 : s2 ≠ s4) (d25 : s2 ≠ s5)
    (d34 : s3 ≠ s4) (d35 : s3 ≠ s5) (d45 : s4 ≠ s5) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] ↔
      ∃ B : Nat → Prop, IsValidBSupport n [s1, s2, s3, s4, s5] B := by
  let S := [s1, s2, s3, s4, s5]
  have hfive_dist : ∀ u, u < n →
      modMate n s1 u ≠ modMate n s2 u ∧ modMate n s1 u ≠ modMate n s3 u ∧
      modMate n s1 u ≠ modMate n s4 u ∧ modMate n s1 u ≠ modMate n s5 u ∧
      modMate n s2 u ≠ modMate n s3 u ∧ modMate n s2 u ≠ modMate n s4 u ∧
      modMate n s2 u ≠ modMate n s5 u ∧ modMate n s3 u ≠ modMate n s4 u ∧
      modMate n s3 u ≠ modMate n s5 u ∧ modMate n s4 u ≠ modMate n s5 u := by
    intro u hu
    exact ⟨modMate_ne_of_ne n s1 s2 u hu h1 h2 d12,
           modMate_ne_of_ne n s1 s3 u hu h1 h3 d13,
           modMate_ne_of_ne n s1 s4 u hu h1 h4 d14,
           modMate_ne_of_ne n s1 s5 u hu h1 h5 d15,
           modMate_ne_of_ne n s2 s3 u hu h2 h3 d23,
           modMate_ne_of_ne n s2 s4 u hu h2 h4 d24,
           modMate_ne_of_ne n s2 s5 u hu h2 h5 d25,
           modMate_ne_of_ne n s3 s4 u hu h3 h4 d34,
           modMate_ne_of_ne n s3 s5 u hu h3 h5 d35,
           modMate_ne_of_ne n s4 s5 u hu h4 h5 d45⟩
  constructor
  · rintro ⟨P, H, ⟨u0, hu0⟩, hP_lt, hH_sub, hH_sym, hH_deg⟩
    let B : Nat → Prop := fun u => u < n ∧ ¬ P u
    let M : Nat → Nat → Prop := fun u v =>
      P u ∧ P v ∧ CayleyPlusAdj n S u v ∧ ¬ H u v
    refine ⟨B, (fun _ hu => hu.1), ⟨u0, hP_lt u0 hu0, fun hb => hb.2 hu0⟩, ?_, ?_, M, ?_, ?_, ?_⟩
    · intro u hu_d4 hnuB v hvB huv
      have huP : P u := by
        by_cases hp : P u
        · exact hp
        · exact False.elim (hnuB ⟨hu_d4.1, hp⟩)
      have hu_lt := hu_d4.1
      have hloop : (2 * u) % n ∈ S := hu_d4.2
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hloop
      rcases hfive_dist u hu_lt with ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
      have hsub5 : ∀ w, H u w →
          w = modMate n s1 u ∨ w = modMate n s2 u ∨ w = modMate n s3 u ∨
          w = modMate n s4 u ∨ w = modMate n s5 u := fun w hw =>
        ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w h1 h2 h3 h4 h5 hu_lt).mp
          (hH_sub u w hw).2.2).2
      rcases exists_unique_missing_of_five_dist e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
          (hH_deg u huP) hsub5 with ⟨_, _, _, hx_uniq⟩
      have hself_nH : ¬ H u u := fun hh => (hH_sub u u hh).2.2.2.2.1 rfl
      have hself_in5 : u = modMate n s1 u ∨ u = modMate n s2 u ∨ u = modMate n s3 u ∨
          u = modMate n s4 u ∨ u = modMate n s5 u := by
        rcases hloop with hs | hs | hs | hs | hs
        · exact Or.inl ((modMate_eq_self_iff n s1 u hu_lt h1).mpr hs).symm
        · exact Or.inr (Or.inl ((modMate_eq_self_iff n s2 u hu_lt h2).mpr hs).symm)
        · exact Or.inr (Or.inr (Or.inl ((modMate_eq_self_iff n s3 u hu_lt h3).mpr hs).symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((modMate_eq_self_iff n s4 u hu_lt h4).mpr hs).symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ((modMate_eq_self_iff n s5 u hu_lt h5).mpr hs).symm)))
      have hv_nH : ¬ H u v := fun hh => hvB.2 (hH_sub u v hh).2.1
      have hv_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u v h1 h2 h3 h4 h5 hu_lt).mp huv).2
      exact huv.2.2.1 ((hx_uniq u hself_in5 hself_nH).trans (hx_uniq v hv_in5 hv_nH).symm)
    · intro u hu_d5 hnuB v1 v2 hv1B hv2B huv1 huv2
      have huP : P u := by
        by_cases hp : P u
        · exact hp
        · exact False.elim (hnuB ⟨hu_d5.1, hp⟩)
      have hu_lt := hu_d5.1
      rcases hfive_dist u hu_lt with ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
      have hsub5 : ∀ w, H u w →
          w = modMate n s1 u ∨ w = modMate n s2 u ∨ w = modMate n s3 u ∨
          w = modMate n s4 u ∨ w = modMate n s5 u := fun w hw =>
        ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w h1 h2 h3 h4 h5 hu_lt).mp
          (hH_sub u w hw).2.2).2
      rcases exists_unique_missing_of_five_dist e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
          (hH_deg u huP) hsub5 with ⟨_, _, _, hx_uniq⟩
      have hv1_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u v1 h1 h2 h3 h4 h5 hu_lt).mp huv1).2
      have hv2_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u v2 h1 h2 h3 h4 h5 hu_lt).mp huv2).2
      have hv1_nH : ¬ H u v1 := fun hh => hv1B.2 (hH_sub u v1 hh).2.1
      have hv2_nH : ¬ H u v2 := fun hh => hv2B.2 (hH_sub u v2 hh).2.1
      exact (hx_uniq v1 hv1_in5 hv1_nH).trans (hx_uniq v2 hv2_in5 hv2_nH).symm
    · intro u v ⟨huP, hvP, huv, hnotH⟩
      have hu_lt := hP_lt u huP
      have hv_lt := hP_lt v hvP
      have hactive : ∀ a b, P a → P b → CayleyPlusAdj n S a b → ¬ H a b →
          activeDeg5 n S B a := by
        intro a b haP hbP hab hnHab
        have ha_lt := hP_lt a haP
        have hnaB : ¬ B a := fun hba => hba.2 haP
        rcases hfive_dist a ha_lt with ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
        have hsub5 : ∀ w, H a w →
            w = modMate n s1 a ∨ w = modMate n s2 a ∨ w = modMate n s3 a ∨
            w = modMate n s4 a ∨ w = modMate n s5 a := fun w hw =>
          ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 a w h1 h2 h3 h4 h5 ha_lt).mp
            (hH_sub a w hw).2.2).2
        rcases exists_unique_missing_of_five_dist e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
            (hH_deg a haP) hsub5 with ⟨_, _, _, hx_uniq⟩
        have hb_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 a b h1 h2 h3 h4 h5 ha_lt).mp hab).2
        have ha_d5 : isDeg5Vertex n S a := by
          refine ⟨ha_lt, fun ha_d4 => ?_⟩
          have hloop : (2 * a) % n ∈ S := ha_d4.2
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hloop
          have hself_in5 : a = modMate n s1 a ∨ a = modMate n s2 a ∨ a = modMate n s3 a ∨
              a = modMate n s4 a ∨ a = modMate n s5 a := by
            rcases hloop with hs | hs | hs | hs | hs
            · exact Or.inl ((modMate_eq_self_iff n s1 a ha_lt h1).mpr hs).symm
            · exact Or.inr (Or.inl ((modMate_eq_self_iff n s2 a ha_lt h2).mpr hs).symm)
            · exact Or.inr (Or.inr (Or.inl ((modMate_eq_self_iff n s3 a ha_lt h3).mpr hs).symm))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ((modMate_eq_self_iff n s4 a ha_lt h4).mpr hs).symm)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ((modMate_eq_self_iff n s5 a ha_lt h5).mpr hs).symm)))
          have hself_nH : ¬ H a a := fun hh => (hH_sub a a hh).2.2.2.2.1 rfl
          exact hab.2.2.1 ((hx_uniq a hself_in5 hself_nH).trans (hx_uniq b hb_in5 hnHab).symm)
        refine ⟨ha_d5, hnaB, fun c hcB hac => ?_⟩
        have hc_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 a c h1 h2 h3 h4 h5 ha_lt).mp hac).2
        have hc_nH : ¬ H a c := fun hh => hcB.2 (hH_sub a c hh).2.1
        have hbc : b = c := (hx_uniq b hb_in5 hnHab).trans (hx_uniq c hc_in5 hc_nH).symm
        rw [hbc] at hbP; exact hcB.2 hbP
      have huv_sym : CayleyPlusAdj n S v u :=
        ⟨hv_lt, hu_lt, huv.2.2.1.symm, by rw [Nat.add_comm]; exact huv.2.2.2⟩
      exact ⟨hactive u v huP hvP huv hnotH,
             hactive v u hvP huP huv_sym (fun hh => hnotH (hH_sym v u hh)),
             huv⟩
    · intro u v ⟨huP, hvP, huv, hnotH⟩
      exact ⟨hvP, huP,
        ⟨hP_lt v hvP, hP_lt u huP, huv.2.2.1.symm, by rw [Nat.add_comm]; exact huv.2.2.2⟩,
        fun hh => hnotH (hH_sym v u hh)⟩
    · intro u ⟨hu_d5, hnuB, hu_noB⟩
      have huP : P u := by
        by_cases hp : P u
        · exact hp
        · exact False.elim (hnuB ⟨hu_d5.1, hp⟩)
      have hu_lt := hu_d5.1
      rcases hfive_dist u hu_lt with ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
      have hsub5 : ∀ w, H u w →
          w = modMate n s1 u ∨ w = modMate n s2 u ∨ w = modMate n s3 u ∨
          w = modMate n s4 u ∨ w = modMate n s5 u := fun w hw =>
        ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w h1 h2 h3 h4 h5 hu_lt).mp
          (hH_sub u w hw).2.2).2
      rcases exists_unique_missing_of_five_dist e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
          (hH_deg u huP) hsub5 with ⟨x, hx5, hnxH, hx_uniq⟩
      have hx_ne : x ≠ u := by
        intro heq; subst heq
        apply hu_d5.2; refine ⟨hu_lt, ?_⟩
        rcases hx5 with h | h | h | h | h
        · rw [(modMate_eq_self_iff n s1 x hu_lt h1).mp h.symm]; simp
        · rw [(modMate_eq_self_iff n s2 x hu_lt h2).mp h.symm]; simp
        · rw [(modMate_eq_self_iff n s3 x hu_lt h3).mp h.symm]; simp
        · rw [(modMate_eq_self_iff n s4 x hu_lt h4).mp h.symm]; simp
        · rw [(modMate_eq_self_iff n s5 x hu_lt h5).mp h.symm]; simp
      have hux : CayleyPlusAdj n S u x :=
        (adj_iff_exists_modMate n s1 s2 s3 s4 s5 u x h1 h2 h3 h4 h5 hu_lt).mpr ⟨hx_ne, hx5⟩
      have hxP : P x := by
        by_cases hxp : P x
        · exact hxp
        · exact False.elim (hu_noB x ⟨hux.2.1, hxp⟩ hux)
      refine ⟨x, ⟨huP, hxP, hux, hnxH⟩, ?_⟩
      intro w' ⟨_, _, huw', hnHuw'⟩
      have hw'_in5 := ((adj_iff_exists_modMate n s1 s2 s3 s4 s5 u w' h1 h2 h3 h4 h5 hu_lt).mp huw').2
      exact hx_uniq w' hw'_in5 hnHuw'
  · rintro ⟨B, _hB_lt, ⟨u0, hu0_lt, hu0_nB⟩, hd4_noB, hd5_le1B, M, hM_sub, hM_sym, hM_perf⟩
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
      rcases hfive_dist u hu_lt with ⟨hm12, hm13, hm14, hm15, hm23, hm24, hm25, hm34, hm35, hm45⟩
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
        have hnH_self : ¬ H u u := fun hh => hh.2.2.1.2.2.1 rfl
        have hloop := hd4.2
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hloop
        rcases hloop with hs | hs | hs | hs | hs
        · have heq : modMate n s1 u = u := (modMate_eq_self_iff n s1 u hu_lt h1).mpr hs
          exact Or.inl ⟨by change ¬ H u (modMate n s1 u); rwa [heq],
            hH_of_ne m2 hi2 (fun h => hm12 (heq.trans h.symm)),
            hH_of_ne m3 hi3 (fun h => hm13 (heq.trans h.symm)),
            hH_of_ne m4 hi4 (fun h => hm14 (heq.trans h.symm)),
            hH_of_ne m5 hi5 (fun h => hm15 (heq.trans h.symm))⟩
        · have heq : modMate n s2 u = u := (modMate_eq_self_iff n s2 u hu_lt h2).mpr hs
          exact Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm12 (h.trans heq.symm)),
            by change ¬ H u (modMate n s2 u); rwa [heq],
            hH_of_ne m3 hi3 (fun h => hm23 (heq.trans h.symm)),
            hH_of_ne m4 hi4 (fun h => hm24 (heq.trans h.symm)),
            hH_of_ne m5 hi5 (fun h => hm25 (heq.trans h.symm))⟩)
        · have heq : modMate n s3 u = u := (modMate_eq_self_iff n s3 u hu_lt h3).mpr hs
          exact Or.inr (Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm13 (h.trans heq.symm)),
            hH_of_ne m2 hi2 (fun h => hm23 (h.trans heq.symm)),
            by change ¬ H u (modMate n s3 u); rwa [heq],
            hH_of_ne m4 hi4 (fun h => hm34 (heq.trans h.symm)),
            hH_of_ne m5 hi5 (fun h => hm35 (heq.trans h.symm))⟩))
        · have heq : modMate n s4 u = u := (modMate_eq_self_iff n s4 u hu_lt h4).mpr hs
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH_of_ne m1 hi1 (fun h => hm14 (h.trans heq.symm)),
            hH_of_ne m2 hi2 (fun h => hm24 (h.trans heq.symm)),
            hH_of_ne m3 hi3 (fun h => hm34 (h.trans heq.symm)),
            by change ¬ H u (modMate n s4 u); rwa [heq],
            hH_of_ne m5 hi5 (fun h => hm45 (heq.trans h.symm))⟩)))
        · have heq : modMate n s5 u = u := (modMate_eq_self_iff n s5 u hu_lt h5).mpr hs
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hH_of_ne m1 hi1 (fun h => hm15 (h.trans heq.symm)),
            hH_of_ne m2 hi2 (fun h => hm25 (h.trans heq.symm)),
            hH_of_ne m3 hi3 (fun h => hm35 (h.trans heq.symm)),
            hH_of_ne m4 hi4 (fun h => hm45 (h.trans heq.symm)),
            by change ¬ H u (modMate n s5 u); rwa [heq]⟩)))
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

/-- **Theorem C (`4 | n`, `|S_odd| = 3`, General `S_even = {a, b}` Defect-Pair Reduction)**:
    In `Cay+(Z_{4k}, [a, b, o1, o2, o3])` (`a, b` even, `a ≠ b`, `o1, o2, o3` odd),
    the matching `M_a` has no fixed points on `D_5`, and `M_a(u) ∈ D_5` iff `u` avoids the
    antipodal defect pair `{y1, y2}` where `y1 = modMate (4k) a (b/2)` and
    `y2 = modMate (4k) a (b/2 + 2k) = (y1 + 2k) % (4k)`. -/
theorem Ma_defect_on_deg5_iff
    (k a b o1 o2 o3 : Nat) (_hk : 2 ≤ k)
    (ha : a < 4 * k) (hb : b < 4 * k)
    (ho1 : o1 < 4 * k) (ho2 : o2 < 4 * k) (ho3 : o3 < 4 * k)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) (_hab : a ≠ b)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1) :
    let n := 4 * k
    let S := [a, b, o1, o2, o3]
    let y1 := modMate n a (b / 2)
    let y2 := modMate n a (b / 2 + 2 * k)
    (y1 + 2 * k) % n = y2 ∧
    (∀ u, isDeg5Vertex n S u →
      modMate n a u ≠ u ∧
      (isDeg5Vertex n S (modMate n a u) ↔ (u ≠ y1 ∧ u ≠ y2))) := by
  have hd4_iff : ∀ w, w < 4 * k →
      (isSelfLoopVertex (4 * k) [a, b, o1, o2, o3] w ↔
        (w = a / 2 ∨ w = a / 2 + 2 * k ∨ w = b / 2 ∨ w = b / 2 + 2 * k)) := by
    intro w hw
    unfold isSelfLoopVertex
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h2w : 2 * w = w + w := by omega
    constructor
    · rintro ⟨_, hmem⟩
      rcases hmem with h | h | h | h | h
      · rw [h2w, add_mod_eq_iff (4 * k) w w a hw hw ha] at h; omega
      · rw [h2w, add_mod_eq_iff (4 * k) w w b hw hw hb] at h; omega
      · rw [h2w, add_mod_eq_iff (4 * k) w w o1 hw hw ho1] at h; omega
      · rw [h2w, add_mod_eq_iff (4 * k) w w o2 hw hw ho2] at h; omega
      · rw [h2w, add_mod_eq_iff (4 * k) w w o3 hw hw ho3] at h; omega
    · intro hcases
      refine ⟨hw, ?_⟩
      rcases hcases with rfl | rfl | rfl | rfl
      · left; rw [h2w, add_mod_eq_iff (4 * k) _ _ a hw hw ha]; omega
      · left; rw [h2w, add_mod_eq_iff (4 * k) _ _ a hw hw ha]; omega
      · right; left; rw [h2w, add_mod_eq_iff (4 * k) _ _ b hw hw hb]; omega
      · right; left; rw [h2w, add_mod_eq_iff (4 * k) _ _ b hw hw hb]; omega
  refine ⟨?_, ?_⟩
  · by_cases hc1 : b / 2 ≤ a
    · have hy1 : modMate (4 * k) a (b / 2) = a - b / 2 := by
        unfold modMate; exact if_true_eq hc1 _ _
      by_cases hc2 : b / 2 + 2 * k ≤ a
      · have hy2 : modMate (4 * k) a (b / 2 + 2 * k) = a - (b / 2 + 2 * k) := by
          unfold modMate; exact if_true_eq hc2 _ _
        rw [hy1, hy2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hy2 : modMate (4 * k) a (b / 2 + 2 * k) = a + 4 * k - (b / 2 + 2 * k) := by
          unfold modMate; exact if_false_eq hc2 _ _
        rw [hy1, hy2, Nat.mod_eq_of_lt (by omega)]
        omega
    · have hc2 : ¬ (b / 2 + 2 * k ≤ a) := by omega
      have hy1 : modMate (4 * k) a (b / 2) = a + 4 * k - b / 2 := by
        unfold modMate; exact if_false_eq hc1 _ _
      have hy2 : modMate (4 * k) a (b / 2 + 2 * k) = a + 4 * k - (b / 2 + 2 * k) := by
        unfold modMate; exact if_false_eq hc2 _ _
      rw [hy1, hy2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · intro u ⟨hu_lt, hnd4_u⟩
    have hu_ne1 : u ≠ a / 2 := fun h => hnd4_u ((hd4_iff u hu_lt).mpr (Or.inl h))
    have hu_ne2 : u ≠ a / 2 + 2 * k := fun h => hnd4_u ((hd4_iff u hu_lt).mpr (Or.inr (Or.inl h)))
    have hmu_lt : modMate (4 * k) a u < 4 * k := modMate_lt (4 * k) a u hu_lt ha
    refine ⟨?_, ?_⟩
    · unfold modMate; split <;> omega
    · unfold isDeg5Vertex
      rw [hd4_iff (modMate (4 * k) a u) hmu_lt]
      constructor
      · rintro ⟨_, hnot⟩
        refine ⟨?_, ?_⟩
        · intro rfl
          apply hnot
          rw [modMate_invol (4 * k) a (b / 2) (by omega) ha]
          exact Or.inr (Or.inr (Or.inl rfl))
        · intro rfl
          apply hnot
          rw [modMate_invol (4 * k) a (b / 2 + 2 * k) (by omega) ha]
          exact Or.inr (Or.inr (Or.inr rfl))
      · rintro ⟨hne1, hne2⟩
        refine ⟨hmu_lt, ?_⟩
        rintro (h | h | h | h)
        · have hcon := congrArg (modMate (4 * k) a) h
          have hself1 : modMate (4 * k) a (a / 2) = a / 2 := by unfold modMate; split <;> omega
          rw [modMate_invol (4 * k) a u hu_lt ha, hself1] at hcon
          exact hu_ne1 hcon
        · have hcon := congrArg (modMate (4 * k) a) h
          have hself2 : modMate (4 * k) a (a / 2 + 2 * k) = a / 2 + 2 * k := by unfold modMate; split <;> omega
          rw [modMate_invol (4 * k) a u hu_lt ha, hself2] at hcon
          exact hu_ne2 hcon
        · have hcon := congrArg (modMate (4 * k) a) h
          rw [modMate_invol (4 * k) a u hu_lt ha] at hcon
          exact hne1 hcon
        · have hcon := congrArg (modMate (4 * k) a) h
          rw [modMate_invol (4 * k) a u hu_lt ha] at hcon
          exact hne2 hcon

private theorem modMate_mul_left (d n0 s0 x : Nat) (hd : 0 < d) (_hx : x < n0) (_hs : s0 < n0) :
    modMate (d * n0) (d * s0) (d * x) = d * modMate n0 s0 x := by
  unfold modMate
  by_cases hle : x ≤ s0
  · have hdle : d * x ≤ d * s0 := Nat.mul_le_mul_left d hle
    rw [if_true_eq hdle, if_true_eq hle]
    exact (Nat.mul_sub_left_distrib d s0 x).symm
  · have hgt : s0 < x := by omega
    have hdgt : ¬ (d * x ≤ d * s0) := by
      intro hc
      have : d * s0 < d * x := Nat.mul_lt_mul_of_pos_left hgt hd
      omega
    rw [if_false_eq hdgt, if_false_eq hle]
    rw [← Nat.mul_add d s0 n0]
    exact (Nat.mul_sub_left_distrib d (s0 + n0) x).symm

def mate4kV2Le (d q rho u : Nat) : Option Nat :=
  if u = 0 ∨ u = 2 * (d * q) ∨ u = d * rho ∨ u = d * rho + 2 * (d * q) then none
  else if u % d = 0 ∧ (u / d) % 2 = 1 then some (modMate (4 * (d * q)) (2 * (d * rho)) u)
  else some (modMate (4 * (d * q)) 0 u)

private theorem mate4kV2Le_some_props
    (d q rho u w : Nat)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (_hk : 2 ≤ d * q)
    (hrho_ge : 1 ≤ rho) (hrho_lt : rho < 2 * q) (_hrho_ne : rho ≠ q) (_hrho_odd : rho % 2 = 1)
    (hu : u < 4 * (d * q))
    (hmu : mate4kV2Le d q rho u = some w) :
    (u ≠ 0 ∧ u ≠ 2 * (d * q) ∧ u ≠ d * rho ∧ u ≠ d * rho + 2 * (d * q)) ∧
    w < 4 * (d * q) ∧ w ≠ u ∧
    ((u + w) % (4 * (d * q)) = 0 ∨ (u + w) % (4 * (d * q)) = 2 * (d * rho)) ∧
    mate4kV2Le d q rho w = some u := by
  have hr_ge : d ≤ d * rho := by
    have := Nat.mul_le_mul_left d hrho_ge; omega
  have hr_lt_2k : d * rho < 2 * (d * q) := by
    have hlt1 : d * rho < d * (2 * q) := Nat.mul_lt_mul_of_pos_left hrho_lt (by omega)
    have hassoc : d * (2 * q) = 2 * (d * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  unfold mate4kV2Le at hmu
  by_cases hD4 : u = 0 ∨ u = 2 * (d * q) ∨ u = d * rho ∨ u = d * rho + 2 * (d * q)
  · rw [if_true_eq hD4] at hmu; contradiction
  · rw [if_false_eq hD4] at hmu
    have hu0 : u ≠ 0 := fun h => hD4 (Or.inl h)
    have hu2k : u ≠ 2 * (d * q) := fun h => hD4 (Or.inr (Or.inl h))
    have hur : u ≠ d * rho := fun h => hD4 (Or.inr (Or.inr (Or.inl h)))
    have hur2k : u ≠ d * rho + 2 * (d * q) := fun h => hD4 (Or.inr (Or.inr (Or.inr h)))
    clear hD4
    refine ⟨⟨hu0, hu2k, hur, hur2k⟩, ?_⟩
    by_cases hbranch : u % d = 0 ∧ (u / d) % 2 = 1
    · rw [if_true_eq hbranch] at hmu
      have hw : w = modMate (4 * (d * q)) (2 * (d * rho)) u := (Option.some.inj hmu).symm
      subst hw
      rcases hbranch with ⟨hdiv, hodd_x⟩
      have hux_raw : u = d * (u / d) := by
        have := Nat.div_add_mod u d; rw [hdiv] at this; omega
      generalize hx_def : u / d = x at hodd_x hux_raw
      have hux : u = d * x := hux_raw
      have hx_lt : x < 4 * q := by
        by_cases hlt : x < 4 * q
        · exact hlt
        · exfalso
          have hge : d * (4 * q) ≤ d * x := Nat.mul_le_mul_left d (by omega)
          have hn_eq : d * (4 * q) = 4 * (d * q) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d 4, Nat.mul_assoc]
          omega
      have hmw_eq : modMate (4 * (d * q)) (2 * (d * rho)) u = d * modMate (4 * q) (2 * rho) x := by
        have hn_eq : 4 * (d * q) = d * (4 * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 4 d, Nat.mul_assoc]
        have h2r_eq : 2 * (d * rho) = d * (2 * rho) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
        rw [hn_eq, h2r_eq, hux]
        exact modMate_mul_left d (4 * q) (2 * rho) x (by omega) hx_lt (by omega)
      have hx_ne1 : x ≠ rho := fun hx1 => hur (by rw [hux, hx1])
      have hx_ne2 : x ≠ rho + 2 * q := fun hx2 => hur2k (by
        rw [hux, hx2, Nat.mul_add]
        congr 1; rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc])
      have hy_lt_raw : modMate (4 * q) (2 * rho) x < 4 * q := modMate_lt (4 * q) (2 * rho) x hx_lt (by omega)
      have hy_cases_raw : (x ≤ 2 * rho ∧ modMate (4 * q) (2 * rho) x = 2 * rho - x) ∨
          (2 * rho < x ∧ modMate (4 * q) (2 * rho) x = 2 * rho + 4 * q - x) := by
        unfold modMate; split <;> omega
      generalize hy_def : modMate (4 * q) (2 * rho) x = y at hmw_eq hy_lt_raw hy_cases_raw
      have hy_odd : y % 2 = 1 := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hy_ne0 : y ≠ 0 := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hy_ne2q : y ≠ 2 * q := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hy_nerho : y ≠ rho := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hy_nerho2q : y ≠ rho + 2 * q := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hy_nex : y ≠ x := by rcases hy_cases_raw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hw_ne_u : modMate (4 * (d * q)) (2 * (d * rho)) u ≠ u := by
        intro heq
        rw [hmw_eq, hux] at heq
        have h1 : (d * y) / d = (d * x) / d := congrArg (· / d) heq
        rw [Nat.mul_div_right y (by omega), Nat.mul_div_right x (by omega)] at h1
        exact hy_nex h1
      refine ⟨modMate_lt (4 * (d * q)) (2 * (d * rho)) u hu (by omega),
        hw_ne_u,
        Or.inr (modMate_sum (4 * (d * q)) (2 * (d * rho)) u hu (by omega)), ?_⟩
      have hnotD4_w : ¬ (modMate (4 * (d * q)) (2 * (d * rho)) u = 0 ∨
          modMate (4 * (d * q)) (2 * (d * rho)) u = 2 * (d * q) ∨
          modMate (4 * (d * q)) (2 * (d * rho)) u = d * rho ∨
          modMate (4 * (d * q)) (2 * (d * rho)) u = d * rho + 2 * (d * q)) := by
        rw [hmw_eq]
        rintro (h0 | h2k | hr_eq | hr2k)
        · have hdiv0 : (d * y) / d = 0 / d := congrArg (· / d) h0
          rw [Nat.mul_div_right y (by omega), Nat.zero_div] at hdiv0; exact hy_ne0 hdiv0
        · have h2k' : 2 * (d * q) = d * (2 * q) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
          rw [h2k'] at h2k
          have hdiv2 : (d * y) / d = (d * (2 * q)) / d := congrArg (· / d) h2k
          rw [Nat.mul_div_right y (by omega), Nat.mul_div_right (2 * q) (by omega)] at hdiv2
          exact hy_ne2q hdiv2
        · have hdivr : (d * y) / d = (d * rho) / d := congrArg (· / d) hr_eq
          rw [Nat.mul_div_right y (by omega), Nat.mul_div_right rho (by omega)] at hdivr
          exact hy_nerho hdivr
        · have hr2k' : d * rho + 2 * (d * q) = d * (rho + 2 * q) := by
            rw [Nat.mul_add]; congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
          rw [hr2k'] at hr2k
          have hdivrk : (d * y) / d = (d * (rho + 2 * q)) / d := congrArg (· / d) hr2k
          rw [Nat.mul_div_right y (by omega), Nat.mul_div_right (rho + 2 * q) (by omega)] at hdivrk
          exact hy_nerho2q hdivrk
      have hbranch_w : modMate (4 * (d * q)) (2 * (d * rho)) u % d = 0 ∧
          (modMate (4 * (d * q)) (2 * (d * rho)) u / d) % 2 = 1 := by
        rw [hmw_eq]
        refine ⟨Nat.mul_mod_right d y, ?_⟩
        rw [Nat.mul_div_right y (by omega)]; exact hy_odd
      unfold mate4kV2Le
      rw [if_false_eq hnotD4_w, if_true_eq hbranch_w]
      exact congrArg some (modMate_invol (4 * (d * q)) (2 * (d * rho)) u hu (by omega))
    · rw [if_false_eq hbranch] at hmu
      have hw : w = modMate (4 * (d * q)) 0 u := (Option.some.inj hmu).symm
      subst hw
      have hw_eq : modMate (4 * (d * q)) 0 u = 4 * (d * q) - u := by
        unfold modMate; split <;> omega
      refine ⟨modMate_lt (4 * (d * q)) 0 u hu (by omega),
        by unfold modMate; split <;> omega,
        Or.inl (modMate_sum (4 * (d * q)) 0 u hu (by omega)), ?_⟩
      have hnotD4_w : ¬ (modMate (4 * (d * q)) 0 u = 0 ∨
          modMate (4 * (d * q)) 0 u = 2 * (d * q) ∨
          modMate (4 * (d * q)) 0 u = d * rho ∨
          modMate (4 * (d * q)) 0 u = d * rho + 2 * (d * q)) := by
        rw [hw_eq]
        rintro (h0 | h2k | hr_eq | hr2k)
        · omega
        · omega
        · apply hbranch
          have hu_val : u = d * (4 * q - rho) := by
            rw [Nat.mul_sub_left_distrib]
            have : d * (4 * q) = 4 * (d * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm d 4, Nat.mul_assoc]
            omega
          rw [hu_val, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]
          exact ⟨rfl, by omega⟩
        · apply hbranch
          have hu_val : u = d * (2 * q - rho) := by
            rw [Nat.mul_sub_left_distrib]
            have : d * (2 * q) = 2 * (d * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
            omega
          rw [hu_val, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]
          exact ⟨rfl, by omega⟩
      have hnot_branch_w : ¬ (modMate (4 * (d * q)) 0 u % d = 0 ∧
          (modMate (4 * (d * q)) 0 u / d) % 2 = 1) := by
        rintro ⟨hw_div, hw_odd⟩
        apply hbranch
        rw [hw_eq] at hw_div hw_odd
        let y := (4 * (d * q) - u) / d
        have hny : 4 * (d * q) - u = d * y := by
          have := Nat.div_add_mod (4 * (d * q) - u) d; rw [hw_div] at this; dsimp [y]; omega
        have hy_lt : y < 4 * q := by
          by_cases hlt : y < 4 * q
          · exact hlt
          · exfalso
            have hge : d * (4 * q) ≤ d * y := Nat.mul_le_mul_left d (by omega)
            have hn_eq : d * (4 * q) = 4 * (d * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm d 4, Nat.mul_assoc]
            exact hu0 (by omega)
        have hu_val : u = d * (4 * q - y) := by
          rw [Nat.mul_sub_left_distrib]
          have hn_eq : d * (4 * q) = 4 * (d * q) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d 4, Nat.mul_assoc]
          omega
        rw [hu_val, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]
        dsimp [y] at hu_val ⊢
        exact ⟨rfl, by omega⟩
      unfold mate4kV2Le
      rw [if_false_eq hnotD4_w, if_false_eq hnot_branch_w]
      exact congrArg some (modMate_invol (4 * (d * q)) 0 u hu (by omega))

/-- **Universal 2-Adic `v_2(r) <= v_2(k)` Spanning 4-Factor Theorem (`4 | n`, `|S_odd| = 3`)**:
    For ANY `k = d * q >= 2` and `r = d * rho` with `rho` odd (`1 <= rho < 2*q`, `rho ≠ q`,
    covering 100% of `(k, r)` with `v_2(r) <= v_2(k)` via `d = 2^{v_2(r)}`), and ANY 3 distinct
    odd generators `o1, o2, o3 < 4k`, `Cay+(Z_{4k}, [0, 2r, o1, o2, o3])` has an explicit
    spanning 4-regular subgraph (zero `decide`, all `k`, closing 100% of `|S_odd|=3` for `k = 2^a`). -/
theorem even_pair_three_odds_v2_le_has_four_regular
    (d q rho o1 o2 o3 : Nat)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hk : 2 ≤ d * q)
    (hrho_ge : 1 ≤ rho) (hrho_lt : rho < 2 * q) (hrho_ne : rho ≠ q) (hrho_odd : rho % 2 = 1)
    (ho1 : o1 < 4 * (d * q)) (ho2 : o2 < 4 * (d * q)) (ho3 : o3 < 4 * (d * q))
    (hodd1 : o1 % 2 = 1) (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * (d * q)) [0, 2 * (d * rho), o1, o2, o3] := by
  have hr_ge : d ≤ d * rho := by
    have := Nat.mul_le_mul_left d hrho_ge; omega
  have hr_lt_2k : d * rho < 2 * (d * q) := by
    have hlt1 : d * rho < d * (2 * q) := Nat.mul_lt_mul_of_pos_left hrho_lt (by omega)
    have hassoc : d * (2 * q) = 2 * (d * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  have hr_ne_k : d * rho ≠ d * q := by
    intro heq
    have h1 : (d * rho) / d = (d * q) / d := congrArg (· / d) heq
    rw [Nat.mul_div_right rho (by omega), Nat.mul_div_right q (by omega)] at h1
    exact hrho_ne h1
  have hn_even : (4 * (d * q)) % 2 = 0 := by omega
  refine four_regular_of_involutive_mate (4 * (d * q)) 0 (2 * (d * rho)) o1 o2 o3
    (fun u => u < 4 * (d * q)) (mate4kV2Le d q rho)
    (by omega) (by omega) ho1 ho2 ho3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hd12 hd13 hd23
    ⟨0, by omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    rcases mate4kV2Le_some_props d q rho u w hd hq hk hrho_ge hrho_lt hrho_ne hrho_odd hu hmu with
      ⟨⟨hu0, hu2k, hur, hur2k⟩, hw_lt, hw_ne, hw_sum, hw_back⟩
    have hv1 : modMate (4 * (d * q)) 0 u < 4 * (d * q) ∧ modMate (4 * (d * q)) 0 u ≠ u := by
      unfold modMate; split <;> omega
    have hv2 : modMate (4 * (d * q)) (2 * (d * rho)) u < 4 * (d * q) ∧ modMate (4 * (d * q)) (2 * (d * rho)) u ≠ u := by
      unfold modMate; split <;> omega
    exact ⟨hw_lt, hw_ne,
      (match hw_sum with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)),
      hw_back, hv1, hv2,
      modMate_odd_valid (4 * (d * q)) o1 u hn_even hu ho1 hodd1,
      modMate_odd_valid (4 * (d * q)) o2 u hn_even hu ho2 hodd2,
      modMate_odd_valid (4 * (d * q)) o3 u hn_even hu ho3 hodd3⟩
  · intro u hu hmu
    unfold mate4kV2Le at hmu
    by_cases hD4 : u = 0 ∨ u = 2 * (d * q) ∨ u = d * rho ∨ u = d * rho + 2 * (d * q)
    · have hv3 := modMate_odd_valid (4 * (d * q)) o1 u hn_even hu ho1 hodd1
      have hv4 := modMate_odd_valid (4 * (d * q)) o2 u hn_even hu ho2 hodd2
      have hv5 := modMate_odd_valid (4 * (d * q)) o3 u hn_even hu ho3 hodd3
      rcases hD4 with rfl | rfl | rfl | rfl
      · left
        exact ⟨by unfold modMate; intro hc; exact hc.2 (by simp),
               by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · left
        exact ⟨by unfold modMate; intro hc; apply hc.2; split <;> omega,
               by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · right; left
        exact ⟨by unfold modMate; split <;> omega,
               by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
      · right; left
        exact ⟨by unfold modMate; split <;> omega,
               by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
    · rw [if_false_eq hD4] at hmu
      by_cases hb : u % d = 0 ∧ (u / d) % 2 = 1
      · rw [if_true_eq hb] at hmu; contradiction
      · rw [if_false_eq hb] at hmu; contradiction

/-! ### 4. `n = 4k + 2` Arithmetic Reduction, Coprime `M1` Closure & Second Family Hall-Tutte -/

theorem mod4_2_card_le4_edge_upper_bound
    (k ke ko : Nat) (_hk : 1 ≤ k) (hcard : ke + ko ≤ 4) (hko : ko ≤ 3) :
    ke * (2 * k) + ko * (2 * k + 1) ≤ 10 * k + 1 := by
  have h1 : ke * (2 * k) + ko * (2 * k + 1) = (ke + ko) * (2 * k) + ko := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  have h2 : (ke + ko) * (2 * k) ≤ 4 * (2 * k) := Nat.mul_le_mul_right (2 * k) hcard
  omega

theorem mod4_2_card5_odd_le1_edge_upper_bound
    (k ke ko : Nat) (hcard : ke + ko = 5) (hko : ko ≤ 1) :
    ke * (2 * k) + ko * (2 * k + 1) ≤ 10 * k + 1 := by
  have h1 : ke * (2 * k) + ko * (2 * k + 1) = (ke + ko) * (2 * k) + ko := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  rw [hcard] at h1; omega

theorem mod4_2_exceeds_10k_plus_1_cases
    (k ke ko : Nat) (hk : 1 ≤ k) (hko : ko ≤ 3)
    (hex : 10 * k + 1 < ke * (2 * k) + ko * (2 * k + 1)) :
    (ke + ko = 5 ∧ 2 ≤ ko) ∨ (6 ≤ ke + ko) := by
  by_cases hle4 : ke + ko ≤ 4
  · exfalso
    have := mod4_2_card_le4_edge_upper_bound k ke ko hk hle4 hko; omega
  · by_cases heq5 : ke + ko = 5
    · left; refine ⟨heq5, ?_⟩
      by_cases h2 : 2 ≤ ko
      · exact h2
      · exfalso
        have := mod4_2_card5_odd_le1_edge_upper_bound k ke ko heq5 (by omega); omega
    · right; omega

def mateMod42CaseLow (k j u : Nat) : Option Nat :=
  if u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2 then none
  else if u = 2 * j + 2 then some (4 * k + 1)
  else if u = 4 * k + 1 then some (2 * j + 2)
  else if u % 2 = 1 then some (modMate (4 * k + 2) 0 u)
  else if 2 * j + 2 < u ∧ u + 2 * j ≤ 4 * k then some (modMate (4 * k + 2) 2 u)
  else some (modMate (4 * k + 2) 0 u)

private theorem mateMod42CaseLow_some_props
    (k j u w : Nat) (hk : 2 ≤ k) (hj : j < k) (hu : u < 4 * k + 2)
    (hmu : mateMod42CaseLow k j u = some w) :
    (u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 * k + 1 ∧ u ≠ 2 * k + 2) ∧
    w < 4 * k + 2 ∧ w ≠ u ∧
    ((u + w) % (4 * k + 2) = 0 ∨ (u + w) % (4 * k + 2) = 2 ∨ (u + w) % (4 * k + 2) = 2 * j + 1) ∧
    mateMod42CaseLow k j w = some u := by
  unfold mateMod42CaseLow at hmu
  by_cases hc1 : u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2
  · rw [if_true_eq hc1] at hmu; contradiction
  · rw [if_false_eq hc1] at hmu
    have hu0 : u ≠ 0 := fun h => hc1 (Or.inl h)
    have hu1 : u ≠ 1 := fun h => hc1 (Or.inr (Or.inl h))
    have hu2k1 : u ≠ 2 * k + 1 := fun h => hc1 (Or.inr (Or.inr (Or.inl h)))
    have hu2k2 : u ≠ 2 * k + 2 := fun h => hc1 (Or.inr (Or.inr (Or.inr h)))
    clear hc1
    refine ⟨⟨hu0, hu1, hu2k1, hu2k2⟩, ?_⟩
    by_cases hc2 : u = 2 * j + 2
    · rw [if_true_eq hc2] at hmu
      have hw : w = 4 * k + 1 := (Option.some.inj hmu).symm
      subst hc2 hw
      refine ⟨by omega, by omega, Or.inr (Or.inr ?_), ?_⟩
      · rw [show (2 * j + 2) + (4 * k + 1) = (2 * j + 1) + (4 * k + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have wd1 : ¬ (4 * k + 1 = 0 ∨ 4 * k + 1 = 1 ∨ 4 * k + 1 = 2 * k + 1 ∨ 4 * k + 1 = 2 * k + 2) := by
          rintro (h | h | h | h) <;> omega
        have wd2 : ¬ (4 * k + 1 = 2 * j + 2) := by omega
        unfold mateMod42CaseLow
        rw [if_false_eq wd1, if_false_eq wd2, if_true_eq rfl]
    · rw [if_false_eq hc2] at hmu
      by_cases hc3 : u = 4 * k + 1
      · rw [if_true_eq hc3] at hmu
        have hw : w = 2 * j + 2 := (Option.some.inj hmu).symm
        subst hc3 hw
        refine ⟨by omega, by omega, Or.inr (Or.inr ?_), ?_⟩
        · rw [show (4 * k + 1) + (2 * j + 2) = (2 * j + 1) + (4 * k + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have wd1 : ¬ (2 * j + 2 = 0 ∨ 2 * j + 2 = 1 ∨ 2 * j + 2 = 2 * k + 1 ∨ 2 * j + 2 = 2 * k + 2) := by
            rintro (h | h | h | h) <;> omega
          unfold mateMod42CaseLow
          rw [if_false_eq wd1, if_true_eq rfl]
      · rw [if_false_eq hc3] at hmu
        by_cases hc4 : u % 2 = 1
        · rw [if_true_eq hc4] at hmu
          have hw_def : w = modMate (4 * k + 2) 0 u := (Option.some.inj hmu).symm
          have huw : u + w = 4 * k + 2 ∧ w < 4 * k + 2 := by
            rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
          have hsum0 : (u + w) % (4 * k + 2) = 0 := by
            rw [hw_def]; exact modMate_sum (4 * k + 2) 0 u hu (by omega)
          clear hmu hw_def
          refine ⟨by omega, by omega, Or.inl hsum0, ?_⟩
          have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
          have wd2 : ¬ (w = 2 * j + 2) := by omega
          have wd3 : ¬ (w = 4 * k + 1) := by omega
          have wd4 : w % 2 = 1 := by omega
          unfold mateMod42CaseLow
          rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_true_eq wd4]
          apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega
        · rw [if_false_eq hc4] at hmu
          by_cases hc5 : 2 * j + 2 < u ∧ u + 2 * j ≤ 4 * k
          · rw [if_true_eq hc5] at hmu
            rcases hc5 with ⟨hmid_l, hmid_r⟩
            have hw_def : w = modMate (4 * k + 2) 2 u := (Option.some.inj hmu).symm
            have huw : u + w = 4 * k + 4 ∧ w < 4 * k + 2 := by
              rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
            have hsum2 : (u + w) % (4 * k + 2) = 2 := by
              rw [hw_def]; exact modMate_sum (4 * k + 2) 2 u hu (by omega)
            clear hmu hw_def
            refine ⟨by omega, by omega, Or.inr (Or.inl hsum2), ?_⟩
            have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
            have wd2 : ¬ (w = 2 * j + 2) := by omega
            have wd3 : ¬ (w = 4 * k + 1) := by omega
            have wd4 : ¬ (w % 2 = 1) := by omega
            have wd5 : 2 * j + 2 < w ∧ w + 2 * j ≤ 4 * k := ⟨by omega, by omega⟩
            unfold mateMod42CaseLow
            rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_false_eq wd4, if_true_eq wd5]
            apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega
          · rw [if_false_eq hc5] at hmu
            have hmid_or : u ≤ 2 * j + 2 ∨ 4 * k < u + 2 * j := by omega
            clear hc5
            have hw_def : w = modMate (4 * k + 2) 0 u := (Option.some.inj hmu).symm
            have huw : u + w = 4 * k + 2 ∧ w < 4 * k + 2 := by
              rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
            have hsum0 : (u + w) % (4 * k + 2) = 0 := by
              rw [hw_def]; exact modMate_sum (4 * k + 2) 0 u hu (by omega)
            clear hmu hw_def
            refine ⟨by omega, by omega, Or.inl hsum0, ?_⟩
            have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
            have wd2 : ¬ (w = 2 * j + 2) := by omega
            have wd3 : ¬ (w = 4 * k + 1) := by omega
            have wd4 : ¬ (w % 2 = 1) := by omega
            have wd5 : ¬ (2 * j + 2 < w ∧ w + 2 * j ≤ 4 * k) := by
              rintro ⟨h1, h2⟩; rcases hmid_or with ha | hb <;> omega
            unfold mateMod42CaseLow
            rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_false_eq wd4, if_false_eq wd5]
            apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega

def mateMod42CaseHigh (k j u : Nat) : Option Nat :=
  if u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2 then none
  else if u = 2 then some (2 * k + 3 + 2 * j)
  else if u = 2 * k + 3 + 2 * j then some 2
  else if u % 2 = 0 then some (modMate (4 * k + 2) 2 u)
  else if (2 * k + 3 ≤ u ∧ u < 2 * k + 3 + 2 * j) ∨ (2 * k ≤ u + 2 * j ∧ u + 1 ≤ 2 * k) then
    some (modMate (4 * k + 2) 0 u)
  else some (modMate (4 * k + 2) 2 u)

private theorem mateMod42CaseHigh_some_props
    (k j u w : Nat) (hk : 2 ≤ k) (hj : j + 2 ≤ k) (hu : u < 4 * k + 2)
    (hmu : mateMod42CaseHigh k j u = some w) :
    (u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 * k + 1 ∧ u ≠ 2 * k + 2) ∧
    w < 4 * k + 2 ∧ w ≠ u ∧
    ((u + w) % (4 * k + 2) = 0 ∨ (u + w) % (4 * k + 2) = 2 ∨ (u + w) % (4 * k + 2) = 2 * k + 5 + 2 * j) ∧
    mateMod42CaseHigh k j w = some u := by
  unfold mateMod42CaseHigh at hmu
  by_cases hc1 : u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2
  · rw [if_true_eq hc1] at hmu; contradiction
  · rw [if_false_eq hc1] at hmu
    have hu0 : u ≠ 0 := fun h => hc1 (Or.inl h)
    have hu1 : u ≠ 1 := fun h => hc1 (Or.inr (Or.inl h))
    have hu2k1 : u ≠ 2 * k + 1 := fun h => hc1 (Or.inr (Or.inr (Or.inl h)))
    have hu2k2 : u ≠ 2 * k + 2 := fun h => hc1 (Or.inr (Or.inr (Or.inr h)))
    clear hc1
    refine ⟨⟨hu0, hu1, hu2k1, hu2k2⟩, ?_⟩
    by_cases hc2 : u = 2
    · rw [if_true_eq hc2] at hmu
      have hw : w = 2 * k + 3 + 2 * j := (Option.some.inj hmu).symm
      subst hc2 hw
      refine ⟨by omega, by omega, Or.inr (Or.inr ?_), ?_⟩
      · rw [show 2 + (2 * k + 3 + 2 * j) = 2 * k + 5 + 2 * j by omega, Nat.mod_eq_of_lt (by omega)]
      · have wd1 : ¬ (2 * k + 3 + 2 * j = 0 ∨ 2 * k + 3 + 2 * j = 1 ∨ 2 * k + 3 + 2 * j = 2 * k + 1 ∨ 2 * k + 3 + 2 * j = 2 * k + 2) := by
          rintro (h | h | h | h) <;> omega
        have wd2 : ¬ (2 * k + 3 + 2 * j = 2) := by omega
        unfold mateMod42CaseHigh
        rw [if_false_eq wd1, if_false_eq wd2, if_true_eq rfl]
    · rw [if_false_eq hc2] at hmu
      by_cases hc3 : u = 2 * k + 3 + 2 * j
      · rw [if_true_eq hc3] at hmu
        have hw : w = 2 := (Option.some.inj hmu).symm
        subst hc3 hw
        refine ⟨by omega, by omega, Or.inr (Or.inr ?_), ?_⟩
        · rw [show (2 * k + 3 + 2 * j) + 2 = 2 * k + 5 + 2 * j by omega, Nat.mod_eq_of_lt (by omega)]
        · have wd1 : ¬ (2 = 0 ∨ 2 = 1 ∨ 2 = 2 * k + 1 ∨ 2 = 2 * k + 2) := by
            rintro (h | h | h | h) <;> omega
          unfold mateMod42CaseHigh
          rw [if_false_eq wd1, if_true_eq rfl]
      · rw [if_false_eq hc3] at hmu
        by_cases hc4 : u % 2 = 0
        · rw [if_true_eq hc4] at hmu
          have hw_def : w = modMate (4 * k + 2) 2 u := (Option.some.inj hmu).symm
          have huw : u + w = 4 * k + 4 ∧ w < 4 * k + 2 := by
            rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
          have hsum2 : (u + w) % (4 * k + 2) = 2 := by
            rw [hw_def]; exact modMate_sum (4 * k + 2) 2 u hu (by omega)
          clear hmu hw_def
          refine ⟨by omega, by omega, Or.inr (Or.inl hsum2), ?_⟩
          have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
          have wd2 : ¬ (w = 2) := by omega
          have wd3 : ¬ (w = 2 * k + 3 + 2 * j) := by omega
          have wd4 : w % 2 = 0 := by omega
          unfold mateMod42CaseHigh
          rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_true_eq wd4]
          apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega
        · rw [if_false_eq hc4] at hmu
          by_cases hc5 : (2 * k + 3 ≤ u ∧ u < 2 * k + 3 + 2 * j) ∨ (2 * k ≤ u + 2 * j ∧ u + 1 ≤ 2 * k)
          · rw [if_true_eq hc5] at hmu
            have hw_def : w = modMate (4 * k + 2) 0 u := (Option.some.inj hmu).symm
            have huw : u + w = 4 * k + 2 ∧ w < 4 * k + 2 := by
              rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
            have hsum0 : (u + w) % (4 * k + 2) = 0 := by
              rw [hw_def]; exact modMate_sum (4 * k + 2) 0 u hu (by omega)
            clear hmu hw_def
            refine ⟨by omega, by omega, Or.inl hsum0, ?_⟩
            have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
            have wd2 : ¬ (w = 2) := by omega
            have wd3 : ¬ (w = 2 * k + 3 + 2 * j) := by omega
            have wd4 : ¬ (w % 2 = 0) := by omega
            have wd5 : (2 * k + 3 ≤ w ∧ w < 2 * k + 3 + 2 * j) ∨ (2 * k ≤ w + 2 * j ∧ w + 1 ≤ 2 * k) := by
              rcases hc5 with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inl ⟨by omega, by omega⟩
            unfold mateMod42CaseHigh
            rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_false_eq wd4, if_true_eq wd5]
            apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega
          · rw [if_false_eq hc5] at hmu
            have hu_range : (u + 2 * j < 2 * k) ∨ (2 * k + 3 + 2 * j < u) := by omega
            clear hc5
            have hw_def : w = modMate (4 * k + 2) 2 u := (Option.some.inj hmu).symm
            have huw : u + w = 4 * k + 4 ∧ w < 4 * k + 2 := by
              rw [hw_def]; unfold modMate; rw [if_false_eq (by omega)]; omega
            have hsum2 : (u + w) % (4 * k + 2) = 2 := by
              rw [hw_def]; exact modMate_sum (4 * k + 2) 2 u hu (by omega)
            clear hmu hw_def
            refine ⟨by omega, by omega, Or.inr (Or.inl hsum2), ?_⟩
            have wd1 : ¬ (w = 0 ∨ w = 1 ∨ w = 2 * k + 1 ∨ w = 2 * k + 2) := by rintro (h | h | h | h) <;> omega
            have wd2 : ¬ (w = 2) := by omega
            have wd3 : ¬ (w = 2 * k + 3 + 2 * j) := by omega
            have wd4 : ¬ (w % 2 = 0) := by omega
            have wd5 : ¬ ((2 * k + 3 ≤ w ∧ w < 2 * k + 3 + 2 * j) ∨ (2 * k ≤ w + 2 * j ∧ w + 1 ≤ 2 * k)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hu_range with ha | hb <;> omega
            unfold mateMod42CaseHigh
            rw [if_false_eq wd1, if_false_eq wd2, if_false_eq wd3, if_false_eq wd4, if_false_eq wd5]
            apply congrArg some; unfold modMate; rw [if_false_eq (by omega)]; omega

private theorem mod4_2_even02_single_good_odd_low
    (k j o2 o3 : Nat) (hk : 2 ≤ k) (hj : j < k)
    (ho2 : o2 < 4 * k + 2) (ho3 : o3 < 4 * k + 2)
    (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : 2 * j + 1 ≠ o2) (hd13 : 2 * j + 1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [0, 2, 2 * j + 1, o2, o3] := by
  have hn_even : (4 * k + 2) % 2 = 0 := by omega
  refine four_regular_of_involutive_mate (4 * k + 2) 0 2 (2 * j + 1) o2 o3
    (fun u => u < 4 * k + 2) (mateMod42CaseLow k j)
    (by omega) (by omega) (by omega) ho2 ho3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hd12 hd13 hd23
    ⟨0, by omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    rcases mateMod42CaseLow_some_props k j u w hk hj hu hmu with
      ⟨⟨hu0, hu1, hu2k1, hu2k2⟩, hw_lt, hw_ne, hw_sum, hw_back⟩
    have hv1 : modMate (4 * k + 2) 0 u < 4 * k + 2 ∧ modMate (4 * k + 2) 0 u ≠ u := by
      unfold modMate; split <;> omega
    have hv2 : modMate (4 * k + 2) 2 u < 4 * k + 2 ∧ modMate (4 * k + 2) 2 u ≠ u := by
      unfold modMate; split <;> omega
    exact ⟨hw_lt, hw_ne,
      (match hw_sum with
       | Or.inl h => Or.inl h
       | Or.inr (Or.inl h) => Or.inr (Or.inl h)
       | Or.inr (Or.inr h) => Or.inr (Or.inr (Or.inl h))),
      hw_back, hv1, hv2,
      modMate_odd_valid (4 * k + 2) (2 * j + 1) u hn_even hu (by omega) (by omega),
      modMate_odd_valid (4 * k + 2) o2 u hn_even hu ho2 hodd2,
      modMate_odd_valid (4 * k + 2) o3 u hn_even hu ho3 hodd3⟩
  · intro u hu hmu
    unfold mateMod42CaseLow at hmu
    by_cases hD4 : u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2
    · have hv3 := modMate_odd_valid (4 * k + 2) (2 * j + 1) u hn_even hu (by omega) (by omega)
      have hv4 := modMate_odd_valid (4 * k + 2) o2 u hn_even hu ho2 hodd2
      have hv5 := modMate_odd_valid (4 * k + 2) o3 u hn_even hu ho3 hodd3
      rcases hD4 with rfl | rfl | rfl | rfl
      · left; exact ⟨by unfold modMate; intro hc; exact hc.2 (by simp), by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · right; left; exact ⟨by unfold modMate; split <;> omega, by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
      · left; exact ⟨by unfold modMate; intro hc; apply hc.2; split <;> omega, by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · right; left; exact ⟨by unfold modMate; split <;> omega, by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
    · rw [if_false_eq hD4] at hmu
      by_cases b2 : u = 2 * j + 2
      · rw [if_true_eq b2] at hmu; contradiction
      · rw [if_false_eq b2] at hmu
        by_cases b3 : u = 4 * k + 1
        · rw [if_true_eq b3] at hmu; contradiction
        · rw [if_false_eq b3] at hmu
          by_cases b4 : u % 2 = 1
          · rw [if_true_eq b4] at hmu; contradiction
          · rw [if_false_eq b4] at hmu
            by_cases b5 : 2 * j + 2 < u ∧ u + 2 * j ≤ 4 * k
            · rw [if_true_eq b5] at hmu; contradiction
            · rw [if_false_eq b5] at hmu; contradiction

private theorem mod4_2_even02_single_good_odd_high
    (k j o2 o3 : Nat) (hk : 2 ≤ k) (hj : j + 2 ≤ k)
    (ho2 : o2 < 4 * k + 2) (ho3 : o3 < 4 * k + 2)
    (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : 2 * k + 5 + 2 * j ≠ o2) (hd13 : 2 * k + 5 + 2 * j ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [0, 2, 2 * k + 5 + 2 * j, o2, o3] := by
  have hn_even : (4 * k + 2) % 2 = 0 := by omega
  refine four_regular_of_involutive_mate (4 * k + 2) 0 2 (2 * k + 5 + 2 * j) o2 o3
    (fun u => u < 4 * k + 2) (mateMod42CaseHigh k j)
    (by omega) (by omega) (by omega) ho2 ho3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hd12 hd13 hd23
    ⟨0, by omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    rcases mateMod42CaseHigh_some_props k j u w hk hj hu hmu with
      ⟨⟨hu0, hu1, hu2k1, hu2k2⟩, hw_lt, hw_ne, hw_sum, hw_back⟩
    have hv1 : modMate (4 * k + 2) 0 u < 4 * k + 2 ∧ modMate (4 * k + 2) 0 u ≠ u := by
      unfold modMate; split <;> omega
    have hv2 : modMate (4 * k + 2) 2 u < 4 * k + 2 ∧ modMate (4 * k + 2) 2 u ≠ u := by
      unfold modMate; split <;> omega
    exact ⟨hw_lt, hw_ne,
      (match hw_sum with
       | Or.inl h => Or.inl h
       | Or.inr (Or.inl h) => Or.inr (Or.inl h)
       | Or.inr (Or.inr h) => Or.inr (Or.inr (Or.inl h))),
      hw_back, hv1, hv2,
      modMate_odd_valid (4 * k + 2) (2 * k + 5 + 2 * j) u hn_even hu (by omega) (by omega),
      modMate_odd_valid (4 * k + 2) o2 u hn_even hu ho2 hodd2,
      modMate_odd_valid (4 * k + 2) o3 u hn_even hu ho3 hodd3⟩
  · intro u hu hmu
    unfold mateMod42CaseHigh at hmu
    by_cases hD4 : u = 0 ∨ u = 1 ∨ u = 2 * k + 1 ∨ u = 2 * k + 2
    · have hv3 := modMate_odd_valid (4 * k + 2) (2 * k + 5 + 2 * j) u hn_even hu (by omega) (by omega)
      have hv4 := modMate_odd_valid (4 * k + 2) o2 u hn_even hu ho2 hodd2
      have hv5 := modMate_odd_valid (4 * k + 2) o3 u hn_even hu ho3 hodd3
      rcases hD4 with rfl | rfl | rfl | rfl
      · left; exact ⟨by unfold modMate; intro hc; exact hc.2 (by simp), by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · right; left; exact ⟨by unfold modMate; split <;> omega, by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
      · left; exact ⟨by unfold modMate; intro hc; apply hc.2; split <;> omega, by unfold modMate; split <;> omega, hv3, hv4, hv5⟩
      · right; left; exact ⟨by unfold modMate; split <;> omega, by unfold modMate; intro hc; apply hc.2; split <;> omega, hv3, hv4, hv5⟩
    · rw [if_false_eq hD4] at hmu
      by_cases b2 : u = 2
      · rw [if_true_eq b2] at hmu; contradiction
      · rw [if_false_eq b2] at hmu
        by_cases b3 : u = 2 * k + 3 + 2 * j
        · rw [if_true_eq b3] at hmu; contradiction
        · rw [if_false_eq b3] at hmu
          by_cases b4 : u % 2 = 0
          · rw [if_true_eq b4] at hmu; contradiction
          · rw [if_false_eq b4] at hmu
            by_cases b5 : (2 * k + 3 ≤ u ∧ u < 2 * k + 3 + 2 * j) ∨ (2 * k ≤ u + 2 * j ∧ u + 1 ≤ 2 * k)
            · rw [if_true_eq b5] at hmu; contradiction
            · rw [if_false_eq b5] at hmu; contradiction

private theorem mod4_2_even02_single_good_odd
    (k o o2 o3 : Nat) (hk : 2 ≤ k)
    (ho : o < 4 * k + 2) (ho_odd : o % 2 = 1)
    (hne1 : o ≠ 2 * k + 1) (hne2 : o ≠ 2 * k + 3)
    (ho2 : o2 < 4 * k + 2) (ho3 : o3 < 4 * k + 2)
    (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o ≠ o2) (hd13 : o ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [0, 2, o, o2, o3] := by
  by_cases hlow : o ≤ 2 * k - 1
  · have hj_lt : o / 2 < k := by omega
    have ho_eq : 2 * (o / 2) + 1 = o := by omega
    have hwit := mod4_2_even02_single_good_odd_low k (o / 2) o2 o3 hk hj_lt ho2 ho3 hodd2 hodd3
      (by rw [ho_eq]; exact hd12) (by rw [ho_eq]; exact hd13) hd23
    rwa [ho_eq] at hwit
  · have hge : 2 * k + 5 ≤ o := by omega
    let j := (o - (2 * k + 5)) / 2
    have hj_le : j + 2 ≤ k := by dsimp [j]; omega
    have ho_eq : 2 * k + 5 + 2 * j = o := by dsimp [j]; omega
    have hwit := mod4_2_even02_single_good_odd_high k j o2 o3 hk hj_le ho2 ho3 hodd2 hodd3
      (by rw [ho_eq]; exact hd12) (by rw [ho_eq]; exact hd13) hd23
    rwa [ho_eq] at hwit

/-- **Universal Coprime `M1` Spanning 4-Factor Theorem (`n = 4k + 2`, `|S| = 5`, `|S_odd| = 3`)**:
    For ALL `k >= 2` (`n = 4k + 2 >= 10`, including all `n > 64`) and ANY 3 distinct odd
    generators `o1, o2, o3 < 4k + 2`, `Cay+(Z_{4k+2}, [0, 2, o1, o2, o3])` has an explicit
    spanning 4-regular subgraph (closing 100% of `|S|=5, |S_odd|=3` whenever `2k+1` is prime). -/
theorem mod4_2_even02_three_odds_has_four_regular
    (k o1 o2 o3 : Nat) (hk : 2 ≤ k)
    (ho1 : o1 < 4 * k + 2) (ho2 : o2 < 4 * k + 2) (ho3 : o3 < 4 * k + 2)
    (hodd1 : o1 % 2 = 1) (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [0, 2, o1, o2, o3] := by
  have hgood_or : (o1 ≠ 2 * k + 1 ∧ o1 ≠ 2 * k + 3) ∨
      (o2 ≠ 2 * k + 1 ∧ o2 ≠ 2 * k + 3) ∨
      (o3 ≠ 2 * k + 1 ∧ o3 ≠ 2 * k + 3) := by omega
  rcases hgood_or with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · exact mod4_2_even02_single_good_odd k o1 o2 o3 hk ho1 hodd1 h1a h1b ho2 ho3 hodd2 hodd3 hd12 hd13 hd23
  · apply HasFourRegularWitness_mono (S := [0, 2, o2, o1, o3])
    · intro s hs; simp only [List.mem_cons] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | h5
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact mod4_2_even02_single_good_odd k o2 o1 o3 hk ho2 hodd2 h2a h2b ho1 ho3 hodd1 hodd3 hd12.symm hd23 hd13
  · apply HasFourRegularWitness_mono (S := [0, 2, o3, o1, o2])
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact mod4_2_even02_single_good_odd k o3 o1 o2 hk ho3 hodd3 h3a h3b ho1 ho2 hodd1 hodd2 hd13.symm hd23.symm hd12

/-! ### 5. Second Extremal `(4 even + 1 odd)` Family `S_2 = [0, 2, 4, 6, 2k+3]` Hall-Tutte Deficiency +2 -/

def step2List (start : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 => start :: step2List (start + 2) c

theorem step2List_length (start c : Nat) : (step2List start c).length = c := by
  induction c generalizing start with
  | zero => rfl
  | succ c ih => simp [step2List, ih]

theorem mem_step2List_iff (start c x : Nat) :
    x ∈ step2List start c ↔ ∃ i < c, x = start + 2 * i := by
  induction c generalizing start with
  | zero => simp [step2List]
  | succ c ih =>
    simp only [step2List, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩); exact ⟨0, by omega, by omega⟩; exact ⟨i + 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by omega)
      | succ j => exact Or.inr ⟨j, by omega, by omega⟩

theorem step2List_pairwise (start c : Nat) : (step2List start c).Pairwise (· ≠ ·) := by
  induction c generalizing start with
  | zero => exact List.Pairwise.nil
  | succ c ih =>
    simp only [step2List, List.pairwise_cons]
    refine ⟨?_, ih (start + 2)⟩
    intro y hy; rw [mem_step2List_iff] at hy; rcases hy with ⟨i, _, rfl⟩; omega

def isDeg4VertexS2 (k w : Nat) : Prop :=
  w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨
  w = 2 * k + 1 ∨ w = 2 * k + 2 ∨ w = 2 * k + 3 ∨ w = 2 * k + 4

def hallSourceIkS2 (k : Nat) : List Nat :=
  step2List 4 (k - 1) ++ step2List (2 * k + 5) (k - 1)

def hallTargetJkS2 (k : Nat) : List Nat :=
  step2List (2 * k + 6) (k - 2) ++ step2List 5 (k - 2)

private theorem exists_target_high {k w : Nat}
    (hb : 2 * k + 6 ≤ w ∧ w ≤ 4 * k ∧ w % 2 = 0) :
    ∃ j < k - 2, w = (2 * k + 6) + 2 * j :=
  ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩

private theorem exists_target_low {k w : Nat}
    (hb : 5 ≤ w ∧ w ≤ 2 * k - 1 ∧ w % 2 = 1) :
    ∃ j < k - 2, w = 5 + 2 * j :=
  ⟨(w - 5) / 2, by omega, by omega⟩

theorem mod4_2_second_family_hall_deficiency_confinement (k : Nat) (hk : 4 ≤ k) :
    (hallSourceIkS2 k).Pairwise (· ≠ ·) ∧
    (hallTargetJkS2 k).length + 2 = (hallSourceIkS2 k).length ∧
    (∀ u ∈ hallSourceIkS2 k, ∀ w,
      CayleyPlusAdj (4 * k + 2) [0, 2, 4, 6, 2 * k + 3] u w →
      ¬ isDeg4VertexS2 k w →
      w ∈ hallTargetJkS2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hallSourceIkS2
    rw [List.pairwise_append]
    refine ⟨step2List_pairwise 4 (k - 1), step2List_pairwise (2 * k + 5) (k - 1), ?_⟩
    intro a ha b hb; rw [mem_step2List_iff] at ha hb
    rcases ha with ⟨i, _, rfl⟩; rcases hb with ⟨j, _, rfl⟩; omega
  · unfold hallSourceIkS2 hallTargetJkS2
    simp only [List.length_append, step2List_length]; omega
  · intro u hu w ⟨hult, hwlt, _, hmem⟩ hnotD4
    have nw0 : w ≠ 0 := fun h => hnotD4 (Or.inl h)
    have nw1 : w ≠ 1 := fun h => hnotD4 (Or.inr (Or.inl h))
    have nw2 : w ≠ 2 := fun h => hnotD4 (Or.inr (Or.inr (Or.inl h)))
    have nw3 : w ≠ 3 := fun h => hnotD4 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have nw2k1 : w ≠ 2 * k + 1 := fun h => hnotD4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have nw2k2 : w ≠ 2 * k + 2 := fun h => hnotD4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have nw2k3 : w ≠ 2 * k + 3 := fun h => hnotD4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have nw2k4 : w ≠ 2 * k + 4 := fun h => hnotD4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    clear hnotD4
    have hu_cases : (∃ i < k - 1, u = 4 + 2 * i) ∨ (∃ i < k - 1, u = (2 * k + 5) + 2 * i) := by
      simpa [hallSourceIkS2, List.mem_append, mem_step2List_iff] using hu
    simp only [hallTargetJkS2, List.mem_append, mem_step2List_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hu_cases with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases hmem with hs | hs | hs | hs | hs
      · rw [add_mod_eq_iff (4 * k + 2) _ w 0 hult hwlt (by omega)] at hs
        exact Or.inl (exists_target_high ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 2 hult hwlt (by omega)] at hs
        exact Or.inl (exists_target_high ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 4 hult hwlt (by omega)] at hs
        exact Or.inl (exists_target_high ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 6 hult hwlt (by omega)] at hs
        exact Or.inl (exists_target_high ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w (2 * k + 3) hult hwlt (by omega)] at hs
        exact Or.inr (exists_target_low ⟨by omega, by omega, by omega⟩)
    · rcases hmem with hs | hs | hs | hs | hs
      · rw [add_mod_eq_iff (4 * k + 2) _ w 0 hult hwlt (by omega)] at hs
        exact Or.inr (exists_target_low ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 2 hult hwlt (by omega)] at hs
        exact Or.inr (exists_target_low ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 4 hult hwlt (by omega)] at hs
        exact Or.inr (exists_target_low ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w 6 hult hwlt (by omega)] at hs
        exact Or.inr (exists_target_low ⟨by omega, by omega, by omega⟩)
      · rw [add_mod_eq_iff (4 * k + 2) _ w (2 * k + 3) hult hwlt (by omega)] at hs
        exact Or.inl (exists_target_high ⟨by omega, by omega, by omega⟩)

theorem five_distinct_has_four_nonzero
    (t1 t2 t3 t4 t5 : Nat)
    (d12 : t1 ≠ t2) (d13 : t1 ≠ t3) (d14 : t1 ≠ t4) (d15 : t1 ≠ t5)
    (d23 : t2 ≠ t3) (d24 : t2 ≠ t4) (d25 : t2 ≠ t5)
    (d34 : t3 ≠ t4) (d35 : t3 ≠ t5) (d45 : t4 ≠ t5) :
    ∃ a b c d,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a ∈ [t1, t2, t3, t4, t5] ∧ b ∈ [t1, t2, t3, t4, t5] ∧
      c ∈ [t1, t2, t3, t4, t5] ∧ d ∈ [t1, t2, t3, t4, t5] := by
  by_cases h1 : t1 = 0
  · refine ⟨t2, t3, t4, t5, by omega, by omega, by omega, by omega,
      d23, d24, d25, d34, d35, d45, by simp, by simp, by simp, by simp⟩
  · by_cases h2 : t2 = 0
    · refine ⟨t1, t3, t4, t5, h1, by omega, by omega, by omega,
        d13, d14, d15, d34, d35, d45, by simp, by simp, by simp, by simp⟩
    · by_cases h3 : t3 = 0
      · refine ⟨t1, t2, t4, t5, h1, h2, by omega, by omega,
          d12, d14, d15, d24, d25, d45, by simp, by simp, by simp, by simp⟩
      · by_cases h4 : t4 = 0
        · refine ⟨t1, t2, t3, t5, h1, h2, h3, by omega,
            d12, d13, d15, d23, d25, d35, by simp, by simp, by simp, by simp⟩
        · refine ⟨t1, t2, t3, t4, h1, h2, h3, h4,
            d12, d13, d14, d23, d24, d34, by simp, by simp, by simp, by simp⟩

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
#print axioms CayleySum4DivNUpperBoundCarbon.E3_true_F3_doubled_odd_q_ge_5_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.HasFourRegularWitness_mono
#print axioms CayleySum4DivNUpperBoundCarbon.HasFourRegularWitness_translate_even
#print axioms CayleySum4DivNUpperBoundCarbon.coset_four_any_divisor_ge3_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.hasFourRegularWitness_iff_exists_b_support
#print axioms CayleySum4DivNUpperBoundCarbon.Ma_defect_on_deg5_iff
#print axioms CayleySum4DivNUpperBoundCarbon.even_pair_three_odds_v2_le_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.mod4_2_exceeds_10k_plus_1_cases
#print axioms CayleySum4DivNUpperBoundCarbon.mod4_2_even02_three_odds_has_four_regular
#print axioms CayleySum4DivNUpperBoundCarbon.mod4_2_second_family_hall_deficiency_confinement
#print axioms CayleySum4DivNUpperBoundCarbon.five_distinct_has_four_nonzero
