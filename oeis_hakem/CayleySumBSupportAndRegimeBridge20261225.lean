/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

CayleySumBSupportAndRegimeBridge20261225.lean
AlpLab U206 (OT-HAVUZ-2612221942-7e57) — Pure-Init Lean 4 Formal Bridge:
1. Exact Two-Way General B-Support Characterization (`hasFourRegularWitness_iff_exists_b_support`)
   and Strict D4-Disjointness Corollary (`b_support_strict_d4_disjoint`).
2. Monotonicity (`HasFourRegularWitness_mono`), Even-Translation Invariance
   (`HasFourRegularWitness_translate_even`), and Unconditional d >= 3 Divisor Coset-4 Theorem
   (`coset_four_any_divisor_ge3_has_four_regular`).
3. 4 | n (n = 4k): Theorem C Defect-Pair Characterization (`Ma_defect_on_deg5_iff`)
   and Universal 2-Adic v_2(r) <= v_2(k) Spanning 4-Factor Theorem
   (`even_pair_three_odds_v2_le_has_four_regular`).
4. n = 4k + 2: Universal Arithmetic Upper-Bound Reduction (`mod4_2_exceeds_10k_plus_1_cases`),
   Universal Coprime |S| = 5, |S_odd| = 3 Spanning 4-Factor Theorem
   (`mod4_2_even02_three_odds_has_four_regular`), Second Extremal (4 even + 1 odd) Family
   Hall-Tutte Deficiency +2 Theorem (`mod4_2_second_family_hall_deficiency_confinement`),
   and M4 Zero-Avoiding 4-Subset Lemma (`five_distinct_has_four_nonzero`).
5. Turn 4 (`4 | n`, `|S_odd| = 3`, `v_2(r) > v_2(k)` Full Closure): `exists_step_a_mod_q`,
   `inP2r_boundary_a_zero`, `inPo_boundary_t_two`, `coset_mod_4d_disjointness`,
   `v2GtAlpha_inj_lt_q`, `P_o_disjoint_P_2r_on_odd_cosets`, `mate4kV2Gt_invol_and_closed`,
   `even_pair_three_odds_v2_gt_has_four_regular`, and master theorem
   `even_pair_three_odds_non_antipodal_all_has_four_regular`.
6. Turn 4 (`n = 4k + 2`, `M4` Sub-Closures & Non-Spanning `B_3`/`A_3` via Lemma A):
   `mod4_2_m4_Mm_defect_characterization` (M4.1), `mod4_2_m4_symmetric_T_has_four_regular` (M4.2),
   `mod4_2_m4_nonzero_T_deg5_no_isolated` (M4.3), `mod4_2_m4_B3_family_valid_b_support` /
   `mod4_2_m4_B3_family_has_four_regular` (full `B_3` infinite family via Lemma A), and
   `mod4_2_m4_A3_m9r_family_valid_b_support` / `mod4_2_m4_A3_m9r_family_has_four_regular`
   (resonant `A_3` `m = 9*r` infinite family via Lemma A).
-/
module

@[expose] public section

namespace CayleySumBSupportAndRegimeBridge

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

private theorem mod_of_mul_mod (d q x : Nat) (_hd : 0 < d) :
    (x % (d * q)) % d = x % d :=
  Nat.mod_mod_of_dvd x ⟨q, rfl⟩

private theorem modMate_residue_mod_divisor
    (d q s u : Nat) (hd : 0 < d) (_hq : 0 < q)
    (hu : u < d * q) (hs : s < d * q) :
    (modMate (d * q) s u) % d = (s % d + d - u % d) % d := by
  have hsum : (u + modMate (d * q) s u) % (d * q) = s := modMate_sum (d * q) s u hu hs
  have hmod : ((u + modMate (d * q) s u) % (d * q)) % d = s % d := by rw [hsum]
  rw [mod_of_mul_mod d q (u + modMate (d * q) s u) hd] at hmod
  have hu_lt : u % d < d := Nat.mod_lt u hd
  have hm_lt : (modMate (d * q) s u) % d < d := Nat.mod_lt _ hd
  have hs_lt : s % d < d := Nat.mod_lt s hd
  rw [Nat.add_mod u (modMate (d * q) s u) d] at hmod
  by_cases hwrap : u % d + (modMate (d * q) s u) % d < d
  · rw [Nat.mod_eq_of_lt hwrap] at hmod
    have htarget : s % d + d - u % d = (modMate (d * q) s u) % d + d := by omega
    rw [htarget, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have htarget : s % d + d - u % d = (modMate (d * q) s u) % d := by omega
    rw [htarget, Nat.mod_eq_of_lt hm_lt]

/-- **Unconditional `d >= 3` Divisor Coset-4 Obstruction Theorem**:
    Whenever `d >= 3` divides `n = d * q` (`q >= 1`) and 4 distinct generators in `S` share any
    residue `gamma < d` modulo `d`, `Cay+(Z_{d*q}, S)` unconditionally has a `2q`-vertex bipartite
    4-regular subgraph (selecting `r = 1` if `gamma = 0` and `r = 0` if `gamma ≠ 0`). -/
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
  let r' := (gamma + d - r) % d
  have hrr'_ne : r ≠ r' := by
    by_cases hle : r ≤ gamma
    · have hr'_eq : r' = gamma - r := by
        dsimp [r']
        rw [show gamma + d - r = (gamma - r) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      intro heq
      have h2r : 2 * r = gamma := by omega
      rw [h2r, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
    · have hr'_eq : r' = gamma + d - r := by
        dsimp [r']; exact Nat.mod_eq_of_lt (by omega)
      intro heq
      have h2r : 2 * r = gamma + d := by omega
      rw [h2r, Nat.add_mod_right, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
  have hflip_r : (gamma + d - r') % d = r := by
    by_cases hle : r ≤ gamma
    · have hr'_eq : r' = gamma - r := by
        dsimp [r']
        rw [show gamma + d - r = (gamma - r) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr'_eq, show gamma + d - (gamma - r) = r + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have hr'_eq : r' = gamma + d - r := by
        dsimp [r']; exact Nat.mod_eq_of_lt (by omega)
      rw [hr'_eq, show gamma + d - (gamma + d - r) = r by omega, Nat.mod_eq_of_lt hr]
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

/-! ### 2. Exact Two-Way General `B`-Support Characterization Bridge (`Lemma A`) -/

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

/-! ### 3. Involutive-Partner Deletion Helper & `4 | n`, `|S_odd| = 3` New Closures -/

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
      exact hnotmate (hSome v u hPv hmv).2.2.2.1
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
    have hm1_sum : (u + m1) % n ∈ S := by simp only [S, List.mem_cons]; exact Or.inl (modMate_sum n s1 u hu hs1)
    have hm2_sum : (u + m2) % n ∈ S := by simp only [S, List.mem_cons]; exact Or.inr (Or.inl (modMate_sum n s2 u hu hs2))
    have hm3_sum : (u + m3) % n ∈ S := by simp only [S, List.mem_cons]; exact Or.inr (Or.inr (Or.inl (modMate_sum n s3 u hu hs3)))
    have hm4_sum : (u + m4) % n ∈ S := by simp only [S, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl (modMate_sum n s4 u hu hs4))))
    have hm5_sum : (u + m5) % n ∈ S := by simp only [S, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (modMate_sum n s5 u hu hs5)))))
    cases hmu : mate u with
    | none =>
      have hN := hNone u hPu hmu
      have hEq1 : H u m1 ↔ (P m1 ∧ m1 ≠ u) := by dsimp [H]; rw [hmu]; exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨hp, hne⟩ => ⟨hPu, hp, hne, hm1_sum, by simp⟩⟩
      have hEq2 : H u m2 ↔ (P m2 ∧ m2 ≠ u) := by dsimp [H]; rw [hmu]; exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨hp, hne⟩ => ⟨hPu, hp, hne, hm2_sum, by simp⟩⟩
      have hEq3 : H u m3 ↔ (P m3 ∧ m3 ≠ u) := by dsimp [H]; rw [hmu]; exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨hp, hne⟩ => ⟨hPu, hp, hne, hm3_sum, by simp⟩⟩
      have hEq4 : H u m4 ↔ (P m4 ∧ m4 ≠ u) := by dsimp [H]; rw [hmu]; exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨hp, hne⟩ => ⟨hPu, hp, hne, hm4_sum, by simp⟩⟩
      have hEq5 : H u m5 ↔ (P m5 ∧ m5 ≠ u) := by dsimp [H]; rw [hmu]; exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨hp, hne⟩ => ⟨hPu, hp, hne, hm5_sum, by simp⟩⟩
      refine five_drop_one_witness hm12 hm13 hm14 hm15 hm23 hm24 hm25 hm34 hm35 hm45 hiff ?_
      rw [hEq1, hEq2, hEq3, hEq4, hEq5]; exact hN
    | some w =>
      rcases hSome u w hPu hmu with ⟨hPw, _, hwsum, _, hv1, hv2, hv3, hv4, hv5⟩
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


/-! ### 6. Turn-4 Closure of `4DIVN_S5_ODD3_V2_GT` (`mate4kV2Gt` Chain & Unconditional Non-Antipodal `|S_odd| = 3`) -/

private theorem bezout_nat_both : ∀ (sum a b : Nat), a + b ≤ sum → 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 →
    (∃ u v, u * a = v * b + 1) ∧ (∃ u' v', u' * b = v' * a + 1)
  | 0, a, _, hsum, ha, _, _ => by omega
  | sum + 1, a, b, hsum, ha, hb, hgcd => by
    by_cases hab : a = b
    · subst hab
      rw [Nat.gcd_self] at hgcd
      subst hgcd
      exact ⟨⟨1, 0, rfl⟩, ⟨1, 0, rfl⟩⟩
    · by_cases hlt : a < b
      · let b' := b - a
        have hb' : 1 ≤ b' := by omega
        have hba : b = b' + a := by omega
        have hgcd' : Nat.gcd a b' = 1 := by
          rw [hba, Nat.gcd_comm, Nat.gcd_add_self_left, Nat.gcd_comm] at hgcd
          exact hgcd
        rcases bezout_nat_both sum a b' (by omega) ha hb' hgcd' with ⟨⟨u1, v1, h1⟩, ⟨u2, v2, h2⟩⟩
        refine ⟨⟨u1 + v1, v1, ?_⟩, ⟨u2, v2 + u2, ?_⟩⟩
        · rw [Nat.add_mul, h1, hba, Nat.mul_add]; omega
        · rw [hba, Nat.mul_add, h2, Nat.add_mul]; omega
      · let a' := a - b
        have ha' : 1 ≤ a' := by omega
        have hab' : a = a' + b := by omega
        have hgcd' : Nat.gcd a' b = 1 := by
          rw [hab', Nat.gcd_add_self_left] at hgcd
          exact hgcd
        rcases bezout_nat_both sum a' b (by omega) ha' hb hgcd' with ⟨⟨u1, v1, h1⟩, ⟨u2, v2, h2⟩⟩
        refine ⟨⟨u1, v1 + u1, ?_⟩, ⟨u2 + v2, v2, ?_⟩⟩
        · rw [hab', Nat.mul_add, h1, Nat.add_mul]; omega
        · rw [Nat.add_mul, h2, hab', Nat.mul_add]; omega

/-- **Lemma 1 (`exists_step_a_mod_q`)**: Positive Bézout modular solver mod `q` (zero `decide`). -/
theorem exists_step_a_mod_q (s q M : Nat) (hq : 1 ≤ q) (hs : 1 ≤ s) (hgcd : Nat.gcd s q = 1) :
    ∃ a < q, (a * s) % q = M % q := by
  rcases (bezout_nat_both (s + q) s q (by omega) hs hq hgcd).1 with ⟨u, v, huv⟩
  refine ⟨((M % q) * u) % q, Nat.mod_lt _ (by omega), ?_⟩
  calc (((M % q) * u) % q * s) % q
    _ = (((M % q) * u) * s) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((M % q) * (u * s)) % q := by rw [Nat.mul_assoc]
    _ = ((M % q) * (v * q + 1)) % q := by rw [huv]
    _ = ((M % q) * v * q + (M % q)) % q := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    _ = (M % q) % q := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    _ = M % q := Nat.mod_eq_of_lt (Nat.mod_lt M (by omega))

private theorem gcd_div_left_right (d o : Nat) (hd : 1 ≤ d) :
    1 ≤ Nat.gcd d o ∧ (Nat.gcd d o) ∣ d ∧ (Nat.gcd d o) ∣ o ∧
    d = (Nat.gcd d o) * (d / Nat.gcd d o) ∧
    o = (Nat.gcd d o) * (o / Nat.gcd d o) ∧
    Nat.gcd (d / Nat.gcd d o) (o / Nat.gcd d o) = 1 := by
  let g := Nat.gcd d o
  have hgd : g ∣ d := Nat.gcd_dvd_left d o
  have hgo : g ∣ o := Nat.gcd_dvd_right d o
  have hg_pos : 1 ≤ g := by
    by_cases hg0 : g = 0
    · rcases hgd with ⟨c, hc⟩; rw [hg0, Nat.zero_mul] at hc; omega
    · omega
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' hgd).symm
  have ho_eq : o = g * (o / g) := (Nat.mul_div_cancel' hgo).symm
  have hcop : Nat.gcd (d / g) (o / g) = 1 := by
    have h1 : g * 1 = g * Nat.gcd (d / g) (o / g) := by
      calc g * 1 = g := Nat.mul_one g
        _ = Nat.gcd d o := rfl
        _ = Nat.gcd (g * (d / g)) (g * (o / g)) := by rw [← hd_eq, ← ho_eq]
        _ = g * Nat.gcd (d / g) (o / g) := Nat.gcd_mul_left g (d / g) (o / g)
    exact (Nat.mul_left_cancel (by omega : 0 < g) h1).symm
  exact ⟨hg_pos, hgd, hgo, hd_eq, ho_eq, hcop⟩

private theorem not_dvd_mul_of_coprime_lt (m K A : Nat)
    (hcop : Nat.gcd K A = 1) (hm1 : 1 ≤ m) (hm2 : m < K) :
    ¬ (K ∣ m * A) := by
  intro hdvd
  have hcop' : Nat.Coprime K A := hcop
  have hdvd_m : K ∣ m := hcop'.dvd_of_dvd_mul_right hdvd
  rcases hdvd_m with ⟨c, hc⟩
  cases c with
  | zero => omega
  | succ c' =>
    have : K * 1 ≤ K * (c' + 1) := Nat.mul_le_mul_left K (by omega)
    omega

private theorem order_mod_2d_and_4d (d o : Nat) (hd : 1 ≤ d) (ho_odd : o % 2 = 1) :
    2 ≤ 2 * (d / Nat.gcd d o) ∧
    (2 * (d / Nat.gcd d o)) % 2 = 0 ∧
    (o / Nat.gcd d o) % 2 = 1 ∧
    (∀ m, 1 ≤ m → m < 2 * (d / Nat.gcd d o) → (m * o) % (2 * d) ≠ 0) ∧
    (∀ m, 1 ≤ m → m < 4 * (d / Nat.gcd d o) → (m * o) % (4 * d) ≠ 0) := by
  rcases gcd_div_left_right d o hd with ⟨hg_pos, _, _, hd_eq, ho_eq, hcop⟩
  generalize hg_def : Nat.gcd d o = g at hd_eq ho_eq hcop hg_pos ⊢
  generalize hd'_def : d / g = d' at hd_eq hcop ⊢
  generalize ho'_def : o / g = o' at ho_eq hcop ⊢
  have hd'_pos : 1 ≤ d' := by
    cases d' with
    | zero => rw [Nat.mul_zero] at hd_eq; omega
    | succ k => omega
  have ho'_odd : o' % 2 = 1 := by
    by_cases he : o' % 2 = 0
    · have : (g * o') % 2 = 0 := by rw [Nat.mul_mod, he, Nat.mul_zero]
      rw [← ho_eq] at this; omega
    · omega
  have hcop_2_o' : Nat.Coprime 2 o' := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, ho'_odd]
    exact Nat.gcd_one_left 2
  have hcop_2d' : Nat.gcd (2 * d') o' = 1 := Nat.Coprime.mul_left hcop_2_o' hcop
  have hcop_4d' : Nat.gcd (4 * d') o' = 1 := by
    rw [show 4 * d' = 2 * (2 * d') by omega]
    exact Nat.Coprime.mul_left hcop_2_o' hcop_2d'
  refine ⟨by omega, by omega, ho'_odd, ?_, ?_⟩
  · intro m hm1 hm2 hmod0
    have hdvd : (2 * d) ∣ m * o := Nat.dvd_of_mod_eq_zero hmod0
    have h2d : 2 * d = g * (2 * d') := by rw [hd_eq]; ac_rfl
    have hmo : m * o = g * (m * o') := by rw [ho_eq]; ac_rfl
    rw [h2d, hmo] at hdvd
    rcases hdvd with ⟨c, hc⟩
    have hc' : m * o' = (2 * d') * c := by
      apply Nat.mul_left_cancel (by omega : 0 < g)
      rw [hc, Nat.mul_assoc]
    exact not_dvd_mul_of_coprime_lt m (2 * d') o' hcop_2d' hm1 hm2 ⟨c, hc'⟩
  · intro m hm1 hm2 hmod0
    have hdvd : (4 * d) ∣ m * o := Nat.dvd_of_mod_eq_zero hmod0
    have h4d : 4 * d = g * (4 * d') := by rw [hd_eq]; ac_rfl
    have hmo : m * o = g * (m * o') := by rw [ho_eq]; ac_rfl
    rw [h4d, hmo] at hdvd
    rcases hdvd with ⟨c, hc⟩
    have hc' : m * o' = (4 * d') * c := by
      apply Nat.mul_left_cancel (by omega : 0 < g)
      rw [hc, Nat.mul_assoc]
    exact not_dvd_mul_of_coprime_lt m (4 * d') o' hcop_4d' hm1 hm2 ⟨c, hc'⟩

def v2GtAlpha (n r o i : Nat) : Nat :=
  (o + r + 2 * i * r) % n

def v2GtBeta (n r o a j : Nat) : Nat :=
  ((j + 1) * o + r + 2 * a * r) % n

def inPo (n r o a t u : Nat) : Prop :=
  u = n - r ∨
  u = v2GtAlpha n r o 0 ∨
  (∃ j, 1 ≤ j ∧ j < t ∧ u = modMate n 0 (v2GtBeta n r o a (j - 1))) ∨
  (∃ j, 1 ≤ j ∧ j < t ∧ u = v2GtBeta n r o a j)

def inP2r (n r o a u : Nat) : Prop :=
  (∃ i, i < a ∧ u = modMate n 0 (v2GtAlpha n r o i)) ∨
  (∃ i, i < a ∧ u = v2GtAlpha n r o (i + 1))

theorem inP2r_boundary_a_zero (n r o u : Nat) :
    ¬ inP2r n r o 0 u ∧ v2GtBeta n r o 0 0 = v2GtAlpha n r o 0 := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩) <;> omega
  · unfold v2GtBeta v2GtAlpha; simp

theorem inPo_boundary_t_two (n r o a u : Nat) :
    inPo n r o a 2 u ↔
      (u = n - r ∨ u = v2GtAlpha n r o 0 ∨
       u = modMate n 0 (v2GtBeta n r o a 0) ∨ u = v2GtBeta n r o a 1) := by
  unfold inPo
  constructor
  · rintro (h1 | h2 | ⟨j, hj1, hj2, h3⟩ | ⟨j, hj1, hj2, h4⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · have : j = 1 := by omega
      subst this; exact Or.inr (Or.inr (Or.inl h3))
    · have : j = 1 := by omega
      subst this; exact Or.inr (Or.inr (Or.inr h4))
  · rintro (h1 | h2 | h3 | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨1, by omega, by omega, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, by omega, by omega, h4⟩))

private theorem exists_v2gt_endpoint_a
    (d q s o : Nat) (hd : 1 ≤ d) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hs2 : s < q) (hcop_sq : Nat.gcd s q = 1)
    (ho_odd : o % 2 = 1) :
    ∃ a < q,
      v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (2 * (d / Nat.gcd d o) - 1) =
        2 * (d * q) - d * (2 * s) := by
  rcases gcd_div_left_right d o hd with ⟨_, _, _, hd_eq, ho_eq, _⟩
  rcases order_mod_2d_and_4d d o hd ho_odd with ⟨ht_ge2, _, ho'_odd, _, _⟩
  generalize hg_def : Nat.gcd d o = g at hd_eq ho_eq ht_ge2 ho'_odd ⊢
  generalize hd'_def : d / g = d' at hd_eq ht_ge2 ⊢
  generalize ho'_def : o / g = o' at ho_eq ho'_odd
  let mo := o' / 2
  have ho'_split : o' = 2 * mo + 1 := by dsimp [mo]; omega
  let mq := q / 2
  have hq_split : q = 2 * mq + 1 := by dsimp [mq]; omega
  have hto : (2 * d') * o = (4 * d) * mo + 2 * d := by
    calc (2 * d') * o = (2 * d') * (g * (2 * mo + 1)) := by rw [ho_eq, ho'_split]
      _ = 2 * (g * d') * (2 * mo + 1) := by ac_rfl
      _ = 2 * d * (2 * mo + 1) := by rw [← hd_eq]
      _ = 2 * d * (2 * mo) + 2 * d * 1 := Nat.mul_add (2 * d) (2 * mo) 1
      _ = (4 * d) * mo + 2 * d := by
          rw [Nat.mul_one]
          have : 2 * d * (2 * mo) = (4 * d) * mo := by
            calc 2 * d * (2 * mo) = (2 * 2) * d * mo := by ac_rfl
              _ = (4 * d) * mo := rfl
          rw [this]
  let rem := (mo + s) % q
  let M := mq + q - rem
  rcases exists_step_a_mod_q s q M (by omega) hs1 hcop_sq with ⟨a, ha_lt, ha_mod⟩
  refine ⟨a, ha_lt, ?_⟩
  have hX_mod : (mo + a * s) % q = (mq + q - s) % q := by
    have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
    have hmq_lt : mq < q := by dsimp [mq]; omega
    have hsum_q : ((mo + s) % q + (a * s) % q) % q = mq := by
      rw [ha_mod]
      have h1 : ((mo + s) % q + M % q) % q = ((mo + s) % q + M) % q := by
        rw [← Nat.add_mod (mo + s) M q]; simp [Nat.add_mod]
      rw [h1]
      have hremM : (mo + s) % q + M = mq + q := by dsimp [M, rem]; omega
      rw [hremM, Nat.add_mod_right, Nat.mod_eq_of_lt hmq_lt]
    have h2 : (mo + s + a * s) % q = mq := by
      rw [Nat.add_mod (mo + s) (a * s) q, hsum_q]
    have h3 : ((mo + a * s) % q + s) % q = mq := by
      calc ((mo + a * s) % q + s) % q
        _ = (((mo + a * s) % q) % q + s % q) % q := by
            rw [Nat.add_mod ((mo + a * s) % q) s q]
        _ = ((mo + a * s) % q + s % q) % q := by rw [Nat.mod_mod]
        _ = (mo + a * s + s) % q := by rw [← Nat.add_mod]
        _ = (mo + s + a * s) % q := by congr 1; omega
        _ = mq := h2
    have h4lt : (mo + a * s) % q < q := Nat.mod_lt _ (by omega)
    by_cases hwrap : (mo + a * s) % q + s < q
    · rw [Nat.mod_eq_of_lt hwrap] at h3
      have : mq + q - s = (mo + a * s) % q + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h4lt]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      have : mq + q - s = (mo + a * s) % q := by omega
      rw [this, Nat.mod_eq_of_lt h4lt]
  unfold v2GtBeta
  have ht_sub : (2 * d' - 1) + 1 = 2 * d' := by omega
  rw [ht_sub, hto]
  have hexpr : (4 * d) * mo + 2 * d + d * (2 * s) + 2 * a * (d * (2 * s)) =
      (4 * d) * (mo + a * s) + (2 * d + 2 * d * s) := by
    have h1 : d * (2 * s) = 2 * d * s := by ac_rfl
    have h2 : 2 * a * (2 * d * s) = (4 * d) * (a * s) := by
      calc 2 * a * (2 * d * s) = (2 * 2) * d * (a * s) := by ac_rfl
        _ = (4 * d) * (a * s) := rfl
    rw [h1, h2, Nat.mul_add (4 * d) mo (a * s)]
    omega
  rw [hexpr]
  generalize hX_def : mo + a * s = X at hX_mod ⊢
  have hX_split : X = q * (X / q) + X % q := (Nat.div_add_mod X q).symm
  have hn_eq : 4 * (d * q) = (4 * d) * q := by ac_rfl
  rw [hn_eq]
  conv => lhs; arg 1; arg 1; rw [hX_split]
  rw [Nat.mul_add (4 * d) (q * (X / q)) (X % q), ← Nat.mul_assoc (4 * d) q (X / q)]
  have hadd_reord : (4 * d * q) * (X / q) + (4 * d) * (X % q) + (2 * d + 2 * d * s) =
      ((4 * d) * (X % q) + (2 * d + 2 * d * s)) + (X / q) * (4 * d * q) := by
    rw [Nat.mul_comm (4 * d * q) (X / q)]; omega
  rw [hadd_reord, Nat.add_mul_mod_self_right, hX_mod]
  have h2dq : 2 * (d * q) = (4 * d) * mq + 2 * d := by
    rw [hq_split, Nat.mul_add d (2 * mq) 1, Nat.mul_one, Nat.mul_add 2]
    have : 2 * (d * (2 * mq)) = (4 * d) * mq := by
      calc 2 * (d * (2 * mq)) = (2 * 2) * d * mq := by ac_rfl
        _ = (4 * d) * mq := rfl
    rw [this]
  have hr_eq : d * (2 * s) = 2 * d * s := by ac_rfl
  have h2s_4s : (2 * d * s) + (2 * d * s) = (4 * d) * s := by
    calc 2 * d * s + 2 * d * s = 2 * (2 * d * s) := (Nat.two_mul _).symm
      _ = (2 * 2) * d * s := by ac_rfl
      _ = (4 * d) * s := rfl
  have hlt_bound : 2 * (d * q) - d * (2 * s) < (4 * d) * q := by
    have hpos : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    have : (4 * d) * q = 4 * (d * q) := by ac_rfl
    omega
  by_cases hle : s ≤ mq
  · have hmq_mod : (mq + q - s) % q = mq - s := by
      rw [show mq + q - s = (mq - s) + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by dsimp [mq]; omega)]
    rw [hmq_mod]
    have hval : (4 * d) * (mq - s) + (2 * d + 2 * d * s) = 2 * (d * q) - d * (2 * s) := by
      rw [hr_eq, h2dq, Nat.mul_sub_left_distrib (4 * d) mq s]
      have hle4 : (4 * d) * s ≤ (4 * d) * mq := Nat.mul_le_mul_left (4 * d) hle
      omega
    rw [hval, Nat.mod_eq_of_lt hlt_bound]
  · have hmq_mod : (mq + q - s) % q = mq + q - s := Nat.mod_eq_of_lt (by omega)
    rw [hmq_mod]
    have hval : (4 * d) * (mq + q - s) + (2 * d + 2 * d * s) =
        (2 * (d * q) - d * (2 * s)) + (4 * d) * q := by
      rw [hr_eq, h2dq, Nat.mul_sub_left_distrib (4 * d) (mq + q) s, Nat.mul_add (4 * d) mq q]
      have hle4 : (4 * d) * s ≤ (4 * d) * (mq + q) := Nat.mul_le_mul_left (4 * d) (by omega)
      have hle2 : 2 * d * s ≤ (4 * d) * mq + 2 * d := by
        have : s ≤ 2 * mq := by omega
        have hm1 : (2 * d) * s ≤ (2 * d) * (2 * mq) := Nat.mul_le_mul_left (2 * d) this
        have hm2 : (2 * d) * (2 * mq) = (4 * d) * mq := by
          calc (2 * d) * (2 * mq) = (2 * 2) * d * mq := by ac_rfl
            _ = (4 * d) * mq := rfl
        omega
      omega
    rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_bound]


private theorem add_mod_cancel_right (A B K : Nat) (hK : 0 < K)
    (heq : (A + B) % K = B % K) : A % K = 0 := by
  have h1 : (A % K + B % K) % K = B % K := by
    rw [← Nat.add_mod A B K]; exact heq
  have hA : A % K < K := Nat.mod_lt A hK
  have hB : B % K < K := Nat.mod_lt B hK
  by_cases hlt : A % K + B % K < K
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem mod_of_dvd_mod (K N X : Nat) (hdvd : K ∣ N) :
    (X % N) % K = X % K :=
  Nat.mod_mod_of_dvd X hdvd

/-- **Lemma 2 (`coset_mod_4d_disjointness`)**: Mod-`2d` and mod-`4d` coset separation of `D_4`, `P_o`, and `P_{2r}`,
    including the boundary `t = 2` (`j = 0`, where `(2 * o) % (4 * d) = 2 * d ≠ 0`). -/
theorem coset_mod_4d_disjointness
    (d q s o a : Nat) (hd : 1 ≤ d) (hq : 3 ≤ q) (_hq_odd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hs2 : s < q)
    (_ho_lt : o < 4 * (d * q)) (ho_odd : o % 2 = 1)
    (_ha_lt : a < q)
    (hbeta_end : v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (2 * (d / Nat.gcd d o) - 1) =
      2 * (d * q) - d * (2 * s)) :
    let n := 4 * (d * q)
    let r := d * (2 * s)
    let t := 2 * (d / Nat.gcd d o)
    (∀ u, inPo n r o a t u → u < n ∧ ¬ (u = 0 ∨ u = 2 * (d * q) ∨ u = r ∨ u = r + 2 * (d * q))) ∧
    (∀ u, inP2r n r o a u → u < n ∧ ¬ (u = 0 ∨ u = 2 * (d * q) ∨ u = r ∨ u = r + 2 * (d * q))) ∧
    (∀ i1 i2, v2GtAlpha n r o i1 ≠ modMate n 0 (v2GtAlpha n r o i2)) ∧
    (∀ i j, j + 1 < t →
      v2GtAlpha n r o i ≠ modMate n 0 (v2GtBeta n r o a j) ∧
      v2GtBeta n r o a j ≠ modMate n 0 (v2GtAlpha n r o i)) ∧
    (∀ i j, 1 ≤ j → j + 1 < t → v2GtBeta n r o a j ≠ v2GtAlpha n r o i) := by
  rcases order_mod_2d_and_4d d o hd ho_odd with ⟨ht_ge2, _, _, hord2d, hord4d⟩
  let n := 4 * (d * q)
  let r := d * (2 * s)
  let t := 2 * (d / Nat.gcd d o)
  have hn_pos : 0 < n := by
    have : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    dsimp [n]; omega
  have hr_pos : 2 ≤ r := by
    have : 1 * 2 ≤ d * (2 * s) := Nat.mul_le_mul hd (by omega)
    dsimp [r]; omega
  have hr_lt_2dq : r < 2 * (d * q) := by
    have h1 : 2 * s < 2 * q := by omega
    have h2 : d * (2 * s) < d * (2 * q) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : d * (2 * q) = 2 * (d * q) := by ac_rfl
    dsimp [r]; omega
  have hr_ne_dq : r ≠ d * q := by
    intro heq
    have h1 : (d * (2 * s)) / d = (d * q) / d := congrArg (· / d) heq
    rw [Nat.mul_div_right (2 * s) (by omega), Nat.mul_div_right q (by omega)] at h1
    omega
  have hdvd_2d_n : (2 * d) ∣ n := ⟨2 * q, by dsimp [n]; ac_rfl⟩
  have hdvd_4d_n : (4 * d) ∣ n := ⟨q, by dsimp [n]; ac_rfl⟩
  have hdvd_2_n : 2 ∣ n := ⟨2 * (d * q), by dsimp [n]; ac_rfl⟩
  have hD4_mod2d : ∀ w, (w = 0 ∨ w = 2 * (d * q) ∨ w = r ∨ w = r + 2 * (d * q)) → w % (2 * d) = 0 := by
    rintro w (rfl | rfl | rfl | rfl)
    · simp
    · have : 2 * (d * q) = (2 * d) * q := by ac_rfl
      rw [this, Nat.mul_mod_right]
    · have : r = (2 * d) * s := by dsimp [r]; ac_rfl
      rw [this, Nat.mul_mod_right]
    · have : r + 2 * (d * q) = (2 * d) * (s + q) := by
        rw [Nat.mul_add]; congr 1
        · dsimp [r]; ac_rfl
        · ac_rfl
      rw [this, Nat.mul_mod_right]
  have halpha_odd : ∀ i, (v2GtAlpha n r o i) % 2 = 1 := by
    intro i
    unfold v2GtAlpha
    rw [mod_of_dvd_mod 2 n _ hdvd_2_n]
    have hr_even : (r + 2 * i * r) % 2 = 0 := by
      have : r + 2 * i * r = 2 * (d * s + i * r) := by
        rw [Nat.mul_add]; congr 1
        · dsimp [r]; ac_rfl
        · ac_rfl
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_assoc, Nat.add_mod, ho_odd, hr_even]
  have halpha_mod4d : ∀ i, (v2GtAlpha n r o i) % (4 * d) = (o + r) % (4 * d) := by
    intro i
    unfold v2GtAlpha
    rw [mod_of_dvd_mod (4 * d) n _ hdvd_4d_n]
    have h2ir : 2 * i * r = (i * s) * (4 * d) := by dsimp [r]; ac_rfl
    rw [h2ir, Nat.add_mul_mod_self_right]
  have hbeta_mod2d : ∀ j, j + 1 < t → (v2GtBeta n r o a j) % (2 * d) ≠ 0 := by
    intro j hj
    unfold v2GtBeta
    rw [mod_of_dvd_mod (2 * d) n _ hdvd_2d_n]
    have hrmul : r + 2 * a * r = (s + 2 * a * s) * (2 * d) := by
      rw [Nat.add_mul]; congr 1
      · dsimp [r]; ac_rfl
      · dsimp [r]; ac_rfl
    rw [Nat.add_assoc, hrmul, Nat.add_mul_mod_self_right]
    exact hord2d (j + 1) (by omega) hj
  have hbeta_mod4d : ∀ j, (v2GtBeta n r o a j) % (4 * d) = ((j + 1) * o + r) % (4 * d) := by
    intro j
    unfold v2GtBeta
    rw [mod_of_dvd_mod (4 * d) n _ hdvd_4d_n]
    have h2ar : 2 * a * r = (a * s) * (4 * d) := by dsimp [r]; ac_rfl
    rw [h2ar, Nat.add_mul_mod_self_right]
  have hmate0_mod2d_ne0 : ∀ x < n, x % (2 * d) ≠ 0 → (modMate n 0 x) % (2 * d) ≠ 0 := by
    intro x hx hne0 hmod0
    have hx_pos : 0 < x := by
      by_cases h0 : x = 0
      · subst h0; simp at hne0
      · omega
    have hm_eq : modMate n 0 x = n - x := by unfold modMate; rw [if_false_eq (by omega)]; omega
    rw [hm_eq] at hmod0
    have hsum : ((n - x) + x) % (2 * d) = 0 := by
      rw [show n - x + x = n by omega]
      rcases hdvd_2d_n with ⟨c, hc⟩
      rw [hc, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod] at hsum
    exact hne0 hsum
  have halpha_mod2d_ne0 : ∀ i, (v2GtAlpha n r o i) % (2 * d) ≠ 0 := by
    intro i h0
    have h1 := halpha_odd i
    have hdvd2 : 2 ∣ 2 * d := ⟨d, rfl⟩
    have h2 : ((v2GtAlpha n r o i) % (2 * d)) % 2 = 1 := by
      rw [mod_of_dvd_mod 2 (2 * d) _ hdvd2]; exact h1
    rw [h0] at h2; simp at h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · refine ⟨by omega, ?_⟩
      rintro (h | h | h | h) <;> omega
    · refine ⟨Nat.mod_lt _ hn_pos, ?_⟩
      intro hd4; exact halpha_mod2d_ne0 0 (hD4_mod2d _ hd4)
    · have hb_lt : v2GtBeta n r o a (j - 1) < n := Nat.mod_lt _ hn_pos
      refine ⟨modMate_lt n 0 _ hb_lt hn_pos, ?_⟩
      intro hd4; exact hmate0_mod2d_ne0 _ hb_lt (hbeta_mod2d (j - 1) (by omega)) (hD4_mod2d _ hd4)
    · by_cases hlast : j = t - 1
      · subst hlast; rw [hbeta_end]
        refine ⟨by omega, ?_⟩
        rintro (h | h | h | h) <;> omega
      · refine ⟨Nat.mod_lt _ hn_pos, ?_⟩
        intro hd4; exact hbeta_mod2d j (by omega) (hD4_mod2d _ hd4)
  · intro u hu
    rcases hu with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · have ha_lt_n : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
      refine ⟨modMate_lt n 0 _ ha_lt_n hn_pos, ?_⟩
      intro hd4; exact hmate0_mod2d_ne0 _ ha_lt_n (halpha_mod2d_ne0 i) (hD4_mod2d _ hd4)
    · refine ⟨Nat.mod_lt _ hn_pos, ?_⟩
      intro hd4; exact halpha_mod2d_ne0 (i + 1) (hD4_mod2d _ hd4)
  · intro i1 i2 heq
    have hsum_ne0 : (v2GtAlpha n r o i2 + v2GtAlpha n r o i1) % (4 * d) ≠ 0 := by
      rw [Nat.add_mod, halpha_mod4d i2, halpha_mod4d i1, ← Nat.add_mod]
      have hrew : o + r + (o + r) = 2 * o + s * (4 * d) := by
        have h2r : r + r = s * (4 * d) := by
          calc r + r = 2 * (d * (2 * s)) := (Nat.two_mul _).symm
            _ = s * (4 * d) := by ac_rfl
        omega
      rw [hrew, Nat.add_mul_mod_self_right]
      exact hord4d 2 (by omega) (by omega)
    apply hsum_ne0
    have ha2_lt : v2GtAlpha n r o i2 < n := Nat.mod_lt _ hn_pos
    have h0 : (v2GtAlpha n r o i2 + v2GtAlpha n r o i1) % n = 0 := by
      rw [heq]; exact modMate_sum n 0 _ ha2_lt hn_pos
    have h1 : ((v2GtAlpha n r o i2 + v2GtAlpha n r o i1) % n) % (4 * d) = 0 := by rw [h0]; simp
    rwa [mod_of_dvd_mod (4 * d) n _ hdvd_4d_n] at h1
  · intro i j hj
    have hsum_ne0 : (v2GtAlpha n r o i + v2GtBeta n r o a j) % (4 * d) ≠ 0 := by
      rw [Nat.add_mod, halpha_mod4d i, hbeta_mod4d j, ← Nat.add_mod]
      have hrew : o + r + ((j + 1) * o + r) = (j + 2) * o + s * (4 * d) := by
        rw [show (j + 2) * o = (j + 1) * o + o by rw [show j + 2 = (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]]
        have h2r : r + r = s * (4 * d) := by
          calc r + r = 2 * (d * (2 * s)) := (Nat.two_mul _).symm
            _ = s * (4 * d) := by ac_rfl
        omega
      rw [hrew, Nat.add_mul_mod_self_right]
      exact hord4d (j + 2) (by omega) (by omega)
    have ha_lt_n : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
    have hb_lt_n : v2GtBeta n r o a j < n := Nat.mod_lt _ hn_pos
    refine ⟨?_, ?_⟩
    · intro heq
      apply hsum_ne0
      have h0 : (v2GtBeta n r o a j + v2GtAlpha n r o i) % n = 0 := by
        rw [heq]; exact modMate_sum n 0 _ hb_lt_n hn_pos
      rw [Nat.add_comm] at h0
      have h1 : ((v2GtAlpha n r o i + v2GtBeta n r o a j) % n) % (4 * d) = 0 := by rw [h0]; simp
      rwa [mod_of_dvd_mod (4 * d) n _ hdvd_4d_n] at h1
    · intro heq
      apply hsum_ne0
      have h0 : (v2GtAlpha n r o i + v2GtBeta n r o a j) % n = 0 := by
        rw [heq]; exact modMate_sum n 0 _ ha_lt_n hn_pos
      have h1 : ((v2GtAlpha n r o i + v2GtBeta n r o a j) % n) % (4 * d) = 0 := by rw [h0]; simp
      rwa [mod_of_dvd_mod (4 * d) n _ hdvd_4d_n] at h1
  · intro i j hj1 hj2 heq
    have hcon : (v2GtBeta n r o a j) % (4 * d) = (v2GtAlpha n r o i) % (4 * d) := by rw [heq]
    rw [hbeta_mod4d j, halpha_mod4d i] at hcon
    have hsplit : (j + 1) * o + r = j * o + (o + r) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsplit] at hcon
    have h0 := add_mod_cancel_right (j * o) (o + r) (4 * d) (by omega) hcon
    exact hord4d j hj1 (by omega) h0

/-- **Visible Boundary 3 (`a = q - 1` upper bound)**: `v2GtAlpha` is injective across the full range `0 .. q - 1`. -/
theorem v2GtAlpha_inj_lt_q
    (d q s o i1 i2 : Nat) (hd : 1 ≤ d) (_hq : 3 ≤ q)
    (_hs1 : 1 ≤ s) (_hs2 : s < q) (hcop_sq : Nat.gcd s q = 1)
    (hi12 : i1 < i2) (hi2 : i2 < q) :
    v2GtAlpha (4 * (d * q)) (d * (2 * s)) o i1 ≠
      v2GtAlpha (4 * (d * q)) (d * (2 * s)) o i2 := by
  intro heq
  let n := 4 * (d * q)
  let r := d * (2 * s)
  have hn_pos : 0 < n := by
    have : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    dsimp [n]; omega
  unfold v2GtAlpha at heq
  have hsplit : o + r + 2 * i2 * r = (2 * (i2 - i1) * r) + (o + r + 2 * i1 * r) := by
    have hsub : 2 * i2 = 2 * (i2 - i1) + 2 * i1 := by omega
    rw [hsub, Nat.add_mul]; omega
  rw [hsplit] at heq
  have h0 := add_mod_cancel_right (2 * (i2 - i1) * r) (o + r + 2 * i1 * r) n hn_pos heq.symm
  have hdvd : n ∣ 2 * (i2 - i1) * r := Nat.dvd_of_mod_eq_zero h0
  have hn_eq : n = (4 * d) * q := by dsimp [n]; ac_rfl
  have hr_eq : 2 * (i2 - i1) * r = (4 * d) * ((i2 - i1) * s) := by
    calc 2 * (i2 - i1) * (d * (2 * s)) = (2 * 2) * d * ((i2 - i1) * s) := by ac_rfl
      _ = (4 * d) * ((i2 - i1) * s) := rfl
  rw [hn_eq, hr_eq] at hdvd
  rcases hdvd with ⟨c, hc⟩
  have hc' : (i2 - i1) * s = q * c := by
    apply Nat.mul_left_cancel (by omega : 0 < 4 * d)
    rw [hc, Nat.mul_assoc]
  have hcop_qs : Nat.gcd q s = 1 := by rw [Nat.gcd_comm]; exact hcop_sq
  exact not_dvd_mul_of_coprime_lt (i2 - i1) q s hcop_qs (by omega) (by omega) ⟨c, hc'⟩

/-- **Lemma 3 (`P_o_disjoint_P_2r_on_odd_cosets`)**: Complete disjointness of `inPo` and `inP2r`. -/
theorem P_o_disjoint_P_2r_on_odd_cosets
    (d q s o a : Nat) (hd : 1 ≤ d) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hs2 : s < q) (hcop_sq : Nat.gcd s q = 1)
    (ho_lt : o < 4 * (d * q)) (ho_odd : o % 2 = 1)
    (ha_lt : a < q)
    (hbeta_end : v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (2 * (d / Nat.gcd d o) - 1) =
      2 * (d * q) - d * (2 * s)) :
    let n := 4 * (d * q)
    let r := d * (2 * s)
    let t := 2 * (d / Nat.gcd d o)
    ∀ u, inPo n r o a t u → ¬ inP2r n r o a u := by
  rcases coset_mod_4d_disjointness d q s o a hd hq hq_odd hs1 hs2 ho_lt ho_odd ha_lt hbeta_end with
    ⟨_, _, halpha_cross, hcross, hdiff_j⟩
  let n := 4 * (d * q)
  let r := d * (2 * s)
  let t := 2 * (d / Nat.gcd d o)
  have hn_pos : 0 < n := by
    have : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    dsimp [n]; omega
  have hdvd_2_n : 2 ∣ n := ⟨2 * (d * q), by dsimp [n]; ac_rfl⟩
  have halpha_odd : ∀ i, (v2GtAlpha n r o i) % 2 = 1 := by
    intro i
    unfold v2GtAlpha
    rw [mod_of_dvd_mod 2 n _ hdvd_2_n]
    have hr_even : (r + 2 * i * r) % 2 = 0 := by
      have : r + 2 * i * r = 2 * (d * s + i * r) := by
        rw [Nat.mul_add]; congr 1
        · dsimp [r]; ac_rfl
        · ac_rfl
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_assoc, Nat.add_mod, ho_odd, hr_even]
  have hP2r_odd : ∀ u, inP2r n r o a u → u % 2 = 1 := by
    rintro u (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · have ha_lt_n : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
      have hao := halpha_odd i
      have hm_eq : modMate n 0 (v2GtAlpha n r o i) = n - v2GtAlpha n r o i := by
        unfold modMate; rw [if_false_eq (by omega)]; omega
      rw [hm_eq]
      have hn_even : n % 2 = 0 := by
        have : n = 2 * (2 * (d * q)) := by dsimp [n]; ac_rfl
        rw [this, Nat.mul_mod_right]
      omega
    · exact halpha_odd (i + 1)
  have hnr_even : (n - r) % 2 = 0 := by
    have h1 : n = 2 * (2 * (d * q)) := by dsimp [n]; ac_rfl
    have h2 : r = 2 * (d * s) := by dsimp [r]; ac_rfl
    rw [h1, h2, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  have hy2_even : (2 * (d * q) - r) % 2 = 0 := by
    have h1 : 2 * (d * q) = 2 * (d * q) := rfl
    have h2 : r = 2 * (d * s) := by dsimp [r]; ac_rfl
    rw [h2, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  have hbeta0_eq : v2GtBeta n r o a 0 = v2GtAlpha n r o a := by
    unfold v2GtBeta v2GtAlpha; simp
  dsimp only
  intro u huPo huP2r
  rcases huPo with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
  · have := hP2r_odd (n - r) huP2r; omega
  · rcases huP2r with ⟨i, _, heq⟩ | ⟨i, hi, heq⟩
    · exact halpha_cross 0 i heq
    · exact v2GtAlpha_inj_lt_q d q s o 0 (i + 1) hd hq hs1 hs2 hcop_sq (by omega) (by omega) heq
  · rcases huP2r with ⟨i, hi, heq⟩ | ⟨i, _, heq⟩
    · have hcon : modMate (4 * (d * q)) 0 (modMate (4 * (d * q)) 0 (v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (j - 1))) =
          modMate (4 * (d * q)) 0 (modMate (4 * (d * q)) 0 (v2GtAlpha (4 * (d * q)) (d * (2 * s)) o i)) :=
        congrArg (modMate (4 * (d * q)) 0) heq
      rw [modMate_invol (4 * (d * q)) 0 (v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (j - 1)) (Nat.mod_lt _ hn_pos) hn_pos,
          modMate_invol (4 * (d * q)) 0 (v2GtAlpha (4 * (d * q)) (d * (2 * s)) o i) (Nat.mod_lt _ hn_pos) hn_pos] at hcon
      by_cases hj_one : j = 1
      · subst hj_one; simp at hcon; rw [hbeta0_eq] at hcon
        exact v2GtAlpha_inj_lt_q d q s o i a hd hq hs1 hs2 hcop_sq hi ha_lt hcon.symm
      · exact hdiff_j i (j - 1) (by omega) (by omega) hcon
    · exact (hcross (i + 1) (j - 1) (by omega)).1 heq.symm
  · by_cases hlast : j = t - 1
    · subst hlast; rw [hbeta_end] at huP2r
      have := hP2r_odd (2 * (d * q) - r) huP2r; omega
    · rcases huP2r with ⟨i, _, heq⟩ | ⟨i, _, heq⟩
      · exact (hcross i j (by omega)).2 heq
      · exact hdiff_j (i + 1) j hj1 (by omega) heq

private theorem classical_ite_true {α : Sort _} (c : Prop) (hc : c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = t := by
  exact @if_true_eq α c (Classical.propDecidable c) hc t e

private theorem classical_ite_false {α : Sort _} (c : Prop) (hc : ¬ c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = e := by
  exact @if_false_eq α c (Classical.propDecidable c) hc t e

noncomputable def mate4kV2Gt (d q s o a t u : Nat) : Option Nat :=
  let n := 4 * (d * q)
  let r := d * (2 * s)
  if u = 0 ∨ u = 2 * (d * q) ∨ u = r ∨ u = r + 2 * (d * q) then none
  else @ite _ (inPo n r o a t u) (Classical.propDecidable _) (some (modMate n o u))
    (@ite _ (inP2r n r o a u) (Classical.propDecidable _) (some (modMate n (2 * r) u))
      (some (modMate n 0 u)))

/-- **Lemma 4 (`mate4kV2Gt_invol_and_closed`)**: Closure of `P_o` under `M_o`, `P_{2r}` under `M_{2r}`,
    and `D_5 \ (P_o ∪ P_{2r})` under `M_0` (explicitly handling `a = 0`, `a = q - 1`, and `t = 2`),
    yielding full involutivity of `mate4kV2Gt`. -/
theorem mate4kV2Gt_invol_and_closed
    (d q s o a u w : Nat)
    (hd : 1 ≤ d) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hs2 : s < q) (hcop_sq : Nat.gcd s q = 1)
    (ho_lt : o < 4 * (d * q)) (ho_odd : o % 2 = 1)
    (ha_lt : a < q)
    (hbeta_end : v2GtBeta (4 * (d * q)) (d * (2 * s)) o a (2 * (d / Nat.gcd d o) - 1) =
      2 * (d * q) - d * (2 * s))
    (hu : u < 4 * (d * q))
    (hmu : mate4kV2Gt d q s o a (2 * (d / Nat.gcd d o)) u = some w) :
    let n := 4 * (d * q)
    let r := d * (2 * s)
    let t := 2 * (d / Nat.gcd d o)
    (u ≠ 0 ∧ u ≠ 2 * (d * q) ∧ u ≠ r ∧ u ≠ r + 2 * (d * q)) ∧
    w < n ∧ w ≠ u ∧
    ((u + w) % n = 0 ∨ (u + w) % n = 2 * r ∨ (u + w) % n = o) ∧
    mate4kV2Gt d q s o a t w = some u := by
  rcases coset_mod_4d_disjointness d q s o a hd hq hq_odd hs1 hs2 ho_lt ho_odd ha_lt hbeta_end with
    ⟨hPo_nd4, hP2r_nd4, _, _, _⟩
  have hdisj := P_o_disjoint_P_2r_on_odd_cosets d q s o a hd hq hq_odd hs1 hs2 hcop_sq ho_lt ho_odd ha_lt hbeta_end
  rcases order_mod_2d_and_4d d o hd ho_odd with ⟨ht_ge2, _, _, _, _⟩
  let n := 4 * (d * q)
  let r := d * (2 * s)
  let t := 2 * (d / Nat.gcd d o)
  have hn_pos : 0 < n := by
    have : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    dsimp [n]; omega
  have hr_pos : 2 ≤ r := by
    have : 1 * 2 ≤ d * (2 * s) := Nat.mul_le_mul hd (by omega)
    dsimp [r]; omega
  have hr_lt_2dq : r < 2 * (d * q) := by
    have h1 : 2 * s < 2 * q := by omega
    have h2 : d * (2 * s) < d * (2 * q) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : d * (2 * q) = 2 * (d * q) := by ac_rfl
    dsimp [r]; omega
  have h2r_lt : 2 * r < n := by dsimp [n]; omega
  have hbeta0_eq : v2GtBeta n r o a 0 = v2GtAlpha n r o a := by
    unfold v2GtBeta v2GtAlpha; simp
  -- Closure of inPo under modMate n o
  have hPo_closed : ∀ x, inPo n r o a t x → inPo n r o a t (modMate n o x) := by
    intro x hx
    have hsum_y1 : ((n - r) + v2GtAlpha n r o 0) % n = o := by
      unfold v2GtAlpha
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      have h1 : ((n - r) + (o + r) % n) % n = ((n - r) + (o + r)) % n := by
        rw [Nat.add_mod (n - r) ((o + r) % n) n, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show (n - r) + (o + r) = o + n by dsimp [n] at hr_lt_2dq ⊢; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ho_lt]
    have hnr_lt : n - r < n := by dsimp [n]; omega
    have ha0_lt : v2GtAlpha n r o 0 < n := Nat.mod_lt _ hn_pos
    have hy1_mate : modMate n o (n - r) = v2GtAlpha n r o 0 :=
      ((eq_modMate_iff n o (n - r) (v2GtAlpha n r o 0) hnr_lt ha0_lt ho_lt).mp hsum_y1).symm
    have hv0_mate : modMate n o (v2GtAlpha n r o 0) = n - r := by
      rw [← hy1_mate, modMate_invol n o (n - r) hnr_lt ho_lt]
    have hsum_j : ∀ j, 1 ≤ j → j < t →
        (modMate n 0 (v2GtBeta n r o a (j - 1)) + v2GtBeta n r o a j) % n = o := by
      intro j hj1 _
      have hbm_lt : v2GtBeta n r o a (j - 1) < n := Nat.mod_lt _ hn_pos
      have hm_lt : modMate n 0 (v2GtBeta n r o a (j - 1)) < n := modMate_lt n 0 _ hbm_lt hn_pos
      have h0 := modMate_sum n 0 (v2GtBeta n r o a (j - 1)) hbm_lt hn_pos
      rw [Nat.add_comm] at h0
      have hstep : v2GtBeta n r o a j = (v2GtBeta n r o a (j - 1) + o) % n := by
        unfold v2GtBeta
        rw [Nat.add_mod (((j - 1 + 1) * o + r + 2 * a * r) % n) o n, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        have : (j - 1 + 1) * o + o = (j + 1) * o := by
          rw [show j - 1 + 1 = j by omega, show (j + 1) * o = j * o + o by rw [Nat.add_mul]; omega]
        omega
      rw [hstep, Nat.add_mod (modMate n 0 (v2GtBeta n r o a (j - 1))) ((v2GtBeta n r o a (j - 1) + o) % n) n,
          Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc, Nat.add_mod (modMate n 0 (v2GtBeta n r o a (j - 1)) + v2GtBeta n r o a (j - 1)) o n,
          h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ho_lt]
    rcases hx with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · rw [hy1_mate]; exact Or.inr (Or.inl rfl)
    · rw [hv0_mate]; exact Or.inl rfl
    · have hbm_lt : v2GtBeta n r o a (j - 1) < n := Nat.mod_lt _ hn_pos
      have hm_lt : modMate n 0 (v2GtBeta n r o a (j - 1)) < n := modMate_lt n 0 _ hbm_lt hn_pos
      have hbj_lt : v2GtBeta n r o a j < n := Nat.mod_lt _ hn_pos
      have heq_m := ((eq_modMate_iff n o _ _ hm_lt hbj_lt ho_lt).mp (hsum_j j hj1 hj2)).symm
      rw [heq_m]; exact Or.inr (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    · have hbm_lt : v2GtBeta n r o a (j - 1) < n := Nat.mod_lt _ hn_pos
      have hm_lt : modMate n 0 (v2GtBeta n r o a (j - 1)) < n := modMate_lt n 0 _ hbm_lt hn_pos
      have hbj_lt : v2GtBeta n r o a j < n := Nat.mod_lt _ hn_pos
      have hcomm := hsum_j j hj1 hj2
      rw [Nat.add_comm] at hcomm
      have heq_m := ((eq_modMate_iff n o _ _ hbj_lt hm_lt ho_lt).mp hcomm).symm
      rw [heq_m]; exact Or.inr (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
  -- Closure of inP2r under modMate n (2 * r)
  have hP2r_closed : ∀ x, inP2r n r o a x → inP2r n r o a (modMate n (2 * r) x) := by
    intro x hx
    have hsum_i : ∀ i, i < a →
        (modMate n 0 (v2GtAlpha n r o i) + v2GtAlpha n r o (i + 1)) % n = 2 * r := by
      intro i _
      have hai_lt : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
      have h0 := modMate_sum n 0 (v2GtAlpha n r o i) hai_lt hn_pos
      rw [Nat.add_comm] at h0
      have hstep : v2GtAlpha n r o (i + 1) = (v2GtAlpha n r o i + 2 * r) % n := by
        unfold v2GtAlpha
        rw [Nat.add_mod ((o + r + 2 * i * r) % n) (2 * r) n, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        have : 2 * (i + 1) * r = 2 * i * r + 2 * r := by
          rw [show 2 * (i + 1) = 2 * i + 2 by omega, Nat.add_mul]
        omega
      rw [hstep, Nat.add_mod (modMate n 0 (v2GtAlpha n r o i)) ((v2GtAlpha n r o i + 2 * r) % n) n,
          Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc, Nat.add_mod (modMate n 0 (v2GtAlpha n r o i) + v2GtAlpha n r o i) (2 * r) n,
          h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h2r_lt]
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have hai_lt : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
      have hm_lt : modMate n 0 (v2GtAlpha n r o i) < n := modMate_lt n 0 _ hai_lt hn_pos
      have hai1_lt : v2GtAlpha n r o (i + 1) < n := Nat.mod_lt _ hn_pos
      have heq_m := ((eq_modMate_iff n (2 * r) _ _ hm_lt hai1_lt h2r_lt).mp (hsum_i i hi)).symm
      rw [heq_m]; exact Or.inr ⟨i, hi, rfl⟩
    · have hai_lt : v2GtAlpha n r o i < n := Nat.mod_lt _ hn_pos
      have hm_lt : modMate n 0 (v2GtAlpha n r o i) < n := modMate_lt n 0 _ hai_lt hn_pos
      have hai1_lt : v2GtAlpha n r o (i + 1) < n := Nat.mod_lt _ hn_pos
      have hcomm := hsum_i i hi
      rw [Nat.add_comm] at hcomm
      have heq_m := ((eq_modMate_iff n (2 * r) _ _ hai1_lt hm_lt h2r_lt).mp hcomm).symm
      rw [heq_m]; exact Or.inl ⟨i, hi, rfl⟩
  -- Closure of Po union P2r (except endpoints y1, y2) under modMate n 0 (handling a=0, a=q-1, t=2)
  have hUnion_m0 : ∀ z, (inPo n r o a t z ∨ inP2r n r o a z) →
      z = n - r ∨ z = 2 * (d * q) - r ∨
      (inPo n r o a t (modMate n 0 z) ∨ inP2r n r o a (modMate n 0 z)) := by
    intro z hz
    rcases hz with (rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · by_cases ha0 : a = 0
      · subst ha0
        right; right; left
        exact Or.inr (Or.inr (Or.inl ⟨1, by omega, by dsimp [t] at ht_ge2 ⊢; omega, by rw [hbeta0_eq]⟩))
      · right; right; right
        exact Or.inl ⟨0, by omega, rfl⟩
    · rw [modMate_invol n 0 (v2GtBeta n r o a (j - 1)) (Nat.mod_lt _ hn_pos) hn_pos]
      by_cases hj_one : j = 1
      · subst hj_one; simp only [Nat.sub_self]; rw [hbeta0_eq]
        by_cases ha0 : a = 0
        · subst ha0; right; right; left; exact Or.inr (Or.inl rfl)
        · right; right; right
          exact Or.inr ⟨a - 1, by omega, by rw [show a - 1 + 1 = a by omega]⟩
      · right; right; left
        exact Or.inr (Or.inr (Or.inr ⟨j - 1, by omega, by omega, rfl⟩))
    · by_cases hlast : j = t - 1
      · subst hlast; rw [hbeta_end]; exact Or.inr (Or.inl rfl)
      · right; right; left
        exact Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by omega, rfl⟩))
    · rw [modMate_invol n 0 (v2GtAlpha n r o i) (Nat.mod_lt _ hn_pos) hn_pos]
      by_cases hi0 : i = 0
      · subst hi0; right; right; left; exact Or.inr (Or.inl rfl)
      · right; right; right
        exact Or.inr ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩
    · by_cases hia : i + 1 < a
      · right; right; right
        exact Or.inl ⟨i + 1, hia, rfl⟩
      · have hia_eq : i + 1 = a := by omega
        rw [hia_eq, ← hbeta0_eq]
        right; right; left
        exact Or.inr (Or.inr (Or.inl ⟨1, by omega, by dsimp [t] at ht_ge2 ⊢; omega, rfl⟩))
  -- Unfold mate4kV2Gt and split into the 3 branches
  dsimp only
  unfold mate4kV2Gt at hmu
  dsimp only at hmu
  by_cases hD4 : u = 0 ∨ u = 2 * (d * q) ∨ u = r ∨ u = r + 2 * (d * q)
  · rw [if_true_eq hD4] at hmu; contradiction
  · rw [if_false_eq hD4] at hmu
    have hu0 : u ≠ 0 := fun h => hD4 (Or.inl h)
    have hu2k : u ≠ 2 * (d * q) := fun h => hD4 (Or.inr (Or.inl h))
    have hur : u ≠ r := fun h => hD4 (Or.inr (Or.inr (Or.inl h)))
    have hur2k : u ≠ r + 2 * (d * q) := fun h => hD4 (Or.inr (Or.inr (Or.inr h)))
    refine ⟨⟨hu0, hu2k, hur, hur2k⟩, ?_⟩
    by_cases hPo : inPo n r o a t u
    · rw [classical_ite_true _ hPo] at hmu
      have hw : w = modMate n o u := (Option.some.inj hmu).symm
      subst hw
      have hw_Po : inPo n r o a t (modMate n o u) := hPo_closed u hPo
      rcases hPo_nd4 _ hw_Po with ⟨hw_lt, hw_nd4⟩
      have hw_ne : modMate n o u ≠ u := by
        intro heq
        have h2u := (modMate_eq_self_iff n o u hu ho_lt).mp heq
        rw [show 2 * u = u + u by omega, add_mod_eq_iff n u u o hu hu ho_lt] at h2u
        have hn_even : n % 2 = 0 := by
          have : n = 2 * (2 * (d * q)) := by dsimp [n]; ac_rfl
          rw [this, Nat.mul_mod_right]
        omega
      refine ⟨hw_lt, hw_ne, Or.inr (Or.inr (modMate_sum n o u hu ho_lt)), ?_⟩
      unfold mate4kV2Gt; dsimp only
      rw [if_false_eq hw_nd4, classical_ite_true _ hw_Po]
      exact congrArg some (modMate_invol n o u hu ho_lt)
    · rw [classical_ite_false _ hPo] at hmu
      by_cases hP2r : inP2r n r o a u
      · rw [classical_ite_true _ hP2r] at hmu
        have hw : w = modMate n (2 * r) u := (Option.some.inj hmu).symm
        subst hw
        have hw_P2r : inP2r n r o a (modMate n (2 * r) u) := hP2r_closed u hP2r
        rcases hP2r_nd4 _ hw_P2r with ⟨hw_lt, hw_nd4⟩
        have hw_nPo : ¬ inPo n r o a t (modMate n (2 * r) u) :=
          fun hc => hdisj _ hc hw_P2r
        have hw_ne : modMate n (2 * r) u ≠ u := by
          intro heq
          have h2u := (modMate_eq_self_iff n (2 * r) u hu h2r_lt).mp heq
          rw [show 2 * u = u + u by omega, add_mod_eq_iff n u u (2 * r) hu hu h2r_lt] at h2u
          dsimp [n] at h2u hur hur2k; omega
        refine ⟨hw_lt, hw_ne, Or.inr (Or.inl (modMate_sum n (2 * r) u hu h2r_lt)), ?_⟩
        unfold mate4kV2Gt; dsimp only
        rw [if_false_eq hw_nd4, classical_ite_false _ hw_nPo, classical_ite_true _ hw_P2r]
        exact congrArg some (modMate_invol n (2 * r) u hu h2r_lt)
      · rw [classical_ite_false _ hP2r] at hmu
        have hw : w = modMate n 0 u := (Option.some.inj hmu).symm
        subst hw
        have hw_eq : modMate n 0 u = n - u := by
          unfold modMate; split <;> omega
        have hw_lt : modMate n 0 u < n := modMate_lt n 0 u hu hn_pos
        have hw_ne : modMate n 0 u ≠ u := by rw [hw_eq]; dsimp [n] at hu2k hu ⊢; omega
        have hw_nd4 : ¬ (modMate n 0 u = 0 ∨ modMate n 0 u = 2 * (d * q) ∨
            modMate n 0 u = r ∨ modMate n 0 u = r + 2 * (d * q)) := by
          rw [hw_eq]
          rintro (h0 | h2k | hr_eq | hr2k)
          · omega
          · dsimp [n] at h2k hu2k; omega
          · apply hPo; left; omega
          · apply hPo; right; right; right
            refine ⟨t - 1, by dsimp [t] at ht_ge2 ⊢; omega, by dsimp [t] at ht_ge2 ⊢; omega, ?_⟩
            rw [hbeta_end]; dsimp [n] at hr2k ⊢; omega
        have hw_not_union : ¬ (inPo n r o a t (modMate n 0 u) ∨ inP2r n r o a (modMate n 0 u)) := by
          intro hunion
          rcases hUnion_m0 (modMate n 0 u) hunion with hy1 | hy2 | hback
          · rw [hw_eq] at hy1; exact hur (by omega)
          · rw [hw_eq] at hy2; exact hur2k (by dsimp [n] at hy2; omega)
          · rw [modMate_invol n 0 u hu hn_pos] at hback
            rcases hback with hc1 | hc2
            · exact hPo hc1
            · exact hP2r hc2
        have hw_nPo : ¬ inPo n r o a t (modMate n 0 u) := fun hc => hw_not_union (Or.inl hc)
        have hw_nP2r : ¬ inP2r n r o a (modMate n 0 u) := fun hc => hw_not_union (Or.inr hc)
        refine ⟨hw_lt, hw_ne, Or.inl (modMate_sum n 0 u hu hn_pos), ?_⟩
        unfold mate4kV2Gt; dsimp only
        rw [if_false_eq hw_nd4, classical_ite_false _ hw_nPo, classical_ite_false _ hw_nP2r]
        exact congrArg some (modMate_invol n 0 u hu hn_pos)

/-- **Lemma 5 (`even_pair_three_odds_v2_gt_has_four_regular`)**:
    Universal 2-Adic `v_2(r) > v_2(k)` Spanning 4-Factor Theorem (`4 | n`, `|S_odd| = 3`). -/
theorem even_pair_three_odds_v2_gt_has_four_regular
    (d q s o1 o2 o3 : Nat)
    (hd : 1 ≤ d) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hs2 : s < q) (hcop_sq : Nat.gcd s q = 1)
    (ho1 : o1 < 4 * (d * q)) (ho2 : o2 < 4 * (d * q)) (ho3 : o3 < 4 * (d * q))
    (hodd1 : o1 % 2 = 1) (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * (d * q)) [0, 2 * (d * (2 * s)), o1, o2, o3] := by
  rcases exists_v2gt_endpoint_a d q s o1 hd hq hq_odd hs1 hs2 hcop_sq hodd1 with ⟨a, ha_lt, hbeta_end⟩
  let n := 4 * (d * q)
  let r := d * (2 * s)
  let t := 2 * (d / Nat.gcd d o1)
  have hr_pos : 2 ≤ r := by
    have : 1 * 2 ≤ d * (2 * s) := Nat.mul_le_mul hd (by omega)
    dsimp [r]; omega
  have hr_lt_2dq : r < 2 * (d * q) := by
    have h1 : 2 * s < 2 * q := by omega
    have h2 : d * (2 * s) < d * (2 * q) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : d * (2 * q) = 2 * (d * q) := by ac_rfl
    dsimp [r]; omega
  have hn_even : n % 2 = 0 := by
    have : n = 2 * (2 * (d * q)) := by dsimp [n]; ac_rfl
    rw [this, Nat.mul_mod_right]
  refine four_regular_of_involutive_mate n 0 (2 * r) o1 o2 o3
    (fun u => u < n) (mate4kV2Gt d q s o1 a t)
    (by dsimp [n]; omega) (by dsimp [n]; omega) ho1 ho2 ho3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hd12 hd13 hd23
    ⟨0, by dsimp [n]; omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    rcases mate4kV2Gt_invol_and_closed d q s o1 a u w hd hq hq_odd hs1 hs2 hcop_sq ho1 hodd1 ha_lt hbeta_end hu hmu with
      ⟨⟨hu0, hu2k, hur, hur2k⟩, hw_lt, hw_ne, hw_sum, hw_back⟩
    have hv1 : modMate n 0 u < n ∧ modMate n 0 u ≠ u := by
      unfold modMate; split <;> (dsimp [n] at hu ⊢; omega)
    have hv2 : modMate n (2 * r) u < n ∧ modMate n (2 * r) u ≠ u := by
      unfold modMate; split <;> (dsimp [n] at hu ⊢; omega)
    exact ⟨hw_lt, hw_ne,
      (match hw_sum with
       | Or.inl h => Or.inl h
       | Or.inr (Or.inl h) => Or.inr (Or.inl h)
       | Or.inr (Or.inr h) => Or.inr (Or.inr (Or.inl h))),
      hw_back, hv1, hv2,
      modMate_odd_valid n o1 u hn_even hu ho1 hodd1,
      modMate_odd_valid n o2 u hn_even hu ho2 hodd2,
      modMate_odd_valid n o3 u hn_even hu ho3 hodd3⟩
  · intro u hu hmu
    unfold mate4kV2Gt at hmu
    dsimp only at hmu
    by_cases hD4 : u = 0 ∨ u = 2 * (d * q) ∨ u = r ∨ u = r + 2 * (d * q)
    · have hv3 := modMate_odd_valid n o1 u hn_even hu ho1 hodd1
      have hv4 := modMate_odd_valid n o2 u hn_even hu ho2 hodd2
      have hv5 := modMate_odd_valid n o3 u hn_even hu ho3 hodd3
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
      by_cases b1 : inPo n r o1 a t u
      · rw [classical_ite_true _ b1] at hmu; contradiction
      · rw [classical_ite_false _ b1] at hmu
        by_cases b2 : inP2r n r o1 a u
        · rw [classical_ite_true _ b2] at hmu; contradiction
        · rw [classical_ite_false _ b2] at hmu; contradiction

/-- **Unconditional Master Non-Antipodal `4 | n`, `|S_odd| = 3` Theorem**:
    Unites `v_2(r) <= v_2(k)` (`rho` odd) and `v_2(r) > v_2(k)` (`rho` even) via `d = Nat.gcd r k`,
    closing EVERY `k >= 2`, `1 <= r < 2*k` (`r ≠ k`), and ANY 3 distinct odd generators `o1, o2, o3 < 4*k`. -/
theorem even_pair_three_odds_non_antipodal_all_has_four_regular
    (k r o1 o2 o3 : Nat)
    (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < 2 * k) (hr_ne : r ≠ k)
    (ho1 : o1 < 4 * k) (ho2 : o2 < 4 * k) (ho3 : o3 < 4 * k)
    (hodd1 : o1 % 2 = 1) (hodd2 : o2 % 2 = 1) (hodd3 : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k) [0, 2 * r, o1, o2, o3] := by
  rcases gcd_div_left_right r k hr1 with ⟨hd_pos, _, _, hr_eq, hk_eq, hcop_rq⟩
  generalize hd_def : Nat.gcd r k = d at hd_pos hr_eq hk_eq hcop_rq
  generalize hrho_def : r / d = rho at hr_eq hcop_rq
  generalize hq_def : k / d = q at hk_eq hcop_rq
  have hrho_pos : 1 ≤ rho := by
    cases rho with
    | zero => rw [Nat.mul_zero] at hr_eq; omega
    | succ _ => omega
  have hq_pos : 1 ≤ q := by
    cases q with
    | zero => rw [Nat.mul_zero] at hk_eq; omega
    | succ _ => omega
  have hrho_lt_2q : rho < 2 * q := by
    by_cases hlt : rho < 2 * q
    · exact hlt
    · exfalso
      have hge : d * (2 * q) ≤ d * rho := Nat.mul_le_mul_left d (by omega)
      have h2k : 2 * k = d * (2 * q) := by rw [hk_eq]; ac_rfl
      omega
  have hrho_ne_q : rho ≠ q := fun heq => hr_ne (by rw [hr_eq, hk_eq, heq])
  rw [hk_eq] at ho1 ho2 ho3 hk ⊢
  rw [hr_eq]
  by_cases hrho_odd : rho % 2 = 1
  · exact even_pair_three_odds_v2_le_has_four_regular d q rho o1 o2 o3
      hd_pos hq_pos hk hrho_pos hrho_lt_2q hrho_ne_q hrho_odd
      ho1 ho2 ho3 hodd1 hodd2 hodd3 hd12 hd13 hd23
  · have hrho_ev : rho % 2 = 0 := by omega
    let s := rho / 2
    have hrho_2s : rho = 2 * s := by dsimp [s]; omega
    have hs_pos : 1 ≤ s := by omega
    have hs_lt_q : s < q := by omega
    have hq_odd : q % 2 = 1 := by
      by_cases hqe : q % 2 = 0
      · have hdvd1 : 2 ∣ rho := Nat.dvd_of_mod_eq_zero hrho_ev
        have hdvd2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqe
        have hdvdg : 2 ∣ Nat.gcd rho q := Nat.dvd_gcd hdvd1 hdvd2
        rw [hcop_rq] at hdvdg
        rcases hdvdg with ⟨c, hc⟩; omega
      · omega
    have hq_ge3 : 3 ≤ q := by omega
    have hcop_sq : Nat.gcd s q = 1 := by
      rw [hrho_2s] at hcop_rq
      exact Nat.Coprime.coprime_mul_left hcop_rq
    rw [hrho_2s]
    exact even_pair_three_odds_v2_gt_has_four_regular d q s o1 o2 o3
      hd_pos hq_ge3 hq_odd hs_pos hs_lt_q hcop_sq
      ho1 ho2 ho3 hodd1 hodd2 hodd3 hd12 hd13 hd23

/-! ### M4.1, M4.2 (`T' = -T'`), M4.3, and `B_3` Infinite Family via Lemma A -/

private theorem two_mul_mod_two_mul_eq (m t u : Nat) (ht1 : 0 < t) (ht2 : t < m) (hu : u < 2 * m) :
    (2 * u) % (2 * m) = 2 * t ↔ u % m = t := by
  have h2u : 2 * u = u + u := by omega
  rw [h2u, add_mod_eq_iff (2 * m) u u (2 * t) hu hu (by omega)]
  by_cases hlt : u < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem two_mul_mod_two_mul_ne_m (m u : Nat) (hm_odd : m % 2 = 1) (hu : u < 2 * m) :
    (2 * u) % (2 * m) ≠ m := by
  intro heq
  have h2u : 2 * u = u + u := by omega
  rw [h2u, add_mod_eq_iff (2 * m) u u m hu hu (by omega)] at heq
  omega

private theorem modMate_m_ne_self_odd (m u : Nat) (hm_odd : m % 2 = 1) (hu : u < 2 * m) :
    modMate (2 * m) m u ≠ u := by
  unfold modMate; split <;> omega

private theorem modMate_m_mod_m (m u : Nat) (_hm_pos : 0 < m) (hu : u < 2 * m) :
    (modMate (2 * m) m u) % m = (m - u % m) % m := by
  unfold modMate
  by_cases hle : u ≤ m
  · rw [if_true_eq hle]
    by_cases heq : u = m
    · subst heq; simp
    · have hlt : u < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
  · rw [if_false_eq hle]
    have hu_mod : u % m = u - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hu_mod, show m + 2 * m - u = (m - (u - m)) + m by omega, Nat.add_mod_right]

theorem mod4_2_m4_Mm_defect_characterization
    (k t1 t2 t3 t4 u : Nat) (_hk : 2 ≤ k)
    (ht1 : 0 < t1 ∧ t1 < 2 * k + 1)
    (ht2 : 0 < t2 ∧ t2 < 2 * k + 1)
    (ht3 : 0 < t3 ∧ t3 < 2 * k + 1)
    (ht4 : 0 < t4 ∧ t4 < 2 * k + 1) :
    let m := 2 * k + 1
    let S := [m, 2 * t1, 2 * t2, 2 * t3, 2 * t4]
    (isSelfLoopVertex (2 * m) S u ↔
      (u < 2 * m ∧ (u % m = t1 ∨ u % m = t2 ∨ u % m = t3 ∨ u % m = t4))) ∧
    (u < 2 * m → modMate (2 * m) m u ≠ u) ∧
    (isDeg5Vertex (2 * m) S u →
      (isDeg5Vertex (2 * m) S (modMate (2 * m) m u) ↔
        ((m - u % m) % m ≠ t1 ∧ (m - u % m) % m ≠ t2 ∧
         (m - u % m) % m ≠ t3 ∧ (m - u % m) % m ≠ t4))) ∧
    (∀ t, 0 < t → t < m → m - t ≠ t) := by
  let m := 2 * k + 1
  have hm_odd : m % 2 = 1 := by dsimp [m]; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hSL : ∀ v, isSelfLoopVertex (2 * m) [m, 2 * t1, 2 * t2, 2 * t3, 2 * t4] v ↔
      (v < 2 * m ∧ (v % m = t1 ∨ v % m = t2 ∨ v % m = t3 ∨ v % m = t4)) := by
    intro v
    unfold isSelfLoopVertex
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hv, hmem⟩
      refine ⟨hv, ?_⟩
      rcases hmem with h0 | h1 | h2 | h3 | h4
      · exact False.elim (two_mul_mod_two_mul_ne_m m v hm_odd hv h0)
      · exact Or.inl ((two_mul_mod_two_mul_eq m t1 v ht1.1 ht1.2 hv).mp h1)
      · exact Or.inr (Or.inl ((two_mul_mod_two_mul_eq m t2 v ht2.1 ht2.2 hv).mp h2))
      · exact Or.inr (Or.inr (Or.inl ((two_mul_mod_two_mul_eq m t3 v ht3.1 ht3.2 hv).mp h3)))
      · exact Or.inr (Or.inr (Or.inr ((two_mul_mod_two_mul_eq m t4 v ht4.1 ht4.2 hv).mp h4)))
    · rintro ⟨hv, hres⟩
      refine ⟨hv, ?_⟩
      rcases hres with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl ((two_mul_mod_two_mul_eq m t1 v ht1.1 ht1.2 hv).mpr h1))
      · exact Or.inr (Or.inr (Or.inl ((two_mul_mod_two_mul_eq m t2 v ht2.1 ht2.2 hv).mpr h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((two_mul_mod_two_mul_eq m t3 v ht3.1 ht3.2 hv).mpr h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((two_mul_mod_two_mul_eq m t4 v ht4.1 ht4.2 hv).mpr h4))))
  refine ⟨hSL u, fun hu => modMate_m_ne_self_odd m u hm_odd hu, ?_, fun t _ _ => by omega⟩
  intro hu5
  have hult : u < 2 * m := hu5.1
  have hmlt : modMate (2 * m) m u < 2 * m := modMate_lt (2 * m) m u hult (by omega)
  unfold isDeg5Vertex
  rw [hSL (modMate (2 * m) m u), modMate_m_mod_m m u hm_pos hult]
  constructor
  · intro ⟨_, hnot⟩
    exact ⟨fun h => hnot ⟨hmlt, Or.inl h⟩,
           fun h => hnot ⟨hmlt, Or.inr (Or.inl h)⟩,
           fun h => hnot ⟨hmlt, Or.inr (Or.inr (Or.inl h))⟩,
           fun h => hnot ⟨hmlt, Or.inr (Or.inr (Or.inr h))⟩⟩
  · rintro ⟨hn1, hn2, hn3, hn4⟩
    refine ⟨hmlt, ?_⟩
    rintro ⟨_, h1 | h2 | h3 | h4⟩
    · exact hn1 h1
    · exact hn2 h2
    · exact hn3 h3
    · exact hn4 h4

private theorem modMate_2t_mod_m (m t u : Nat) (hm_pos : 0 < m) (ht : t < m) (hu : u < 2 * m) :
    (modMate (2 * m) (2 * t) u) % m = (2 * t + m - u % m) % m := by
  have hsum := modMate_sum (2 * m) (2 * t) u hu (by omega)
  have hdvd : m ∣ 2 * m := ⟨2, by omega⟩
  have hmod : ((u + modMate (2 * m) (2 * t) u) % (2 * m)) % m = (2 * t) % m := by rw [hsum]
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod u _ m] at hmod
  have hu_lt : u % m < m := Nat.mod_lt u hm_pos
  have hw_lt : (modMate (2 * m) (2 * t) u) % m < m := Nat.mod_lt _ hm_pos
  by_cases ht2 : 2 * t < m
  · rw [Nat.mod_eq_of_lt ht2] at hmod
    by_cases hw : u % m + (modMate (2 * m) (2 * t) u) % m < m
    · rw [Nat.mod_eq_of_lt hw] at hmod
      rw [show 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      rw [show 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m by omega,
          Nat.mod_eq_of_lt hw_lt]
  · have ht2_mod : (2 * t) % m = 2 * t - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ht2_mod] at hmod
    by_cases hw : u % m + (modMate (2 * m) (2 * t) u) % m < m
    · rw [Nat.mod_eq_of_lt hw] at hmod
      rw [show 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m + 2 * m by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw_lt]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      rw [show 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]

theorem mod4_2_m4_nonzero_T_deg5_no_isolated
    (k t1 t2 t3 t4 u : Nat) (hk : 2 ≤ k)
    (ht1 : 0 < t1 ∧ t1 < 2 * k + 1)
    (ht2 : 0 < t2 ∧ t2 < 2 * k + 1)
    (ht3 : 0 < t3 ∧ t3 < 2 * k + 1)
    (ht4 : 0 < t4 ∧ t4 < 2 * k + 1)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (hu : isDeg5Vertex (2 * (2 * k + 1)) [2 * k + 1, 2 * t1, 2 * t2, 2 * t3, 2 * t4] u) :
    let m := 2 * k + 1
    let S := [m, 2 * t1, 2 * t2, 2 * t3, 2 * t4]
    ∃ w, isDeg5Vertex (2 * m) S w ∧ CayleyPlusAdj (2 * m) S u w := by
  let m := 2 * k + 1
  let S := [m, 2 * t1, 2 * t2, 2 * t3, 2 * t4]
  have hchar_u := mod4_2_m4_Mm_defect_characterization k t1 t2 t3 t4 u hk ht1 ht2 ht3 ht4
  have hult : u < 2 * m := hu.1
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hadj_of : ∀ s < 2 * m, s ∈ S → modMate (2 * m) s u ≠ u → CayleyPlusAdj (2 * m) S u (modMate (2 * m) s u) := by
    intro s hs hmem hne
    exact ⟨hult, modMate_lt (2 * m) s u hult hs, hne.symm, by rw [modMate_sum (2 * m) s u hult hs]; exact hmem⟩
  have hne_2t : ∀ t, 0 < t → t < m → t ∈ [t1, t2, t3, t4] → modMate (2 * m) (2 * t) u ≠ u := by
    intro t _ htm hmem heq
    apply hu.2
    refine ⟨hult, ?_⟩
    rw [(modMate_eq_self_iff (2 * m) (2 * t) u hult (by omega)).mp heq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  by_cases hw0 : isDeg5Vertex (2 * m) S (modMate (2 * m) m u)
  · exact ⟨modMate (2 * m) m u, hw0,
      hadj_of m (by omega) (by simp [S]) (hchar_u.2.1 hult)⟩
  · have hr_in : (m - u % m) % m = t1 ∨ (m - u % m) % m = t2 ∨
        (m - u % m) % m = t3 ∨ (m - u % m) % m = t4 := by
      have hiff := (hchar_u.2.2.1 hu).mpr
      by_cases e1 : (m - u % m) % m = t1
      · exact Or.inl e1
      · by_cases e2 : (m - u % m) % m = t2
        · exact Or.inr (Or.inl e2)
        · by_cases e3 : (m - u % m) % m = t3
          · exact Or.inr (Or.inr (Or.inl e3))
          · by_cases e4 : (m - u % m) % m = t4
            · exact Or.inr (Or.inr (Or.inr e4))
            · exact False.elim (hw0 (hiff ⟨e1, e2, e3, e4⟩))
    by_cases h1 : isDeg5Vertex (2 * m) S (modMate (2 * m) (2 * t1) u)
    · exact ⟨_, h1, hadj_of (2 * t1) (by omega) (by simp [S]) (hne_2t t1 ht1.1 ht1.2 (by simp))⟩
    · by_cases h2 : isDeg5Vertex (2 * m) S (modMate (2 * m) (2 * t2) u)
      · exact ⟨_, h2, hadj_of (2 * t2) (by omega) (by simp [S]) (hne_2t t2 ht2.1 ht2.2 (by simp))⟩
      · by_cases h3 : isDeg5Vertex (2 * m) S (modMate (2 * m) (2 * t3) u)
        · exact ⟨_, h3, hadj_of (2 * t3) (by omega) (by simp [S]) (hne_2t t3 ht3.1 ht3.2 (by simp))⟩
        · by_cases h4 : isDeg5Vertex (2 * m) S (modMate (2 * m) (2 * t4) u)
          · exact ⟨_, h4, hadj_of (2 * t4) (by omega) (by simp [S]) (hne_2t t4 ht4.1 ht4.2 (by simp))⟩
          · exfalso
            have hd4_of_not_d5 : ∀ t, t < m → ¬ isDeg5Vertex (2 * m) S (modMate (2 * m) (2 * t) u) →
                (2 * t + m - u % m) % m = t1 ∨ (2 * t + m - u % m) % m = t2 ∨
                (2 * t + m - u % m) % m = t3 ∨ (2 * t + m - u % m) % m = t4 := by
              intro t htm hnd5
              have hw_lt : modMate (2 * m) (2 * t) u < 2 * m := modMate_lt (2 * m) (2 * t) u hult (by omega)
              have hch := (mod4_2_m4_Mm_defect_characterization k t1 t2 t3 t4 (modMate (2 * m) (2 * t) u) hk ht1 ht2 ht3 ht4).1
              have hsl : isSelfLoopVertex (2 * m) S (modMate (2 * m) (2 * t) u) := by
                by_cases hs : isSelfLoopVertex (2 * m) S (modMate (2 * m) (2 * t) u)
                · exact hs
                · exact False.elim (hnd5 ⟨hw_lt, hs⟩)
              have hres := (hch.mp hsl).2
              rwa [modMate_2t_mod_m m t u hm_pos htm hult] at hres
            have hc1 := hd4_of_not_d5 t1 ht1.2 h1
            have hc2 := hd4_of_not_d5 t2 ht2.2 h2
            have hc3 := hd4_of_not_d5 t3 ht3.2 h3
            have hc4 := hd4_of_not_d5 t4 ht4.2 h4
            have hu_mod_lt : u % m < m := Nat.mod_lt u hm_pos
            have hu_mod_pos : 0 < u % m := by
              by_cases hz : u % m = 0
              · rw [hz] at hr_in; simp at hr_in
                rcases hr_in with e | e | e | e <;> omega
              · omega
            have hr_val : (m - u % m) % m = m - u % m := Nat.mod_eq_of_lt (by omega)
            rw [hr_val] at hr_in
            have hne_r : ∀ t, 0 < t → t < m → (2 * t + m - u % m) % m ≠ m - u % m := by
              intro t ht0 htm heq
              have hm_odd : m % 2 = 1 := by dsimp [m]; omega
              by_cases hw1 : 2 * t + m - u % m < m
              · rw [Nat.mod_eq_of_lt hw1] at heq; omega
              · by_cases hw2 : 2 * t + m - u % m < 2 * m
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
                · rw [show 2 * t + m - u % m = (2 * t - m - u % m) + 2 * m by omega,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
            have hdist_res : ∀ a b, a < m → b < m → a ≠ b →
                (2 * a + m - u % m) % m ≠ (2 * b + m - u % m) % m := by
              intro a b ha hb hab heq
              have hm_odd : m % 2 = 1 := by dsimp [m]; omega
              have hval_mod : ∀ x < m,
                  ((2 * x + m - u % m < m ∧ (2 * x + m - u % m) % m = 2 * x + m - u % m) ∨
                   (m ≤ 2 * x + m - u % m ∧ 2 * x + m - u % m < 2 * m ∧ (2 * x + m - u % m) % m = 2 * x - u % m) ∨
                   (2 * m ≤ 2 * x + m - u % m ∧ (2 * x + m - u % m) % m = 2 * x - m - u % m)) := by
                intro x hx
                by_cases c1 : 2 * x + m - u % m < m
                · exact Or.inl ⟨c1, Nat.mod_eq_of_lt c1⟩
                · by_cases c2 : 2 * x + m - u % m < 2 * m
                  · exact Or.inr (Or.inl ⟨by omega, c2, by
                      rw [Nat.mod_eq_sub_mod (by omega), show 2 * x + m - u % m - m = 2 * x - u % m by omega,
                          Nat.mod_eq_of_lt (by omega)]⟩)
                  · exact Or.inr (Or.inr ⟨by omega, by
                      rw [show 2 * x + m - u % m = (2 * x - m - u % m) + 2 * m by omega,
                          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩)
              rcases hval_mod a ha with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ea⟩ <;>
              rcases hval_mod b hb with ⟨_, eb⟩ | ⟨_, _, eb⟩ | ⟨_, eb⟩ <;>
              rw [ea, eb] at heq <;> omega
            rcases eliminate_one_from_four hr_in with ⟨c1, c2, c3, hc⟩
            exact not_four_in_three
              (hdist_res t1 t2 ht1.2 ht2.2 h12)
              (hdist_res t1 t3 ht1.2 ht3.2 h13)
              (hdist_res t1 t4 ht1.2 ht4.2 h14)
              (hdist_res t2 t3 ht2.2 ht3.2 h23)
              (hdist_res t2 t4 ht2.2 ht4.2 h24)
              (hdist_res t3 t4 ht3.2 ht4.2 h34)
              (hc _ hc1 (hne_r t1 ht1.1 ht1.2))
              (hc _ hc2 (hne_r t2 ht2.1 ht2.2))
              (hc _ hc3 (hne_r t3 ht3.1 ht3.2))
              (hc _ hc4 (hne_r t4 ht4.1 ht4.2))

/-- **Infinite Non-Spanning Family `B_3` via Lemma A (`IsValidBSupport`)**:
    For every odd `d >= 3` (`m = 3*d`, `n = 6*d = 4*k + 2`), `c ∈ {1, 2}`, and `1 <= a0 < d`,
    `S = [3*d, 2*(c*d), 2*a0, 2*(a0 + d), 2*(a0 + 2*d)]` (which fails spanning 4-factor with
    Tutte deficit +1) satisfies Lemma A (`IsValidBSupport`) with the 2-vertex set `B = {0, 3*d}`
    and 1-line perfect matching `M(u) = modMate (6*d) (2*a0) u` on `A(B)`. -/
theorem mod4_2_m4_B3_family_valid_b_support
    (d c a0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hc : c = 1 ∨ c = 2) (ha1 : 1 ≤ a0) (ha2 : a0 < d) :
    let S := [3 * d, 2 * (c * d), 2 * a0, 2 * (a0 + d), 2 * (a0 + 2 * d)]
    let B : Nat → Prop := fun u => u = 0 ∨ u = 3 * d
    IsValidBSupport (6 * d) S B := by
  dsimp only
  have hn_eq : 6 * d = 2 * (3 * d) := by omega
  rw [hn_eq]
  let m := 3 * d
  let n := 2 * m
  let S := [3 * d, 2 * (c * d), 2 * a0, 2 * (a0 + d), 2 * (a0 + 2 * d)]
  let B : Nat → Prop := fun u => u = 0 ∨ u = 3 * d
  have h2a0_mod_ne0 : (2 * a0) % d ≠ 0 := by
    by_cases hlt : 2 * a0 < d
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2a0_mod_nea0 : (2 * a0) % d ≠ a0 := by
    by_cases hlt : 2 * a0 < d
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSL_B3 : ∀ u, isSelfLoopVertex n S u ↔
      (u < n ∧ (u % m = c * d ∨ u % d = a0)) := by
    intro u
    unfold isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    have hm_odd : m % 2 = 1 := by dsimp [m]; omega
    constructor
    · rintro ⟨hu, h0 | h1 | h2 | h3 | h4⟩
      · exact False.elim (two_mul_mod_two_mul_ne_m m u hm_odd hu h0)
      · refine ⟨hu, Or.inl ?_⟩
        exact (two_mul_mod_two_mul_eq m (c * d) u (by rcases hc with rfl | rfl <;> omega)
          (by dsimp [m]; rcases hc with rfl | rfl <;> omega) hu).mp h1
      · refine ⟨hu, Or.inr ?_⟩
        have h := (two_mul_mod_two_mul_eq m a0 u (by omega) (by dsimp [m]; omega) hu).mp h2
        have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have hm1 : (u % m) % d = a0 % d := by rw [h]
        rwa [Nat.mod_mod_of_dvd u hdvd, Nat.mod_eq_of_lt ha2] at hm1
      · refine ⟨hu, Or.inr ?_⟩
        have h := (two_mul_mod_two_mul_eq m (a0 + d) u (by omega) (by dsimp [m]; omega) hu).mp h3
        have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have hm1 : (u % m) % d = (a0 + d) % d := by rw [h]
        rwa [Nat.mod_mod_of_dvd u hdvd, Nat.add_mod_right, Nat.mod_eq_of_lt ha2] at hm1
      · refine ⟨hu, Or.inr ?_⟩
        have h := (two_mul_mod_two_mul_eq m (a0 + 2 * d) u (by omega) (by dsimp [m]; omega) hu).mp h4
        have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have hm1 : (u % m) % d = (a0 + 2 * d) % d := by rw [h]
        rwa [Nat.mod_mod_of_dvd u hdvd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha2] at hm1
    · rintro ⟨hu, hcd | ha⟩
      · refine ⟨hu, Or.inr (Or.inl ?_)⟩
        exact (two_mul_mod_two_mul_eq m (c * d) u (by rcases hc with rfl | rfl <;> omega)
          (by dsimp [m]; rcases hc with rfl | rfl <;> omega) hu).mpr hcd
      · refine ⟨hu, ?_⟩
        have hum_lt : u % m < 3 * d := Nat.mod_lt u (by dsimp [m]; omega)
        have hum_d : (u % m) % d = a0 := by
          have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
          rwa [Nat.mod_mod_of_dvd u hdvd]
        have hcases : u % m = a0 ∨ u % m = a0 + d ∨ u % m = a0 + 2 * d := by
          have hdiv := (Nat.div_add_mod (u % m) d).symm
          rw [hum_d] at hdiv
          generalize hq_def : (u % m) / d = q0 at hdiv
          have hq_lt : q0 < 3 := by
            by_cases hge : 3 ≤ q0
            · have : d * 3 ≤ d * q0 := Nat.mul_le_mul_left d hge
              omega
            · omega
          have hq012 : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by omega
          rcases hq012 with rfl | rfl | rfl <;> omega
        rcases hcases with h0 | h1 | h2
        · exact Or.inr (Or.inr (Or.inl ((two_mul_mod_two_mul_eq m a0 u (by omega) (by dsimp [m]; omega) hu).mpr h0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((two_mul_mod_two_mul_eq m (a0 + d) u (by omega) (by dsimp [m]; omega) hu).mpr h1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ((two_mul_mod_two_mul_eq m (a0 + 2 * d) u (by omega) (by dsimp [m]; omega) hu).mpr h2))))
  have h2w_helper : ∀ w < 3 * d, (2 * w) % d = (2 * a0) % d →
      (w = a0 ∨ w = a0 + d ∨ w = a0 + 2 * d) := by
    intro w hw_lt h1
    have hw_mod : w % d = a0 := by
      have hw_d_lt : w % d < d := Nat.mod_lt w (by omega)
      have h2w : (2 * (w % d)) % d = (2 * a0) % d := by
        rw [Nat.mul_mod 2 w d, Nat.mod_eq_of_lt (by omega : 2 < d)] at h1; exact h1
      generalize hr_def : w % d = r0 at h2w hw_d_lt
      by_cases c1 : 2 * r0 < d <;> by_cases c2 : 2 * a0 < d
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h2w; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2w; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at h2w; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2w; omega
    have hdiv := (Nat.div_add_mod w d).symm
    rw [hw_mod] at hdiv
    generalize hq_def : w / d = q0 at hdiv
    have hq_lt : q0 < 3 := by
      by_cases hge : 3 ≤ q0
      · have : d * 3 ≤ d * q0 := Nat.mul_le_mul_left d hge
        omega
      · omega
    have hq012 : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by omega
    rcases hq012 with rfl | rfl | rfl <;> omega
  have hadj_B_iff : ∀ u v, u < n → ¬ B u → B v →
      (CayleyPlusAdj n S u v ↔
        ((v = 0 ∧ u % 2 = 0 ∧ (u = 2 * (c * d) ∨ u % d = (2 * a0) % d)) ∨
         (v = 3 * d ∧ u % 2 = 1 ∧ (u % m = (3 - c) * d ∨ u % d = (2 * a0) % d)))) := by
    intro u v hu hnBu hvB
    have hu0 : u ≠ 0 := fun h => hnBu (Or.inl h)
    have hu3d : u ≠ 3 * d := fun h => hnBu (Or.inr h)
    unfold CayleyPlusAdj
    rcases hvB with rfl | rfl
    · constructor
      · rintro ⟨_, _, _, hsum⟩
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hsum
        rw [Nat.add_zero, Nat.mod_eq_of_lt hu] at hsum
        refine Or.inl ⟨rfl, ?_, ?_⟩
        · rcases hsum with h | h | h | h | h <;> omega
        · rcases hsum with h | h | h | h | h
          · exact False.elim (hu3d h)
          · exact Or.inl h
          · exact Or.inr (by rw [h])
          · exact Or.inr (by rw [h, Nat.mul_add, show 2 * d = d * 2 by omega, Nat.add_mul_mod_self_left])
          · exact Or.inr (by rw [h, Nat.mul_add, show 2 * (2 * d) = d * 4 by omega, Nat.add_mul_mod_self_left])
      · rintro (⟨_, hu_ev, hcd | h2a⟩ | ⟨h3d_eq, _, _⟩)
        · refine ⟨hu, by dsimp [n, m]; omega, hu0, ?_⟩
          rw [Nat.add_zero, Nat.mod_eq_of_lt hu]; simp only [S, List.mem_cons]; exact Or.inr (Or.inl hcd)
        · refine ⟨hu, by dsimp [n, m]; omega, hu0, ?_⟩
          rw [Nat.add_zero, Nat.mod_eq_of_lt hu]; simp only [S, List.mem_cons, List.not_mem_nil, or_false]
          have hu_half : u = 2 * (u / 2) := by omega
          have hw_lt : u / 2 < 3 * d := by dsimp [n, m] at hu; omega
          have h2w : (2 * (u / 2)) % d = (2 * a0) % d := by rw [← hu_half]; exact h2a
          rcases h2w_helper (u / 2) hw_lt h2w with hw1 | hw2 | hw3
          · exact Or.inr (Or.inr (Or.inl (by rw [hw1] at hu_half; exact hu_half)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw2] at hu_half; exact hu_half))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw3] at hu_half; exact hu_half))))
        · omega
    · constructor
      · rintro ⟨_, _, _, hsum⟩
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hsum
        by_cases hlt3 : u < 3 * d
        · have hsh : (u + 3 * d) % n = u + 3 * d := Nat.mod_eq_of_lt (by dsimp [n, m] at hu ⊢; omega)
          rw [hsh] at hsum
          refine Or.inr ⟨rfl, by rcases hsum with h | h | h | h | h <;> omega, ?_⟩
          rcases hsum with h | h | h | h | h
          · omega
          · left; dsimp [m]; rcases hc with rfl | rfl <;> (rw [Nat.mod_eq_of_lt hlt3]; omega)
          · omega
          · right
            have hmod_d : ((u + 3 * d) % d) = (2 * (a0 + d)) % d := by rw [h]
            rw [show u + 3 * d = u + d * 3 by omega, Nat.add_mul_mod_self_left,
                Nat.mul_add, show 2 * d = d * 2 by omega, Nat.add_mul_mod_self_left] at hmod_d
            exact hmod_d
          · right
            have hmod_d : ((u + 3 * d) % d) = (2 * (a0 + 2 * d)) % d := by rw [h]
            rw [show u + 3 * d = u + d * 3 by omega, Nat.add_mul_mod_self_left,
                Nat.mul_add, show 2 * (2 * d) = d * 4 by omega, Nat.add_mul_mod_self_left] at hmod_d
            exact hmod_d
        · have hsh : (u + 3 * d) % n = u - 3 * d := by
            rw [Nat.mod_eq_sub_mod (by dsimp [n, m]; omega),
                show u + 3 * d - n = u - 3 * d by dsimp [n, m]; omega,
                Nat.mod_eq_of_lt (by dsimp [n, m] at hu ⊢; omega)]
          rw [hsh] at hsum
          refine Or.inr ⟨rfl, by rcases hsum with h | h | h | h | h <;> omega, ?_⟩
          rcases hsum with h | h | h | h | h
          · omega
          · left
            dsimp [m]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp [n, m] at hu; omega)]
            rcases hc with rfl | rfl <;> omega
          · right
            have hmod_d : ((u - 3 * d) % d) = (2 * a0) % d := by rw [h]
            rw [show u = (u - 3 * d) + d * 3 by omega, Nat.add_mul_mod_self_left]; exact hmod_d
          · right
            have hmod_d : ((u - 3 * d) % d) = (2 * (a0 + d)) % d := by rw [h]
            rw [show u = (u - 3 * d) + d * 3 by omega, Nat.add_mul_mod_self_left]
            rw [Nat.mul_add, show 2 * d = d * 2 by omega, Nat.add_mul_mod_self_left] at hmod_d
            exact hmod_d
          · right
            have hmod_d : ((u - 3 * d) % d) = (2 * (a0 + 2 * d)) % d := by rw [h]
            rw [show u = (u - 3 * d) + d * 3 by omega, Nat.add_mul_mod_self_left]
            rw [Nat.mul_add, show 2 * (2 * d) = d * 4 by omega, Nat.add_mul_mod_self_left] at hmod_d
            exact hmod_d
      · rintro (⟨h0_eq, _, _⟩ | ⟨_, hu_od, h3c | h2a⟩)
        · omega
        · refine ⟨hu, by dsimp [n, m]; omega, hu3d, ?_⟩
          simp only [S, List.mem_cons]
          dsimp [m, n] at h3c hu ⊢
          by_cases hlt3 : u < 3 * d
          · rw [Nat.mod_eq_of_lt hlt3] at h3c
            rcases hc with rfl | rfl
            · omega
            · have hu_eq : u = d := by omega
              rw [hu_eq]
              rw [Nat.mod_eq_of_lt (by omega : d + 3 * d < 2 * (3 * d))]
              exact Or.inr (Or.inl (by omega))
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3c
            rcases hc with rfl | rfl
            · have hu_eq : u = 5 * d := by omega
              rw [hu_eq]
              rw [Nat.mod_eq_sub_mod (by omega : 2 * (3 * d) ≤ 5 * d + 3 * d),
                  show 5 * d + 3 * d - 2 * (3 * d) = 2 * (1 * d) by omega,
                  Nat.mod_eq_of_lt (by omega)]
              exact Or.inr (Or.inl rfl)
            · omega
        · refine ⟨hu, by dsimp [n, m]; omega, hu3d, ?_⟩
          simp only [S, List.mem_cons, List.not_mem_nil, or_false]
          have hv_ev_props : ((u + 3 * d) % n) < 6 * d ∧ ((u + 3 * d) % n) % 2 = 0 ∧
              ((u + 3 * d) % n) % d = (2 * a0) % d := by
            by_cases hlt3 : u < 3 * d
            · have hsh : (u + 3 * d) % n = u + 3 * d := Nat.mod_eq_of_lt (by dsimp [n, m]; omega)
              rw [hsh]
              refine ⟨by omega, by omega, ?_⟩
              rw [show u + 3 * d = u + d * 3 by omega, Nat.add_mul_mod_self_left]; exact h2a
            · have hsh : (u + 3 * d) % n = u - 3 * d := by
                rw [Nat.mod_eq_sub_mod (by dsimp [n, m]; omega),
                    show u + 3 * d - n = u - 3 * d by dsimp [n, m]; omega,
                    Nat.mod_eq_of_lt (by dsimp [n, m] at hu ⊢; omega)]
              rw [hsh]
              refine ⟨by dsimp [n, m] at hu; omega, by omega, ?_⟩
              have : u = (u - 3 * d) + d * 3 := by omega
              rw [this, Nat.add_mul_mod_self_left] at h2a; exact h2a
          generalize hv_def : (u + 3 * d) % n = v_ev at hv_ev_props ⊢
          rcases hv_ev_props with ⟨hv_lt, hv_ev, hv_mod⟩
          have hv_half : v_ev = 2 * (v_ev / 2) := by omega
          have hw_lt : v_ev / 2 < 3 * d := by omega
          have h2w : (2 * (v_ev / 2)) % d = (2 * a0) % d := by rw [← hv_half]; exact hv_mod
          rcases h2w_helper (v_ev / 2) hw_lt h2w with hw1 | hw2 | hw3
          · exact Or.inr (Or.inr (Or.inl (by rw [hw1] at hv_half; exact hv_half)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw2] at hv_half; exact hv_half))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw3] at hv_half; exact hv_half))))
  have hact_iff : ∀ u, activeDeg5 n S B u ↔
      (u < n ∧ u % d ≠ 0 ∧ u % d ≠ a0 ∧ u % d ≠ (2 * a0) % d) := by
    intro u
    unfold activeDeg5 isDeg5Vertex
    rw [hSL_B3 u]
    constructor
    · rintro ⟨⟨hu, hnotSL⟩, hnBu, hnoB⟩
      have hna0 : u % d ≠ a0 := fun h => hnotSL ⟨hu, Or.inr h⟩
      have hn2a0 : u % d ≠ (2 * a0) % d := by
        intro h2a
        by_cases hev : u % 2 = 0
        · exact hnoB 0 (Or.inl rfl) ((hadj_B_iff u 0 hu hnBu (Or.inl rfl)).mpr (Or.inl ⟨rfl, hev, Or.inr h2a⟩))
        · exact hnoB (3 * d) (Or.inr rfl) ((hadj_B_iff u (3 * d) hu hnBu (Or.inr rfl)).mpr (Or.inr ⟨rfl, by omega, Or.inr h2a⟩))
      have hn0 : u % d ≠ 0 := by
        intro h0
        have hu_div : u = d * (u / d) := by
          have := Nat.div_add_mod u d; rw [h0] at this; omega
        generalize hq_def : u / d = q0 at hu_div
        have hq_lt : q0 < 6 := by
          by_cases hge : 6 ≤ q0
          · have : d * 6 ≤ d * q0 := Nat.mul_le_mul_left d hge
            dsimp [n, m] at hu; omega
          · omega
        have hu0 : u ≠ 0 := fun h => hnBu (Or.inl h)
        have hu3d : u ≠ 3 * d := fun h => hnBu (Or.inr h)
        have hnot_cd : u % m ≠ c * d := fun h => hnotSL ⟨hu, Or.inl h⟩
        have hq_05 : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 ∨ q0 = 4 ∨ q0 = 5 := by omega
        rcases hc with rfl | rfl
        · rcases hq_05 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hu0 (by omega)
          · exact hnot_cd (by dsimp [m]; rw [hu_div, Nat.mod_eq_of_lt (by omega)]; omega)
          · exact hnoB 0 (Or.inl rfl) ((hadj_B_iff _ 0 hu hnBu (Or.inl rfl)).mpr
              (Or.inl ⟨rfl, by omega, Or.inl (by omega)⟩))
          · exact hu3d (by omega)
          · exact hnot_cd (by dsimp [m]; rw [hu_div, Nat.mod_eq_sub_mod (by omega), show d * 4 - 3 * d = 1 * d by omega, Nat.mod_eq_of_lt (by omega)])
          · exact hnoB (3 * d) (Or.inr rfl) ((hadj_B_iff _ (3 * d) hu hnBu (Or.inr rfl)).mpr
              (Or.inr ⟨rfl, by omega, Or.inl (by dsimp [m]; rw [hu_div, Nat.mod_eq_sub_mod (by omega), show d * 5 - 3 * d = (3 - 1) * d by omega, Nat.mod_eq_of_lt (by omega)])⟩))
        · rcases hq_05 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hu0 (by omega)
          · exact hnoB (3 * d) (Or.inr rfl) ((hadj_B_iff _ (3 * d) hu hnBu (Or.inr rfl)).mpr
              (Or.inr ⟨rfl, by omega, Or.inl (by dsimp [m]; rw [hu_div, Nat.mod_eq_of_lt (by omega)]; omega)⟩))
          · exact hnot_cd (by dsimp [m]; rw [hu_div, Nat.mod_eq_of_lt (by omega)]; omega)
          · exact hu3d (by omega)
          · exact hnoB 0 (Or.inl rfl) ((hadj_B_iff _ 0 hu hnBu (Or.inl rfl)).mpr
              (Or.inl ⟨rfl, by omega, Or.inl (by omega)⟩))
          · exact hnot_cd (by dsimp [m]; rw [hu_div, Nat.mod_eq_sub_mod (by omega), show d * 5 - 3 * d = 2 * d by omega, Nat.mod_eq_of_lt (by omega)])
      exact ⟨hu, hn0, hna0, hn2a0⟩
    · rintro ⟨hu, hn0, hna0, hn2a0⟩
      have hnBu : ¬ B u := by
        rintro (rfl | rfl)
        · simp at hn0
        · rw [Nat.mul_mod_left] at hn0; exact hn0 rfl
      have hnot_cd : u % m ≠ c * d := by
        intro hcd
        have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h1 : (u % m) % d = (c * d) % d := by rw [hcd]
        rw [Nat.mod_mod_of_dvd u hdvd, Nat.mul_mod_left] at h1
        exact hn0 h1
      refine ⟨⟨hu, fun ⟨_, hh⟩ => by rcases hh with h1 | h2; exact hnot_cd h1; exact hna0 h2⟩, hnBu, ?_⟩
      intro v hvB hadj
      have hiff := (hadj_B_iff u v hu hnBu hvB).mp hadj
      rcases hiff with ⟨_, _, h2cd | h2a⟩ | ⟨_, _, h3c | h2a⟩
      · apply hn0; rw [h2cd, show 2 * (c * d) = (2 * c) * d by ac_rfl, Nat.mul_mod_left]
      · exact hn2a0 h2a
      · apply hn0
        have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h1 : (u % m) % d = ((3 - c) * d) % d := by rw [h3c]
        rw [Nat.mod_mod_of_dvd u hdvd, Nat.mul_mod_left] at h1
        exact h1
      · exact hn2a0 h2a
  refine ⟨?_, ⟨1, by omega, by rintro (h | h) <;> omega⟩, ?_, ?_, ?_⟩
  · rintro u (rfl | rfl) <;> omega
  · intro u huSL hnBu v hvB hadj
    rcases (hSL_B3 u).mp huSL with ⟨hu, hcd | ha⟩
    · rcases (hadj_B_iff u v hu hnBu hvB).mp hadj with ⟨_, _, h2cd | h2a⟩ | ⟨_, _, h3c | h2a⟩
      · dsimp [m] at hcd
        rcases hc with rfl | rfl
        · rw [h2cd, Nat.mod_eq_of_lt (by omega)] at hcd; omega
        · rw [h2cd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hcd; omega
      · have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h1 : (u % m) % d = (c * d) % d := by rw [hcd]
        rw [Nat.mod_mod_of_dvd u hdvd, Nat.mul_mod_left] at h1
        exact h2a0_mod_ne0 (h2a.symm.trans h1)
      · dsimp [m] at hcd h3c; rcases hc with rfl | rfl <;> omega
      · have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h1 : (u % m) % d = (c * d) % d := by rw [hcd]
        rw [Nat.mod_mod_of_dvd u hdvd, Nat.mul_mod_left] at h1
        exact h2a0_mod_ne0 (h2a.symm.trans h1)
    · rcases (hadj_B_iff u v hu hnBu hvB).mp hadj with ⟨_, _, h2cd | h2a⟩ | ⟨_, _, h3c | h2a⟩
      · rw [h2cd, show 2 * (c * d) = (2 * c) * d by ac_rfl, Nat.mul_mod_left] at ha; omega
      · exact h2a0_mod_nea0 (h2a.symm.trans ha)
      · have hdvd : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h1 : (u % m) % d = ((3 - c) * d) % d := by rw [h3c]
        rw [Nat.mod_mod_of_dvd u hdvd, Nat.mul_mod_left] at h1
        omega
      · exact h2a0_mod_nea0 (h2a.symm.trans ha)
  · intro u hu5 hnBu v1 v2 hv1 hv2 ha1' ha2'
    have h1 := (hadj_B_iff u v1 hu5.1 hnBu hv1).mp ha1'
    have h2 := (hadj_B_iff u v2 hu5.1 hnBu hv2).mp ha2'
    rcases h1 with ⟨rfl, hev, _⟩ | ⟨rfl, hod, _⟩ <;>
    rcases h2 with ⟨rfl, hev2, _⟩ | ⟨rfl, hod2, _⟩ <;> omega
  · let M : Nat → Nat → Prop := fun u v =>
      activeDeg5 n S B u ∧ v = modMate n (2 * a0) u
    have hmate_act : ∀ u, activeDeg5 n S B u →
        activeDeg5 n S B (modMate n (2 * a0) u) ∧ modMate n (2 * a0) u ≠ u := by
      intro u hact
      rcases (hact_iff u).mp hact with ⟨hu, hn0, hna0, hn2a0⟩
      have hw_lt : modMate n (2 * a0) u < n := modMate_lt n (2 * a0) u hu (by dsimp [n, m]; omega)
      have hsum := modMate_sum n (2 * a0) u hu (by dsimp [n, m]; omega)
      have hdvd : d ∣ n := ⟨6, by dsimp [n, m]; omega⟩
      have hmod_sum : (u % d + (modMate n (2 * a0) u) % d) % d = (2 * a0) % d := by
        rw [← Nat.add_mod, ← Nat.mod_mod_of_dvd _ hdvd, hsum]
      have hu_d_lt : u % d < d := Nat.mod_lt u (by omega)
      have hw_d_lt : (modMate n (2 * a0) u) % d < d := Nat.mod_lt _ (by omega)
      have h2a_d_lt : (2 * a0) % d < d := Nat.mod_lt _ (by omega)
      have hw_ne0 : (modMate n (2 * a0) u) % d ≠ 0 := by
        intro hz; rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hu_d_lt] at hmod_sum
        exact hn2a0 hmod_sum
      have hw_ne2a0 : (modMate n (2 * a0) u) % d ≠ (2 * a0) % d := by
        intro h2
        rw [h2, Nat.add_comm] at hmod_sum
        by_cases hwrap : (2 * a0) % d + u % d < d
        · rw [Nat.mod_eq_of_lt hwrap] at hmod_sum; exact hn0 (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_sum; omega
      have hw_nea0 : (modMate n (2 * a0) u) % d ≠ a0 := by
        intro ha
        have hsum_ru : (u % d + a0) % d = (a0 + a0) % d := by
          rw [ha] at hmod_sum
          rwa [show 2 * a0 = a0 + a0 by omega] at hmod_sum
        generalize hru : u % d = ru at hsum_ru hu_d_lt hna0
        by_cases c1 : ru + a0 < d <;> by_cases c2 : a0 + a0 < d
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hsum_ru; exact hna0 (by omega)
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_ru; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hsum_ru; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_ru; exact hna0 (by omega)
      have hw_ne_u : modMate n (2 * a0) u ≠ u := by
        intro heq
        have h2u := (modMate_eq_self_iff n (2 * a0) u hu (by dsimp [n, m]; omega)).mp heq
        have h2 : u % m = a0 :=
          (two_mul_mod_two_mul_eq m a0 u (by omega) (by dsimp [m]; omega) hu).mp h2u
        have hdvd_m : d ∣ m := ⟨3, by dsimp [m]; omega⟩
        have h3 : (u % m) % d = a0 % d := by rw [h2]
        rw [Nat.mod_mod_of_dvd u hdvd_m, Nat.mod_eq_of_lt ha2] at h3
        exact hna0 h3
      exact ⟨(hact_iff _).mpr ⟨hw_lt, hw_ne0, hw_nea0, hw_ne2a0⟩, hw_ne_u⟩
    refine ⟨M, ?_, ?_, ?_⟩
    · rintro u v ⟨hact, rfl⟩
      rcases hmate_act u hact with ⟨hw_act, hw_ne⟩
      have hu := hact.1.1
      refine ⟨hact, hw_act, hu, modMate_lt n (2 * a0) u hu (by dsimp [n, m]; omega), hw_ne.symm, ?_⟩
      rw [modMate_sum n (2 * a0) u hu (by dsimp [n, m]; omega)]
      simp
    · rintro u v ⟨hact, rfl⟩
      rcases hmate_act u hact with ⟨hw_act, _⟩
      exact ⟨hw_act, (modMate_invol n (2 * a0) u hact.1.1 (by dsimp [n, m]; omega)).symm⟩
    · intro u hact
      exact ⟨modMate n (2 * a0) u, ⟨hact, rfl⟩, fun _ ⟨_, hw⟩ => hw⟩


/-- **Infinite Non-Spanning Family `A_3` (`m = 9*r`, `d = 3*r`, `r >= 1` odd) via Lemma A (`IsValidBSupport`)**:
    For every odd `r >= 1` (`n = 18*r = 4*k + 2`), `S = [9*r, 6*r, 12*r, 2*r, 8*r]` belongs to the
    non-spanning `A_3` family (`T' = {3*r, 6*r, r, 4*r}`, failing `span4` with Tutte deficit +1)
    and satisfies Lemma A (`IsValidBSupport`) with the 1-vertex support `B = {r}` (`18*r - 1`
    covered vertices) and explicit 3-exception matching `(16*r ↔ 14*r, 2*r ↔ 0, 9*r ↔ 17*r)`
    plus `M_{9r}` on the remaining `18*r - 19` vertices of `A(B)`. -/

private theorem ne_of_eq_sub {u w S A B : Nat}
    (hw : w = S - u) (hle : u ≤ S) (hAB : A + B = S) (hne : u ≠ A) : w ≠ B := by
  intro h; apply hne; omega

private theorem mul_ne_mul_right_pos {a b r : Nat} (hr : 1 ≤ r) (hab : a ≠ b) : a * r ≠ b * r := by
  intro heq
  have h1 : (a * r) / r = (b * r) / r := congrArg (· / r) heq
  rw [Nat.mul_div_left a (by omega), Nat.mul_div_left b (by omega)] at h1
  exact hab h1

theorem mod4_2_m4_A3_m9r_family_valid_b_support
    (r : Nat) (hr : 1 ≤ r) (hr_odd : r % 2 = 1) :
    let S := [9 * r, 6 * r, 12 * r, 2 * r, 8 * r]
    let B : Nat → Prop := fun u => u = r
    IsValidBSupport (18 * r) S B := by
  dsimp only
  let S := [9 * r, 6 * r, 12 * r, 2 * r, 8 * r]
  let B : Nat → Prop := fun u => u = r
  have hSL : ∀ u, isSelfLoopVertex (18 * r) S u ↔
      (u = r ∨ u = 3 * r ∨ u = 4 * r ∨ u = 6 * r ∨
       u = 10 * r ∨ u = 12 * r ∨ u = 13 * r ∨ u = 15 * r) := by
    intro u
    unfold isSelfLoopVertex
    dsimp [S]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h2u : 2 * u = u + u := by omega
    constructor
    · rintro ⟨hu, h1 | h2 | h3 | h4 | h5⟩
      · rw [h2u, add_mod_eq_iff (18 * r) u u (9 * r) hu hu (by omega)] at h1; omega
      · rw [h2u, add_mod_eq_iff (18 * r) u u (6 * r) hu hu (by omega)] at h2; omega
      · rw [h2u, add_mod_eq_iff (18 * r) u u (12 * r) hu hu (by omega)] at h3; omega
      · rw [h2u, add_mod_eq_iff (18 * r) u u (2 * r) hu hu (by omega)] at h4; omega
      · rw [h2u, add_mod_eq_iff (18 * r) u u (8 * r) hu hu (by omega)] at h5; omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))))⟩
      · refine ⟨by omega, Or.inr (Or.inl ?_)⟩; rw [show 2 * (3 * r) = 6 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩; rw [show 2 * (4 * r) = 8 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩; rw [show 2 * (6 * r) = 12 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        rw [Nat.mod_eq_sub_mod (by omega), show 2 * (10 * r) - 18 * r = 2 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inl ?_)⟩
        rw [Nat.mod_eq_sub_mod (by omega), show 2 * (12 * r) - 18 * r = 6 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        rw [Nat.mod_eq_sub_mod (by omega), show 2 * (13 * r) - 18 * r = 8 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [Nat.mod_eq_sub_mod (by omega), show 2 * (15 * r) - 18 * r = 12 * r by omega]; exact Nat.mod_eq_of_lt (by omega)
  have hadj_r_iff : ∀ u, u < 18 * r → u ≠ r →
      (CayleyPlusAdj (18 * r) S u r ↔ (u = 5 * r ∨ u = 7 * r ∨ u = 8 * r ∨ u = 11 * r)) := by
    intro u hu hne
    unfold CayleyPlusAdj
    dsimp [S]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, _, _, h1 | h2 | h3 | h4 | h5⟩
      · rw [add_mod_eq_iff (18 * r) u r (9 * r) hu (by omega) (by omega)] at h1; omega
      · rw [add_mod_eq_iff (18 * r) u r (6 * r) hu (by omega) (by omega)] at h2; omega
      · rw [add_mod_eq_iff (18 * r) u r (12 * r) hu (by omega) (by omega)] at h3; omega
      · rw [add_mod_eq_iff (18 * r) u r (2 * r) hu (by omega) (by omega)] at h4; omega
      · rw [add_mod_eq_iff (18 * r) u r (8 * r) hu (by omega) (by omega)] at h5; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hu, by omega, hne, Or.inr (Or.inl (by rw [show 5 * r + r = 6 * r by omega, Nat.mod_eq_of_lt (by omega)]))⟩
      · exact ⟨hu, by omega, hne, Or.inr (Or.inr (Or.inr (Or.inr (by rw [show 7 * r + r = 8 * r by omega, Nat.mod_eq_of_lt (by omega)]))))⟩
      · exact ⟨hu, by omega, hne, Or.inl (by rw [show 8 * r + r = 9 * r by omega, Nat.mod_eq_of_lt (by omega)])⟩
      · exact ⟨hu, by omega, hne, Or.inr (Or.inr (Or.inl (by rw [show 11 * r + r = 12 * r by omega, Nat.mod_eq_of_lt (by omega)])))⟩
  have hact_iff : ∀ u, activeDeg5 (18 * r) S B u ↔
      (u < 18 * r ∧ u ≠ r ∧ u ≠ 3 * r ∧ u ≠ 4 * r ∧ u ≠ 5 * r ∧ u ≠ 6 * r ∧
       u ≠ 7 * r ∧ u ≠ 8 * r ∧ u ≠ 10 * r ∧ u ≠ 11 * r ∧ u ≠ 12 * r ∧ u ≠ 13 * r ∧ u ≠ 15 * r) := by
    intro u
    unfold activeDeg5 isDeg5Vertex
    rw [hSL u]
    constructor
    · rintro ⟨⟨hu, hnSL⟩, hnB, hnoB⟩
      have hnr : u ≠ r := hnB
      have hnot4 : ¬ (u = 5 * r ∨ u = 7 * r ∨ u = 8 * r ∨ u = 11 * r) :=
        fun hc => hnoB r rfl ((hadj_r_iff u hu hnr).mpr hc)
      refine ⟨hu, hnr,
        fun h => hnSL (Or.inr (Or.inl h)),
        fun h => hnSL (Or.inr (Or.inr (Or.inl h))),
        fun h => hnot4 (Or.inl h),
        fun h => hnSL (Or.inr (Or.inr (Or.inr (Or.inl h)))),
        fun h => hnot4 (Or.inr (Or.inl h)),
        fun h => hnot4 (Or.inr (Or.inr (Or.inl h))),
        fun h => hnSL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        fun h => hnot4 (Or.inr (Or.inr (Or.inr h))),
        fun h => hnSL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        fun h => hnSL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        fun h => hnSL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))⟩
    · rintro ⟨hu, e1, e3, e4, e5, e6, e7, e8, e10, e11, e12, e13, e15⟩
      refine ⟨⟨hu, ?_⟩, e1, ?_⟩
      · rintro (h | h | h | h | h | h | h | h)
        · exact e1 h
        · exact e3 h
        · exact e4 h
        · exact e6 h
        · exact e10 h
        · exact e12 h
        · exact e13 h
        · exact e15 h
      · intro v hvB hadj
        change v = r at hvB; rw [hvB] at hadj
        rcases (hadj_r_iff u hu e1).mp hadj with h | h | h | h
        · exact e5 h
        · exact e7 h
        · exact e8 h
        · exact e11 h
  have hact_of_mul : ∀ c, c < 18 → c ≠ 1 → c ≠ 3 → c ≠ 4 → c ≠ 5 → c ≠ 6 →
      c ≠ 7 → c ≠ 8 → c ≠ 10 → c ≠ 11 → c ≠ 12 → c ≠ 13 → c ≠ 15 →
      activeDeg5 (18 * r) S B (c * r) := by
    intro c hc0 hc1 hc3 hc4 hc5 hc6 hc7 hc8 hc10 hc11 hc12 hc13 hc15
    have hlt18 : c * r < 18 * r := Nat.mul_lt_mul_of_pos_right hc0 (by omega)
    have hne1 : c * r ≠ r := by
      have := mul_ne_mul_right_pos hr hc1; rwa [Nat.one_mul] at this
    exact (hact_iff (c * r)).mpr ⟨hlt18, hne1,
      mul_ne_mul_right_pos hr hc3, mul_ne_mul_right_pos hr hc4,
      mul_ne_mul_right_pos hr hc5, mul_ne_mul_right_pos hr hc6,
      mul_ne_mul_right_pos hr hc7, mul_ne_mul_right_pos hr hc8,
      mul_ne_mul_right_pos hr hc10, mul_ne_mul_right_pos hr hc11,
      mul_ne_mul_right_pos hr hc12, mul_ne_mul_right_pos hr hc13,
      mul_ne_mul_right_pos hr hc15⟩
  refine ⟨by intro u hu; change u = r at hu; omega, ⟨0, by omega, by change 0 ≠ r; omega⟩, ?_, ?_, ?_⟩
  · intro u huSL hnBu v hvB hadj
    change v = r at hvB; change u ≠ r at hnBu; rw [hvB] at hadj
    have h1 := (hSL u).mp huSL
    have h2 := (hadj_r_iff u (by rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) hnBu).mp hadj
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h <;> omega
  · intro u _ _ v1 v2 hv1 hv2 _ _
    change v1 = r at hv1; change v2 = r at hv2; omega
  · let mateA3 : Nat → Nat := fun u =>
      if u = 16 * r then 14 * r
      else if u = 14 * r then 16 * r
      else if u = 2 * r then 0
      else if u = 0 then 2 * r
      else if u = 9 * r then 17 * r
      else if u = 17 * r then 9 * r
      else modMate (18 * r) (9 * r) u
    let M : Nat → Nat → Prop := fun u v => activeDeg5 (18 * r) S B u ∧ v = mateA3 u
    have hm16 : mateA3 (16 * r) = 14 * r := by dsimp [mateA3]; rw [if_true_eq rfl]
    have hm14 : mateA3 (14 * r) = 16 * r := by
      dsimp [mateA3]; rw [if_false_eq (mul_ne_mul_right_pos hr (by omega)), if_true_eq rfl]
    have hm2 : mateA3 (2 * r) = 0 := by
      dsimp [mateA3]
      rw [if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)), if_true_eq rfl]
    have hm0 : mateA3 0 = 2 * r := by
      dsimp [mateA3]
      rw [if_false_eq (by omega), if_false_eq (by omega), if_false_eq (by omega)]
    have hm9 : mateA3 (9 * r) = 17 * r := by
      dsimp [mateA3]
      rw [if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (by omega), if_true_eq rfl]
    have hm17 : mateA3 (17 * r) = 9 * r := by
      dsimp [mateA3]
      rw [if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)),
          if_false_eq (by omega),
          if_false_eq (mul_ne_mul_right_pos hr (by omega)), if_true_eq rfl]
    have hmate_props : ∀ u, activeDeg5 (18 * r) S B u →
        activeDeg5 (18 * r) S B (mateA3 u) ∧
        mateA3 (mateA3 u) = u ∧
        CayleyPlusAdj (18 * r) S u (mateA3 u) := by
      intro u hact
      by_cases c1 : u = 16 * r
      · rw [c1, hm16]
        refine ⟨hact_of_mul 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hm14, by omega, by omega, mul_ne_mul_right_pos hr (by omega), ?_⟩
        dsimp [S]; simp only [List.mem_cons]; right; right; left
        rw [Nat.mod_eq_sub_mod (by omega), show 16 * r + 14 * r - 18 * r = 12 * r by omega, Nat.mod_eq_of_lt (by omega)]
      · by_cases c2 : u = 14 * r
        · rw [c2, hm14]
          refine ⟨hact_of_mul 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hm16, by omega, by omega, mul_ne_mul_right_pos hr (by omega), ?_⟩
          dsimp [S]; simp only [List.mem_cons]; right; right; left
          rw [Nat.mod_eq_sub_mod (by omega), show 14 * r + 16 * r - 18 * r = 12 * r by omega, Nat.mod_eq_of_lt (by omega)]
        · by_cases c3 : u = 2 * r
          · rw [c3, hm2]
            have h0_act : activeDeg5 (18 * r) S B 0 := by
              rw [show (0 : Nat) = 0 * r by simp]
              exact hact_of_mul 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            refine ⟨h0_act, hm0, by omega, by omega, by omega, ?_⟩
            dsimp [S]; simp only [List.mem_cons]; right; right; right; left
            exact Nat.mod_eq_of_lt (by omega)
          · by_cases c4 : u = 0
            · rw [c4, hm0]
              refine ⟨hact_of_mul 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                hm2, by omega, by omega, by omega, ?_⟩
              dsimp [S]; simp only [List.mem_cons]; right; right; right; left
              rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            · by_cases c5 : u = 9 * r
              · rw [c5, hm9]
                refine ⟨hact_of_mul 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hm17, by omega, by omega, mul_ne_mul_right_pos hr (by omega), ?_⟩
                dsimp [S]; simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right
                rw [Nat.mod_eq_sub_mod (by omega), show 9 * r + 17 * r - 18 * r = 8 * r by omega, Nat.mod_eq_of_lt (by omega)]
              · by_cases c6 : u = 17 * r
                · rw [c6, hm17]
                  refine ⟨hact_of_mul 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                    hm9, by omega, by omega, mul_ne_mul_right_pos hr (by omega), ?_⟩
                  dsimp [S]; simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right
                  rw [Nat.mod_eq_sub_mod (by omega), show 17 * r + 9 * r - 18 * r = 8 * r by omega, Nat.mod_eq_of_lt (by omega)]
                · have hm : mateA3 u = modMate (18 * r) (9 * r) u := by
                    dsimp [mateA3]
                    rw [if_false_eq c1, if_false_eq c2, if_false_eq c3, if_false_eq c4, if_false_eq c5, if_false_eq c6]
                  rw [hm]
                  rcases (hact_iff u).mp hact with ⟨hu, e1, e3, e4, e5, e6, e7, e8, e10, e11, e12, e13, e15⟩
                  let w := modMate (18 * r) (9 * r) u
                  have hw_lt : w < 18 * r := modMate_lt (18 * r) (9 * r) u hu (by omega)
                  have hw_cases : (u ≤ 9 * r ∧ w = 9 * r - u) ∨ (9 * r < u ∧ w = 27 * r - u) := by
                    dsimp [w]; unfold modMate; split <;> omega
                  have hw_act : activeDeg5 (18 * r) S B w := by
                    apply (hact_iff w).mpr
                    rcases hw_cases with ⟨hle, ew⟩ | ⟨hgt, ew⟩
                    · have hgt0 : ∀ k, 10 ≤ k → w ≠ k * r := by
                        intro k hk hwk
                        have : 10 * r ≤ k * r := Nat.mul_le_mul_right r hk
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6
                        omega
                      exact ⟨hw_lt,
                        ne_of_eq_sub ew hle (by omega) e8,
                        ne_of_eq_sub ew hle (by omega) e6,
                        ne_of_eq_sub ew hle (by omega) e5,
                        ne_of_eq_sub ew hle (by omega) e4,
                        ne_of_eq_sub ew hle (by omega) e3,
                        ne_of_eq_sub ew hle (by omega) c3,
                        ne_of_eq_sub ew hle (by omega) e1,
                        hgt0 10 (by omega), hgt0 11 (by omega), hgt0 12 (by omega),
                        hgt0 13 (by omega), hgt0 15 (by omega)⟩
                    · have hlt9 : ∀ k, k ≤ 8 → w ≠ k * r := by
                        intro k hk hwk
                        have : k * r ≤ 8 * r := Nat.mul_le_mul_right r hk
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6
                        omega
                      have hle27 : u ≤ 27 * r := by
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6; omega
                      exact ⟨hw_lt,
                        (by have h := hlt9 1 (by omega); rwa [Nat.one_mul] at h), hlt9 3 (by omega), hlt9 4 (by omega),
                        hlt9 5 (by omega), hlt9 6 (by omega), hlt9 7 (by omega), hlt9 8 (by omega),
                        ne_of_eq_sub ew hle27 (by omega) c6,
                        ne_of_eq_sub ew hle27 (by omega) c1,
                        ne_of_eq_sub ew hle27 (by omega) e15,
                        ne_of_eq_sub ew hle27 (by omega) c2,
                        ne_of_eq_sub ew hle27 (by omega) e12⟩
                  have hw_not6 : w ≠ 16 * r ∧ w ≠ 14 * r ∧ w ≠ 2 * r ∧ w ≠ 0 ∧ w ≠ 9 * r ∧ w ≠ 17 * r := by
                    rcases hw_cases with ⟨hle, ew⟩ | ⟨hgt, ew⟩
                    · have hbig : ∀ k, 10 ≤ k → w ≠ k * r := by
                        intro k hk hwk
                        have : 10 * r ≤ k * r := Nat.mul_le_mul_right r hk
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6; omega
                      exact ⟨hbig 16 (by omega), hbig 14 (by omega),
                        ne_of_eq_sub ew hle (by omega) e7,
                        ne_of_eq_sub ew hle (by omega) c5,
                        ne_of_eq_sub ew hle (by omega) c4,
                        hbig 17 (by omega)⟩
                    · have hle27 : u ≤ 27 * r := by
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6; omega
                      have hsmall : ∀ k, k ≤ 9 → w ≠ k * r := by
                        intro k hk hwk
                        have : k * r ≤ 9 * r := Nat.mul_le_mul_right r hk
                        clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6; omega
                      exact ⟨ne_of_eq_sub ew hle27 (by omega) e11,
                        ne_of_eq_sub ew hle27 (by omega) e13,
                        hsmall 2 (by omega),
                        (by clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6; omega),
                        hsmall 9 (by omega),
                        ne_of_eq_sub ew hle27 (by omega) e10⟩
                  have hm_back : mateA3 w = u := by
                    dsimp [mateA3]
                    rw [if_false_eq hw_not6.1, if_false_eq hw_not6.2.1, if_false_eq hw_not6.2.2.1,
                        if_false_eq hw_not6.2.2.2.1, if_false_eq hw_not6.2.2.2.2.1, if_false_eq hw_not6.2.2.2.2.2]
                    exact modMate_invol (18 * r) (9 * r) u hu (by omega)
                  have hw_ne : u ≠ w := by
                    clear e1 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e15 c1 c2 c3 c4 c5 c6
                    rcases hw_cases with ⟨_, ew⟩ | ⟨_, ew⟩ <;> omega
                  refine ⟨hw_act, hm_back, hu, hw_lt, hw_ne, ?_⟩
                  rw [modMate_sum (18 * r) (9 * r) u hu (by omega)]
                  dsimp [S]; simp
    refine ⟨M, ?_, ?_, ?_⟩
    · rintro u v ⟨hact, rfl⟩
      rcases hmate_props u hact with ⟨hw_act, _, hadj⟩
      exact ⟨hact, hw_act, hadj⟩
    · rintro u v ⟨hact, rfl⟩
      rcases hmate_props u hact with ⟨hw_act, hinv, _⟩
      exact ⟨hw_act, hinv.symm⟩
    · intro u hact
      exact ⟨mateA3 u, ⟨hact, rfl⟩, fun _ ⟨_, hw⟩ => hw⟩

/-- **Lemma M4.2 (`mod4_2_m4_symmetric_T_has_four_regular`)**:
    Universal `T' = -T'` Spanning 4-Factor Closure (`|(-T') \ T'| = 0`, zero `decide`). -/
theorem mod4_2_m4_symmetric_T_has_four_regular
    (k a b : Nat) (hk : 2 ≤ k)
    (ha1 : 1 ≤ a) (ha2 : a < 2 * k + 1)
    (hb1 : 1 ≤ b) (hb2 : b < 2 * k + 1)
    (hab : a ≠ b) (hanb : a ≠ (2 * k + 1) - b) :
    let m := 2 * k + 1
    HasFourRegularWitness (2 * m) [m, 2 * a, 2 * (m - a), 2 * b, 2 * (m - b)] := by
  let m := 2 * k + 1
  let n := 2 * m
  have hm_odd : m % 2 = 1 := by dsimp [m]; omega
  let mateSym : Nat → Option Nat := fun u =>
    if u % m = a ∨ u % m = m - a ∨ u % m = b ∨ u % m = m - b then none
    else some (modMate n m u)
  have h2t_self : ∀ t u, 0 < t → t < m → u < n → (modMate n (2 * t) u = u ↔ u % m = t) := by
    intro t u ht1 ht2 hu
    unfold modMate
    by_cases hlt : u < m
    · rw [Nat.mod_eq_of_lt hlt]; split <;> (dsimp [n, m] at hu ht2 ⊢; omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp [n] at hu; omega)]
      split <;> (dsimp [n, m] at hu ht2 ⊢; omega)
  refine four_regular_of_involutive_mate n m (2 * a) (2 * (m - a)) (2 * b) (2 * (m - b))
    (fun u => u < n) mateSym
    (by dsimp [n, m]; omega) (by dsimp [n, m]; omega) (by dsimp [n, m]; omega)
    (by dsimp [n, m]; omega) (by dsimp [n, m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
    (by dsimp [m] at ha2 hb2 hanb ⊢; omega) (by dsimp [m] at ha2 hb2 hab ⊢; omega) (by dsimp [m]; omega)
    ⟨0, by dsimp [n, m]; omega⟩ (fun _ hu => hu) ?_ ?_
  · intro u w hu hmu
    dsimp [mateSym] at hmu
    by_cases hT : u % m = a ∨ u % m = m - a ∨ u % m = b ∨ u % m = m - b
    · rw [if_true_eq hT] at hmu; contradiction
    · rw [if_false_eq hT] at hmu
      have hw : w = modMate n m u := (Option.some.inj hmu).symm
      subst hw
      have hw_lt : modMate n m u < n := modMate_lt n m u hu (by dsimp [n, m]; omega)
      have hw_ne : modMate n m u ≠ u := by
        unfold modMate; split <;> (dsimp [n, m] at hu ⊢; omega)
      have hw_mod : (modMate n m u) % m = (m - u % m) % m := by
        unfold modMate
        by_cases hle : u ≤ m
        · rw [if_true_eq hle]
          by_cases heq : u = m
          · subst heq; simp
          · rw [Nat.mod_eq_of_lt (by omega : u < m)]
        · rw [if_false_eq hle]
          have hu_m : u % m = u - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp [n] at hu; omega)]
          rw [hu_m, show m + n - u = (m - (u - m)) + m by dsimp [n]; omega, Nat.add_mod_right]
      have hw_notT : ¬ ((modMate n m u) % m = a ∨ (modMate n m u) % m = m - a ∨
          (modMate n m u) % m = b ∨ (modMate n m u) % m = m - b) := by
        rw [hw_mod]
        have hum_lt : u % m < m := Nat.mod_lt u (by dsimp [m]; omega)
        by_cases hz : u % m = 0
        · rw [hz]; simp; dsimp [m] at ha2 hb2 ⊢; omega
        · rw [Nat.mod_eq_of_lt (by omega : m - u % m < m)]
          intro hc
          apply hT
          rcases hc with h | h | h | h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inl (by have : a < m := ha2; omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inr (Or.inl (by have : b < m := hb2; omega)))
      have hw_back : mateSym (modMate n m u) = some u := by
        dsimp [mateSym]
        rw [if_false_eq hw_notT]
        exact congrArg some (modMate_invol n m u hu (by dsimp [n, m]; omega))
      refine ⟨hw_lt, hw_ne, Or.inl (modMate_sum n m u hu (by dsimp [n, m]; omega)), hw_back,
        ⟨hw_lt, hw_ne⟩,
        ⟨modMate_lt n (2 * a) u hu (by dsimp [n, m]; omega),
         fun h => hT (Or.inl ((h2t_self a u ha1 ha2 hu).mp h))⟩,
        ⟨modMate_lt n (2 * (m - a)) u hu (by dsimp [n, m]; omega),
         fun h => hT (Or.inr (Or.inl ((h2t_self (m - a) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp h)))⟩,
        ⟨modMate_lt n (2 * b) u hu (by dsimp [n, m]; omega),
         fun h => hT (Or.inr (Or.inr (Or.inl ((h2t_self b u hb1 hb2 hu).mp h))))⟩,
        ⟨modMate_lt n (2 * (m - b)) u hu (by dsimp [n, m]; omega),
         fun h => hT (Or.inr (Or.inr (Or.inr ((h2t_self (m - b) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp h))))⟩⟩
  · intro u hu hmu
    dsimp [mateSym] at hmu
    by_cases hT : u % m = a ∨ u % m = m - a ∨ u % m = b ∨ u % m = m - b
    · have hv1 : modMate n m u < n ∧ modMate n m u ≠ u :=
        ⟨modMate_lt n m u hu (by dsimp [n, m]; omega), by unfold modMate; split <;> (dsimp [n, m] at hu ⊢; omega)⟩
      rcases hT with h | h | h | h
      · right; left
        exact ⟨hv1,
          fun hc => hc.2 ((h2t_self a u ha1 ha2 hu).mpr h),
          ⟨modMate_lt n (2 * (m - a)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - a) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩,
          ⟨modMate_lt n (2 * b) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self b u hb1 hb2 hu).mp hc; omega⟩,
          ⟨modMate_lt n (2 * (m - b)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - b) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩⟩
      · right; right; left
        exact ⟨hv1,
          ⟨modMate_lt n (2 * a) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self a u ha1 ha2 hu).mp hc; dsimp [m] at *; omega⟩,
          fun hc => hc.2 ((h2t_self (m - a) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mpr h),
          ⟨modMate_lt n (2 * b) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self b u hb1 hb2 hu).mp hc; dsimp [m] at *; omega⟩,
          ⟨modMate_lt n (2 * (m - b)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - b) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩⟩
      · right; right; right; left
        exact ⟨hv1,
          ⟨modMate_lt n (2 * a) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self a u ha1 ha2 hu).mp hc; omega⟩,
          ⟨modMate_lt n (2 * (m - a)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - a) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩,
          fun hc => hc.2 ((h2t_self b u hb1 hb2 hu).mpr h),
          ⟨modMate_lt n (2 * (m - b)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - b) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩⟩
      · right; right; right; right
        exact ⟨hv1,
          ⟨modMate_lt n (2 * a) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self a u ha1 ha2 hu).mp hc; dsimp [m] at *; omega⟩,
          ⟨modMate_lt n (2 * (m - a)) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self (m - a) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mp hc; dsimp [m] at *; omega⟩,
          ⟨modMate_lt n (2 * b) u hu (by dsimp [n, m]; omega),
           fun hc => by have := (h2t_self b u hb1 hb2 hu).mp hc; dsimp [m] at *; omega⟩,
          fun hc => hc.2 ((h2t_self (m - b) u (by dsimp [m]; omega) (by dsimp [m]; omega) hu).mpr h)⟩
    · rw [if_false_eq hT] at hmu; contradiction

theorem mod4_2_m4_B3_family_has_four_regular
    (d c a0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hc : c = 1 ∨ c = 2) (ha1 : 1 ≤ a0) (ha2 : a0 < d) :
    HasFourRegularWitness (6 * d)
      [3 * d, 2 * (c * d), 2 * a0, 2 * (a0 + d), 2 * (a0 + 2 * d)] := by
  have hcd_ne0 : ∀ x, x = a0 ∨ x = a0 + d ∨ x = a0 + 2 * d → 2 * (c * d) ≠ 2 * x := by
    rintro x (rfl | rfl | rfl) <;> rcases hc with rfl | rfl <;> omega
  apply (hasFourRegularWitness_iff_exists_b_support (6 * d)
    (3 * d) (2 * (c * d)) (2 * a0) (2 * (a0 + d)) (2 * (a0 + 2 * d))
    (by omega) (by rcases hc with rfl | rfl <;> omega) (by omega) (by omega) (by omega)
    (by rcases hc with rfl | rfl <;> omega) (by omega) (by omega) (by omega)
    (hcd_ne0 a0 (Or.inl rfl)) (hcd_ne0 (a0 + d) (Or.inr (Or.inl rfl))) (hcd_ne0 (a0 + 2 * d) (Or.inr (Or.inr rfl)))
    (by omega) (by omega) (by omega)).mpr
  exact ⟨fun u => u = 0 ∨ u = 3 * d,
    mod4_2_m4_B3_family_valid_b_support d c a0 hd hd_odd hc ha1 ha2⟩

theorem mod4_2_m4_A3_m9r_family_has_four_regular
    (r : Nat) (hr : 1 ≤ r) (hr_odd : r % 2 = 1) :
    HasFourRegularWitness (18 * r) [9 * r, 6 * r, 12 * r, 2 * r, 8 * r] := by
  apply (hasFourRegularWitness_iff_exists_b_support (18 * r)
    (9 * r) (6 * r) (12 * r) (2 * r) (8 * r)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).mpr
  exact ⟨fun u => u = r, mod4_2_m4_A3_m9r_family_valid_b_support r hr hr_odd⟩

end CayleySumBSupportAndRegimeBridge

end

#print axioms CayleySumBSupportAndRegimeBridge.HasFourRegularWitness_mono
#print axioms CayleySumBSupportAndRegimeBridge.HasFourRegularWitness_translate_even
#print axioms CayleySumBSupportAndRegimeBridge.coset_four_any_divisor_ge3_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.hasFourRegularWitness_iff_exists_b_support
#print axioms CayleySumBSupportAndRegimeBridge.Ma_defect_on_deg5_iff
#print axioms CayleySumBSupportAndRegimeBridge.even_pair_three_odds_v2_le_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_exceeds_10k_plus_1_cases
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_even02_three_odds_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_second_family_hall_deficiency_confinement
#print axioms CayleySumBSupportAndRegimeBridge.five_distinct_has_four_nonzero
#print axioms CayleySumBSupportAndRegimeBridge.exists_step_a_mod_q
#print axioms CayleySumBSupportAndRegimeBridge.inP2r_boundary_a_zero
#print axioms CayleySumBSupportAndRegimeBridge.inPo_boundary_t_two
#print axioms CayleySumBSupportAndRegimeBridge.coset_mod_4d_disjointness
#print axioms CayleySumBSupportAndRegimeBridge.v2GtAlpha_inj_lt_q
#print axioms CayleySumBSupportAndRegimeBridge.P_o_disjoint_P_2r_on_odd_cosets
#print axioms CayleySumBSupportAndRegimeBridge.mate4kV2Gt_invol_and_closed
#print axioms CayleySumBSupportAndRegimeBridge.even_pair_three_odds_v2_gt_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.even_pair_three_odds_non_antipodal_all_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_Mm_defect_characterization
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_symmetric_T_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_nonzero_T_deg5_no_isolated
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_B3_family_valid_b_support
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_B3_family_has_four_regular
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_A3_m9r_family_valid_b_support
#print axioms CayleySumBSupportAndRegimeBridge.mod4_2_m4_A3_m9r_family_has_four_regular
