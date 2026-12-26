/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

CayleySumTurn8IsolatedD5AndPolychromatic20261226.lean
AlpLab U206 (OT-HAVUZ-2612221942-7e57, Turn 8) — Pure-Init Lean 4.37.1 Formalization of Neon's Two Outputs:
1. Complete `2*A = A` Orbit-Size Classification (`5` or `2 + 3`, hence `31 | m` or `21 | m`) & End-to-End
   Closure of All Isolated-`D_5` `|T'| = 5` Sets and Their 6-Generator `4K2_M3` Lifts:
   - `isolated_d5_implies_shifted_doubling_invariant`: shifting an isolated-`D_5` set `T'` by `-(2*v0) % m`
     yields a 5-element set `A subset {1..m-1}` invariant under `x -> (2*x) % m`,
   - `derangement_five_cycles` & `isolated_d5_orbit_classification`: every doubling-invariant 5-set in
     `Z_m \ {0}` (`m` odd) decomposes into a 5-cycle (`m = 31*q`, `A = {r*q, 2*r*q, 4*r*q, 8*r*q, 16*r*q} mod m`)
     or a `(2 + 3)`-cycle (`m = 21*q`, `A = {7*r3*q, 14*r3*q, 3*r7*q, 6*r7*q, 12*r7*q} mod m`),
   - `odd_order_m31_doubling_five_has_four_regular` (`B = {1}`, `s0 = 4`, `g1 = 16`, `P1 = {19, 20, 27, 28}`)
     and 6-generator lift `mod4_2_m3_n62_doubling_six_has_four_regular` purely symbolically,
   - `odd_order_isolated_d5_all_has_four_regular` & `mod4_2_m3_any_isolated_five_subset_has_four_regular`:
     reduces `q >= 3` to `coset_four_any_divisor_ge3_has_four_regular`, `m = 21` (`q = 1`) via unit/even-shift
     lifts to `odd_order_m21_doubling_five_has_four_regular`, and `m = 31` (`q = 1`) via unit/even-shift lifts
     to `odd_order_m31_doubling_five_has_four_regular`.
2. Polychromatic Disjoint-Walk Bridge Routed Through the Exact `L = 4` `iff` Equivalence, Tested on
   Monochromatic-Breaking `m = 9, T' = [1, 2, 4, 5]`, and Narrowed to Explicit Odd-Cut / Tutte Inequalities:
   - `polychromatic_disjoint_walks_has_four_regular`: connects generator-switching `(M_{g_j}, M_{s0})` walks
     directly to `(d5_involutive_mate_iff_four_layer_walks ...).mpr`,
   - `mod4_2_m4_m9_no_monochromatic_walk_from_7` & `mod4_2_m4_m9_polychromatic_has_four_regular`: proves
     no single-generator walk from defect `7` exists on `Cay+(Z_18, [9, 2, 4, 8, 10])` and closes it via two
     2-step `(g1 = 4 -> g0 = 2)` polychromatic walks purely symbolically,
   - `d5_four_layer_odd_defect_cut_obstruction` & `d5_four_layer_tutte_barrier_inequality`: narrows any
     failure of the `L = 4` bridge (without assuming the unproved general Menger/Tutte sufficiency core)
     to a single `M_{s0}`-alternating odd-defect cut obstruction and Tutte barrier inequality `q <= |U|`.
-/
module

@[expose] public section

namespace CayleySumTurn8IsolatedD5AndPolychromatic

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

def modSub (n w b : Nat) : Nat :=
  if b ≤ w then w - b else w + n - b

theorem modSub_lt (n w b : Nat) (hw : w < n) (hb : b < n) :
    modSub n w b < n := by
  unfold modSub; split <;> omega

theorem modSub_add_mod (n b u : Nat) (hb : b < n) (hu : u < n) :
    modSub n ((u + b) % n) b = u := by
  unfold modSub
  by_cases hlt : u + b < n
  · rw [Nat.mod_eq_of_lt hlt]; split <;> omega
  · have hmod : (u + b) % n = u + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; split <;> omega

theorem add_modSub_mod (n w b : Nat) (hw : w < n) (hb : b < n) :
    (modSub n w b + b) % n = w := by
  unfold modSub
  split
  · rw [show w - b + b = w by omega, Nat.mod_eq_of_lt hw]
  · rw [Nat.mod_eq_sub_mod (by omega), show w + n - b + b - n = w by omega, Nat.mod_eq_of_lt hw]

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
  let P' : Nat → Prop := fun w => w < n ∧ P (modSub n w b)
  let H' : Nat → Nat → Prop := fun w1 w2 =>
    w1 < n ∧ w2 < n ∧ H (modSub n w1 b) (modSub n w2 b)
  refine ⟨P', H', ?_, (fun _ hw' => hw'.1), ?_, ?_, ?_⟩
  · refine ⟨(u0 + b) % n, Nat.mod_lt _ hn, ?_⟩
    rw [modSub_add_mod n b u0 hb (hlt u0 hu0)]
    exact hu0
  · intro w1 w2 ⟨hw1, hw2, hh⟩
    rcases hHsub _ _ hh with ⟨hp1, hp2, _, _, hne_u, hmem⟩
    refine ⟨⟨hw1, hp1⟩, ⟨hw2, hp2⟩, hw1, hw2, ?_, ?_⟩
    · intro heq; apply hne_u; rw [heq]
    · have hsum : (w1 + w2) % n = ((modSub n w1 b + modSub n w2 b) + 2 * b) % n := by
        calc (w1 + w2) % n
          _ = (((modSub n w1 b + b) % n) + ((modSub n w2 b + b) % n)) % n := by
              conv => lhs; rw [← add_modSub_mod n w1 b hw1 hb, ← add_modSub_mod n w2 b hw2 hb]
          _ = ((modSub n w1 b + modSub n w2 b) + 2 * b) % n :=
              mod_add_twice_eq n (modSub n w1 b) (modSub n w2 b) b
      have hsplit : ((modSub n w1 b + modSub n w2 b) + 2 * b) % n =
          (((modSub n w1 b + modSub n w2 b) % n) + 2 * b) % n := by
        rw [Nat.add_mod ((modSub n w1 b + modSub n w2 b) % n) (2 * b) n,
            Nat.mod_mod, ← Nat.add_mod]
      rw [hsum, hsplit]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro w1 w2 ⟨hw1, hw2, hh⟩
    exact ⟨hw2, hw1, hsym _ _ hh⟩
  · intro w ⟨hw_lt, hpw⟩
    rcases hdeg (modSub n w b) hpw with
      ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hh1, hh2, hh3, hh4, huniq⟩
    have hv1 : v1 < n := hlt v1 (hHsub _ _ hh1).2.1
    have hv2 : v2 < n := hlt v2 (hHsub _ _ hh2).2.1
    have hv3 : v3 < n := hlt v3 (hHsub _ _ hh3).2.1
    have hv4 : v4 < n := hlt v4 (hHsub _ _ hh4).2.1
    let f := fun v => (v + b) % n
    have hinj : ∀ x y, x < n → y < n → f x = f y → x = y := by
      intro x y hx hy hxy
      have hcon := congrArg (fun z => modSub n z b) hxy
      rwa [modSub_add_mod n b x hb hx, modSub_add_mod n b y hb hy] at hcon
    refine ⟨f v1, f v2, f v3, f v4,
      (fun h => h12 (hinj _ _ hv1 hv2 h)),
      (fun h => h13 (hinj _ _ hv1 hv3 h)),
      (fun h => h14 (hinj _ _ hv1 hv4 h)),
      (fun h => h23 (hinj _ _ hv2 hv3 h)),
      (fun h => h24 (hinj _ _ hv2 hv4 h)),
      (fun h => h34 (hinj _ _ hv3 hv4 h)),
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [modSub_add_mod n b v1 hb hv1]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [modSub_add_mod n b v2 hb hv2]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [modSub_add_mod n b v3 hb hv3]⟩,
      ⟨hw_lt, Nat.mod_lt _ hn, by rwa [modSub_add_mod n b v4 hb hv4]⟩, ?_⟩
    intro z ⟨_, hz_lt, hz_h⟩
    have hcases := huniq (modSub n z b) hz_h
    have hz_eq : f (modSub n z b) = z := add_modSub_mod n z b hz_lt hb
    rcases hcases with h | h | h | h
    · exact Or.inl (by rw [← hz_eq, h])
    · exact Or.inr (Or.inl (by rw [← hz_eq, h]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hz_eq, h])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← hz_eq, h])))

/-- Unit-multiplier lift on `Z_n` (`(inv_c * c) % n = 1`, zero Bezout search needed). -/
theorem HasFourRegularWitness_unit_mul
    (n c inv_c : Nat) (S0 : List Nat)
    (hn : 2 ≤ n) (hinv : (inv_c * c) % n = 1)
    (hw : HasFourRegularWitness n S0) :
    HasFourRegularWitness n (S0.map (fun s => (c * s) % n)) := by
  let f : Nat → Nat := fun x => (c * x) % n
  have hf_lt : ∀ x, f x < n := fun _ => Nat.mod_lt _ (by omega)
  have hmul_inv : ∀ x < n, (inv_c * f x) % n = x := by
    intro x hx
    dsimp [f]
    calc (inv_c * ((c * x) % n)) % n
      _ = (inv_c * (c * x)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((inv_c * c) * x) % n := by rw [Nat.mul_assoc]
      _ = (((inv_c * c) % n) * (x % n)) % n := by rw [← Nat.mul_mod]
      _ = (1 * x) % n := by rw [hinv, Nat.mod_eq_of_lt hx]
      _ = x := by rw [Nat.one_mul, Nat.mod_eq_of_lt hx]
  have hf_inj : ∀ x y, x < n → y < n → f x = f y → x = y := by
    intro x y hx hy heq
    have hcon := congrArg (fun z => (inv_c * z) % n) heq
    rwa [hmul_inv x hx, hmul_inv y hy] at hcon
  rcases hw with ⟨P0, H0, ⟨u0, hu0⟩, hPlt, hHsub, hsym, hdeg⟩
  let P : Nat → Prop := fun u => ∃ x < n, P0 x ∧ u = f x
  let H : Nat → Nat → Prop := fun u v =>
    ∃ x y, x < n ∧ y < n ∧ H0 x y ∧ u = f x ∧ v = f y
  refine ⟨P, H, ⟨f u0, u0, hPlt u0 hu0, hu0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨x, _, _, rfl⟩; exact hf_lt x
  · rintro u v ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    rcases hHsub x y hxy with ⟨hPx, hPy, _, _, hne_xy, hmem⟩
    refine ⟨⟨x, hx, hPx, rfl⟩, ⟨y, hy, hPy, rfl⟩, hf_lt x, hf_lt y,
      fun heq => hne_xy (hf_inj x y hx hy heq), ?_⟩
    have hsum : (f x + f y) % n = (c * ((x + y) % n)) % n := by
      dsimp [f]
      calc ((c * x) % n + (c * y) % n) % n
        _ = (c * x + c * y) % n := by rw [← Nat.add_mod]
        _ = (c * (x + y)) % n := by rw [← Nat.mul_add]
        _ = (c * ((x + y) % n)) % n := by
            rw [Nat.mul_mod c ((x + y) % n), Nat.mod_mod, ← Nat.mul_mod]
    rw [hsum]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · rintro u v ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    exact ⟨y, x, hy, hx, hsym x y hxy, rfl, rfl⟩
  · rintro u ⟨x, hx, hPx, rfl⟩
    rcases hdeg x hPx with ⟨v1, v2, v3, v4, d12, d13, d14, d23, d24, d34, h1, h2, h3, h4, huniq⟩
    have hv1 := hPlt v1 (hHsub x v1 h1).2.1
    have hv2 := hPlt v2 (hHsub x v2 h2).2.1
    have hv3 := hPlt v3 (hHsub x v3 h3).2.1
    have hv4 := hPlt v4 (hHsub x v4 h4).2.1
    refine ⟨f v1, f v2, f v3, f v4,
      fun h => d12 (hf_inj _ _ hv1 hv2 h),
      fun h => d13 (hf_inj _ _ hv1 hv3 h),
      fun h => d14 (hf_inj _ _ hv1 hv4 h),
      fun h => d23 (hf_inj _ _ hv2 hv3 h),
      fun h => d24 (hf_inj _ _ hv2 hv4 h),
      fun h => d34 (hf_inj _ _ hv3 hv4 h),
      ⟨x, v1, hx, hv1, h1, rfl, rfl⟩,
      ⟨x, v2, hx, hv2, h2, rfl, rfl⟩,
      ⟨x, v3, hx, hv3, h3, rfl, rfl⟩,
      ⟨x, v4, hx, hv4, h4, rfl, rfl⟩, ?_⟩
    rintro w ⟨x', y', hx', hy', hx'y', hfx, rfl⟩
    have hxx' : x' = x := hf_inj x' x hx' hx hfx.symm
    subst hxx'
    rcases huniq y' hx'y' with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem modMate_residue_mod_divisor
    (d q s u : Nat) (hd : 0 < d) (_hq : 0 < q)
    (hu : u < d * q) (hs : s < d * q) :
    (modMate (d * q) s u) % d = (s % d + d - u % d) % d := by
  have hsum : (u + modMate (d * q) s u) % (d * q) = s := modMate_sum (d * q) s u hu hs
  have hmod : ((u + modMate (d * q) s u) % (d * q)) % d = s % d := by rw [hsum]
  rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.add_mod u (modMate (d * q) s u) d] at hmod
  have hu_lt : u % d < d := Nat.mod_lt u hd
  have hm_lt : (modMate (d * q) s u) % d < d := Nat.mod_lt _ hd
  have hs_lt : s % d < d := Nat.mod_lt s hd
  by_cases hwrap : u % d + (modMate (d * q) s u) % d < d
  · rw [Nat.mod_eq_of_lt hwrap] at hmod
    rw [show s % d + d - u % d = (modMate (d * q) s u) % d + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    rw [show s % d + d - u % d = (modMate (d * q) s u) % d by omega,
        Nat.mod_eq_of_lt hm_lt]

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
        rw [show gamma + d - r = (gamma - r) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      intro heq
      rw [show 2 * r = gamma by omega, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
    · have hr'_eq : r' = gamma + d - r := by dsimp [r']; exact Nat.mod_eq_of_lt (by omega)
      intro heq
      rw [show 2 * r = gamma + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hgamma] at hdisj
      exact hdisj rfl
  have hflip_r : (gamma + d - r') % d = r := by
    by_cases hle : r ≤ gamma
    · have hr'_eq : r' = gamma - r := by
        dsimp [r']
        rw [show gamma + d - r = (gamma - r) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr'_eq, show gamma + d - (gamma - r) = r + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have hr'_eq : r' = gamma + d - r := by dsimp [r']; exact Nat.mod_eq_of_lt (by omega)
      rw [hr'_eq, show gamma + d - (gamma + d - r) = r by omega, Nat.mod_eq_of_lt hr]
  let n := d * q
  let P : Nat → Prop := fun u => u < n ∧ (u % d = r ∨ u % d = r')
  let H : Nat → Nat → Prop := fun u v =>
    P u ∧ P v ∧
    ((u + v) % n = s1 ∨ (u + v) % n = s2 ∨ (u + v) % n = s3 ∨ (u + v) % n = s4)
  have hP_r : P r := by
    refine ⟨?_, Or.inl (Nat.mod_eq_of_lt hr)⟩
    have := Nat.mul_le_mul_left d hq; omega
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
    rw [Nat.add_comm u v] at hsum; exact ⟨hPv, hPu, hsum⟩
  · intro u hPu
    have hPv_of : ∀ s < n, s % d = gamma → P (modMate n s u) := by
      intro s hsn hsd
      refine ⟨modMate_lt n s u hPu.1 hsn, ?_⟩
      have hres := modMate_residue_mod_divisor d q s u (by omega) (by omega) hPu.1 hsn
      rw [hsd] at hres
      rcases hPu.2 with hur | hur'
      · rw [hur] at hres; exact Or.inr hres
      · rw [hur', hflip_r] at hres; exact Or.inl hres
    refine ⟨modMate n s1 u, modMate n s2 u, modMate n s3 u, modMate n s4 u,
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
  by_cases hg0 : gamma = 0
  · subst hg0
    exact coset_four_same_residue_has_four_regular d q 0 1 S s1 s2 s3 s4
      (by omega) hq hgamma (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      hs1 hs2 hs3 hs4 hd12 hd13 hd14 hd23 hd24 hd34 hr1 hr2 hr3 hr4 hm1 hm2 hm3 hm4
  · exact coset_four_same_residue_has_four_regular d q gamma 0 S s1 s2 s3 s4
      (by omega) hq hgamma (by omega) (by simp; omega)
      hs1 hs2 hs3 hs4 hd12 hd13 hd14 hd23 hd24 hd34 hr1 hr2 hr3 hr4 hm1 hm2 hm3 hm4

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
        exact ih (by omega) (fun j hj hji => hdisj j (Nat.lt_succ_of_lt hj) hji)

private theorem deg5_modMate_ne_self
    (n : Nat) (S : List Nat) (hs_lt : ∀ s ∈ S, s < n)
    (s : Nat) (hs : s ∈ S) (u : Nat) (hu : isDeg5Vertex n S u) :
    modMate n s u ≠ u := by
  intro heq
  have h2u := (modMate_eq_self_iff n s u hu.1 (hs_lt s hs)).mp heq
  exact hu.2 ⟨hu.1, by rw [h2u]; exact hs⟩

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

/-! ### Section 1. Complete `2*A = A` Classification & End-to-End Isolated-`D_5` `4K2_M3` Closure -/

/-- Vertex `v0` is isolated in `G[D_5]` of `Cay+(Z_m, [t1, t2, t3, t4, t5])`:
    `v0 in D_5` and all five `modMate` neighbors of `v0` belong to `D_4`. -/
def isolatedD5Vertex (m t1 t2 t3 t4 t5 v0 : Nat) : Prop :=
  let T := [t1, t2, t3, t4, t5]
  isDeg5Vertex m T v0 ∧
  isSelfLoopVertex m T (modMate m t1 v0) ∧
  isSelfLoopVertex m T (modMate m t2 v0) ∧
  isSelfLoopVertex m T (modMate m t3 v0) ∧
  isSelfLoopVertex m T (modMate m t4 v0) ∧
  isSelfLoopVertex m T (modMate m t5 v0)

theorem modSub_ne_of_ne (m t1 t2 s : Nat) (ht1 : t1 < m) (ht2 : t2 < m) (hs : s < m)
    (hne : t1 ≠ t2) :
    modSub m t1 s ≠ modSub m t2 s := by
  unfold modSub; split <;> split <;> omega

theorem modSub_pos_of_ne (m t s : Nat) (_ht : t < m) (_hs : s < m) (hne : t ≠ s) :
    0 < modSub m t s := by
  unfold modSub; split <;> omega

private theorem mul2_modSub_eq_of_mate_loop
    (m t t' v0 : Nat) (ht : t < m) (ht' : t' < m) (hv0 : v0 < m)
    (hloop : (2 * modMate m t v0) % m = t') :
    let s := (2 * v0) % m
    (2 * modSub m t s) % m = modSub m t' s := by
  dsimp only
  let s := (2 * v0) % m
  have hs_lt : s < m := Nat.mod_lt _ (by omega)
  have hs_eq : 2 * v0 = s ∨ 2 * v0 = s + m := by
    have h := (add_mod_eq_iff m v0 v0 s hv0 hv0 hs_lt).mp (show (v0 + v0) % m = s by
      dsimp [s]; rw [show v0 + v0 = 2 * v0 by omega])
    omega
  let w := modMate m t v0
  have hw_lt : w < m := modMate_lt m t v0 hv0 ht
  have hw_eq : v0 + w = t ∨ v0 + w = t + m :=
    (add_mod_eq_iff m v0 w t hv0 hw_lt ht).mp (modMate_sum m t v0 hv0 ht)
  have h2w_eq : 2 * w = t' ∨ 2 * w = t' + m := by
    have h := (add_mod_eq_iff m w w t' hw_lt hw_lt ht').mp (by
      rw [show w + w = 2 * w by omega]; exact hloop)
    omega
  let a := modSub m t s
  let a' := modSub m t' s
  have ha_lt : a < m := modSub_lt m t s ht hs_lt
  have ha'_lt : a' < m := modSub_lt m t' s ht' hs_lt
  have ha_eq : a + s = t ∨ a + s = t + m :=
    (add_mod_eq_iff m a s t ha_lt hs_lt ht).mp (add_modSub_mod m t s ht hs_lt)
  have ha'_eq : a' + s = t' ∨ a' + s = t' + m :=
    (add_mod_eq_iff m a' s t' ha'_lt hs_lt ht').mp (add_modSub_mod m t' s ht' hs_lt)
  have hgoal := add_mod_eq_iff m a a a' ha_lt ha_lt ha'_lt
  rw [show a + a = 2 * a by omega] at hgoal
  exact hgoal.mpr (by omega)

/-- **Isolated-`D_5` to Doubling-Invariant `2*A = A` Reduction (`isolated_d5_implies_shifted_doubling_invariant`)**:
    Shifting `[t1..t5]` by `s = (2*v0) % m` produces 5 pairwise-distinct positive residues `a_i in {1..m-1}`
    closed under `x -> (2*x) % m`. -/
theorem isolated_d5_implies_shifted_doubling_invariant
    (m t1 t2 t3 t4 t5 v0 : Nat)
    (ht1 : t1 < m) (ht2 : t2 < m) (ht3 : t3 < m) (ht4 : t4 < m) (ht5 : t5 < m)
    (hd12 : t1 ≠ t2) (hd13 : t1 ≠ t3) (hd14 : t1 ≠ t4) (hd15 : t1 ≠ t5)
    (hd23 : t2 ≠ t3) (hd24 : t2 ≠ t4) (hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5)
    (hiso : isolatedD5Vertex m t1 t2 t3 t4 t5 v0) :
    let s := (2 * v0) % m
    let A := [modSub m t1 s, modSub m t2 s, modSub m t3 s, modSub m t4 s, modSub m t5 s]
    (∀ a ∈ A, 0 < a ∧ a < m) ∧
    modSub m t1 s ≠ modSub m t2 s ∧ modSub m t1 s ≠ modSub m t3 s ∧
    modSub m t1 s ≠ modSub m t4 s ∧ modSub m t1 s ≠ modSub m t5 s ∧
    modSub m t2 s ≠ modSub m t3 s ∧ modSub m t2 s ≠ modSub m t4 s ∧
    modSub m t2 s ≠ modSub m t5 s ∧ modSub m t3 s ≠ modSub m t4 s ∧
    modSub m t3 s ≠ modSub m t5 s ∧ modSub m t4 s ≠ modSub m t5 s ∧
    (∀ a ∈ A, (2 * a) % m ∈ A) := by
  dsimp only
  rcases hiso with ⟨⟨hv0_lt, hnd4_v0⟩, hL1, hL2, hL3, hL4, hL5⟩
  let s := (2 * v0) % m
  have hs_lt : s < m := Nat.mod_lt _ (by omega)
  have ht_ne_s : ∀ t ∈ [t1, t2, t3, t4, t5], t ≠ s := by
    intro t ht_mem heq
    apply hnd4_v0
    refine ⟨hv0_lt, ?_⟩
    change s ∈ [t1, t2, t3, t4, t5]
    rw [← heq]; exact ht_mem
  have hdouble_mem : ∀ t < m,
      isSelfLoopVertex m [t1, t2, t3, t4, t5] (modMate m t v0) →
      (2 * modSub m t s) % m ∈
        [modSub m t1 s, modSub m t2 s, modSub m t3 s, modSub m t4 s, modSub m t5 s] := by
    intro t ht_lt ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with h | h | h | h | h
    · exact Or.inl (mul2_modSub_eq_of_mate_loop m t t1 v0 ht_lt ht1 hv0_lt h)
    · exact Or.inr (Or.inl (mul2_modSub_eq_of_mate_loop m t t2 v0 ht_lt ht2 hv0_lt h))
    · exact Or.inr (Or.inr (Or.inl (mul2_modSub_eq_of_mate_loop m t t3 v0 ht_lt ht3 hv0_lt h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mul2_modSub_eq_of_mate_loop m t t4 v0 ht_lt ht4 hv0_lt h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mul2_modSub_eq_of_mate_loop m t t5 v0 ht_lt ht5 hv0_lt h))))
  refine ⟨?_,
    modSub_ne_of_ne m t1 t2 s ht1 ht2 hs_lt hd12,
    modSub_ne_of_ne m t1 t3 s ht1 ht3 hs_lt hd13,
    modSub_ne_of_ne m t1 t4 s ht1 ht4 hs_lt hd14,
    modSub_ne_of_ne m t1 t5 s ht1 ht5 hs_lt hd15,
    modSub_ne_of_ne m t2 t3 s ht2 ht3 hs_lt hd23,
    modSub_ne_of_ne m t2 t4 s ht2 ht4 hs_lt hd24,
    modSub_ne_of_ne m t2 t5 s ht2 ht5 hs_lt hd25,
    modSub_ne_of_ne m t3 t4 s ht3 ht4 hs_lt hd34,
    modSub_ne_of_ne m t3 t5 s ht3 ht5 hs_lt hd35,
    modSub_ne_of_ne m t4 t5 s ht4 ht5 hs_lt hd45,
    ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨modSub_pos_of_ne m t1 s ht1 hs_lt (ht_ne_s t1 (by simp)), modSub_lt m t1 s ht1 hs_lt⟩
    · exact ⟨modSub_pos_of_ne m t2 s ht2 hs_lt (ht_ne_s t2 (by simp)), modSub_lt m t2 s ht2 hs_lt⟩
    · exact ⟨modSub_pos_of_ne m t3 s ht3 hs_lt (ht_ne_s t3 (by simp)), modSub_lt m t3 s ht3 hs_lt⟩
    · exact ⟨modSub_pos_of_ne m t4 s ht4 hs_lt (ht_ne_s t4 (by simp)), modSub_lt m t4 s ht4 hs_lt⟩
    · exact ⟨modSub_pos_of_ne m t5 s ht5 hs_lt (ht_ne_s t5 (by simp)), modSub_lt m t5 s ht5 hs_lt⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hdouble_mem t1 ht1 hL1
    · exact hdouble_mem t2 ht2 hL2
    · exact hdouble_mem t3 ht3 hL3
    · exact hdouble_mem t4 ht4 hL4
    · exact hdouble_mem t5 ht5 hL5

theorem mul2_mod_inj_odd (m x y : Nat) (hm : m % 2 = 1) (hx : x < m) (hy : y < m)
    (heq : (2 * x) % m = (2 * y) % m) :
    x = y := by
  by_cases h1 : 2 * x < m <;> by_cases h2 : 2 * y < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

theorem mul2_mod_no_fix_pos (m x : Nat) (hx0 : 0 < x) (hxm : x < m) :
    (2 * x) % m ≠ x := by
  by_cases h1 : 2 * x < m
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem peel4_distinct {c1 c2 c3 c4 x : Nat}
    (d12 : c1 ≠ c2) (d13 : c1 ≠ c3) (d14 : c1 ≠ c4)
    (d23 : c2 ≠ c3) (d24 : c2 ≠ c4) (d34 : c3 ≠ c4)
    (hx : x ∈ [c1, c2, c3, c4]) :
    ∃ d1 d2 d3,
      x ≠ d1 ∧ x ≠ d2 ∧ x ≠ d3 ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
      (∀ z, z ∈ [c1, c2, c3, c4] ↔ z ∈ [x, d1, d2, d3]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine ⟨c2, c3, c4, d12, d13, d14, d23, d24, d34, fun _ => Iff.rfl⟩
  · refine ⟨c1, c3, c4, d12.symm, d23, d24, d13, d14, d34, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp
  · refine ⟨c1, c2, c4, d13.symm, d23.symm, d34, d12, d14, d24, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp
  · refine ⟨c1, c2, c3, d14.symm, d24.symm, d34.symm, d12, d13, d23, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp

private theorem peel3_distinct {d1 d2 d3 x : Nat}
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (hx : x ∈ [d1, d2, d3]) :
    ∃ e1 e2,
      x ≠ e1 ∧ x ≠ e2 ∧ e1 ≠ e2 ∧
      (∀ z, z ∈ [d1, d2, d3] ↔ z ∈ [x, e1, e2]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨d2, d3, h12, h13, h23, fun _ => Iff.rfl⟩
  · refine ⟨d1, d3, h12.symm, h23, h13, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
  · refine ⟨d1, d2, h13.symm, h23.symm, h12, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp

private theorem peel2_distinct {e1 e2 x : Nat}
    (h12 : e1 ≠ e2) (hx : x ∈ [e1, e2]) :
    ∃ y, x ≠ y ∧ (∀ z, z ∈ [e1, e2] ↔ z ∈ [x, y]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨e2, h12, fun _ => Iff.rfl⟩
  · refine ⟨e1, h12.symm, fun z => ?_⟩
    constructor
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp
    · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp

/-- **Exact 5-Element Derangement Cycle Decomposition (`derangement_five_cycles`)**:
    Every injective fixed-point-free self-map `f` on 5 distinct elements `[a1, a2, a3, a4, a5]`
    is either a single `5`-cycle or a disjoint `(2 + 3)`-cycle. -/
theorem derangement_five_cycles
    (f : Nat → Nat) (a1 a2 a3 a4 a5 : Nat)
    (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d14 : a1 ≠ a4) (d15 : a1 ≠ a5)
    (d23 : a2 ≠ a3) (d24 : a2 ≠ a4) (d25 : a2 ≠ a5)
    (d34 : a3 ≠ a4) (d35 : a3 ≠ a5) (d45 : a4 ≠ a5)
    (hf_mem : ∀ x, x ∈ [a1, a2, a3, a4, a5] → f x ∈ [a1, a2, a3, a4, a5])
    (hf_ne : ∀ x, x ∈ [a1, a2, a3, a4, a5] → f x ≠ x)
    (hf_inj : ∀ x y, x ∈ [a1, a2, a3, a4, a5] → y ∈ [a1, a2, a3, a4, a5] → f x = f y → x = y) :
    let A := [a1, a2, a3, a4, a5]
    (∃ x ∈ A,
      f (f (f (f (f x)))) = x ∧
      (∀ z, z ∈ A ↔ z ∈ [x, f x, f (f x), f (f (f x)), f (f (f (f x)))])) ∨
    (∃ x ∈ A, ∃ y ∈ A,
      f (f x) = x ∧ f (f (f y)) = y ∧
      (∀ z, z ∈ A ↔ z ∈ [x, f x, y, f y, f (f y)])) := by
  dsimp only
  let A := [a1, a2, a3, a4, a5]
  have ha1_mem : a1 ∈ A := by simp [A]
  have hfa1_mem : f a1 ∈ A := hf_mem a1 ha1_mem
  have hfa1_ne : f a1 ≠ a1 := hf_ne a1 ha1_mem
  have hfa1_in4 : f a1 ∈ [a2, a3, a4, a5] := by
    have hm := hfa1_mem; dsimp [A] at hm; rw [List.mem_cons] at hm
    rcases hm with h | h
    · exact False.elim (hfa1_ne h)
    · exact h
  rcases peel4_distinct d23 d24 d25 d34 d35 d45 hfa1_in4 with
    ⟨d1, d2, d3, h2_d1, h2_d2, h2_d3, hd1_d2, hd1_d3, hd2_d3, hiff4⟩
  have hA_eq1 : ∀ z, z ∈ A ↔ z ∈ [a1, f a1, d1, d2, d3] := by
    intro z; dsimp [A]; rw [List.mem_cons, hiff4 z, ← List.mem_cons]
  have ha1_not4 : a1 ∉ [a2, a3, a4, a5] := by
    intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h <;> contradiction
  have ha1_d1 : a1 ≠ d1 := fun h => ha1_not4 ((hiff4 a1).mpr (by rw [h]; simp))
  have ha1_d2 : a1 ≠ d2 := fun h => ha1_not4 ((hiff4 a1).mpr (by rw [h]; simp))
  have ha1_d3 : a1 ≠ d3 := fun h => ha1_not4 ((hiff4 a1).mpr (by rw [h]; simp))
  let x2 := f a1
  have hx2_mem : x2 ∈ A := hfa1_mem
  have hfx2_mem : f x2 ∈ A := hf_mem x2 hx2_mem
  have hfx2_ne_x2 : f x2 ≠ x2 := hf_ne x2 hx2_mem
  by_cases h2cyc : f x2 = a1
  · right
    have hd_inA : ∀ z, z ∈ [d1, d2, d3] → z ∈ A := fun z hz =>
      (hA_eq1 z).mpr (by rw [List.mem_cons, List.mem_cons]; exact Or.inr (Or.inr hz))
    have hfd_in3 : ∀ z, z ∈ [d1, d2, d3] → f z ∈ [d1, d2, d3] := by
      intro z hz
      have hzA : z ∈ A := hd_inA z hz
      have hfz5 : f z ∈ [a1, x2, d1, d2, d3] := (hA_eq1 (f z)).mp (hf_mem z hzA)
      have hne_a1 : f z ≠ a1 := by
        intro heq
        have hzx2 : z = x2 := hf_inj z x2 hzA hx2_mem (heq.trans h2cyc.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact h2_d1 hzx2.symm
        · exact h2_d2 hzx2.symm
        · exact h2_d3 hzx2.symm
      have hne_x2 : f z ≠ x2 := by
        intro heq
        have hza1 : z = a1 := hf_inj z a1 hzA ha1_mem heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha1_d1 hza1.symm
        · exact ha1_d2 hza1.symm
        · exact ha1_d3 hza1.symm
      rw [List.mem_cons, List.mem_cons] at hfz5
      rcases hfz5 with h | h | h
      · exact False.elim (hne_a1 h)
      · exact False.elim (hne_x2 h)
      · exact h
    have hfd1_in2 : f d1 ∈ [d2, d3] := by
      have h := hfd_in3 d1 (by simp)
      have hne : f d1 ≠ d1 := hf_ne d1 (hd_inA d1 (by simp))
      rw [List.mem_cons] at h
      rcases h with h1 | h2
      · exact False.elim (hne h1)
      · exact h2
    rcases peel2_distinct hd2_d3 hfd1_in2 with ⟨w3, hfw1_w3, hiff2⟩
    have h3_eq : ∀ z, z ∈ [d1, d2, d3] ↔ z ∈ [d1, f d1, w3] := by
      intro z; rw [List.mem_cons, hiff2 z, ← List.mem_cons]
    have hd1_not2 : d1 ∉ [d2, d3] := by
      intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h <;> contradiction
    have hd1_w3 : d1 ≠ w3 := fun h => hd1_not2 ((hiff2 d1).mpr (by rw [h]; simp))
    have hd1_A : d1 ∈ A := hd_inA d1 (by simp)
    have hfd1_A : f d1 ∈ A := hd_inA (f d1) ((h3_eq (f d1)).mpr (by simp))
    have hw3_A : w3 ∈ A := hd_inA w3 ((h3_eq w3).mpr (by simp))
    have hffd1_in3 : f (f d1) ∈ [d1, f d1, w3] :=
      (h3_eq (f (f d1))).mp (hfd_in3 (f d1) ((h3_eq (f d1)).mpr (by simp)))
    have hffd1_ne_self : f (f d1) ≠ f d1 := hf_ne (f d1) hfd1_A
    have hffd1_ne_d1 : f (f d1) ≠ d1 := by
      intro heq2
      have hfw3_in3 : f w3 ∈ [d1, f d1, w3] :=
        (h3_eq (f w3)).mp (hfd_in3 w3 ((h3_eq w3).mpr (by simp)))
      have hfw3_ne_w3 : f w3 ≠ w3 := hf_ne w3 hw3_A
      have hfw3_ne_fd1 : f w3 ≠ f d1 := fun h => hd1_w3 (hf_inj d1 w3 hd1_A hw3_A h.symm)
      have hfw3_ne_d1 : f w3 ≠ d1 := fun h => hfw1_w3 (hf_inj (f d1) w3 hfd1_A hw3_A (heq2.trans h.symm))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfw3_in3
      rcases hfw3_in3 with h | h | h <;> contradiction
    have hffd1_eq_w3 : f (f d1) = w3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hffd1_in3
      rcases hffd1_in3 with h | h | h
      · exact False.elim (hffd1_ne_d1 h)
      · exact False.elim (hffd1_ne_self h)
      · exact h
    have hfw3_eq_d1 : f w3 = d1 := by
      have hfw3_in3 : f w3 ∈ [d1, f d1, w3] :=
        (h3_eq (f w3)).mp (hfd_in3 w3 ((h3_eq w3).mpr (by simp)))
      have hfw3_ne_w3 : f w3 ≠ w3 := hf_ne w3 hw3_A
      have hfw3_ne_fd1 : f w3 ≠ f d1 := fun h => hd1_w3 (hf_inj d1 w3 hd1_A hw3_A h.symm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfw3_in3
      rcases hfw3_in3 with h | h | h
      · exact h
      · exact False.elim (hfw3_ne_fd1 h)
      · exact False.elim (hfw3_ne_w3 h)
    refine ⟨a1, ha1_mem, d1, hd1_A, h2cyc, ?_, ?_⟩
    · rw [hffd1_eq_w3, hfw3_eq_d1]
    · intro z
      rw [hA_eq1 z, hffd1_eq_w3, List.mem_cons, List.mem_cons, h3_eq z, ← List.mem_cons, ← List.mem_cons]
  · let x3 := f x2
    have hx3_in3 : x3 ∈ [d1, d2, d3] := by
      have h := (hA_eq1 x3).mp hfx2_mem
      rw [List.mem_cons, List.mem_cons] at h
      rcases h with h | h | h
      · exact False.elim (h2cyc h)
      · exact False.elim (hfx2_ne_x2 h)
      · exact h
    rcases peel3_distinct hd1_d2 hd1_d3 hd2_d3 hx3_in3 with
      ⟨e1, e2, hx3_e1, hx3_e2, he1_e2, hiff3⟩
    have hA_eq2 : ∀ z, z ∈ A ↔ z ∈ [a1, x2, x3, e1, e2] := by
      intro z
      rw [hA_eq1 z, List.mem_cons, List.mem_cons, hiff3 z, ← List.mem_cons, ← List.mem_cons]
    have ha1_x3 : a1 ≠ x3 := fun h => h2cyc h.symm
    have hx2_x3 : x2 ≠ x3 := hfx2_ne_x2.symm
    have ha1_not3 : a1 ∉ [d1, d2, d3] := by
      intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h <;> contradiction
    have hx2_not3 : x2 ∉ [d1, d2, d3] := by
      intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h
      · exact h2_d1 h
      · exact h2_d2 h
      · exact h2_d3 h
    have ha1_e1 : a1 ≠ e1 := fun h => ha1_not3 ((hiff3 a1).mpr (by rw [h]; simp))
    have ha1_e2 : a1 ≠ e2 := fun h => ha1_not3 ((hiff3 a1).mpr (by rw [h]; simp))
    have hx2_e1 : x2 ≠ e1 := fun h => hx2_not3 ((hiff3 x2).mpr (by rw [h]; simp))
    have hx2_e2 : x2 ≠ e2 := fun h => hx2_not3 ((hiff3 x2).mpr (by rw [h]; simp))
    have hx3_mem : x3 ∈ A := hfx2_mem
    have he1_mem : e1 ∈ A := (hA_eq2 e1).mpr (by simp)
    have he2_mem : e2 ∈ A := (hA_eq2 e2).mpr (by simp)
    have hfx3_mem : f x3 ∈ A := hf_mem x3 hx3_mem
    have hfx3_ne_x3 : f x3 ≠ x3 := hf_ne x3 hx3_mem
    have hfx3_ne_x2 : f x3 ≠ x2 := fun h => ha1_x3 (hf_inj a1 x3 ha1_mem hx3_mem h.symm)
    by_cases h3cyc : f x3 = a1
    · right
      have hfe1_eq_e2 : f e1 = e2 := by
        have h := (hA_eq2 (f e1)).mp (hf_mem e1 he1_mem)
        have hne_e1 : f e1 ≠ e1 := hf_ne e1 he1_mem
        have hne_a1 : f e1 ≠ a1 := fun hc => hx3_e1 (hf_inj x3 e1 hx3_mem he1_mem (h3cyc.trans hc.symm))
        have hne_x2 : f e1 ≠ x2 := fun hc => ha1_e1 (hf_inj a1 e1 ha1_mem he1_mem hc.symm)
        have hne_x3 : f e1 ≠ x3 := fun hc => hx2_e1 (hf_inj x2 e1 hx2_mem he1_mem hc.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> first | exact h | contradiction
      have hfe2_eq_e1 : f e2 = e1 := by
        have h := (hA_eq2 (f e2)).mp (hf_mem e2 he2_mem)
        have hne_e2 : f e2 ≠ e2 := hf_ne e2 he2_mem
        have hne_a1 : f e2 ≠ a1 := fun hc => hx3_e2 (hf_inj x3 e2 hx3_mem he2_mem (h3cyc.trans hc.symm))
        have hne_x2 : f e2 ≠ x2 := fun hc => ha1_e2 (hf_inj a1 e2 ha1_mem he2_mem hc.symm)
        have hne_x3 : f e2 ≠ x3 := fun hc => hx2_e2 (hf_inj x2 e2 hx2_mem he2_mem hc.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> first | exact h | contradiction
      refine ⟨e1, he1_mem, a1, ha1_mem, by rw [hfe1_eq_e2, hfe2_eq_e1], h3cyc, ?_⟩
      intro z; rw [hA_eq2 z, hfe1_eq_e2]
      constructor
      · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [x2, x3]
      · intro hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [x2, x3]
    · left
      let x4 := f x3
      have hx4_in2 : x4 ∈ [e1, e2] := by
        have h := (hA_eq2 x4).mp hfx3_mem
        rw [List.mem_cons, List.mem_cons, List.mem_cons] at h
        rcases h with h | h | h | h
        · exact False.elim (h3cyc h)
        · exact False.elim (hfx3_ne_x2 h)
        · exact False.elim (hfx3_ne_x3 h)
        · exact h
      rcases peel2_distinct he1_e2 hx4_in2 with ⟨x5, hx4_x5, hiff2⟩
      have hA_eq3 : ∀ z, z ∈ A ↔ z ∈ [a1, x2, x3, x4, x5] := by
        intro z
        rw [hA_eq2 z, List.mem_cons, List.mem_cons, List.mem_cons, hiff2 z,
            ← List.mem_cons, ← List.mem_cons, ← List.mem_cons]
      have ha1_x4 : a1 ≠ x4 := fun h => h3cyc h.symm
      have hx2_x4 : x2 ≠ x4 := hfx3_ne_x2.symm
      have hx3_x4 : x3 ≠ x4 := hfx3_ne_x3.symm
      have ha1_not2 : a1 ∉ [e1, e2] := by
        intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h <;> contradiction
      have hx2_not2 : x2 ∉ [e1, e2] := by
        intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h <;> contradiction
      have hx3_not2 : x3 ∉ [e1, e2] := by
        intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h <;> contradiction
      have ha1_x5 : a1 ≠ x5 := fun h => ha1_not2 ((hiff2 a1).mpr (by rw [h]; simp))
      have hx2_x5 : x2 ≠ x5 := fun h => hx2_not2 ((hiff2 x2).mpr (by rw [h]; simp))
      have hx3_x5 : x3 ≠ x5 := fun h => hx3_not2 ((hiff2 x3).mpr (by rw [h]; simp))
      have hx4_mem : x4 ∈ A := hfx3_mem
      have hx5_mem : x5 ∈ A := (hA_eq3 x5).mpr (by simp)
      have hfx4_in5 : f x4 ∈ [a1, x2, x3, x4, x5] := (hA_eq3 (f x4)).mp (hf_mem x4 hx4_mem)
      have hfx4_ne_x4 : f x4 ≠ x4 := hf_ne x4 hx4_mem
      have hfx4_ne_x2 : f x4 ≠ x2 := fun hc => ha1_x4 (hf_inj a1 x4 ha1_mem hx4_mem hc.symm)
      have hfx4_ne_x3 : f x4 ≠ x3 := fun hc => hx2_x4 (hf_inj x2 x4 hx2_mem hx4_mem hc.symm)
      have hfx4_ne_a1 : f x4 ≠ a1 := by
        intro hc4
        have hfx5_in5 : f x5 ∈ [a1, x2, x3, x4, x5] := (hA_eq3 (f x5)).mp (hf_mem x5 hx5_mem)
        have hne5 : f x5 ≠ x5 := hf_ne x5 hx5_mem
        have hne1 : f x5 ≠ a1 := fun hc => hx4_x5 (hf_inj x4 x5 hx4_mem hx5_mem (hc4.trans hc.symm))
        have hne2 : f x5 ≠ x2 := fun hc => ha1_x5 (hf_inj a1 x5 ha1_mem hx5_mem hc.symm)
        have hne3 : f x5 ≠ x3 := fun hc => hx2_x5 (hf_inj x2 x5 hx2_mem hx5_mem hc.symm)
        have hne4 : f x5 ≠ x4 := fun hc => hx3_x5 (hf_inj x3 x5 hx3_mem hx5_mem hc.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx5_in5
        rcases hfx5_in5 with h | h | h | h | h <;> contradiction
      have hfx4_eq_x5 : f x4 = x5 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx4_in5
        rcases hfx4_in5 with h | h | h | h | h <;> first | exact h | contradiction
      have hfx5_eq_a1 : f x5 = a1 := by
        have hfx5_in5 : f x5 ∈ [a1, x2, x3, x4, x5] := (hA_eq3 (f x5)).mp (hf_mem x5 hx5_mem)
        have hne5 : f x5 ≠ x5 := hf_ne x5 hx5_mem
        have hne2 : f x5 ≠ x2 := fun hc => ha1_x5 (hf_inj a1 x5 ha1_mem hx5_mem hc.symm)
        have hne3 : f x5 ≠ x3 := fun hc => hx2_x5 (hf_inj x2 x5 hx2_mem hx5_mem hc.symm)
        have hne4 : f x5 ≠ x4 := fun hc => hx3_x5 (hf_inj x3 x5 hx3_mem hx5_mem hc.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx5_in5
        rcases hfx5_in5 with h | h | h | h | h <;> first | exact h | contradiction
      refine ⟨a1, ha1_mem, ?_, ?_⟩
      · change f (f x4) = a1; rw [hfx4_eq_x5, hfx5_eq_a1]
      · intro z; rw [hA_eq3 z]; change _ ↔ z ∈ [a1, x2, x3, x4, f x4]; rw [hfx4_eq_x5]

private theorem iter_mul2_mod (m k x : Nat) : (2 * ((k * x) % m)) % m = ((2 * k) * x) % m := by
  rw [Nat.mul_mod 2 ((k * x) % m) m, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

private theorem mod_zero_of_add_self_mod_eq (m n x : Nat) (_hx0 : 0 < x) (hxm : x < m)
    (heq : ((n + 1) * x) % m = x) :
    (n * x) % m = 0 := by
  have hsplit : ((n + 1) * x) % m = ((n * x) % m + x) % m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod ((n * x) % m) x m, Nat.mod_mod, ← Nat.add_mod]
  rw [hsplit] at heq
  have hrem_lt : (n * x) % m < m := Nat.mod_lt _ (by omega)
  have hcases := (add_mod_eq_iff m ((n * x) % m) x x hrem_lt hxm hxm).mp heq
  omega

def invMod31 (r : Nat) : Nat :=
  if r = 1 then 1 else
  if r = 2 then 16 else
  if r = 3 then 21 else
  if r = 4 then 8 else
  if r = 5 then 25 else
  if r = 6 then 26 else
  if r = 7 then 9 else
  if r = 8 then 4 else
  if r = 9 then 7 else
  if r = 10 then 28 else
  if r = 11 then 17 else
  if r = 12 then 13 else
  if r = 13 then 12 else
  if r = 14 then 20 else
  if r = 15 then 29 else
  if r = 16 then 2 else
  if r = 17 then 11 else
  if r = 18 then 19 else
  if r = 19 then 18 else
  if r = 20 then 14 else
  if r = 21 then 3 else
  if r = 22 then 24 else
  if r = 23 then 27 else
  if r = 24 then 22 else
  if r = 25 then 5 else
  if r = 26 then 6 else
  if r = 27 then 23 else
  if r = 28 then 10 else
  if r = 29 then 15 else
  30

def quoMod31 (r : Nat) : Nat :=
  if r = 1 then 0 else
  if r = 2 then 1 else
  if r = 3 then 2 else
  if r = 4 then 1 else
  if r = 5 then 4 else
  if r = 6 then 5 else
  if r = 7 then 2 else
  if r = 8 then 1 else
  if r = 9 then 2 else
  if r = 10 then 9 else
  if r = 11 then 6 else
  if r = 12 then 5 else
  if r = 13 then 5 else
  if r = 14 then 9 else
  if r = 15 then 14 else
  if r = 16 then 1 else
  if r = 17 then 6 else
  if r = 18 then 11 else
  if r = 19 then 11 else
  if r = 20 then 9 else
  if r = 21 then 2 else
  if r = 22 then 17 else
  if r = 23 then 20 else
  if r = 24 then 17 else
  if r = 25 then 4 else
  if r = 26 then 5 else
  if r = 27 then 20 else
  if r = 28 then 9 else
  if r = 29 then 14 else
  29

private theorem bezout31_identity (r : Nat) (hr1 : 1 ≤ r) (hr31 : r < 31) :
    invMod31 r * r = 31 * quoMod31 r + 1 := by
  match r with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | 21 => rfl
  | 22 => rfl
  | 23 => rfl
  | 24 => rfl
  | 25 => rfl
  | 26 => rfl
  | 27 => rfl
  | 28 => rfl
  | 29 => rfl
  | 30 => rfl
  | _ + 31 => omega

theorem invMod31_mul_mod (r : Nat) (hr1 : 1 ≤ r) (hr31 : r < 31) :
    (invMod31 r * r) % 31 = 1 := by
  rw [bezout31_identity r hr1 hr31, Nat.mul_comm 31 (quoMod31 r)]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem prime_factor_from_bezout (p m x r u v : Nat)
    (hp : 0 < p) (hx0 : 0 < x) (hmul : m * r = p * x) (hbez : u * r = p * v + 1) :
    ∃ q, 1 ≤ q ∧ m = p * q ∧ x = r * q := by
  have hid : p * (u * x) = p * (v * m) + m := by
    calc p * (u * x)
      _ = u * (p * x) := by ac_rfl
      _ = u * (m * r) := by rw [← hmul]
      _ = (u * r) * m := by ac_rfl
      _ = (p * v + 1) * m := by rw [hbez]
      _ = p * (v * m) + m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hle : v * m ≤ u * x := by
    by_cases hlt : u * x < v * m
    · have := Nat.mul_lt_mul_of_pos_left hlt hp; omega
    · omega
  let q := u * x - v * m
  have hmq : m = p * q := by
    dsimp [q]; rw [Nat.mul_sub_left_distrib]; omega
  have hxq : x = r * q := by
    apply Nat.mul_left_cancel hp
    calc p * x = m * r := hmul.symm
      _ = (p * q) * r := by rw [hmq]
      _ = p * (r * q) := by ac_rfl
  have hq1 : 1 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hxq; omega
    · omega
  exact ⟨q, hq1, hmq, hxq⟩

theorem div31_of_mul32_mod_eq (m x : Nat) (hm_odd : m % 2 = 1) (hx0 : 0 < x) (hxm : x < m)
    (h32 : (32 * x) % m = x) :
    ∃ q r, 1 ≤ q ∧ q % 2 = 1 ∧ 1 ≤ r ∧ r < 31 ∧ m = 31 * q ∧ x = r * q := by
  have h31 : (31 * x) % m = 0 := mod_zero_of_add_self_mod_eq m 31 x hx0 hxm h32
  have hex_r : ∃ r, m * r = 31 * x := ⟨(31 * x) / m, by
    have hd := Nat.div_add_mod (31 * x) m; rw [h31, Nat.add_zero] at hd; exact hd⟩
  rcases hex_r with ⟨r, hmul⟩
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.mul_zero] at hmul; omega
    · omega
  have hr31 : r < 31 := by
    by_cases hge : 31 ≤ r
    · have h1 : m * 31 ≤ 31 * x := by rw [← hmul]; exact Nat.mul_le_mul_left m hge
      omega
    · omega
  rcases prime_factor_from_bezout 31 m x r (invMod31 r) (quoMod31 r)
    (by omega) hx0 hmul (bezout31_identity r hr1 hr31) with ⟨q, hq1, hmq, hxq⟩
  exact ⟨q, r, hq1, by omega, hr1, hr31, hmq, hxq⟩

private def invMod7 (r : Nat) : Nat :=
  if r = 1 then 1 else if r = 2 then 4 else if r = 3 then 5 else
  if r = 4 then 2 else if r = 5 then 3 else 6

private def quoMod7 (r : Nat) : Nat :=
  if r = 1 then 0 else if r = 2 then 1 else if r = 3 then 2 else
  if r = 4 then 1 else if r = 5 then 2 else 5

private theorem bezout7_identity (r : Nat) (hr1 : 1 ≤ r) (hr7 : r < 7) :
    invMod7 r * r = 7 * quoMod7 r + 1 := by
  match r with
  | 0 => omega
  | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | _ + 7 => omega

theorem div21_of_mul4_and_mul8_mod_eq (m x y : Nat) (hm_odd : m % 2 = 1)
    (hx0 : 0 < x) (hxm : x < m) (hy0 : 0 < y) (hym : y < m)
    (h4 : (4 * x) % m = x) (h8 : (8 * y) % m = y) :
    ∃ q r3 r7, 1 ≤ q ∧ q % 2 = 1 ∧ (r3 = 1 ∨ r3 = 2) ∧ 1 ≤ r7 ∧ r7 < 7 ∧
      m = 21 * q ∧ x = 7 * r3 * q ∧ y = 3 * r7 * q := by
  have h3 : (3 * x) % m = 0 := mod_zero_of_add_self_mod_eq m 3 x hx0 hxm h4
  have h7 : (7 * y) % m = 0 := mod_zero_of_add_self_mod_eq m 7 y hy0 hym h8
  have hex3 : ∃ r3, m * r3 = 3 * x := ⟨(3 * x) / m, by
    have hd := Nat.div_add_mod (3 * x) m; rw [h3, Nat.add_zero] at hd; exact hd⟩
  rcases hex3 with ⟨r3, hm3⟩
  have hr3_ge : 1 ≤ r3 := by
    by_cases h0 : r3 = 0
    · rw [h0, Nat.mul_zero] at hm3; omega
    · omega
  have hr3_lt : r3 < 3 := by
    by_cases hge : 3 ≤ r3
    · have h1 : m * 3 ≤ 3 * x := by rw [← hm3]; exact Nat.mul_le_mul_left m hge
      omega
    · omega
  have hbez3 : (if r3 = 1 then 1 else 2) * r3 = 3 * (if r3 = 1 then 0 else 1) + 1 := by
    match r3 with | 0 => omega | 1 => rfl | 2 => rfl | _ + 3 => omega
  rcases prime_factor_from_bezout 3 m x r3 (if r3 = 1 then 1 else 2) (if r3 = 1 then 0 else 1)
    (by omega) hx0 hm3 hbez3 with ⟨q3, _, hmq3, hxq3⟩
  have hex7 : ∃ r7, m * r7 = 7 * y := ⟨(7 * y) / m, by
    have hd := Nat.div_add_mod (7 * y) m; rw [h7, Nat.add_zero] at hd; exact hd⟩
  rcases hex7 with ⟨r7, hm7⟩
  have hr7_ge : 1 ≤ r7 := by
    by_cases h0 : r7 = 0
    · rw [h0, Nat.mul_zero] at hm7; omega
    · omega
  have hr7_lt : r7 < 7 := by
    by_cases hge : 7 ≤ r7
    · have h1 : m * 7 ≤ 7 * y := by rw [← hm7]; exact Nat.mul_le_mul_left m hge
      omega
    · omega
  rcases prime_factor_from_bezout 7 m y r7 (invMod7 r7) (quoMod7 r7)
    (by omega) hy0 hm7 (bezout7_identity r7 hr7_ge hr7_lt) with ⟨q7, _, hmq7, hyq7⟩
  let q := q3 - 2 * q7
  have hq7_eq : q7 = 3 * q := by omega
  have hq3_eq : q3 = 7 * q := by omega
  refine ⟨q, r3, r7, by omega, by omega, by omega, hr7_ge, hr7_lt, by omega, ?_, ?_⟩
  · rw [hxq3, hq3_eq]; ac_rfl
  · rw [hyq7, hq7_eq]; ac_rfl


/-- **Complete `2*A = A` Isolated-`D_5` Orbit Classification (`isolated_d5_orbit_classification`)**:
    Every isolated-`D_5` 5-set `[t1..t5]` on odd `m` has `m = 31*q` (5-cycle doubling orbit)
    or `m = 21*q` (`2 + 3` doubling orbit), with `q` dividing every shifted element! -/
theorem isolated_d5_orbit_classification
    (m t1 t2 t3 t4 t5 v0 : Nat)
    (hm_odd : m % 2 = 1)
    (ht1 : t1 < m) (ht2 : t2 < m) (ht3 : t3 < m) (ht4 : t4 < m) (ht5 : t5 < m)
    (hd12 : t1 ≠ t2) (hd13 : t1 ≠ t3) (hd14 : t1 ≠ t4) (hd15 : t1 ≠ t5)
    (hd23 : t2 ≠ t3) (hd24 : t2 ≠ t4) (hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5)
    (hiso : isolatedD5Vertex m t1 t2 t3 t4 t5 v0) :
    let s := (2 * v0) % m
    let A := [modSub m t1 s, modSub m t2 s, modSub m t3 s, modSub m t4 s, modSub m t5 s]
    (∃ q r, 1 ≤ q ∧ q % 2 = 1 ∧ 1 ≤ r ∧ r < 31 ∧ m = 31 * q ∧
      ∀ a, a ∈ A ↔ a ∈ [r * q, (2 * (r * q)) % m, (4 * (r * q)) % m,
                        (8 * (r * q)) % m, (16 * (r * q)) % m]) ∨
    (∃ q r3 r7, 1 ≤ q ∧ q % 2 = 1 ∧ (r3 = 1 ∨ r3 = 2) ∧ 1 ≤ r7 ∧ r7 < 7 ∧ m = 21 * q ∧
      ∀ a, a ∈ A ↔ a ∈ [7 * r3 * q, (2 * (7 * r3 * q)) % m,
                        3 * r7 * q, (2 * (3 * r7 * q)) % m, (4 * (3 * r7 * q)) % m]) := by
  dsimp only
  let s := (2 * v0) % m
  rcases isolated_d5_implies_shifted_doubling_invariant m t1 t2 t3 t4 t5 v0
    ht1 ht2 ht3 ht4 ht5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hiso with
    ⟨hA_pos_lt, a12, a13, a14, a15, a23, a24, a25, a34, a35, a45, hA_closed⟩
  let A := [modSub m t1 s, modSub m t2 s, modSub m t3 s, modSub m t4 s, modSub m t5 s]
  let f : Nat → Nat := fun x => (2 * x) % m
  have hf_ne : ∀ x ∈ A, f x ≠ x := fun x hx =>
    mul2_mod_no_fix_pos m x (hA_pos_lt x hx).1 (hA_pos_lt x hx).2
  have hf_inj : ∀ x y, x ∈ A → y ∈ A → f x = f y → x = y := fun x y hx hy hxy =>
    mul2_mod_inj_odd m x y hm_odd (hA_pos_lt x hx).2 (hA_pos_lt y hy).2 hxy
  rcases derangement_five_cycles f
    (modSub m t1 s) (modSub m t2 s) (modSub m t3 s) (modSub m t4 s) (modSub m t5 s)
    a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 hA_closed hf_ne hf_inj with
    ⟨x, hxA, h5_eq, h5_iff⟩ | ⟨x, hxA, y, hyA, h2_eq, h3_eq, h23_iff⟩
  · left
    have hx_bounds := hA_pos_lt x hxA
    have hf2 : f (f x) = (4 * x) % m := by
      dsimp [f]; rw [show 2 * x = 2 * (1 * x) by omega, Nat.one_mul]
      simpa using iter_mul2_mod m 2 x
    have hf3 : f (f (f x)) = (8 * x) % m := by
      change (2 * f (f x)) % m = _; rw [hf2]; exact iter_mul2_mod m 4 x
    have hf4 : f (f (f (f x))) = (16 * x) % m := by
      change (2 * f (f (f x))) % m = _; rw [hf3]; exact iter_mul2_mod m 8 x
    have hf5 : f (f (f (f (f x)))) = (32 * x) % m := by
      change (2 * f (f (f (f x)))) % m = _; rw [hf4]; exact iter_mul2_mod m 16 x
    rw [hf5] at h5_eq
    rcases div31_of_mul32_mod_eq m x hm_odd hx_bounds.1 hx_bounds.2 h5_eq with
      ⟨q, r, hq1, hq_odd, hr1, hr31, hm_eq, hx_eq⟩
    refine ⟨q, r, hq1, hq_odd, hr1, hr31, hm_eq, ?_⟩
    intro a; rw [h5_iff a, hf4, hf3, hf2, hx_eq]
  · right
    have hx_bounds := hA_pos_lt x hxA
    have hy_bounds := hA_pos_lt y hyA
    have hfx2 : f (f x) = (4 * x) % m := by
      dsimp [f]; simpa using iter_mul2_mod m 2 x
    have hfy2 : f (f y) = (4 * y) % m := by
      dsimp [f]; simpa using iter_mul2_mod m 2 y
    have hfy3 : f (f (f y)) = (8 * y) % m := by
      change (2 * f (f y)) % m = _; rw [hfy2]; exact iter_mul2_mod m 4 y
    rw [hfx2] at h2_eq; rw [hfy3] at h3_eq
    rcases div21_of_mul4_and_mul8_mod_eq m x y hm_odd
      hx_bounds.1 hx_bounds.2 hy_bounds.1 hy_bounds.2 h2_eq h3_eq with
      ⟨q, r3, r7, hq1, hq_odd, hr3, hr7_1, hr7_7, hm_eq, hx_eq, hy_eq⟩
    refine ⟨q, r3, r7, hq1, hq_odd, hr3, hr7_1, hr7_7, hm_eq, ?_⟩
    intro a; rw [h23_iff a, hfy2, hx_eq, hy_eq]

/-- `m = 21` doubling-invariant isolated-`D_5` base closure (`B = {11}`, `s0 = 16`, `L = 1`). -/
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

/-- **`m = 31` Doubling-Invariant Isolated-`D_5` Closure (`odd_order_m31_doubling_five_has_four_regular`)**:
    In `Cay+(Z_31, [4, 1, 2, 8, 16])`, vertex `0 in D_5` has all 5 neighbors `{1, 2, 4, 8, 16}` in `D_4`.
    Deleting `B = {1}` repairs `{0, 3, 7, 15}` and leaves `|A(B)| = 22` vertices, closed purely symbolically
    via `s0 = 4`, `L = 1`, `g 0 = 16`, `P 0 = {19, 20, 27, 28}`. -/
theorem odd_order_m31_doubling_five_has_four_regular :
    HasFourRegularWitness 31 [4, 1, 2, 8, 16] := by
  let S := [4, 1, 2, 8, 16]
  let B : Nat → Prop := fun u => u = 1
  have hd4_iff : ∀ u < 31, isSelfLoopVertex 31 S u ↔
      (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 8 ∨ u = 16) := by
    intro u hu; unfold isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hadj1_iff : ∀ u < 31, CayleyPlusAdj 31 S u 1 ↔
      (u = 0 ∨ u = 3 ∨ u = 7 ∨ u = 15) := by
    intro u hu; unfold CayleyPlusAdj
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hact_iff : ∀ u, activeDeg5 31 S B u ↔
      (5 ≤ u ∧ u < 31 ∧ u ≠ 7 ∧ u ≠ 8 ∧ u ≠ 15 ∧ u ≠ 16) := by
    intro u; unfold activeDeg5 isDeg5Vertex B
    by_cases hu : u < 31
    · rw [hd4_iff u hu]
      constructor
      · rintro ⟨⟨_, hnd4⟩, hn1, hnadj⟩
        have hna : ¬ (u = 0 ∨ u = 3 ∨ u = 7 ∨ u = 15) :=
          fun c => hnadj 1 rfl ((hadj1_iff u hu).mpr c)
        omega
      · rintro ⟨h5, _, h7, h8, h15, h16⟩
        refine ⟨⟨hu, by omega⟩, by omega, ?_⟩
        intro v hv hadj; subst hv
        have hc := (hadj1_iff u hu).mp hadj; omega
    · exact ⟨fun h => False.elim (hu h.1.1), fun h => by omega⟩
  let P : Nat → Nat → Prop := fun i u => i = 0 ∧ (u = 19 ∨ u = 20 ∨ u = 27 ∨ u = 28)
  apply b_support_four_regular_of_multi_layer_walks 31 4 1 2 8 16
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    B (fun u hu => by dsimp [B] at hu; omega) ⟨0, by omega, by dsimp [B]; omega⟩
    (fun u hd4 hnb v hv hadj => by
      dsimp [B] at hv hnb; subst hv
      have c1 := (hd4_iff u hd4.1).mp hd4
      have c2 := (hadj1_iff u hd4.1).mp hadj; omega)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by dsimp [B] at hv1 hv2; omega)
    1 (fun _ => 16) P
    (fun _ _ => by simp)
    (fun _ _ u hPu => by rw [hact_iff]; dsimp [P] at hPu; omega)
    (fun i hi j hj hij => by omega)
  · intro i hi u hPu
    rcases hPu with ⟨rfl, rfl | rfl | rfl | rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inl rfl⟩
  · intro u hact hnact
    rcases (hact_iff u).mp hact with ⟨h5, hu_lt, h7, h8, h15, h16⟩
    by_cases c19 : u = 19
    · exact ⟨0, by omega, rfl, Or.inl c19⟩
    · by_cases c20 : u = 20
      · exact ⟨0, by omega, rfl, Or.inr (Or.inl c20)⟩
      · by_cases c27 : u = 27
        · exact ⟨0, by omega, rfl, Or.inr (Or.inr (Or.inl c27))⟩
        · by_cases c28 : u = 28
          · exact ⟨0, by omega, rfl, Or.inr (Or.inr (Or.inr c28))⟩
          · exfalso; apply hnact
            rw [hact_iff]
            unfold modMate; split <;> omega
  · intro i hi u hPu hact_s0
    rcases hPu with ⟨_, rfl | rfl | rfl | rfl⟩
    · rw [show modMate 31 4 19 = 16 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 31 4 20 = 15 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 31 4 27 = 8 from rfl, hact_iff] at hact_s0; omega
    · rw [show modMate 31 4 28 = 7 from rfl, hact_iff] at hact_s0; omega

/-- **`n = 62` (`m = 31`) 6-Generator `4K2_M3` Lift (`mod4_2_m3_n62_doubling_six_has_four_regular`)**:
    Closes `Cay+(Z_62, [2, 4, 8, 16, 32, g6])` for any 6th generator `g6` purely symbolically. -/
theorem mod4_2_m3_n62_doubling_six_has_four_regular (g6 : Nat) :
    HasFourRegularWitness 62 [2, 4, 8, 16, 32, g6] := by
  have hw_ev := even_dilation_even_coset_lift 31 [4, 1, 2, 8, 16]
    odd_order_m31_doubling_five_has_four_regular
  refine HasFourRegularWitness_mono ?_ hw_ev
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem add_two_v0_modSub_eq (m t v0 : Nat) (ht : t < m) (_hv0 : v0 < m) :
    (modSub m t ((2 * v0) % m) + 2 * v0) % m = t := by
  have hs_lt : (2 * v0) % m < m := Nat.mod_lt _ (by omega)
  calc (modSub m t ((2 * v0) % m) + 2 * v0) % m
    _ = ((modSub m t ((2 * v0) % m)) % m + (2 * v0) % m) % m := by rw [Nat.add_mod]
    _ = (modSub m t ((2 * v0) % m) + (2 * v0) % m) % m := by
        rw [Nat.mod_eq_of_lt (modSub_lt m t ((2 * v0) % m) ht hs_lt)]
    _ = t := add_modSub_mod m t ((2 * v0) % m) ht hs_lt

private theorem residue_of_shifted_mul_q
    (q d t s k : Nat) (_hq : 1 ≤ q) (_hd : 1 ≤ d)
    (ht : t < q * d) (hs : s < q * d)
    (hmod : modSub (q * d) t s = (k * q) % (q * d)) :
    t % q = s % q := by
  have h1 : (modSub (q * d) t s + s) % (q * d) = t := add_modSub_mod (q * d) t s ht hs
  have h2 : ((modSub (q * d) t s + s) % (q * d)) % q = t % q := by rw [h1]
  rw [Nat.mod_mod_of_dvd _ ⟨d, rfl⟩, Nat.add_mod, hmod] at h2
  have hk0 : ((k * q) % (q * d)) % q = 0 := by
    rw [Nat.mod_mod_of_dvd _ ⟨d, rfl⟩, Nat.mul_mod_left]
  rw [hk0, Nat.zero_add, Nat.mod_mod] at h2
  exact h2.symm

/-- **Universal Isolated-`D_5` Odd-Order 5-Generator Closure (`odd_order_isolated_d5_all_has_four_regular`)**:
    For EVERY odd `m` and EVERY 5-element generator set `[t1..t5]` on `Z_m` with an isolated `D_5` vertex `v0`:
    - `q >= 3` reduces to `coset_four_any_divisor_ge3_has_four_regular` (`d = q`),
    - `m = 21` (`q = 1`) reduces via unit multiplication (`u in {1, 5}`) + even shift to
      `odd_order_m21_doubling_five_has_four_regular`,
    - `m = 31` (`q = 1`) reduces via unit multiplication (`invMod31 r`) + even shift to
      `odd_order_m31_doubling_five_has_four_regular`. -/
theorem odd_order_isolated_d5_all_has_four_regular
    (m t1 t2 t3 t4 t5 v0 : Nat)
    (hm_odd : m % 2 = 1)
    (ht1 : t1 < m) (ht2 : t2 < m) (ht3 : t3 < m) (ht4 : t4 < m) (ht5 : t5 < m)
    (hd12 : t1 ≠ t2) (hd13 : t1 ≠ t3) (hd14 : t1 ≠ t4) (hd15 : t1 ≠ t5)
    (hd23 : t2 ≠ t3) (hd24 : t2 ≠ t4) (hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5)
    (hiso : isolatedD5Vertex m t1 t2 t3 t4 t5 v0) :
    HasFourRegularWitness m [t1, t2, t3, t4, t5] := by
  have hv0_lt : v0 < m := hiso.1.1
  let s := (2 * v0) % m
  have hs_lt : s < m := Nat.mod_lt _ (by omega)
  let A := [modSub m t1 s, modSub m t2 s, modSub m t3 s, modSub m t4 s, modSub m t5 s]
  have hshift_back : HasFourRegularWitness m A → HasFourRegularWitness m [t1, t2, t3, t4, t5] := by
    intro hwA
    have hw_sh := HasFourRegularWitness_translate_even hv0_lt hwA
    refine HasFourRegularWitness_mono ?_ hw_sh
    intro z hz
    simp only [A, List.map, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rw [add_two_v0_modSub_eq m t1 v0 ht1 hv0_lt,
        add_two_v0_modSub_eq m t2 v0 ht2 hv0_lt,
        add_two_v0_modSub_eq m t3 v0 ht3 hv0_lt,
        add_two_v0_modSub_eq m t4 v0 ht4 hv0_lt,
        add_two_v0_modSub_eq m t5 v0 ht5 hv0_lt] at hz
    exact hz
  rcases isolated_d5_orbit_classification m t1 t2 t3 t4 t5 v0 hm_odd
    ht1 ht2 ht3 ht4 ht5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hiso with
    ⟨q, r, hq1, hq_odd, hr1, hr31, hm_eq, hA_iff⟩ |
    ⟨q, r3, r7, hq1, hq_odd, hr3_cases, hr7_1, hr7_7, hm_eq, hA_iff⟩
  · -- Branch I: m = 31 * q
    by_cases hq_eq1 : q = 1
    · -- m = 31 (q = 1): unit scale [4, 1, 2, 8, 16] by r, then shift back by 2*v0
      apply hshift_back
      subst hq_eq1
      have hm31 : m = 31 := by omega
      subst hm31
      have hw_mul := HasFourRegularWitness_unit_mul 31 r (invMod31 r) [4, 1, 2, 8, 16]
        (by omega) (invMod31_mul_mod r hr1 hr31) odd_order_m31_doubling_five_has_four_regular
      refine HasFourRegularWitness_mono ?_ hw_mul
      intro z hz
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hz
      apply (hA_iff z).mpr
      simp only [Nat.mul_one, List.mem_cons, List.not_mem_nil, or_false]
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by rw [Nat.mul_comm])))
      · exact Or.inl (by rw [Nat.mul_one, Nat.mod_eq_of_lt hr31])
      · exact Or.inr (Or.inl (by rw [Nat.mul_comm]))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.mul_comm]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [Nat.mul_comm]))))
    · -- q >= 3 (odd): all elements of T' have residue s % q modulo q (coset-4!)
      have hq3 : 3 ≤ q := by omega
      have hm_qd : m = q * 31 := by omega
      have hres : ∀ t < m, modSub m t s ∈ A → t % q = s % q := by
        intro t ht_lt hmemA
        have horb := (hA_iff (modSub m t s)).mp hmemA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
        rcases horb with h | h | h | h | h
        · have hlt_rq : r * q < q * 31 := by
            rw [Nat.mul_comm q 31]; exact Nat.mul_lt_mul_of_pos_right hr31 (by omega)
          have hmod : modSub (q * 31) t s = (r * q) % (q * 31) := by
            rw [← hm_qd, h, Nat.mod_eq_of_lt (hm_qd ▸ hlt_rq)]
          exact residue_of_shifted_mul_q q 31 t s r (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) hmod
        · exact residue_of_shifted_mul_q q 31 t s (2 * r) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 2 r q])
        · exact residue_of_shifted_mul_q q 31 t s (4 * r) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 4 r q])
        · exact residue_of_shifted_mul_q q 31 t s (8 * r) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 8 r q])
        · exact residue_of_shifted_mul_q q 31 t s (16 * r) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 16 r q])
      rw [hm_qd]
      exact coset_four_any_divisor_ge3_has_four_regular q 31 (s % q) [t1, t2, t3, t4, t5]
        t1 t2 t3 t4 hq3 (by omega) (Nat.mod_lt _ (by omega))
        (hm_qd ▸ ht1) (hm_qd ▸ ht2) (hm_qd ▸ ht3) (hm_qd ▸ ht4)
        hd12 hd13 hd14 hd23 hd24 hd34
        (hres t1 ht1 (by simp [A]))
        (hres t2 ht2 (by simp [A]))
        (hres t3 ht3 (by simp [A]))
        (hres t4 ht4 (by simp [A]))
        (by simp) (by simp) (by simp) (by simp)
  · -- Branch II: m = 21 * q
    by_cases hq_eq1 : q = 1
    · -- m = 21 (q = 1): reduce via shift +7 (giving [9,14,15,18,7]) and unit u in {1, 5}
      apply hshift_back
      subst hq_eq1
      have hm21 : m = 21 := by omega
      subst hm21
      have hw_base : HasFourRegularWitness 21 [9, 14, 15, 18, 7] := by
        simpa using HasFourRegularWitness_translate_even (n := 21) (b := 7) (by omega)
          odd_order_m21_doubling_five_has_four_regular
      have hw_u5 : HasFourRegularWitness 21 [3, 7, 12, 6, 14] := by
        simpa using HasFourRegularWitness_unit_mul 21 5 17 [9, 14, 15, 18, 7]
          (by omega) rfl hw_base
      have hr7_cases : (r7 = 1 ∨ r7 = 2 ∨ r7 = 4) ∨ (r7 = 3 ∨ r7 = 5 ∨ r7 = 6) := by omega
      rcases hr7_cases with h5_orb | h1_orb
      · refine HasFourRegularWitness_mono ?_ hw_u5
        intro z hz
        apply (hA_iff z).mpr
        simp only [Nat.mul_one, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hr3_cases with rfl | rfl <;> rcases h5_orb with rfl | rfl | rfl <;> omega
      · refine HasFourRegularWitness_mono ?_ hw_base
        intro z hz
        apply (hA_iff z).mpr
        simp only [Nat.mul_one, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        rcases hr3_cases with rfl | rfl <;> rcases h1_orb with rfl | rfl | rfl <;> omega
    · -- q >= 3 (odd): all elements of T' have residue s % q modulo q (coset-4!)
      have hq3 : 3 ≤ q := by omega
      have hm_qd : m = q * 21 := by omega
      have hres : ∀ t < m, modSub m t s ∈ A → t % q = s % q := by
        intro t ht_lt hmemA
        have horb := (hA_iff (modSub m t s)).mp hmemA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
        rcases horb with h | h | h | h | h
        · have h7r3 : 7 * r3 < 21 := by omega
          have hlt1 : (7 * r3) * q < q * 21 := by
            rw [Nat.mul_comm q 21]; exact Nat.mul_lt_mul_of_pos_right h7r3 (by omega)
          have hmod : modSub (q * 21) t s = ((7 * r3) * q) % (q * 21) := by
            rw [← hm_qd, h, Nat.mod_eq_of_lt (hm_qd ▸ hlt1)]
          exact residue_of_shifted_mul_q q 21 t s (7 * r3) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) hmod
        · exact residue_of_shifted_mul_q q 21 t s (2 * (7 * r3)) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 2 (7 * r3) q])
        · have h3r7 : 3 * r7 < 21 := by omega
          have hlt2 : (3 * r7) * q < q * 21 := by
            rw [Nat.mul_comm q 21]; exact Nat.mul_lt_mul_of_pos_right h3r7 (by omega)
          have hmod : modSub (q * 21) t s = ((3 * r7) * q) % (q * 21) := by
            rw [← hm_qd, h, Nat.mod_eq_of_lt (hm_qd ▸ hlt2)]
          exact residue_of_shifted_mul_q q 21 t s (3 * r7) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) hmod
        · exact residue_of_shifted_mul_q q 21 t s (2 * (3 * r7)) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 2 (3 * r7) q])
        · exact residue_of_shifted_mul_q q 21 t s (4 * (3 * r7)) (by omega) (by omega)
            (hm_qd ▸ ht_lt) (hm_qd ▸ hs_lt) (by rw [← hm_qd, h, ← Nat.mul_assoc 4 (3 * r7) q])
      rw [hm_qd]
      exact coset_four_any_divisor_ge3_has_four_regular q 21 (s % q) [t1, t2, t3, t4, t5]
        t1 t2 t3 t4 hq3 (by omega) (Nat.mod_lt _ (by omega))
        (hm_qd ▸ ht1) (hm_qd ▸ ht2) (hm_qd ▸ ht3) (hm_qd ▸ ht4)
        hd12 hd13 hd14 hd23 hd24 hd34
        (hres t1 ht1 (by simp [A]))
        (hres t2 ht2 (by simp [A]))
        (hres t3 ht3 (by simp [A]))
        (hres t4 ht4 (by simp [A]))
        (by simp) (by simp) (by simp) (by simp)

/-- **End-to-End 6-Generator `4K2_M3` Isolated-`D_5` Lift (`mod4_2_m3_any_isolated_five_subset_has_four_regular`)**:
    For EVERY odd `m` and ANY 6-generator all-even set `T6.map (2 * ·)` on `Z_{2m}` containing a
    5-generator subset `[t1..t5]` with an isolated `D_5` vertex `v0` on `Z_m`, `Cay+(Z_{2m}, T6.map (2 * ·))`
    admits a 4-regular subgraph unconditionally across all `q >= 1` (`m = 21*q` and `m = 31*q`). -/
theorem mod4_2_m3_any_isolated_five_subset_has_four_regular
    (m t1 t2 t3 t4 t5 v0 : Nat) (T6 : List Nat)
    (hm_odd : m % 2 = 1)
    (ht1 : t1 < m) (ht2 : t2 < m) (ht3 : t3 < m) (ht4 : t4 < m) (ht5 : t5 < m)
    (hd12 : t1 ≠ t2) (hd13 : t1 ≠ t3) (hd14 : t1 ≠ t4) (hd15 : t1 ≠ t5)
    (hd23 : t2 ≠ t3) (hd24 : t2 ≠ t4) (hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5)
    (hsub : ∀ t ∈ [t1, t2, t3, t4, t5], t ∈ T6)
    (hiso : isolatedD5Vertex m t1 t2 t3 t4 t5 v0) :
    HasFourRegularWitness (2 * m) (T6.map (fun t => 2 * t)) := by
  have hw5 := odd_order_isolated_d5_all_has_four_regular m t1 t2 t3 t4 t5 v0 hm_odd
    ht1 ht2 ht3 ht4 ht5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hiso
  have hw_ev := even_dilation_even_coset_lift m [t1, t2, t3, t4, t5] hw5
  refine HasFourRegularWitness_mono ?_ hw_ev
  intro s hs
  rcases List.mem_map.mp hs with ⟨t, ht_mem, rfl⟩
  exact List.mem_map.mpr ⟨t, hsub t ht_mem, rfl⟩

/-! ### Section 2. Polychromatic Disjoint-Walk Bridge via `L = 4` `iff`, `m = 9` Test, and Single Cut / Tutte Narrowing -/

/-- `j`-th left vertex of a generator-switching (polychromatic) `(M_{g(stepIdx j)}, M_{s0})` walk on `Z_n`. -/
def polyWalkVertex (n s0 : Nat) (g : Nat → Nat) (stepIdx : Nat → Nat) (d0 : Nat) : Nat → Nat
  | 0 => d0
  | j + 1 => modMate n s0 (modMate n (g (stepIdx j)) (polyWalkVertex n s0 g stepIdx d0 j))

def polyStepPair (n s0 : Nat) (g : Nat → Nat) (stepIdx : Nat → Nat → Nat)
    (d0 : Nat → Nat) (w j u : Nat) : Prop :=
  let x := polyWalkVertex n s0 g (stepIdx w) (d0 w) j
  u = x ∨ u = modMate n (g (stepIdx w j)) x

def polyLayer4 (n s0 : Nat) (g : Nat → Nat) (W : Nat)
    (stepIdx : Nat → Nat → Nat) (d0 m : Nat → Nat) (i u : Nat) : Prop :=
  i < 4 ∧ ∃ w < W, ∃ j < m w + 1,
    stepIdx w j = i ∧ polyStepPair n s0 g stepIdx d0 w j u

theorem polyWalkVertex_lt (n s0 : Nat) (g : Nat → Nat) (stepIdx : Nat → Nat) (d0 j : Nat)
    (hs0 : s0 < n) (hg : ∀ i < 4, g i < n) (hIdx : ∀ k < j, stepIdx k < 4) (hd0 : d0 < n) :
    polyWalkVertex n s0 g stepIdx d0 j < n := by
  induction j with
  | zero => exact hd0
  | succ k ih =>
      have hk_lt := ih (fun r hr => hIdx r (Nat.lt_succ_of_lt hr))
      have hgk_lt := hg (stepIdx k) (hIdx k (Nat.lt_succ_self k))
      exact modMate_lt n s0 _ (modMate_lt n (g (stepIdx k)) _ hk_lt hgk_lt) hs0

/-- **Polychromatic Disjoint-Walk Theorem Routed Directly Through `d5_involutive_mate_iff_four_layer_walks`
    (`polychromatic_disjoint_walks_has_four_regular`)**:
    Given `W` pairwise step-disjoint generator-switching `(M_{g(stepIdx w j)}, M_{s0})` walks on `D_5`
    that exit into `D_4` and cover all `M_{s0}`-defects, constructs the `L = 4` layer predicates
    `polyLayer4`, discharges the RHS of `d5_involutive_mate_iff_four_layer_walks`, and synthesizes a
    4-regular subgraph witness. -/
theorem polychromatic_disjoint_walks_has_four_regular
    (n s0 g0 g1 g2 g3 : Nat)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3)
    (W : Nat) (stepIdx : Nat → Nat → Nat) (d0 m : Nat → Nat)
    (hIdx_lt : ∀ w < W, ∀ j < m w + 1, stepIdx w j < 4)
    (hd0_d5 : ∀ w < W, isDeg5Vertex n [s0, g0, g1, g2, g3] (d0 w))
    (hd0_def : ∀ w < W, ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 (d0 w)))
    (hStep_d5 : ∀ w < W, ∀ j < m w + 1, ∀ u,
      polyStepPair n s0 (layerGen4 s0 g0 g1 g2 g3) stepIdx d0 w j u →
      isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hStep_disj : ∀ w1 < W, ∀ j1 < m w1 + 1, ∀ w2 < W, ∀ j2 < m w2 + 1,
      (w1 ≠ w2 ∨ j1 ≠ j2) → ∀ u,
        polyStepPair n s0 (layerGen4 s0 g0 g1 g2 g3) stepIdx d0 w1 j1 u →
        ¬ polyStepPair n s0 (layerGen4 s0 g0 g1 g2 g3) stepIdx d0 w2 j2 u)
    (hExit : ∀ w < W,
      ¬ isDeg5Vertex n [s0, g0, g1, g2, g3]
        (polyWalkVertex n s0 (layerGen4 s0 g0 g1 g2 g3) (stepIdx w) (d0 w) (m w + 1)))
    (hAllDefects : ∀ u, isDeg5Vertex n [s0, g0, g1, g2, g3] u →
      ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 u) →
      ∃ w < W, u = d0 w ∨
        u = modMate n (layerGen4 s0 g0 g1 g2 g3 (stepIdx w (m w)))
          (polyWalkVertex n s0 (layerGen4 s0 g0 g1 g2 g3) (stepIdx w) (d0 w) (m w))) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  let S := [s0, g0, g1, g2, g3]
  let g := layerGen4 s0 g0 g1 g2 g3
  let P := polyLayer4 n s0 g W stepIdx d0 m
  rcases layerGen4_props n s0 g0 g1 g2 g3 hs0 hg0 hg1 hg2 hg3
    hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23 with ⟨_, hg_lt, _, _⟩
  have hiff := d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3
    hs0 hg0 hg1 hg2 hg3 hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23
  have hex_mate := hiff.mpr ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hex_mate with ⟨mate, hMem, hNe, hInv, hEdge⟩
    exact four_regular_of_d5_involutive_mate n s0 g0 g1 g2 g3
      hs0 hg0 hg1 hg2 hg3 hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23
      mate hMem hNe hInv hEdge
  · -- 1) P i subset D_5
    rintro i _hi u ⟨_, w, hw, j, hj, _, hpair⟩
    exact hStep_d5 w hw j hj u hpair
  · -- 2) Pairwise disjointness across layers i != i'
    rintro i _hi i' _hi' hii' u ⟨_, w1, hw1, j1, hj1, hidx1, hp1⟩ ⟨_, w2, hw2, j2, hj2, hidx2, hp2⟩
    have hdiff : w1 ≠ w2 ∨ j1 ≠ j2 := by
      by_cases hw_eq : w1 = w2
      · subst hw_eq
        refine Or.inr (fun hj_eq => ?_)
        subst hj_eq; exact hii' (hidx1.symm.trans hidx2)
      · exact Or.inl hw_eq
    exact hStep_disj w1 hw1 j1 hj1 w2 hw2 j2 hj2 hdiff u hp1 hp2
  · -- 3) Closure of layer P i under modMate n (g i)
    rintro i hi u ⟨_, w, hw, j, hj, hidx, hpair⟩
    refine ⟨hi, w, hw, j, hj, hidx, ?_⟩
    unfold polyStepPair at hpair ⊢; dsimp only at hpair ⊢
    rcases hpair with rfl | rfl
    · rw [hidx]; exact Or.inr rfl
    · rw [hidx]
      refine Or.inl ?_
      have hx_lt : polyWalkVertex n s0 g (stepIdx w) (d0 w) j < n :=
        polyWalkVertex_lt n s0 g (stepIdx w) (d0 w) j hs0 hg_lt
          (fun k hk => hIdx_lt w hw k (Nat.lt_trans hk hj)) (hd0_d5 w hw).1
      exact modMate_invol n (g i) _ hx_lt (hg_lt i hi)
  · -- 4) Absorption of all M_{s0}-defects on D_5
    intro u hu_d5 hu_def
    rcases hAllDefects u hu_d5 hu_def with ⟨w, hw, rfl | rfl⟩
    · refine ⟨stepIdx w 0, hIdx_lt w hw 0 (by omega),
        hIdx_lt w hw 0 (by omega), w, hw, 0, by omega, rfl, Or.inl rfl⟩
    · refine ⟨stepIdx w (m w), hIdx_lt w hw (m w) (Nat.lt_succ_self _),
        hIdx_lt w hw (m w) (Nat.lt_succ_self _), w, hw, m w, Nat.lt_succ_self _, rfl, Or.inr rfl⟩
  · -- 5) M_{s0}-exit guard across polychromatic generator transitions
    rintro i _hi u ⟨_, w, hw, j, hj, _hidx, hpair⟩ hAct_s0
    rcases hpair with hu_left | hu_right
    · cases j with
      | zero =>
          rw [hu_left] at hAct_s0
          exact False.elim (hd0_def w hw hAct_s0)
      | succ j' =>
          have hj'_lt : j' < m w + 1 := Nat.lt_of_succ_lt hj
          have hx'_lt : polyWalkVertex n s0 g (stepIdx w) (d0 w) j' < n :=
            polyWalkVertex_lt n s0 g (stepIdx w) (d0 w) j' hs0 hg_lt
              (fun k hk => hIdx_lt w hw k (Nat.lt_trans hk hj'_lt)) (hd0_d5 w hw).1
          have hg'_lt : g (stepIdx w j') < n := hg_lt _ (hIdx_lt w hw j' hj'_lt)
          refine ⟨stepIdx w j', hIdx_lt w hw j' hj'_lt,
            hIdx_lt w hw j' hj'_lt, w, hw, j', hj'_lt, rfl, Or.inr ?_⟩
          rw [hu_left]
          change modMate n s0 (modMate n s0 (modMate n (g (stepIdx w j'))
            (polyWalkVertex n s0 g (stepIdx w) (d0 w) j'))) = _
          exact modMate_invol n s0 _ (modMate_lt n _ _ hx'_lt hg'_lt) hs0
    · have hnext : modMate n s0 u = polyWalkVertex n s0 g (stepIdx w) (d0 w) (j + 1) := by
        rw [hu_right]; rfl
      by_cases hj1 : j + 1 < m w + 1
      · refine ⟨stepIdx w (j + 1), hIdx_lt w hw (j + 1) hj1,
          hIdx_lt w hw (j + 1) hj1, w, hw, j + 1, hj1, rfl, Or.inl hnext⟩
      · have heq : j + 1 = m w + 1 := by omega
        rw [hnext, heq] at hAct_s0
        exact False.elim (hExit w hw hAct_s0)

def iterBaseGenWalk (n s0 g d0 : Nat) : Nat → Nat
  | 0 => d0
  | j + 1 => modMate n s0 (modMate n g (iterBaseGenWalk n s0 g d0 j))

def walkLayerPred (n s0 g d0 K u : Nat) : Prop :=
  ∃ j < K,
    u = iterBaseGenWalk n s0 g d0 j ∨
    u = modMate n g (iterBaseGenWalk n s0 g d0 j)

/-- **Formal Refutation of Monochromatic Walks from Defect `7` on `m = 9, T' = [1, 2, 4, 5]`
    (`mod4_2_m4_m9_no_monochromatic_walk_from_7`)**:
    In `Cay+(Z_18, [9, 2, 4, 8, 10])`, vertex `7 in D_5` has `M_9(7) = 2 in D_4`, yet for EVERY
    single generator `g_mono in [9, 2, 4, 8, 10]` and EVERY step count `m1`, no monochromatic
    `walkLayerPred 18 9 g_mono 7 (m1 + 1)` stays inside `D_5` and exits into `D_4`. -/
theorem mod4_2_m4_m9_no_monochromatic_walk_from_7
    (g_mono m1 : Nat)
    (hg_mem : g_mono ∈ [9, 2, 4, 8, 10]) :
    ¬ ((∀ u, walkLayerPred 18 9 g_mono 7 (m1 + 1) u → isDeg5Vertex 18 [9, 2, 4, 8, 10] u) ∧
       ¬ isDeg5Vertex 18 [9, 2, 4, 8, 10] (iterBaseGenWalk 18 9 g_mono 7 (m1 + 1))) := by
  let S := [9, 2, 4, 8, 10]
  have hd5_iff : ∀ u, isDeg5Vertex 18 S u ↔
      (u < 18 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 4 ∧ u ≠ 5 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 13 ∧ u ≠ 14) := by
    intro u; unfold isDeg5Vertex isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h9 : u < 9 <;> omega
  rintro ⟨hW_d5, hExit⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_mem
  rcases hg_mem with rfl | rfl | rfl | rfl | rfl
  · have h2 : isDeg5Vertex 18 S 2 := hW_d5 2 ⟨0, by omega, Or.inr rfl⟩
    rw [hd5_iff] at h2; omega
  · have h13 : isDeg5Vertex 18 S 13 := hW_d5 13 ⟨0, by omega, Or.inr rfl⟩
    rw [hd5_iff] at h13; omega
  · cases m1 with
    | zero =>
        apply hExit
        change isDeg5Vertex 18 S 12
        rw [hd5_iff]; omega
    | succ k =>
        have h10 : isDeg5Vertex 18 S 10 := hW_d5 10 ⟨1, by omega, Or.inr rfl⟩
        rw [hd5_iff] at h10; omega
  · have h1 : isDeg5Vertex 18 S 1 := hW_d5 1 ⟨0, by omega, Or.inr rfl⟩
    rw [hd5_iff] at h1; omega
  · cases m1 with
    | zero =>
        apply hExit
        change isDeg5Vertex 18 S 6
        rw [hd5_iff]; omega
    | succ k =>
        have h4 : isDeg5Vertex 18 S 4 := hW_d5 4 ⟨1, by omega, Or.inr rfl⟩
        rw [hd5_iff] at h4; omega

/-- **Polychromatic Disjoint-Walk Closure of `m = 9, T' = [1, 2, 4, 5]`
    (`mod4_2_m4_m9_polychromatic_has_four_regular`)**:
    Closes `Cay+(Z_18, [9, 2, 4, 8, 10])` via `polychromatic_disjoint_walks_has_four_regular`
    (`W = 2` generator-switching walks: `7 --M_4--> 15 --M_9--> 12 --M_2--> 8` and
    `16 --M_4--> 6 --M_9--> 3 --M_2--> 17`, purely symbolic). -/
theorem mod4_2_m4_m9_polychromatic_has_four_regular :
    HasFourRegularWitness 18 [9, 2, 4, 8, 10] := by
  let S := [9, 2, 4, 8, 10]
  let g := layerGen4 9 2 4 8 10
  let stepIdx : Nat → Nat → Nat := fun _ j => if j = 0 then 1 else 0
  let d0 : Nat → Nat := fun w => if w = 0 then 7 else 16
  let m : Nat → Nat := fun _ => 1
  have hd5_iff : ∀ u, isDeg5Vertex 18 S u ↔
      (u < 18 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 4 ∧ u ≠ 5 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 13 ∧ u ≠ 14) := by
    intro u; unfold isDeg5Vertex isSelfLoopVertex
    simp only [S, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h9 : u < 9 <;> omega
  have hpair00 : ∀ u, polyStepPair 18 9 g stepIdx d0 0 0 u ↔ (u = 7 ∨ u = 15) := by
    intro u; unfold polyStepPair; rfl
  have hpair01 : ∀ u, polyStepPair 18 9 g stepIdx d0 0 1 u ↔ (u = 12 ∨ u = 8) := by
    intro u; unfold polyStepPair; rfl
  have hpair10 : ∀ u, polyStepPair 18 9 g stepIdx d0 1 0 u ↔ (u = 16 ∨ u = 6) := by
    intro u; unfold polyStepPair; rfl
  have hpair11 : ∀ u, polyStepPair 18 9 g stepIdx d0 1 1 u ↔ (u = 3 ∨ u = 17) := by
    intro u; unfold polyStepPair; rfl
  apply polychromatic_disjoint_walks_has_four_regular 18 9 2 4 8 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    2 stepIdx d0 m
  · intro w _ j _; dsimp [stepIdx]; split <;> omega
  · intro w hw
    have hwc : w = 0 ∨ w = 1 := by omega
    rcases hwc with rfl | rfl <;> (dsimp [d0]; rw [hd5_iff]; omega)
  · intro w hw
    have hwc : w = 0 ∨ w = 1 := by omega
    rcases hwc with rfl | rfl
    · change ¬ isDeg5Vertex 18 S 2; rw [hd5_iff]; omega
    · change ¬ isDeg5Vertex 18 S 11; rw [hd5_iff]; omega
  · intro w hw j hj u hpair
    have hwc : w = 0 ∨ w = 1 := by omega
    have hjc : j = 0 ∨ j = 1 := by dsimp [m] at hj; omega
    rcases hwc with rfl | rfl <;> rcases hjc with rfl | rfl
    · rw [hpair00] at hpair; rw [hd5_iff]; omega
    · rw [hpair01] at hpair; rw [hd5_iff]; omega
    · rw [hpair10] at hpair; rw [hd5_iff]; omega
    · rw [hpair11] at hpair; rw [hd5_iff]; omega
  · intro w1 hw1 j1 hj1 w2 hw2 j2 hj2 hdiff u hp1 hp2
    have hw1c : w1 = 0 ∨ w1 = 1 := by omega
    have hj1c : j1 = 0 ∨ j1 = 1 := by dsimp [m] at hj1; omega
    have hw2c : w2 = 0 ∨ w2 = 1 := by omega
    have hj2c : j2 = 0 ∨ j2 = 1 := by dsimp [m] at hj2; omega
    rcases hw1c with rfl | rfl <;> rcases hj1c with rfl | rfl <;>
      rcases hw2c with rfl | rfl <;> rcases hj2c with rfl | rfl
    · exfalso; rcases hdiff with h | h <;> exact h rfl
    · rw [hpair00] at hp1; rw [hpair01] at hp2; omega
    · rw [hpair00] at hp1; rw [hpair10] at hp2; omega
    · rw [hpair00] at hp1; rw [hpair11] at hp2; omega
    · rw [hpair01] at hp1; rw [hpair00] at hp2; omega
    · exfalso; rcases hdiff with h | h <;> exact h rfl
    · rw [hpair01] at hp1; rw [hpair10] at hp2; omega
    · rw [hpair01] at hp1; rw [hpair11] at hp2; omega
    · rw [hpair10] at hp1; rw [hpair00] at hp2; omega
    · rw [hpair10] at hp1; rw [hpair01] at hp2; omega
    · exfalso; rcases hdiff with h | h <;> exact h rfl
    · rw [hpair10] at hp1; rw [hpair11] at hp2; omega
    · rw [hpair11] at hp1; rw [hpair00] at hp2; omega
    · rw [hpair11] at hp1; rw [hpair01] at hp2; omega
    · rw [hpair11] at hp1; rw [hpair10] at hp2; omega
    · exfalso; rcases hdiff with h | h <;> exact h rfl
  · intro w hw
    have hwc : w = 0 ∨ w = 1 := by omega
    rcases hwc with rfl | rfl
    · change ¬ isDeg5Vertex 18 S 1; rw [hd5_iff]; omega
    · change ¬ isDeg5Vertex 18 S 10; rw [hd5_iff]; omega
  · intro u hu hndef
    rcases (hd5_iff u).mp hu with ⟨hu_lt, h1, h2, h4, h5, h10, h11, h13, h14⟩
    have hu_d5_vals : u = 0 ∨ u = 3 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨
        u = 9 ∨ u = 12 ∨ u = 15 ∨ u = 16 ∨ u = 17 := by
      by_cases h9 : u < 9 <;> omega
    rcases hu_d5_vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hndef; change isDeg5Vertex 18 S 9; rw [hd5_iff]; omega
    · exfalso; apply hndef; change isDeg5Vertex 18 S 6; rw [hd5_iff]; omega
    · exfalso; apply hndef; change isDeg5Vertex 18 S 3; rw [hd5_iff]; omega
    · exact ⟨0, by omega, Or.inl rfl⟩
    · exact ⟨0, by omega, Or.inr rfl⟩
    · exfalso; apply hndef; change isDeg5Vertex 18 S 0; rw [hd5_iff]; omega
    · exfalso; apply hndef; change isDeg5Vertex 18 S 15; rw [hd5_iff]; omega
    · exfalso; apply hndef; change isDeg5Vertex 18 S 12; rw [hd5_iff]; omega
    · exact ⟨1, by omega, Or.inl rfl⟩
    · exact ⟨1, by omega, Or.inr rfl⟩

/-! #### Explicit Single Odd-Cut & Tutte Barrier Narrowing of `d5_involutive_mate_iff_four_layer_walks` -/

/-- Exact Pure-Init cardinality counter on `{0, ..., k - 1}` for any predicate `P : Nat -> Prop`. -/
noncomputable def countPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      @ite Nat (P k) (Classical.propDecidable (P k))
        (countPred P k + 1)
        (countPred P k)

theorem countPred_ext {P Q : Nat → Prop} (n : Nat)
    (hext : ∀ u < n, P u ↔ Q u) :
    countPred P n = countPred Q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold countPred
      have ihk := ih (fun u hu => hext u (Nat.lt_succ_of_lt hu))
      have hk := hext k (Nat.lt_succ_self k)
      rcases Classical.em (P k) with hPk | hnPk
      · rw [classical_ite_true (P k) hPk, classical_ite_true (Q k) (hk.mp hPk), ihk]
      · rw [classical_ite_false (P k) hnPk,
            classical_ite_false (Q k) (fun hQk => hnPk (hk.mpr hQk)), ihk]

theorem countPred_zero_of_none {P : Nat → Prop} (n : Nat)
    (hnone : ∀ u < n, ¬ P u) :
    countPred P n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold countPred
      rw [classical_ite_false (P k) (hnone k (Nat.lt_succ_self k))]
      exact ih (fun u hu => hnone u (Nat.lt_succ_of_lt hu))

theorem countPred_erase_one {P : Nat → Prop} (n x : Nat)
    (hx : x < n) (hPx : P x) :
    countPred (fun u => P u ∧ u ≠ x) n + 1 = countPred P n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ k ih =>
      unfold countPred
      by_cases hxk : x = k
      · subst hxk
        rw [classical_ite_false (P x ∧ x ≠ x) (fun h => h.2 rfl),
            classical_ite_true (P x) hPx]
        congr 1
        exact countPred_ext _ (fun u hu => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩)
      · have hxl : x < k := by omega
        have ihk := ih hxl
        rcases Classical.em (P k) with hPk | hnPk
        · rw [classical_ite_true (P k ∧ k ≠ x) ⟨hPk, Ne.symm hxk⟩,
              classical_ite_true (P k) hPk]
          omega
        · rw [classical_ite_false (P k ∧ k ≠ x) (fun h => hnPk h.1),
              classical_ite_false (P k) hnPk]
          exact ihk

theorem countPred_disjoint_add {P Q : Nat → Prop} (n : Nat)
    (hdisj : ∀ u < n, P u → ¬ Q u) :
    countPred (fun u => P u ∨ Q u) n = countPred P n + countPred Q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold countPred
      have ihk := ih (fun u hu => hdisj u (Nat.lt_succ_of_lt hu))
      rcases Classical.em (P k) with hPk | hnPk
      · have hnQk : ¬ Q k := hdisj k (Nat.lt_succ_self k) hPk
        rw [classical_ite_true (P k ∨ Q k) (Or.inl hPk),
            classical_ite_true (P k) hPk,
            classical_ite_false (Q k) hnQk]
        omega
      · rcases Classical.em (Q k) with hQk | hnQk
        · rw [classical_ite_true (P k ∨ Q k) (Or.inr hQk),
              classical_ite_false (P k) hnPk,
              classical_ite_true (Q k) hQk]
          omega
        · rw [classical_ite_false (P k ∨ Q k) (fun h => h.elim hnPk hnQk),
              classical_ite_false (P k) hnPk,
              classical_ite_false (Q k) hnQk]
          exact ihk

/-- Any predicate `P` admitting a fixed-point-free involution on `{0, ..., n - 1}` has even count. -/
theorem involution_even_count (n : Nat) (f : Nat → Nat) :
    ∀ (P : Nat → Prop),
      (∀ u < n, P u → f u < n ∧ P (f u) ∧ f u ≠ u ∧ f (f u) = u) →
      (countPred P n) % 2 = 0 := by
  have hstrong : ∀ c, ∀ (P : Nat → Prop), countPred P n = c →
      (∀ u < n, P u → f u < n ∧ P (f u) ∧ f u ≠ u ∧ f (f u) = u) →
      c % 2 = 0 := by
    intro c
    refine Nat.strongRecOn c ?_
    intro c ih P hcount hinv
    rcases Classical.em (∃ u0 < n, P u0) with ⟨u0, hu0_lt, hPu0⟩ | hnone
    · rcases hinv u0 hu0_lt hPu0 with ⟨hv0_lt, hPv0, hv0_ne, hffu0⟩
      let v0 := f u0
      let P1 : Nat → Prop := fun u => P u ∧ u ≠ u0
      let P2 : Nat → Prop := fun u => P1 u ∧ u ≠ v0
      have hc1 : countPred P1 n + 1 = c := by
        rw [← hcount]; exact countPred_erase_one n u0 hu0_lt hPu0
      have hc2 : countPred P2 n + 1 = countPred P1 n :=
        countPred_erase_one n v0 hv0_lt ⟨hPv0, hv0_ne⟩
      have hlt_c : countPred P2 n < c := by omega
      have hinv2 : ∀ u < n, P2 u → f u < n ∧ P2 (f u) ∧ f u ≠ u ∧ f (f u) = u := by
        intro u hu_lt ⟨⟨hPu, hnu0⟩, hnv0⟩
        rcases hinv u hu_lt hPu with ⟨hfu_lt, hPfu, hfu_ne, hffu⟩
        refine ⟨hfu_lt, ⟨⟨hPfu, ?_⟩, ?_⟩, hfu_ne, hffu⟩
        · intro hfu_u0
          have : u = v0 := by rw [← hffu, hfu_u0]
          exact hnv0 this
        · intro hfu_v0
          have : u = u0 := by rw [← hffu, hfu_v0]; exact hffu0
          exact hnu0 this
      have hev2 : (countPred P2 n) % 2 = 0 := ih (countPred P2 n) hlt_c P2 rfl hinv2
      omega
    · have hc0 : countPred P n = 0 :=
        countPred_zero_of_none n (fun u hu hP => hnone ⟨u, hu, hP⟩)
      omega
  intro P hinv
  exact hstrong (countPred P n) P rfl hinv

/-- **Single `M_{s0}`-Alternating Odd-Defect Cut Obstruction (`d5_four_layer_odd_defect_cut_obstruction`)**:
    Narrows any failure of the `L = 4` `iff` bridge to a single alternating-cut inequality:
    for ANY subset `C subset D_5` closed under `M_{s0}` on non-defects and containing an ODD number
    of `M_{s0}`-defects, EVERY valid `L = 4` layer family `P` MUST send at least one non-base edge
    `(u, modMate n (g i) u)` across the cut `C <-> D_5 \ C`. -/
theorem d5_four_layer_odd_defect_cut_obstruction
    (n s0 g0 g1 g2 g3 : Nat)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3)
    (P : Nat → Nat → Prop)
    (hP_sub : ∀ i < 4, ∀ u, P i u → isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hP_disj : ∀ i < 4, ∀ j < 4, i ≠ j → ∀ u, P i u → ¬ P j u)
    (hP_closed : ∀ i < 4, ∀ u, P i u → P i (modMate n (layerGen4 s0 g0 g1 g2 g3 i) u))
    (hDefect_absorb : ∀ u, isDeg5Vertex n [s0, g0, g1, g2, g3] u →
      ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 u) → ∃ i < 4, P i u)
    (hExit_guard : ∀ i < 4, ∀ u, P i u →
      isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 u) →
      ∃ j < 4, P j (modMate n s0 u))
    (C : Nat → Prop)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hC_s0_closed : ∀ u, C u →
      isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 u) → C (modMate n s0 u))
    (hC_odd_defects :
      (countPred (fun u => C u ∧ ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] (modMate n s0 u)) n) % 2 = 1) :
    let g := layerGen4 s0 g0 g1 g2 g3
    ∃ i < 4, ∃ u < n, P i u ∧ C u ∧ ¬ C (modMate n (g i) u) := by
  dsimp only
  let S := [s0, g0, g1, g2, g3]
  let g := layerGen4 s0 g0 g1 g2 g3
  have hs_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  -- 1. Decompose C into C_def (odd count) disjoint union C_pair (even count via M_{s0} involution)
  let C_def : Nat → Prop := fun u => C u ∧ ¬ isDeg5Vertex n S (modMate n s0 u)
  let C_pair : Nat → Prop := fun u => C u ∧ isDeg5Vertex n S (modMate n s0 u)
  have hC_split : countPred C n = countPred C_def n + countPred C_pair n := by
    rw [← countPred_disjoint_add n (fun _ _ h1 h2 => h1.2 h2.2)]
    exact countPred_ext n (fun u _ =>
      ⟨fun hCu => by
        rcases Classical.em (isDeg5Vertex n S (modMate n s0 u)) with hd | hnd
        · exact Or.inr ⟨hCu, hd⟩
        · exact Or.inl ⟨hCu, hnd⟩,
       fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩)
  have hpair_even : (countPred C_pair n) % 2 = 0 := by
    apply involution_even_count n (modMate n s0) C_pair
    intro u hu_lt ⟨hCu, hv_d5⟩
    have hv_C : C (modMate n s0 u) := hC_s0_closed u hCu hv_d5
    have hinv_u : modMate n s0 (modMate n s0 u) = u := modMate_invol n s0 u hu_lt hs0
    refine ⟨hv_d5.1, ⟨hv_C, by rw [hinv_u]; exact hC_d5 u hCu⟩,
      deg5_modMate_ne_self n S hs_lt s0 (by simp [S]) u (hC_d5 u hCu), hinv_u⟩
  have hdef_odd : (countPred C_def n) % 2 = 1 := hC_odd_defects
  have hC_odd : (countPred C n) % 2 = 1 := by omega
  -- 2. Reconstruct the global D_5 involution `mate` from the L=4 layer family
  rcases layerGen4_props n s0 g0 g1 g2 g3 hs0 hg0 hg1 hg2 hg3
    hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23 with ⟨hg_mem, _, _, _⟩
  have hmate := active_involutive_mate_of_layer_family n S (isDeg5Vertex n S)
    (fun _ h => h.1) (deg5_modMate_ne_self n S hs_lt) hs_lt
    s0 (by simp [S]) 4 g P hg_mem hP_sub hP_disj hP_closed hDefect_absorb hExit_guard
  let mate := mateMultiLayer n s0 g P 4
  -- 3. If no layer edge crosses out of C, `mate` restricts to an involution on C (even count -> contradiction!)
  apply Classical.byContradiction
  intro hno_cross
  have hmate_C : ∀ u < n, C u → mate u < n ∧ C (mate u) ∧ mate u ≠ u ∧ mate (mate u) = u := by
    intro u _hu_lt hCu
    have hu_d5 := hC_d5 u hCu
    have hmu_d5 := hmate.1 u hu_d5
    refine ⟨hmu_d5.1, ?_, hmate.2.1 u hu_d5, hmate.2.2.1 u hu_d5⟩
    rcases Classical.em (∃ i < 4, P i u) with ⟨i, hi, hPiu⟩ | hnone
    · have hm_eq : mate u = modMate n (g i) u :=
        mateMultiLayer_eq_of_mem n s0 g P 4 i u hi hPiu
          (fun j hj hji hPju => hP_disj i hi j hj (Ne.symm hji) u hPiu hPju)
      rw [hm_eq]
      exact Classical.byContradiction (fun hnC => hno_cross ⟨i, hi, u, hu_d5.1, hPiu, hCu, hnC⟩)
    · have hm_eq : mateMultiLayer n s0 g P 4 u = modMate n s0 u :=
        mateMultiLayer_eq_base n s0 g P 4 u (fun i hi hP => hnone ⟨i, hi, hP⟩)
      dsimp [mate] at hmu_d5 ⊢
      rw [hm_eq] at hmu_d5 ⊢
      exact hC_s0_closed u hCu hmu_d5
  have hC_even : (countPred C n) % 2 = 0 := involution_even_count n mate C hmate_C
  omega

private theorem inj_component_witness_le_countPred
    (n : Nat) (Act : Nat → Prop) (mate : Nat → Nat)
    (hInv : ∀ u, Act u → mate (mate u) = u)
    (hMem : ∀ u, Act u → Act (mate u))
    (hAct_lt : ∀ u, Act u → u < n)
    (C : Nat → Nat → Prop)
    (hC_act : ∀ r, ∀ u, C r u → Act u)
    (hC_disj : ∀ r1 r2, r1 ≠ r2 → ∀ u, C r1 u → ¬ C r2 u) :
    ∀ (q : Nat) (U : Nat → Prop),
      (∀ r < q, ∃ u < n, C r u ∧ U (mate u)) →
      q ≤ countPred U n := by
  intro q
  induction q with
  | zero => intro _ _; omega
  | succ q' ih =>
      intro U hex
      rcases hex q' (Nat.lt_succ_self q') with ⟨u_top, _hu_lt, hCu_top, hUw_top⟩
      let w_top := mate u_top
      have hu_act := hC_act q' u_top hCu_top
      have hw_lt : w_top < n := hAct_lt w_top (hMem u_top hu_act)
      let U' : Nat → Prop := fun w => U w ∧ w ≠ w_top
      have herase : countPred U' n + 1 = countPred U n :=
        countPred_erase_one n w_top hw_lt hUw_top
      have hex' : ∀ r < q', ∃ u < n, C r u ∧ U' (mate u) := by
        intro r hr_lt
        rcases hex r (Nat.lt_succ_of_lt hr_lt) with ⟨u, hu_lt, hCru, hUmu⟩
        refine ⟨u, hu_lt, hCru, hUmu, ?_⟩
        intro heq_w
        have hu_eq : u = u_top := by
          calc u = mate (mate u) := (hInv u (hC_act r u hCru)).symm
            _ = mate w_top := by rw [heq_w]
            _ = u_top := hInv u_top hu_act
        subst hu_eq
        exact hC_disj r q' (by omega) u hCru hCu_top
      have hle' := ih U' hex'
      omega

/-- **Exact Tutte Odd-Component Barrier Inequality for the `L = 4` Bridge
    (`d5_four_layer_tutte_barrier_inequality`)**:
    For ANY barrier `U subset D_5` and `q` pairwise-disjoint odd-cardinality components
    `C 0 .. C (q - 1) subset D_5 \ U` whose `G[D_5]` boundary lies inside `U`, the `L = 4`
    four-layer walk condition implies `q <= countPred U n` (`o(G[D_5] - U) <= |U|`). -/
theorem d5_four_layer_tutte_barrier_inequality
    (n s0 g0 g1 g2 g3 : Nat)
    (hs0 : s0 < n) (hg0 : g0 < n) (hg1 : g1 < n) (hg2 : g2 < n) (hg3 : g3 < n)
    (hd0_0 : s0 ≠ g0) (hd0_1 : s0 ≠ g1) (hd0_2 : s0 ≠ g2) (hd0_3 : s0 ≠ g3)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3)
    (hFourLayer :
      let S := [s0, g0, g1, g2, g3]
      let g := layerGen4 s0 g0 g1 g2 g3
      ∃ P : Nat → Nat → Prop,
        (∀ i < 4, ∀ u, P i u → isDeg5Vertex n S u) ∧
        (∀ i < 4, ∀ j < 4, i ≠ j → ∀ u, P i u → ¬ P j u) ∧
        (∀ i < 4, ∀ u, P i u → P i (modMate n (g i) u)) ∧
        (∀ u, isDeg5Vertex n S u → ¬ isDeg5Vertex n S (modMate n s0 u) → ∃ i < 4, P i u) ∧
        (∀ i < 4, ∀ u, P i u → isDeg5Vertex n S (modMate n s0 u) → ∃ j < 4, P j (modMate n s0 u)))
    (U : Nat → Prop)
    (q : Nat) (C : Nat → Nat → Prop)
    (hC_d5 : ∀ r, ∀ u, C r u → isDeg5Vertex n [s0, g0, g1, g2, g3] u)
    (hC_disj : ∀ r1 r2, r1 ≠ r2 → ∀ u, C r1 u → ¬ C r2 u)
    (hC_boundary : ∀ r < q, ∀ u, C r u → ∀ v,
      isDeg5Vertex n [s0, g0, g1, g2, g3] v →
      CayleyPlusAdj n [s0, g0, g1, g2, g3] u v → C r v ∨ U v)
    (hC_odd : ∀ r < q, (countPred (C r) n) % 2 = 1) :
    q ≤ countPred U n := by
  let S := [s0, g0, g1, g2, g3]
  have hiff := d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3
    hs0 hg0 hg1 hg2 hg3 hd0_0 hd0_1 hd0_2 hd0_3 hd01 hd02 hd03 hd12 hd13 hd23
  rcases hiff.mpr hFourLayer with ⟨mate, hMem, hNe, hInv, hEdge⟩
  apply inj_component_witness_le_countPred n (isDeg5Vertex n S) mate
    hInv hMem (fun _ h => h.1) C hC_d5 hC_disj q U
  intro r hr_lt
  apply Classical.byContradiction
  intro hno_exit
  have hmate_Cr : ∀ u < n, C r u → mate u < n ∧ C r (mate u) ∧ mate u ≠ u ∧ mate (mate u) = u := by
    intro u hu_lt hCru
    have hu_d5 := hC_d5 r u hCru
    have hmu_d5 := hMem u hu_d5
    have hadj : CayleyPlusAdj n S u (mate u) :=
      ⟨hu_lt, hmu_d5.1, (hNe u hu_d5).symm, hEdge u hu_d5⟩
    rcases hC_boundary r hr_lt u hCru (mate u) hmu_d5 hadj with hCr_m | hU_m
    · exact ⟨hmu_d5.1, hCr_m, hNe u hu_d5, hInv u hu_d5⟩
    · exact False.elim (hno_exit ⟨u, hu_lt, hCru, hU_m⟩)
  have hev := involution_even_count n mate (C r) hmate_Cr
  have hodd := hC_odd r hr_lt
  omega

end CayleySumTurn8IsolatedD5AndPolychromatic

end

#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.HasFourRegularWitness_translate_even
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.HasFourRegularWitness_unit_mul
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.coset_four_any_divisor_ge3_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.d5_involutive_mate_iff_four_layer_walks
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.isolated_d5_implies_shifted_doubling_invariant
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.derangement_five_cycles
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.div31_of_mul32_mod_eq
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.div21_of_mul4_and_mul8_mod_eq
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.isolated_d5_orbit_classification
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.odd_order_m21_doubling_five_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.odd_order_m31_doubling_five_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.mod4_2_m3_n62_doubling_six_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.odd_order_isolated_d5_all_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.mod4_2_m3_any_isolated_five_subset_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.polychromatic_disjoint_walks_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.mod4_2_m4_m9_no_monochromatic_walk_from_7
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.mod4_2_m4_m9_polychromatic_has_four_regular
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.involution_even_count
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.d5_four_layer_odd_defect_cut_obstruction
#print axioms CayleySumTurn8IsolatedD5AndPolychromatic.d5_four_layer_tutte_barrier_inequality
