/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

CayleySumTurn5Closures20261225.lean
AlpLab U206 (OT-HAVUZ-2612221942-7e57, Turn 5) — Pure-Init Lean 4 Formal Closures:
1. Reusable Multi-Layer D5 & Active-B-Support Matching Bridges:
   `four_regular_of_d5_involutive_mate`, `d5_involutive_mate_of_base_and_two_layers`,
   `d5_involutive_mate_of_base_and_one_layer`, `b_support_of_active_base_and_three_layers`,
   and Negation Invariance `HasFourRegularWitness_negate`.
2. Complete End-to-End Closures of `4K2_M1_NON_COPRIME` (`g = gcd(r, 2k+1) >= 3`),
   Universal `4K2_M1` (`mod4_2_m1_all_has_four_regular` for all `k >= 1`), and
   Universal All-Even `4 | n` Class `4DIVN_S5_ODD0_ALL_EVEN`
   (`all_even_five_generators_has_four_regular` for all `k >= 2`), plus Shared D5
   Matching Closures on `4K2_M2` and `4DIVN_S5_ODD2`.
3. Complete End-to-End Closure of General-K Non-Spanning Family `A_3` (`m = 3*d`, `d >= 3` odd,
   `K = (d / gcd(x0, d) - 1) / 2`) via Lemma A (`IsValidBSupport` with `B = {x0}` and explicit
   `K = 0/1` & `K >= 2` boundary lemmas -> `mod4_2_m4_A3_all_family_has_four_regular`), plus
   Two-Defect (`|(-T') \ T'| = 2`) Quotient Twin-Layer Same-Arc & Single-`2b/2c`-Bridge Theorems.
4. `4K2_M3` Six-to-Five Odd-Order Reduction (`mod4_2_m3_of_odd_five_subset`), Universal
   Centered-Symmetric Closure (`odd_order_centered_symmetric_five_has_four_regular` &
   `mod4_2_m3_centered_two_pairs_has_four_regular`), and Infinite `3 | m` Two-Coset
   `span4`-Counterexample Hall-Tutte `+2` Obstruction (`odd_order_m3_coset_five_hall_obstruction`)
   paired with its Non-Spanning `B = {q + 1}` Lemma-A Closure (`mod4_2_m3_two_cosets_mod3_has_four_regular`).
-/
module

@[expose] public section


namespace CayleySumTurn5Closures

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

/-! ### 1. Symmetry Invariances, Lifts & Reusable Multi-Layer D5 / B-Support Bridges -/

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

private def negMod (n u : Nat) : Nat :=
  if u = 0 then 0 else n - u

private theorem negMod_lt {n u : Nat} (hu : u < n) : negMod n u < n := by
  unfold negMod; split <;> omega

private theorem negMod_invol {n u : Nat} (hu : u < n) : negMod n (negMod n u) = u := by
  unfold negMod; split <;> split <;> omega

private theorem negMod_eq_mod {n u : Nat} (hu : u < n) : negMod n u = (n - u) % n := by
  unfold negMod
  split
  · rename_i h0; subst h0; rw [Nat.sub_zero, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem negMod_add_mod {n u v : Nat} (hu : u < n) (hv : v < n) :
    (negMod n u + negMod n v) % n = (n - (u + v) % n) % n := by
  unfold negMod
  by_cases hu0 : u = 0
  · subst hu0
    rw [if_true_eq rfl, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hv]
    by_cases hv0 : v = 0
    · subst hv0; rw [if_true_eq rfl, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
    · rw [if_false_eq hv0]
  · rw [if_false_eq hu0]
    by_cases hv0 : v = 0
    · subst hv0
      rw [if_true_eq rfl, Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hu]
    · rw [if_false_eq hv0]
      by_cases hlt : u + v < n
      · rw [Nat.mod_eq_of_lt hlt,
            show n - u + (n - v) = (n - (u + v)) + n by omega,
            Nat.add_mod_right]
      · by_cases heq : u + v = n
        · rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
              show n - u + (n - v) = n by omega, Nat.mod_self]
        · have hge : n ≤ u + v := by omega
          have hsub : u + v - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub,
              show n - u + (n - v) = n - (u + v - n) by omega]

/-- **Negation Invariance Theorem (`u ↦ -u mod n`)**:
    If `Cay+(Z_n, S)` has a 4-regular subgraph, then so does `Cay+(Z_n, (-S) mod n)`. -/
theorem HasFourRegularWitness_negate {n : Nat} {S : List Nat}
    (hw : HasFourRegularWitness n S) :
    HasFourRegularWitness n (S.map (fun s => (n - s) % n)) := by
  rcases hw with ⟨P, H, ⟨u0, hu0⟩, hPlt, hHsub, hsym, hdeg⟩
  let P' : Nat → Prop := fun w => w < n ∧ P (negMod n w)
  let H' : Nat → Nat → Prop := fun w1 w2 =>
    w1 < n ∧ w2 < n ∧ H (negMod n w1) (negMod n w2)
  refine ⟨P', H', ?_, (fun _ hw' => hw'.1), ?_, ?_, ?_⟩
  · exact ⟨negMod n u0, negMod_lt (hPlt u0 hu0), by rw [negMod_invol (hPlt u0 hu0)]; exact hu0⟩
  · intro w1 w2 ⟨hw1, hw2, h12⟩
    rcases hHsub _ _ h12 with ⟨hp1, hp2, hu1, hu2, hne, hmem⟩
    refine ⟨⟨hw1, hp1⟩, ⟨hw2, hp2⟩, hw1, hw2, ?_, ?_⟩
    · intro heq; apply hne; rw [heq]
    · have hsum : (w1 + w2) % n = (n - (negMod n w1 + negMod n w2) % n) % n := by
        have h := negMod_add_mod hu1 hu2
        rwa [negMod_invol hw1, negMod_invol hw2] at h
      rw [hsum]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro w1 w2 ⟨hw1, hw2, h12⟩
    exact ⟨hw2, hw1, hsym _ _ h12⟩
  · intro w ⟨hw_lt, hp⟩
    rcases hdeg (negMod n w) hp with
      ⟨v1, v2, v3, v4, d12, d13, d14, d23, d24, d34, h1, h2, h3, h4, honly⟩
    have hv1 : v1 < n := hPlt v1 (hHsub _ _ h1).2.1
    have hv2 : v2 < n := hPlt v2 (hHsub _ _ h2).2.1
    have hv3 : v3 < n := hPlt v3 (hHsub _ _ h3).2.1
    have hv4 : v4 < n := hPlt v4 (hHsub _ _ h4).2.1
    have inj : ∀ x y, x < n → y < n → negMod n x = negMod n y → x = y := by
      intro x y hx hy heq
      have hcon := congrArg (negMod n) heq
      rwa [negMod_invol hx, negMod_invol hy] at hcon
    refine ⟨negMod n v1, negMod n v2, negMod n v3, negMod n v4,
      fun h => d12 (inj _ _ hv1 hv2 h),
      fun h => d13 (inj _ _ hv1 hv3 h),
      fun h => d14 (inj _ _ hv1 hv4 h),
      fun h => d23 (inj _ _ hv2 hv3 h),
      fun h => d24 (inj _ _ hv2 hv4 h),
      fun h => d34 (inj _ _ hv3 hv4 h),
      ⟨hw_lt, negMod_lt hv1, by rw [negMod_invol hv1]; exact h1⟩,
      ⟨hw_lt, negMod_lt hv2, by rw [negMod_invol hv2]; exact h2⟩,
      ⟨hw_lt, negMod_lt hv3, by rw [negMod_invol hv3]; exact h3⟩,
      ⟨hw_lt, negMod_lt hv4, by rw [negMod_invol hv4]; exact h4⟩, ?_⟩
    intro z ⟨_, hz, hwz⟩
    rcases honly (negMod n z) hwz with h | h | h | h
    · left; have hc := congrArg (negMod n) h; rwa [negMod_invol hz] at hc
    · right; left; have hc := congrArg (negMod n) h; rwa [negMod_invol hz] at hc
    · right; right; left; have hc := congrArg (negMod n) h; rwa [negMod_invol hz] at hc
    · right; right; right; have hc := congrArg (negMod n) h; rwa [negMod_invol hz] at hc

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
  · intro x ⟨_, hPx⟩
    have := hPlt (x / 2) hPx; omega
  · intro x y ⟨hxo, hyo, hHxy⟩
    rcases hHsub (x / 2) (y / 2) hHxy with ⟨hPx, hPy, hxlt, hylt, _, hmem⟩
    refine ⟨⟨hxo, hPx⟩, ⟨hyo, hPy⟩, by omega, by omega, by omega, ?_⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨t, htT, ht_eq⟩
    have ht_lt : t < m := hTlt t htT
    rw [show x + y = 2 * (x / 2 + y / 2 + 1) by omega, Nat.mul_mod_mul_left]
    have ht_eq' : (x / 2 + y / 2) % m = (t + m - 1) % m := ht_eq.symm
    have hsum_mod : (x / 2 + y / 2 + 1) % m = t := by
      by_cases ht0 : t = 0
      · subst ht0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
            add_mod_eq_iff m (x / 2) (y / 2) (m - 1) hxlt hylt (by omega)] at ht_eq'
        rcases ht_eq' with h1 | h2
        · rw [show x / 2 + y / 2 + 1 = m by omega, Nat.mod_self]
        · rw [show x / 2 + y / 2 + 1 = 2 * m by omega, Nat.mul_mod_left]
      · have hm1 : (t + m - 1) % m = t - 1 := by
          rw [show t + m - 1 = (t - 1) + m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, add_mod_eq_iff m (x / 2) (y / 2) (t - 1) hxlt hylt (by omega)] at ht_eq'
        rcases ht_eq' with h1 | h2
        · rw [show x / 2 + y / 2 + 1 = t by omega, Nat.mod_eq_of_lt ht_lt]
        · rw [show x / 2 + y / 2 + 1 = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
    rw [hsum_mod]
    exact List.mem_map.mpr ⟨_, htT, rfl⟩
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
    · refine ⟨hu, modMate_lt n s1 u hu h1, hne.symm, ?_⟩; rw [modMate_sum n s1 u hu h1]; simp
    · refine ⟨hu, modMate_lt n s2 u hu h2, hne.symm, ?_⟩; rw [modMate_sum n s2 u hu h2]; simp
    · refine ⟨hu, modMate_lt n s3 u hu h3, hne.symm, ?_⟩; rw [modMate_sum n s3 u hu h3]; simp
    · refine ⟨hu, modMate_lt n s4 u hu h4, hne.symm, ?_⟩; rw [modMate_sum n s4 u hu h4]; simp
    · refine ⟨hu, modMate_lt n s5 u hu h5, hne.symm, ?_⟩; rw [modMate_sum n s5 u hu h5]; simp

/-- **Lemma A Sufficiency (`hasFourRegularWitness_of_valid_b_support`)**:
    Any valid `B`-support (`IsValidBSupport n [s1..s5] B`) yields a 4-regular subgraph witness. -/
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
      have hnH_self : ¬ H u u := fun hh => hh.2.2.1.2.2.1 rfl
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

/-- **Reusable `D_5` Involutive-Mate Bridge (`four_regular_of_d5_involutive_mate`)**:
    For ANY `n` (even or odd!) and ANY 5 pairwise distinct generators `s1..s5 < n`,
    a fixed-point-free involution `d5Mate` on `D_5 = isDeg5Vertex n [s1..s5]` choosing valid
    generator sums automatically yields `HasFourRegularWitness n [s1..s5]` (with `B = ∅` in Lemma A). -/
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

noncomputable def mateThreeLayers
    (n s0 g1 g2 g3 : Nat) (P1 P2 P3 : Nat → Prop) (u : Nat) : Nat :=
  @ite Nat (P1 u) (Classical.propDecidable _) (modMate n g1 u)
    (@ite Nat (P2 u) (Classical.propDecidable _) (modMate n g2 u)
      (@ite Nat (P3 u) (Classical.propDecidable _) (modMate n g3 u) (modMate n s0 u)))

/-- **Reusable 3-Layer `A(B)` Perfect-Matching Builder for Lemma A (`b_support_of_active_base_and_three_layers`)**:
    Given base generator `s0 ∈ S` and three pairwise disjoint subsets `P1, P2, P3 ⊆ activeDeg5 n S B`
    closed & fixed-point-free under `modMate n g1`, `modMate n g2`, `modMate n g3` respectively,
    such that `P1 ∪ P2 ∪ P3` absorbs all `modMate n s0` defects on `activeDeg5 n S B` and is
    otherwise closed under `modMate n s0`, `IsValidBSupport n S B` holds immediately. -/
theorem b_support_of_active_base_and_three_layers
    (n : Nat) (S : List Nat) (B : Nat → Prop)
    (hB_lt : ∀ u, B u → u < n)
    (hNonempty : ∃ u0, u0 < n ∧ ¬ B u0)
    (hd4_noB : ∀ u, isSelfLoopVertex n S u → ¬ B u → ∀ v, B v → ¬ CayleyPlusAdj n S u v)
    (hd5_le1B : ∀ u, isDeg5Vertex n S u → ¬ B u →
      ∀ v1 v2, B v1 → B v2 → CayleyPlusAdj n S u v1 → CayleyPlusAdj n S u v2 → v1 = v2)
    (hS_lt : ∀ s ∈ S, s < n)
    (s0 g1 g2 g3 : Nat)
    (hs0 : s0 ∈ S) (hg1 : g1 ∈ S) (hg2 : g2 ∈ S) (hg3 : g3 ∈ S)
    (P1 P2 P3 : Nat → Prop)
    (hDisj12 : ∀ u, P1 u → ¬ P2 u)
    (hDisj13 : ∀ u, P1 u → ¬ P3 u)
    (hDisj23 : ∀ u, P2 u → ¬ P3 u)
    (hP1Sub : ∀ u, P1 u → activeDeg5 n S B u)
    (hP2Sub : ∀ u, P2 u → activeDeg5 n S B u)
    (hP3Sub : ∀ u, P3 u → activeDeg5 n S B u)
    (hP1Closed : ∀ u, P1 u → P1 (modMate n g1 u))
    (hP2Closed : ∀ u, P2 u → P2 (modMate n g2 u))
    (hP3Closed : ∀ u, P3 u → P3 (modMate n g3 u))
    (hP1Ne : ∀ u, P1 u → modMate n g1 u ≠ u)
    (hP2Ne : ∀ u, P2 u → modMate n g2 u ≠ u)
    (hP3Ne : ∀ u, P3 u → modMate n g3 u ≠ u)
    (hS0Ne : ∀ u, activeDeg5 n S B u → ¬ P1 u → ¬ P2 u → ¬ P3 u → modMate n s0 u ≠ u)
    (hDefectIn : ∀ u, activeDeg5 n S B u → ¬ activeDeg5 n S B (modMate n s0 u) →
      P1 u ∨ P2 u ∨ P3 u)
    (hS0Closed : ∀ u, P1 u ∨ P2 u ∨ P3 u →
      ¬ activeDeg5 n S B (modMate n s0 u) ∨
      P1 (modMate n s0 u) ∨ P2 (modMate n s0 u) ∨ P3 (modMate n s0 u)) :
    IsValidBSupport n S B := by
  have hs0Lt : s0 < n := hS_lt s0 hs0
  have hg1Lt : g1 < n := hS_lt g1 hg1
  have hg2Lt : g2 < n := hS_lt g2 hg2
  have hg3Lt : g3 < n := hS_lt g3 hg3
  refine ⟨hB_lt, hNonempty, hd4_noB, hd5_le1B, ?_⟩
  let fn := mateThreeLayers n s0 g1 g2 g3 P1 P2 P3
  let M : Nat → Nat → Prop := fun u v => activeDeg5 n S B u ∧ v = fn u
  have hfn_props : ∀ u, activeDeg5 n S B u →
      activeDeg5 n S B (fn u) ∧ fn (fn u) = u ∧ fn u ≠ u ∧ ((u + fn u) % n) ∈ S := by
    intro u hact
    have hu : u < n := hact.1.1
    by_cases h1 : P1 u
    · have hv1 := hP1Closed u h1
      have hfn_u : fn u = modMate n g1 u := by
        dsimp [fn, mateThreeLayers]; exact classical_ite_true _ h1 _ _
      have hfn_v : fn (modMate n g1 u) = modMate n g1 (modMate n g1 u) := by
        dsimp [fn, mateThreeLayers]; exact classical_ite_true _ hv1 _ _
      rw [hfn_u]
      refine ⟨hP1Sub _ hv1, ?_, hP1Ne u h1, ?_⟩
      · rw [hfn_v]; exact modMate_invol n g1 u hu hg1Lt
      · rw [modMate_sum n g1 u hu hg1Lt]; exact hg1
    · by_cases h2 : P2 u
      · have hv2 := hP2Closed u h2
        have hn1v : ¬ P1 (modMate n g2 u) := fun c => hDisj12 _ c hv2
        have hfn_u : fn u = modMate n g2 u := by
          dsimp [fn, mateThreeLayers]
          rw [classical_ite_false _ h1, classical_ite_true _ h2]
        have hfn_v : fn (modMate n g2 u) = modMate n g2 (modMate n g2 u) := by
          dsimp [fn, mateThreeLayers]
          rw [classical_ite_false _ hn1v, classical_ite_true _ hv2]
        rw [hfn_u]
        refine ⟨hP2Sub _ hv2, ?_, hP2Ne u h2, ?_⟩
        · rw [hfn_v]; exact modMate_invol n g2 u hu hg2Lt
        · rw [modMate_sum n g2 u hu hg2Lt]; exact hg2
      · by_cases h3 : P3 u
        · have hv3 := hP3Closed u h3
          have hn1v : ¬ P1 (modMate n g3 u) := fun c => hDisj13 _ c hv3
          have hn2v : ¬ P2 (modMate n g3 u) := fun c => hDisj23 _ c hv3
          have hfn_u : fn u = modMate n g3 u := by
            dsimp [fn, mateThreeLayers]
            rw [classical_ite_false _ h1, classical_ite_false _ h2, classical_ite_true _ h3]
          have hfn_v : fn (modMate n g3 u) = modMate n g3 (modMate n g3 u) := by
            dsimp [fn, mateThreeLayers]
            rw [classical_ite_false _ hn1v, classical_ite_false _ hn2v, classical_ite_true _ hv3]
          rw [hfn_u]
          refine ⟨hP3Sub _ hv3, ?_, hP3Ne u h3, ?_⟩
          · rw [hfn_v]; exact modMate_invol n g3 u hu hg3Lt
          · rw [modMate_sum n g3 u hu hg3Lt]; exact hg3
        · have hfn_u : fn u = modMate n s0 u := by
            dsimp [fn, mateThreeLayers]
            rw [classical_ite_false _ h1, classical_ite_false _ h2, classical_ite_false _ h3]
          have hv_act : activeDeg5 n S B (modMate n s0 u) := by
            by_cases hva : activeDeg5 n S B (modMate n s0 u)
            · exact hva
            · rcases hDefectIn u hact hva with c1 | c2 | c3
              · exact False.elim (h1 c1)
              · exact False.elim (h2 c2)
              · exact False.elim (h3 c3)
          have hnot_union : ¬ (P1 (modMate n s0 u) ∨ P2 (modMate n s0 u) ∨ P3 (modMate n s0 u)) := by
            intro hun
            have hback := hS0Closed (modMate n s0 u) hun
            rw [modMate_invol n s0 u hu hs0Lt] at hback
            rcases hback with hna | c1 | c2 | c3
            · exact hna hact
            · exact h1 c1
            · exact h2 c2
            · exact h3 c3
          have hn1v : ¬ P1 (modMate n s0 u) := fun c => hnot_union (Or.inl c)
          have hn2v : ¬ P2 (modMate n s0 u) := fun c => hnot_union (Or.inr (Or.inl c))
          have hn3v : ¬ P3 (modMate n s0 u) := fun c => hnot_union (Or.inr (Or.inr c))
          have hfn_v : fn (modMate n s0 u) = modMate n s0 (modMate n s0 u) := by
            dsimp [fn, mateThreeLayers]
            rw [classical_ite_false _ hn1v, classical_ite_false _ hn2v, classical_ite_false _ hn3v]
          rw [hfn_u]
          refine ⟨hv_act, ?_, hS0Ne u hact h1 h2 h3, ?_⟩
          · rw [hfn_v]; exact modMate_invol n s0 u hu hs0Lt
          · rw [modMate_sum n s0 u hu hs0Lt]; exact hs0
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro u v ⟨hact, rfl⟩
    rcases hfn_props u hact with ⟨hv_act, _, hne, hsum⟩
    exact ⟨hact, hv_act, hact.1.1, hv_act.1.1, hne.symm, hsum⟩
  · rintro u v ⟨hact, rfl⟩
    rcases hfn_props u hact with ⟨hv_act, hinv, _, _⟩
    exact ⟨hv_act, hinv.symm⟩
  · intro u hact
    exact ⟨fn u, ⟨hact, rfl⟩, fun _ ⟨_, hw⟩ => hw⟩

/-- **Reusable 2-Layer `D_5` Spanning-Factor Bridge (`d5_involutive_mate_of_base_and_two_layers`)**:
    Abstracts the `mate4kV2Gt` schema (`M_{s0}` + two disjoint generator-closed sets `P1`, `P2`
    on `D_5`) into a single reusable theorem for all `4 | n` and `4k + 2` classes. -/
theorem d5_involutive_mate_of_base_and_two_layers
    (n s1 s2 s3 s4 s5 : Nat)
    (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4) (hd15 : s1 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (s0 g1 g2 : Nat)
    (hs0 : s0 ∈ [s1, s2, s3, s4, s5])
    (hg1 : g1 ∈ [s1, s2, s3, s4, s5])
    (hg2 : g2 ∈ [s1, s2, s3, s4, s5])
    (P1 P2 : Nat → Prop)
    (hDisj : ∀ u, P1 u → ¬ P2 u)
    (hP1Sub : ∀ u, P1 u → isDeg5Vertex n [s1, s2, s3, s4, s5] u)
    (hP2Sub : ∀ u, P2 u → isDeg5Vertex n [s1, s2, s3, s4, s5] u)
    (hP1Closed : ∀ u, P1 u → P1 (modMate n g1 u))
    (hP2Closed : ∀ u, P2 u → P2 (modMate n g2 u))
    (hP1Ne : ∀ u, P1 u → modMate n g1 u ≠ u)
    (hP2Ne : ∀ u, P2 u → modMate n g2 u ≠ u)
    (hS0Ne : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → ¬ P1 u → ¬ P2 u → modMate n s0 u ≠ u)
    (hDefectIn : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s1, s2, s3, s4, s5] (modMate n s0 u) → P1 u ∨ P2 u)
    (hS0Closed : ∀ u, P1 u ∨ P2 u →
      ¬ isDeg5Vertex n [s1, s2, s3, s4, s5] (modMate n s0 u) ∨
      P1 (modMate n s0 u) ∨ P2 (modMate n s0 u)) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] := by
  let S := [s1, s2, s3, s4, s5]
  let B : Nat → Prop := fun _ => False
  have hact_iff : ∀ u, activeDeg5 n S B u ↔ isDeg5Vertex n S u := by
    intro u; unfold activeDeg5
    exact ⟨fun h => h.1, fun h => ⟨h, id, fun _ hv => False.elim hv⟩⟩
  have hS_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  apply hasFourRegularWitness_of_valid_b_support n s1 s2 s3 s4 s5
    hs1 hs2 hs3 hs4 hs5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 B
  exact b_support_of_active_base_and_three_layers n S B
    (fun _ h => False.elim h) ⟨0, by omega, id⟩
    (fun _ _ _ _ hv => False.elim hv)
    (fun _ _ _ _ _ hv1 => False.elim hv1)
    hS_lt s0 g1 g2 g2 hs0 hg1 hg2 hg2 P1 P2 (fun _ => False)
    hDisj (fun _ _ h => h) (fun _ _ h => h)
    (fun u h => (hact_iff u).mpr (hP1Sub u h))
    (fun u h => (hact_iff u).mpr (hP2Sub u h))
    (fun _ h => False.elim h)
    hP1Closed hP2Closed (fun _ h => False.elim h)
    hP1Ne hP2Ne (fun _ h => False.elim h)
    (fun u ha h1 h2 _ => hS0Ne u ((hact_iff u).mp ha) h1 h2)
    (fun u ha hna => match hDefectIn u ((hact_iff u).mp ha) (fun h5 => hna ((hact_iff _).mpr h5)) with
      | Or.inl h1 => Or.inl h1
      | Or.inr h2 => Or.inr (Or.inl h2))
    (fun u hun => by
      have hun' : P1 u ∨ P2 u := by
        rcases hun with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim h3
      rcases hS0Closed u hun' with hnd | h1 | h2
      · exact Or.inl (fun ha => hnd ((hact_iff _).mp ha))
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2)))

/-- Single-layer specialization (`P2 = False`) of `d5_involutive_mate_of_base_and_two_layers`. -/
theorem d5_involutive_mate_of_base_and_one_layer
    (n s1 s2 s3 s4 s5 : Nat)
    (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) (hs4 : s4 < n) (hs5 : s5 < n)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4) (hd15 : s1 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5)
    (s0 g1 : Nat)
    (hs0 : s0 ∈ [s1, s2, s3, s4, s5])
    (hg1 : g1 ∈ [s1, s2, s3, s4, s5])
    (P1 : Nat → Prop)
    (hP1Sub : ∀ u, P1 u → isDeg5Vertex n [s1, s2, s3, s4, s5] u)
    (hP1Closed : ∀ u, P1 u → P1 (modMate n g1 u))
    (hP1Ne : ∀ u, P1 u → modMate n g1 u ≠ u)
    (hS0Ne : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u → ¬ P1 u → modMate n s0 u ≠ u)
    (hDefectIn : ∀ u, isDeg5Vertex n [s1, s2, s3, s4, s5] u →
      ¬ isDeg5Vertex n [s1, s2, s3, s4, s5] (modMate n s0 u) → P1 u)
    (hS0Closed : ∀ u, P1 u →
      ¬ isDeg5Vertex n [s1, s2, s3, s4, s5] (modMate n s0 u) ∨ P1 (modMate n s0 u)) :
    HasFourRegularWitness n [s1, s2, s3, s4, s5] :=
  d5_involutive_mate_of_base_and_two_layers n s1 s2 s3 s4 s5
    hs1 hs2 hs3 hs4 hs5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
    s0 g1 g1 hs0 hg1 hg1 P1 (fun _ => False)
    (fun _ _ h => h) hP1Sub (fun _ h => False.elim h) hP1Closed (fun _ h => False.elim h)
    hP1Ne (fun _ h => False.elim h)
    (fun u hu h1 _ => hS0Ne u hu h1)
    (fun u hu hnd => Or.inl (hDefectIn u hu hnd))
    (fun u hun => by
      rcases hun with h1 | h2
      · rcases hS0Closed u h1 with hnd | hp
        · exact Or.inl hnd
        · exact Or.inr (Or.inl hp)
      · exact False.elim h2)

theorem bezout_nat_both : ∀ (sum a b : Nat), a + b ≤ sum → 1 ≤ a → 1 ≤ b → Nat.gcd a b = 1 →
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

theorem gcd_div_left_right (d o : Nat) (hd : 1 ≤ d) :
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

theorem not_dvd_mul_of_coprime_lt (m K A : Nat)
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

/-- **Invertible Multiplier + Subgroup Dilation Lift (`unit_mul_subgroup_lift_has_four_regular`)**:
    Embeds a 4-regular witness on `Cay+(Z_{n0}, S0)` into `Cay+(Z_{g * n0}, S0.map (fun s => g * ((c * s) % n0)))`
    for any `g >= 1` and `c` coprime to `n0`. -/
theorem unit_mul_subgroup_lift_has_four_regular
    (g n0 c : Nat) (S0 : List Nat)
    (hg : 1 ≤ g) (hn0 : 1 ≤ n0) (hc : 1 ≤ c) (hcop : Nat.gcd c n0 = 1)
    (hw : HasFourRegularWitness n0 S0) :
    HasFourRegularWitness (g * n0) (S0.map (fun s => g * ((c * s) % n0))) := by
  rcases (bezout_nat_both (c + n0) c n0 (by omega) hc hn0 hcop).1 with ⟨inv_c, qv, hbez⟩
  let f : Nat → Nat := fun x => g * ((c * x) % n0)
  have hf_lt : ∀ x, f x < g * n0 := fun x =>
    Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by omega)) (by omega)
  have hmul_inv : ∀ x < n0, (inv_c * ((c * x) % n0)) % n0 = x := by
    intro x hx
    calc (inv_c * ((c * x) % n0)) % n0
      _ = (inv_c * (c * x)) % n0 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((inv_c * c) * x) % n0 := by rw [Nat.mul_assoc]
      _ = ((qv * n0 + 1) * x) % n0 := by rw [hbez]
      _ = (x + n0 * (qv * x)) % n0 := by
          rw [Nat.add_mul, Nat.one_mul]
          congr 1; ac_rfl
      _ = x % n0 := Nat.add_mul_mod_self_left x n0 (qv * x)
      _ = x := Nat.mod_eq_of_lt hx
  have hf_inj : ∀ x y, x < n0 → y < n0 → f x = f y → x = y := by
    intro x y hx hy heq
    have hmod_eq : (c * x) % n0 = (c * y) % n0 := Nat.mul_left_cancel (by omega : 0 < g) heq
    have hcon : (inv_c * ((c * x) % n0)) % n0 = (inv_c * ((c * y) % n0)) % n0 :=
      congrArg (fun z => (inv_c * z) % n0) hmod_eq
    rwa [hmul_inv x hx, hmul_inv y hy] at hcon
  rcases hw with ⟨P0, H0, ⟨u0, hu0⟩, hPlt, hHsub, hsym, hdeg⟩
  let P : Nat → Prop := fun u => ∃ x < n0, P0 x ∧ u = f x
  let H : Nat → Nat → Prop := fun u v =>
    ∃ x y, x < n0 ∧ y < n0 ∧ H0 x y ∧ u = f x ∧ v = f y
  refine ⟨P, H, ⟨f u0, u0, hPlt u0 hu0, hu0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨x, _, _, rfl⟩; exact hf_lt x
  · rintro u v ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    rcases hHsub x y hxy with ⟨hPx, hPy, _, _, hne_xy, hmem⟩
    refine ⟨⟨x, hx, hPx, rfl⟩, ⟨y, hy, hPy, rfl⟩, hf_lt x, hf_lt y,
      fun heq => hne_xy (hf_inj x y hx hy heq), ?_⟩
    have hsum : (f x + f y) % (g * n0) = g * ((c * ((x + y) % n0)) % n0) := by
      dsimp [f]
      rw [← Nat.mul_add, Nat.mul_mod_mul_left]
      congr 1
      calc ((c * x) % n0 + (c * y) % n0) % n0
        _ = (c * x + c * y) % n0 := by rw [← Nat.add_mod]
        _ = (c * (x + y)) % n0 := by rw [← Nat.mul_add]
        _ = (c * ((x + y) % n0)) % n0 := by rw [Nat.mul_mod c ((x + y) % n0), Nat.mod_mod, ← Nat.mul_mod]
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


-- ============================================================================
-- Module Section: Sec2a1
-- ============================================================================
/-! ### 2. Complete Closure of `4K2_M1_NON_COPRIME`, Universal `4K2_M1`, `4DIVN_S5_ODD0_ALL_EVEN`, and Shared `M2` / `ODD2` Bridges -/

private theorem sub_mod_eq_zero_of_mod_eq (A B N : Nat) (hle : B ≤ A) (hmod : A % N = B % N) :
    (A - B) % N = 0 := by
  have hA := (Nat.div_add_mod A N).symm
  have hB := (Nat.div_add_mod B N).symm
  have hmul : N * (A / N - B / N) = N * (A / N) - N * (B / N) :=
    Nat.mul_sub_left_distrib N (A / N) (B / N)
  have hdiff : A - B = N * (A / N - B / N) := by omega
  rw [hdiff, Nat.mul_mod_right]

private theorem neg_add_step_mod (n x step : Nat) (_hx0 : x ≠ 0) (hx : x < n) (hs : step < n) :
    ((n - x) + ((x + step) % n)) % n = step := by
  rw [Nat.add_mod_mod, show (n - x) + (x + step) = step + n by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hs

private theorem coprime_odd_two (c : Nat) (hc : c % 2 = 1) : Nat.Coprime c 2 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, hc]
  exact Nat.gcd_one_left 2

theorem two_mul_mod_two_mul_even (M u : Nat) (_hM : 1 ≤ M) (hu : u < 2 * M) :
    ((2 * u) % (2 * M)) % 2 = 0 := by
  by_cases hlt : u < M
  · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega
  · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega

theorem even_pair_three_odds_d4_iff
    (M r o1 o2 o3 u : Nat) (hM : 1 ≤ M) (_hr1 : 1 ≤ r) (hr2 : r < M)
    (ho1 : o1 % 2 = 1) (ho2 : o2 % 2 = 1) (ho3 : o3 % 2 = 1)
    (hu : u < 2 * M) :
    isSelfLoopVertex (2 * M) [0, 2 * r, o1, o2, o3] u ↔
      (u = 0 ∨ u = M ∨ u = r ∨ u = M + r) := by
  unfold isSelfLoopVertex
  have hev : ((2 * u) % (2 * M)) % 2 = 0 := two_mul_mod_two_mul_even M u hM hu
  constructor
  · rintro ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h2r | hc1 | hc2 | hc3
    · by_cases hlt : u < M
      · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega)
        omega
      · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < M
      · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega)
        omega
      · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · rw [hc1] at hev; omega
    · rw [hc2] at hev; omega
    · rw [hc3] at hev; omega
  · intro hcases
    refine ⟨hu, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
    · left; simp
    · left; exact Nat.mod_self (2 * M)
    · right; left; exact Nat.mod_eq_of_lt (by omega)
    · right; left
      rw [show 2 * (M + r) = 2 * r + 2 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)

theorem even_pair_three_odds_M0_defect_iff
    (M r o1 o2 o3 u : Nat) (_hM : 2 ≤ M) (hr1 : 1 ≤ r) (hr2 : r < M) (_hne : 2 * r ≠ M)
    (ho1 : o1 % 2 = 1) (ho2 : o2 % 2 = 1) (ho3 : o3 % 2 = 1)
    (hu5 : isDeg5Vertex (2 * M) [0, 2 * r, o1, o2, o3] u) :
    ¬ isDeg5Vertex (2 * M) [0, 2 * r, o1, o2, o3] (modMate (2 * M) 0 u) ↔
      (u = 2 * M - r ∨ u = M - r) := by
  have hu : u < 2 * M := hu5.1
  have hu_nd4 : ¬ (u = 0 ∨ u = M ∨ u = r ∨ u = M + r) := fun c =>
    hu5.2 ((even_pair_three_odds_d4_iff M r o1 o2 o3 u (by omega) hr1 hr2 ho1 ho2 ho3 hu).mpr c)
  have hu0 : u ≠ 0 := fun c => hu_nd4 (Or.inl c)
  have hmate_eq : modMate (2 * M) 0 u = 2 * M - u := by
    unfold modMate; rw [if_false_eq (by omega)]; simp
  have hmate_lt : modMate (2 * M) 0 u < 2 * M := by omega
  unfold isDeg5Vertex
  rw [even_pair_three_odds_d4_iff M r o1 o2 o3 (modMate (2 * M) 0 u) (by omega) hr1 hr2 ho1 ho2 ho3 hmate_lt]
  rw [hmate_eq]
  omega

def sandAlpha (n r o i : Nat) : Nat :=
  (o + r + 2 * i * r) % n

def sandBeta (n r o a j : Nat) : Nat :=
  ((j + 1) * o + r + 2 * a * r) % n

def inSandPo (n r o a t u : Nat) : Prop :=
  u = n - r ∨
  u = sandAlpha n r o 0 ∨
  (∃ j, 1 ≤ j ∧ j < t ∧ u = modMate n 0 (sandBeta n r o a (j - 1))) ∨
  (∃ j, 1 ≤ j ∧ j < t ∧ u = sandBeta n r o a j)

def inSandP2r (n r o a u : Nat) : Prop :=
  (∃ i, i < a ∧ u = modMate n 0 (sandAlpha n r o i)) ∨
  (∃ i, i < a ∧ u = sandAlpha n r o (i + 1))

private theorem mod_g_of_add_mul_g (g q x y : Nat) :
    ((x + g * y) % (2 * (g * q))) % g = x % g := by
  have hdvd : g ∣ 2 * (g * q) := ⟨2 * q, by ac_rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left]

private theorem modMate0_mod_g (g q u : Nat) (hg : 1 ≤ g)
    (hu : u < 2 * (g * q)) (hng : u % g ≠ 0) :
    (modMate (2 * (g * q)) 0 u) % g = g - u % g := by
  have hu0 : u ≠ 0 := by intro rfl; simp at hng
  have hm_eq : modMate (2 * (g * q)) 0 u = 2 * (g * q) - u := by
    unfold modMate; rw [if_false_eq (by omega)]; simp
  rw [hm_eq]
  have hdiv : u = g * (u / g) + u % g := (Nat.div_add_mod u g).symm
  have hlt_rem : u % g < g := Nat.mod_lt u (by omega)
  have hdiv_lt : u / g < 2 * q := by
    by_cases hc : u / g < 2 * q
    · exact hc
    · exfalso
      have := Nat.mul_le_mul_left g (by omega : 2 * q ≤ u / g)
      have : 2 * (g * q) = g * (2 * q) := by ac_rfl
      omega
  have hrew : 2 * (g * q) - u = (g - u % g) + g * (2 * q - 1 - u / g) := by
    have h1 : 2 * (g * q) = g * (2 * q - 1 - u / g) + g * (u / g) + g := by
      calc 2 * (g * q) = g * (2 * q) := by ac_rfl
        _ = g * ((2 * q - 1 - u / g) + (u / g) + 1) := by congr 1; omega
        _ = g * (2 * q - 1 - u / g) + g * (u / g) + g := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [hrew, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Unified Sandwiched 2-Layer `D_5` Closure (`even_pair_three_odds_odd_quotient_not_dvd_has_four_regular`)**:
    Simultaneously closes `4K2_M1_NON_COPRIME` Subcase 1 (`M = 2k+1`, `g >= 3` odd, `o1 % g != 0`)
    and `4DIVN_S5_ODD3` `v_2(r) > v_2(k)` (`M = 2k`, `g = 2d >= 2` even, `q >= 3` odd, `o1 % g != 0`)
    using `d5_involutive_mate_of_base_and_two_layers`. -/
theorem even_pair_three_odds_odd_quotient_not_dvd_has_four_regular
    (g q rho o1 o2 o3 : Nat)
    (hg : 2 ≤ g) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hrho1 : 1 ≤ rho) (hrho2 : rho < q) (hcop_rq : Nat.gcd rho q = 1)
    (ho1_lt : o1 < 2 * (g * q)) (ho2_lt : o2 < 2 * (g * q)) (ho3_lt : o3 < 2 * (g * q))
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3)
    (hnot_dvd : o1 % g ≠ 0) :
    HasFourRegularWitness (2 * (g * q)) [0, 2 * (g * rho), o1, o2, o3] := by
  let M := g * q
  let n := 2 * M
  let r := g * rho
  have hM_ge : 6 ≤ M := by have := Nat.mul_le_mul hg hq; omega
  have hr_ge : 2 ≤ r := by have := Nat.mul_le_mul_left g hrho1; omega
  have hr_lt : r < M := Nat.mul_lt_mul_of_pos_left hrho2 (by omega)
  have h2r_ne_M : 2 * r ≠ M := by
    intro heq
    have h1 : g * (2 * rho) = g * q := by
      calc g * (2 * rho) = 2 * (g * rho) := by ac_rfl
        _ = g * q := heq
    have h2 : 2 * rho = q := Nat.mul_left_cancel (by omega : 0 < g) h1
    omega
  rcases gcd_div_left_right g o1 (by omega) with ⟨hg0_pos, _, _, hg_eq, ho1_eq, hcop_to'⟩
  generalize hg0_def : Nat.gcd g o1 = g0 at hg0_pos hg_eq ho1_eq hcop_to'
  generalize ht_def : g / g0 = t at hg_eq hcop_to'
  generalize ho'_def : o1 / g0 = o' at ho1_eq hcop_to'
  have ht_ge2 : 2 ≤ t := by
    by_cases ht2 : 2 ≤ t
    · exact ht2
    · exfalso
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with ht0 | ht1
      · rw [ht0, Nat.mul_zero] at hg_eq; omega
      · rw [ht1, Nat.mul_one] at hg_eq
        rw [← hg_eq] at ho1_eq
        have : o1 % g = 0 := by rw [ho1_eq, Nat.mul_mod_right]
        exact hnot_dvd this
  have ho'_odd : o' % 2 = 1 := by
    by_cases he : o' % 2 = 0
    · have : (g0 * o') % 2 = 0 := by rw [Nat.mul_mod, he, Nat.mul_zero]
      rw [← ho1_eq] at this; omega
    · omega
  have hord_g : ∀ m, 1 ≤ m → m < t → (m * o1) % g ≠ 0 := by
    intro m hm1 hm2 hmod0
    have hdvd : g ∣ m * o1 := Nat.dvd_of_mod_eq_zero hmod0
    rw [hg_eq, ho1_eq, show m * (g0 * o') = g0 * (m * o') by ac_rfl] at hdvd
    rcases hdvd with ⟨c, hc⟩
    have hc' : m * o' = t * c := by
      apply Nat.mul_left_cancel (by omega : 0 < g0)
      rw [hc]; ac_rfl
    exact not_dvd_mul_of_coprime_lt m t o' hcop_to' hm1 hm2 ⟨c, hc'⟩
  have hto1_mod_g : (t * o1) % g = 0 := by
    have : t * o1 = g * o' := by
      calc t * o1 = t * (g0 * o') := by rw [ho1_eq]
        _ = (g0 * t) * o' := by ac_rfl
        _ = g * o' := by rw [← hg_eq]
    rw [this, Nat.mul_mod_right]
  have h2mr_ne0 : ∀ m, 1 ≤ m → m < q → (2 * m * r) % n ≠ 0 := by
    intro m hm1 hm2 h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
    have hc1 : (2 * g) * (m * rho) = (2 * g) * (q * c) := by
      calc (2 * g) * (m * rho) = 2 * m * (g * rho) := by ac_rfl
        _ = (2 * (g * q)) * c := hc
        _ = (2 * g) * (q * c) := by ac_rfl
    have hc2 : m * rho = q * c := Nat.mul_left_cancel (by omega : 0 < 2 * g) hc1
    have hcop_qr : Nat.gcd q rho = 1 := by rw [Nat.gcd_comm]; exact hcop_rq
    exact not_dvd_mul_of_coprime_lt m q rho hcop_qr hm1 hm2 ⟨c, hc2⟩
  have hM_plus_2kr_ne0 : ∀ k, (M + 2 * k * r) % n ≠ 0 := by
    intro k h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
    have hc1 : g * (q + 2 * k * rho) = g * (2 * q * c) := by
      calc g * (q + 2 * k * rho) = g * q + 2 * k * (g * rho) := by
            rw [Nat.mul_add]; congr 1; ac_rfl
        _ = (2 * (g * q)) * c := hc
        _ = g * (2 * q * c) := by ac_rfl
    have hc2 : q + 2 * k * rho = 2 * q * c := Nat.mul_left_cancel (by omega : 0 < g) hc1
    have hpar : (q + 2 * k * rho) % 2 = (2 * q * c) % 2 := congrArg (· % 2) hc2
    have hl : (q + 2 * k * rho) % 2 = 1 := by
      rw [Nat.add_mod, show 2 * k * rho = 2 * (k * rho) by ac_rfl, Nat.mul_mod_right, hq_odd]
    have hr0 : (2 * q * c) % 2 = 0 := by
      rw [show 2 * q * c = 2 * (q * c) by ac_rfl, Nat.mul_mod_right]
    omega
  let mo := o' / 2
  let mq := q / 2
  have ho'_split : o' = 2 * mo + 1 := by dsimp [mo]; omega
  have hq_split : q = 2 * mq + 1 := by dsimp [mq]; omega
  let rem := (mo + rho) % q
  rcases exists_step_a_mod_q rho q (mq + q - rem) (by omega) hrho1 hcop_rq with ⟨a, ha_lt, ha_mod⟩
  have hbeta_end : sandBeta n r o1 a (t - 1) = M - r := by
    unfold sandBeta
    rw [show t - 1 + 1 = t by omega]
    have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
    have hmod_q : (mo + rho + a * rho) % q = mq := by
      calc (mo + rho + a * rho) % q
        _ = (rem + (a * rho) % q) % q := by rw [Nat.add_mod (mo + rho) (a * rho) q]
        _ = (rem + (mq + q - rem) % q) % q := by rw [ha_mod]
        _ = (rem % q + (mq + q - rem) % q) % q := by rw [Nat.mod_eq_of_lt hrem_lt]
        _ = (rem + (mq + q - rem)) % q := by rw [← Nat.add_mod]
        _ = (mq + q) % q := by congr 1; omega
        _ = mq := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hdiv_q : mo + rho + a * rho = q * ((mo + rho + a * rho) / q) + mq := by
      have := (Nat.div_add_mod (mo + rho + a * rho) q).symm
      rw [hmod_q] at this; exact this
    generalize hc_q : (mo + rho + a * rho) / q = cq at hdiv_q
    have hto1 : t * o1 = (2 * g) * mo + g := by
      calc t * o1 = t * (g0 * (2 * mo + 1)) := by rw [ho1_eq, ho'_split]
        _ = (g0 * t) * (2 * mo + 1) := by ac_rfl
        _ = g * (2 * mo + 1) := by rw [← hg_eq]
        _ = (2 * g) * mo + g := by rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
    have h1 : (t * o1 + r + 2 * a * r) + r = M + n * cq := by
      calc (t * o1 + r + 2 * a * r) + r
        _ = (2 * g) * mo + (2 * g) * rho + (2 * g) * (a * rho) + g := by
            dsimp [r]; rw [hto1]
            have h2gr : g * rho + g * rho = (2 * g) * rho := by rw [← Nat.two_mul]; ac_rfl
            have h2gar : 2 * a * (g * rho) = (2 * g) * (a * rho) := by ac_rfl
            omega
        _ = (2 * g) * (mo + rho + a * rho) + g := by rw [Nat.mul_add, Nat.mul_add]
        _ = (2 * g) * (q * cq + mq) + g := by rw [hdiv_q]
        _ = (2 * g) * (q * cq) + ((2 * g) * mq + g) := by rw [Nat.mul_add]; ac_rfl
        _ = n * cq + M := by
            dsimp [n, M]
            have h2gcq : (2 * g) * (q * cq) = (2 * (g * q)) * cq := by ac_rfl
            have h2mq : (2 * g) * mq + g = g * q := by
              calc (2 * g) * mq + g = g * (2 * mq + 1) := by rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
                _ = g * q := by rw [← hq_split]
            rw [h2gcq, h2mq]
        _ = M + n * cq := Nat.add_comm _ _
    have htotal : t * o1 + r + 2 * a * r = (M - r) + n * cq := by omega
    rw [htotal, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have halpha_mod_g : ∀ i, (sandAlpha n r o1 i) % g = o1 % g := by
    intro i; unfold sandAlpha
    have hrew : o1 + r + 2 * i * r = o1 + g * (rho + 2 * i * rho) := by
      dsimp [r]; rw [Nat.mul_add]; have : 2 * i * (g * rho) = g * (2 * i * rho) := by ac_rfl
      omega
    rw [hrew]; exact mod_g_of_add_mul_g g q o1 _
  have hbeta_mod_g : ∀ j, (sandBeta n r o1 a j) % g = ((j + 1) * o1) % g := by
    intro j; unfold sandBeta
    have hrew : (j + 1) * o1 + r + 2 * a * r = (j + 1) * o1 + g * (rho + 2 * a * rho) := by
      dsimp [r]; rw [Nat.mul_add]; have : 2 * a * (g * rho) = g * (2 * a * rho) := by ac_rfl
      omega
    rw [hrew]; exact mod_g_of_add_mul_g g q ((j + 1) * o1) _
  have halpha_lt : ∀ i, sandAlpha n r o1 i < n := fun _ => Nat.mod_lt _ (by omega)
  have hbeta_lt : ∀ j, sandBeta n r o1 a j < n := fun _ => Nat.mod_lt _ (by omega)
  let S := [0, 2 * r, o1, o2, o3]
  have hd5_of_mod_g_ne0 : ∀ u < n, u % g ≠ 0 → isDeg5Vertex n S u := by
    intro u hu hng
    refine ⟨hu, fun hd4 => ?_⟩
    rcases (even_pair_three_odds_d4_iff M r o1 o2 o3 u (by omega) (by omega) hr_lt ho1_odd ho2_odd ho3_odd hu).mp hd4
      with rfl | huM | hur | huMr
    · simp at hng
    · rw [huM] at hng; dsimp [M] at hng; rw [Nat.mul_mod_right] at hng; exact hng rfl
    · rw [hur] at hng; dsimp [r] at hng; rw [Nat.mul_mod_right] at hng; exact hng rfl
    · rw [huMr] at hng; dsimp [M, r] at hng; rw [← Nat.mul_add, Nat.mul_mod_right] at hng; exact hng rfl
  let P1 := inSandPo n r o1 a t
  let P2 := inSandP2r n r o1 a
  have h2r_ne_o : ∀ o, o % 2 = 1 → 2 * r ≠ o := by intro o ho h; omega
  apply d5_involutive_mate_of_base_and_two_layers n 0 (2 * r) o1 o2 o3
    (by omega) (by omega) ho1_lt ho2_lt ho3_lt
    (by omega) (by omega) (by omega) (by omega)
    (h2r_ne_o o1 ho1_odd) (h2r_ne_o o2 ho2_odd) (h2r_ne_o o3 ho3_odd)
    hd12 hd13 hd23
    0 o1 (2 * r) (by simp) (by simp) (by simp) P1 P2
  -- 1. hDisj
  · intro u hp1 hp2
    rcases hp2 with ⟨i, hi, hu_p2⟩ | ⟨i, hi, hu_p2⟩
    · have hng_a : (sandAlpha n r o1 i) % g ≠ 0 := by rw [halpha_mod_g]; exact hnot_dvd
      rcases hp1 with hnr | ha0 | ⟨j, hj1, hj2, hmb⟩ | ⟨j, hj1, hj2, hb⟩
      · have hu_mod_g : u % g = g - o1 % g := by
          rw [hu_p2, modMate0_mod_g g q _ (by omega) (halpha_lt i) hng_a, halpha_mod_g]
        have : u % g = 0 := by
          rw [hnr, show n - r = g * (2 * q - rho) by dsimp [n, M, r]; rw [Nat.mul_sub_left_distrib]; congr 1; ac_rfl,
              Nat.mul_mod_right]
        have := Nat.mod_lt o1 (by omega : 0 < g); omega
      · have hsum0 : (sandAlpha n r o1 0 + sandAlpha n r o1 i) % n = 0 := by
          have := modMate_sum n 0 (sandAlpha n r o1 i) (halpha_lt i) (by omega)
          rw [← hu_p2, ha0, Nat.add_comm] at this; exact this
        have hsum_raw : (2 * o1 + 2 * r + 2 * i * r) % n = 0 := by
          unfold sandAlpha at hsum0
          rw [Nat.add_mod_mod, Nat.mod_add_mod] at hsum0
          have hrew : (o1 + r + 2 * 0 * r) + (o1 + r + 2 * i * r) = 2 * o1 + 2 * r + 2 * i * r := by omega
          rwa [hrew] at hsum0
        have h2o_g : (2 * o1) % g = 0 := by
          have h0 : ((2 * o1 + 2 * r + 2 * i * r) % n) % g = 0 := by rw [hsum_raw, Nat.zero_mod]
          have hrew : 2 * o1 + 2 * r + 2 * i * r = 2 * o1 + g * (2 * rho + 2 * i * rho) := by
            dsimp [r]; rw [Nat.mul_add]
            have h1 : 2 * (g * rho) = g * (2 * rho) := by ac_rfl
            have h2 : 2 * i * (g * rho) = g * (2 * i * rho) := by ac_rfl
            omega
          rw [hrew, mod_g_of_add_mul_g g q (2 * o1) _] at h0
          exact h0
        have ht_eq2 : t = 2 := by
          by_cases hgt : 2 < t
          · exact False.elim (hord_g 2 (by omega) hgt h2o_g)
          · omega
        have hbeta1 : (2 * o1 + r + 2 * a * r) % n = M - r := by
          have := hbeta_end; rw [ht_eq2] at this; simpa [sandBeta] using this
        have hcomb : (M + 2 * (i + q - a) * r) % n = 0 := by
          have h2qr : 2 * q * r = n * rho := by dsimp [n, M, r]; ac_rfl
          have hsplit : (2 * o1 + r + 2 * a * r) + (r + 2 * (i + q - a) * r) =
              (2 * o1 + 2 * r + 2 * i * r) + n * rho := by
            have hsub_mul : 2 * (i + q - a) * r = 2 * i * r + 2 * q * r - 2 * a * r := by
              rw [show 2 * (i + q - a) * r = (2 * r) * (i + q - a) by ac_rfl,
                  Nat.mul_sub_left_distrib, Nat.mul_add]
              have h1 : (2 * r) * i = 2 * i * r := by ac_rfl
              have h2 : (2 * r) * q = 2 * q * r := by ac_rfl
              have h3 : (2 * r) * a = 2 * a * r := by ac_rfl
              rw [h1, h2, h3]
            have hle_ar : 2 * a * r ≤ 2 * i * r + 2 * q * r := by
              have := Nat.mul_le_mul_right (2 * r) (by omega : a ≤ i + q)
              have h1 : (i + q) * (2 * r) = 2 * i * r + 2 * q * r := by rw [Nat.add_mul]; ac_rfl
              have h2 : a * (2 * r) = 2 * a * r := by ac_rfl
              omega
            omega
          calc (M + 2 * (i + q - a) * r) % n
            _ = ((M - r) + (r + 2 * (i + q - a) * r)) % n := by congr 1; omega
            _ = (((2 * o1 + r + 2 * a * r) % n) + (r + 2 * (i + q - a) * r)) % n := by rw [hbeta1]
            _ = ((2 * o1 + r + 2 * a * r) + (r + 2 * (i + q - a) * r)) % n := by rw [Nat.mod_add_mod]
            _ = ((2 * o1 + 2 * r + 2 * i * r) + n * rho) % n := by rw [hsplit]
            _ = (2 * o1 + 2 * r + 2 * i * r) % n := Nat.add_mul_mod_self_left _ n rho
            _ = 0 := hsum_raw
        exact hM_plus_2kr_ne0 (i + q - a) hcomb
      · have heq_ba : sandBeta n r o1 a (j - 1) = sandAlpha n r o1 i := by
          have hcon := congrArg (modMate n 0) (hmb.symm.trans hu_p2)
          rwa [modMate_invol n 0 _ (hbeta_lt _) (by omega),
               modMate_invol n 0 _ (halpha_lt _) (by omega)] at hcon
        have hbg : (j * o1) % g = o1 % g := by
          have hcon := congrArg (· % g) heq_ba
          rw [hbeta_mod_g, show j - 1 + 1 = j by omega, halpha_mod_g] at hcon
          exact hcon
        have hj_eq1 : j = 1 := by
          by_cases hjgt : 1 < j
          · exfalso
            have hle : o1 ≤ j * o1 := by
              have := Nat.mul_le_mul_right o1 hj1; simpa using this
            have hsub0 := sub_mod_eq_zero_of_mod_eq (j * o1) o1 g hle hbg
            rw [show j * o1 - o1 = (j - 1) * o1 by rw [Nat.sub_mul, Nat.one_mul]] at hsub0
            exact hord_g (j - 1) (by omega) (by omega) hsub0
          · omega
        subst hj_eq1
        unfold sandBeta sandAlpha at heq_ba
        simp only [Nat.sub_self, Nat.zero_add, Nat.one_mul] at heq_ba
        have hle_ia : 2 * i * r ≤ 2 * a * r :=
          Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 (by omega : i ≤ a))
        have hdiff0 := sub_mod_eq_zero_of_mod_eq (o1 + r + 2 * a * r) (o1 + r + 2 * i * r) n
          (by omega) heq_ba
        have hdiff_eq : (o1 + r + 2 * a * r) - (o1 + r + 2 * i * r) = 2 * (a - i) * r := by
          have : 2 * (a - i) * r = 2 * a * r - 2 * i * r := by
            rw [show 2 * (a - i) * r = (2 * r) * (a - i) by ac_rfl, Nat.mul_sub_left_distrib]
            have h1 : (2 * r) * a = 2 * a * r := by ac_rfl
            have h2 : (2 * r) * i = 2 * i * r := by ac_rfl
            rw [h1, h2]
          omega
        rw [hdiff_eq] at hdiff0
        exact h2mr_ne0 (a - i) (by omega) (by omega) hdiff0
      · have hsum0 : (sandBeta n r o1 a j + sandAlpha n r o1 i) % n = 0 := by
          have := modMate_sum n 0 (sandAlpha n r o1 i) (halpha_lt i) (by omega)
          rw [← hu_p2, hb, Nat.add_comm] at this; exact this
        have hsum_raw : ((j + 2) * o1 + 2 * r + 2 * (a + i) * r) % n = 0 := by
          unfold sandBeta sandAlpha at hsum0
          rw [Nat.add_mod_mod, Nat.mod_add_mod] at hsum0
          have hrew : ((j + 1) * o1 + r + 2 * a * r) + (o1 + r + 2 * i * r) =
              (j + 2) * o1 + 2 * r + 2 * (a + i) * r := by
            have h1 : (j + 2) * o1 = (j + 1) * o1 + o1 := by
              rw [show j + 2 = (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have h2 : 2 * (a + i) * r = 2 * a * r + 2 * i * r := by
              rw [show 2 * (a + i) * r = (2 * r) * (a + i) by ac_rfl, Nat.mul_add]; ac_rfl
            omega
          rwa [hrew] at hsum0
        have hj2_g : ((j + 2) * o1) % g = 0 := by
          have h0 : (((j + 2) * o1 + 2 * r + 2 * (a + i) * r) % n) % g = 0 := by
            rw [hsum_raw, Nat.zero_mod]
          have hrew : (j + 2) * o1 + 2 * r + 2 * (a + i) * r =
              (j + 2) * o1 + g * (2 * rho + 2 * (a + i) * rho) := by
            dsimp [r]
            calc (j + 2) * o1 + 2 * (g * rho) + 2 * (a + i) * (g * rho)
              _ = (j + 2) * o1 + (g * (2 * rho) + g * (2 * (a + i) * rho)) := by
                  rw [Nat.add_assoc]; congr 1; congr 1 <;> ac_rfl
              _ = (j + 2) * o1 + g * (2 * rho + 2 * (a + i) * rho) := by rw [← Nat.mul_add]
          rw [hrew, mod_g_of_add_mul_g g q ((j + 2) * o1) _] at h0
          exact h0
        have hj2_eq_t : j + 2 = t := by
          by_cases hlt : j + 2 < t
          · exact False.elim (hord_g (j + 2) (by omega) hlt hj2_g)
          · by_cases heq : j + 2 = t
            · exact heq
            · exfalso
              have : ((t + 1) * o1) % g = 0 := by rwa [show j + 2 = t + 1 by omega] at hj2_g
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hto1_mod_g, Nat.zero_add, Nat.mod_mod] at this
              exact hnot_dvd this
        have hbetat : (t * o1 + r + 2 * a * r) % n = M - r := by
          have := hbeta_end; unfold sandBeta at this
          rwa [show t - 1 + 1 = t by omega] at this
        have hcomb : (M + 2 * i * r) % n = 0 := by
          calc (M + 2 * i * r) % n
            _ = ((M - r) + (r + 2 * i * r)) % n := by congr 1; omega
            _ = (((t * o1 + r + 2 * a * r) % n) + (r + 2 * i * r)) % n := by rw [hbetat]
            _ = ((t * o1 + r + 2 * a * r) + (r + 2 * i * r)) % n := by rw [Nat.mod_add_mod]
            _ = ((j + 2) * o1 + 2 * r + 2 * (a + i) * r) % n := by
                rw [← hj2_eq_t]
                congr 1
                have : 2 * (a + i) * r = 2 * a * r + 2 * i * r := by
                  rw [show 2 * (a + i) * r = (2 * r) * (a + i) by ac_rfl, Nat.mul_add]; ac_rfl
                omega
            _ = 0 := hsum_raw
        exact hM_plus_2kr_ne0 i hcomb
    · rcases hp1 with hnr | ha0 | ⟨j, hj1, hj2, hmb⟩ | ⟨j, hj1, hj2, hb⟩
      · have : u % g = 0 := by
          rw [hnr, show n - r = g * (2 * q - rho) by dsimp [n, M, r]; rw [Nat.mul_sub_left_distrib]; congr 1; ac_rfl,
              Nat.mul_mod_right]
        rw [hu_p2, halpha_mod_g] at this
        exact hnot_dvd this
      · have heq : sandAlpha n r o1 (i + 1) = sandAlpha n r o1 0 := hu_p2.symm.trans ha0
        unfold sandAlpha at heq
        have hdiff0 := sub_mod_eq_zero_of_mod_eq (o1 + r + 2 * (i + 1) * r) (o1 + r + 2 * 0 * r) n
          (by omega) heq
        rw [show (o1 + r + 2 * (i + 1) * r) - (o1 + r + 2 * 0 * r) = 2 * (i + 1) * r by omega] at hdiff0
        exact h2mr_ne0 (i + 1) (by omega) (by omega) hdiff0
      · have hsum0 : (sandBeta n r o1 a (j - 1) + sandAlpha n r o1 (i + 1)) % n = 0 := by
          have := modMate_sum n 0 (sandBeta n r o1 a (j - 1)) (hbeta_lt _) (by omega)
          rwa [← hmb, hu_p2] at this
        have hsum_raw : ((j + 1) * o1 + 2 * r + 2 * (a + i + 1) * r) % n = 0 := by
          unfold sandBeta sandAlpha at hsum0
          rw [Nat.add_mod_mod, Nat.mod_add_mod, show j - 1 + 1 = j by omega] at hsum0
          have hrew : (j * o1 + r + 2 * a * r) + (o1 + r + 2 * (i + 1) * r) =
              (j + 1) * o1 + 2 * r + 2 * (a + i + 1) * r := by
            have h1 : (j + 1) * o1 = j * o1 + o1 := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : 2 * (a + i + 1) * r = 2 * a * r + 2 * (i + 1) * r := by
              rw [show 2 * (a + i + 1) * r = (2 * r) * (a + (i + 1)) by ac_rfl, Nat.mul_add]; ac_rfl
            omega
          rwa [hrew] at hsum0
        have hj1_g : ((j + 1) * o1) % g = 0 := by
          have h0 : (((j + 1) * o1 + 2 * r + 2 * (a + i + 1) * r) % n) % g = 0 := by
            rw [hsum_raw, Nat.zero_mod]
          have hrew : (j + 1) * o1 + 2 * r + 2 * (a + i + 1) * r =
              (j + 1) * o1 + g * (2 * rho + 2 * (a + i + 1) * rho) := by
            dsimp [r]
            calc (j + 1) * o1 + 2 * (g * rho) + 2 * (a + i + 1) * (g * rho)
              _ = (j + 1) * o1 + (g * (2 * rho) + g * (2 * (a + i + 1) * rho)) := by
                  rw [Nat.add_assoc]; congr 1; congr 1 <;> ac_rfl
              _ = (j + 1) * o1 + g * (2 * rho + 2 * (a + i + 1) * rho) := by rw [← Nat.mul_add]
          rw [hrew, mod_g_of_add_mul_g g q ((j + 1) * o1) _] at h0
          exact h0
        have hj1_eq_t : j + 1 = t := by
          by_cases hlt : j + 1 < t
          · exact False.elim (hord_g (j + 1) (by omega) hlt hj1_g)
          · omega
        have hbetat : (t * o1 + r + 2 * a * r) % n = M - r := by
          have := hbeta_end; unfold sandBeta at this
          rwa [show t - 1 + 1 = t by omega] at this
        have hcomb : (M + 2 * (i + 1) * r) % n = 0 := by
          calc (M + 2 * (i + 1) * r) % n
            _ = ((M - r) + (r + 2 * (i + 1) * r)) % n := by congr 1; omega
            _ = (((t * o1 + r + 2 * a * r) % n) + (r + 2 * (i + 1) * r)) % n := by rw [hbetat]
            _ = ((t * o1 + r + 2 * a * r) + (r + 2 * (i + 1) * r)) % n := by rw [Nat.mod_add_mod]
            _ = ((j + 1) * o1 + 2 * r + 2 * (a + i + 1) * r) % n := by
                rw [← hj1_eq_t]
                congr 1
                have : 2 * (a + i + 1) * r = 2 * a * r + 2 * (i + 1) * r := by
                  rw [show 2 * (a + i + 1) * r = (2 * r) * (a + (i + 1)) by ac_rfl, Nat.mul_add]; ac_rfl
                omega
            _ = 0 := hsum_raw
        exact hM_plus_2kr_ne0 (i + 1) hcomb
      · have hbg : ((j + 1) * o1) % g = o1 % g := by
          have hcon := congrArg (· % g) (hb.symm.trans hu_p2)
          rwa [hbeta_mod_g, halpha_mod_g] at hcon
        have hle : o1 ≤ (j + 1) * o1 := by
          have := Nat.mul_le_mul_right o1 (by omega : 1 ≤ j + 1); simpa using this
        have hsub0 := sub_mod_eq_zero_of_mod_eq ((j + 1) * o1) o1 g hle hbg
        rw [show (j + 1) * o1 - o1 = j * o1 by rw [Nat.add_mul, Nat.one_mul]; omega] at hsub0
        exact hord_g j hj1 hj2 hsub0
  -- 2. hP1Sub
  · intro u hp1
    rcases hp1 with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · refine ⟨by omega, fun hd4 => ?_⟩
      rcases (even_pair_three_odds_d4_iff M r o1 o2 o3 (n - r) (by omega) (by omega) hr_lt ho1_odd ho2_odd ho3_odd (by omega)).mp hd4
        with h | h | h | h <;> omega
    · exact hd5_of_mod_g_ne0 _ (halpha_lt 0) (by rw [halpha_mod_g]; exact hnot_dvd)
    · have hng : (sandBeta n r o1 a (j - 1)) % g ≠ 0 := by
        rw [hbeta_mod_g, show j - 1 + 1 = j by omega]; exact hord_g j hj1 hj2
      have hng_m : (modMate n 0 (sandBeta n r o1 a (j - 1))) % g ≠ 0 := by
        rw [modMate0_mod_g g q _ (by omega) (hbeta_lt _) hng]
        have := Nat.mod_lt (sandBeta n r o1 a (j - 1)) (by omega : 0 < g); omega
      exact hd5_of_mod_g_ne0 _ (modMate_lt n 0 _ (hbeta_lt _) (by omega)) hng_m
    · by_cases hlast : j = t - 1
      · subst hlast
        rw [hbeta_end]
        refine ⟨by omega, fun hd4 => ?_⟩
        rcases (even_pair_three_odds_d4_iff M r o1 o2 o3 (M - r) (by omega) (by omega) hr_lt ho1_odd ho2_odd ho3_odd (by omega)).mp hd4
          with h | h | h | h <;> omega
      · exact hd5_of_mod_g_ne0 _ (hbeta_lt j) (by rw [hbeta_mod_g]; exact hord_g (j + 1) (by omega) (by omega))
  -- 3. hP2Sub
  · intro u hp2
    rcases hp2 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · have hng : (sandAlpha n r o1 i) % g ≠ 0 := by rw [halpha_mod_g]; exact hnot_dvd
      have hng_m : (modMate n 0 (sandAlpha n r o1 i)) % g ≠ 0 := by
        rw [modMate0_mod_g g q _ (by omega) (halpha_lt i) hng]
        have := Nat.mod_lt (sandAlpha n r o1 i) (by omega : 0 < g); omega
      exact hd5_of_mod_g_ne0 _ (modMate_lt n 0 _ (halpha_lt i) (by omega)) hng_m
    · exact hd5_of_mod_g_ne0 _ (halpha_lt (i + 1)) (by rw [halpha_mod_g]; exact hnot_dvd)
  -- 4. hP1Closed
  · intro u hp1
    have hpair0 : ((n - r) + sandAlpha n r o1 0) % n = o1 := by
      unfold sandAlpha
      rw [Nat.add_mod_mod, show (n - r) + (o1 + r + 2 * 0 * r) = o1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ho1_lt]
    have hpairj : ∀ j, 1 ≤ j → j < t →
        (modMate n 0 (sandBeta n r o1 a (j - 1)) + sandBeta n r o1 a j) % n = o1 := by
      intro j hj1 hj2
      have hng : (sandBeta n r o1 a (j - 1)) % g ≠ 0 := by
        rw [hbeta_mod_g, show j - 1 + 1 = j by omega]; exact hord_g j hj1 hj2
      have hne0 : sandBeta n r o1 a (j - 1) ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hng; exact hng rfl
      have hlt_b := hbeta_lt (j - 1)
      have hm0 : modMate n 0 (sandBeta n r o1 a (j - 1)) = n - sandBeta n r o1 a (j - 1) := by
        unfold modMate; rw [if_false_eq (by omega)]; simp
      have hstep : (sandBeta n r o1 a (j - 1) + o1) % n = sandBeta n r o1 a j := by
        unfold sandBeta
        rw [Nat.mod_add_mod, show j - 1 + 1 = j by omega,
            show j * o1 + r + 2 * a * r + o1 = (j + 1) * o1 + r + 2 * a * r by
              rw [Nat.add_mul, Nat.one_mul]; omega]
      rw [hm0, ← hstep]
      exact neg_add_step_mod n _ o1 hne0 hlt_b ho1_lt
    rcases hp1 with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · have hm := (eq_modMate_iff n o1 (n - r) (sandAlpha n r o1 0) (by omega) (halpha_lt 0) ho1_lt).mp hpair0
      rw [← hm]; exact Or.inr (Or.inl rfl)
    · rw [Nat.add_comm] at hpair0
      have hm := (eq_modMate_iff n o1 (sandAlpha n r o1 0) (n - r) (halpha_lt 0) (by omega) ho1_lt).mp hpair0
      rw [← hm]; exact Or.inl rfl
    · have hp := hpairj j hj1 hj2
      have hm := (eq_modMate_iff n o1 _ _ (modMate_lt n 0 _ (hbeta_lt _) (by omega)) (hbeta_lt j) ho1_lt).mp hp
      rw [← hm]; exact Or.inr (Or.inr (Or.inr ⟨j, hj1, hj2, rfl⟩))
    · have hp := hpairj j hj1 hj2
      rw [Nat.add_comm] at hp
      have hm := (eq_modMate_iff n o1 _ _ (hbeta_lt j) (modMate_lt n 0 _ (hbeta_lt _) (by omega)) ho1_lt).mp hp
      rw [← hm]; exact Or.inr (Or.inr (Or.inl ⟨j, hj1, hj2, rfl⟩))
  -- 5. hP2Closed
  · intro u hp2
    have hpair_i : ∀ i < a, (modMate n 0 (sandAlpha n r o1 i) + sandAlpha n r o1 (i + 1)) % n = 2 * r := by
      intro i _
      have hng : (sandAlpha n r o1 i) % g ≠ 0 := by rw [halpha_mod_g]; exact hnot_dvd
      have hne0 : sandAlpha n r o1 i ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hng; exact hng rfl
      have hlt_a := halpha_lt i
      have hm0 : modMate n 0 (sandAlpha n r o1 i) = n - sandAlpha n r o1 i := by
        unfold modMate; rw [if_false_eq (by omega)]; simp
      have hstep : (sandAlpha n r o1 i + 2 * r) % n = sandAlpha n r o1 (i + 1) := by
        unfold sandAlpha
        rw [Nat.mod_add_mod]
        congr 1
        have : 2 * (i + 1) * r = 2 * i * r + 2 * r := by
          rw [show 2 * (i + 1) * r = (2 * r) * (i + 1) by ac_rfl, Nat.mul_add, Nat.mul_one]; ac_rfl
        omega
      rw [hm0, ← hstep]
      exact neg_add_step_mod n _ (2 * r) hne0 hlt_a (by omega)
    rcases hp2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have hp := hpair_i i hi
      have hm := (eq_modMate_iff n (2 * r) _ _ (modMate_lt n 0 _ (halpha_lt i) (by omega)) (halpha_lt _) (by omega)).mp hp
      rw [← hm]; exact Or.inr ⟨i, hi, rfl⟩
    · have hp := hpair_i i hi
      rw [Nat.add_comm] at hp
      have hm := (eq_modMate_iff n (2 * r) _ _ (halpha_lt _) (modMate_lt n 0 _ (halpha_lt i) (by omega)) (by omega)).mp hp
      rw [← hm]; exact Or.inl ⟨i, hi, rfl⟩
  -- 6. hP1Ne
  · intro u hp1 heq
    have hu_lt : u < n := by
      rcases hp1 with rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · omega
      · exact halpha_lt 0
      · exact modMate_lt n 0 _ (hbeta_lt _) (by omega)
      · exact hbeta_lt _
    have h2u := (modMate_eq_self_iff n o1 u hu_lt ho1_lt).mp heq
    have hev := two_mul_mod_two_mul_even M u (by omega) hu_lt
    rw [h2u] at hev; omega
  -- 7. hP2Ne
  · intro u hp2 heq
    have hu5 : isDeg5Vertex n S u := by
      rcases hp2 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · have hng : (sandAlpha n r o1 i) % g ≠ 0 := by rw [halpha_mod_g]; exact hnot_dvd
        have hng_m : (modMate n 0 (sandAlpha n r o1 i)) % g ≠ 0 := by
          rw [modMate0_mod_g g q _ (by omega) (halpha_lt i) hng]
          have := Nat.mod_lt (sandAlpha n r o1 i) (by omega : 0 < g); omega
        exact hd5_of_mod_g_ne0 _ (modMate_lt n 0 _ (halpha_lt i) (by omega)) hng_m
      · exact hd5_of_mod_g_ne0 _ (halpha_lt (i + 1)) (by rw [halpha_mod_g]; exact hnot_dvd)
    have h2u := (modMate_eq_self_iff n (2 * r) u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp [S]⟩
  -- 8. hS0Ne
  · intro u hu5 _ _ heq
    have h2u := (modMate_eq_self_iff n 0 u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  -- 9. hDefectIn
  · intro u hu5 hnd5
    rcases (even_pair_three_odds_M0_defect_iff M r o1 o2 o3 u (by omega) (by omega) hr_lt h2r_ne_M ho1_odd ho2_odd ho3_odd hu5).mp hnd5
      with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨t - 1, by omega, by omega, hbeta_end.symm⟩)))
  -- 10. hS0Closed
  · intro u hun
    have hba0 : sandBeta n r o1 a 0 = sandAlpha n r o1 a := by
      unfold sandBeta sandAlpha; simp
    rcases hun with hp1 | hp2
    · rcases hp1 with rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · left
        intro hd5
        have hmr : modMate n 0 (n - r) = r := by
          unfold modMate; rw [if_false_eq (by omega)]; omega
        rw [hmr] at hd5
        exact hd5.2 ((even_pair_three_odds_d4_iff M r o1 o2 o3 r (by omega) (by omega) hr_lt ho1_odd ho2_odd ho3_odd (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))))
      · by_cases ha0 : a = 0
        · subst ha0
          right; left
          refine Or.inr (Or.inr (Or.inl ⟨1, by omega, ht_ge2, ?_⟩))
          rw [Nat.sub_self, hba0]
        · right; right
          exact Or.inl ⟨0, by omega, rfl⟩
      · rw [modMate_invol n 0 _ (hbeta_lt _) (by omega)]
        by_cases hj_one : j = 1
        · subst hj_one
          simp only [Nat.sub_self, hba0]
          by_cases ha0 : a = 0
          · subst ha0; right; left; exact Or.inr (Or.inl rfl)
          · right; right; exact Or.inr ⟨a - 1, by omega, by rw [show a - 1 + 1 = a by omega]⟩
        · right; left
          exact Or.inr (Or.inr (Or.inr ⟨j - 1, by omega, by omega, rfl⟩))
      · by_cases hlast : j = t - 1
        · subst hlast
          rw [hbeta_end]
          left
          intro hd5
          have hmr : modMate n 0 (M - r) = M + r := by
            unfold modMate; rw [if_false_eq (by omega)]; omega
          rw [hmr] at hd5
          exact hd5.2 ((even_pair_three_odds_d4_iff M r o1 o2 o3 (M + r) (by omega) (by omega) hr_lt ho1_odd ho2_odd ho3_odd (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl))))
        · right; left
          exact Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by omega, by rw [show j + 1 - 1 = j by omega]⟩))
    · rcases hp2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [modMate_invol n 0 _ (halpha_lt i) (by omega)]
        by_cases hi0 : i = 0
        · subst hi0; right; left; exact Or.inr (Or.inl rfl)
        · right; right; exact Or.inr ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩
      · by_cases hilast : i + 1 = a
        · right; left
          refine Or.inr (Or.inr (Or.inl ⟨1, by omega, ht_ge2, ?_⟩))
          rw [Nat.sub_self, hba0, hilast]
        · right; right
          exact Or.inl ⟨i + 1, by omega, rfl⟩



-- ============================================================================
-- Module Section: Sec2a2
-- ============================================================================
private theorem mod4_2_normalized_one_good_odd_lt_q
    (q o1 o2 o3 alpha : Nat)
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (ho1_lt : o1 < 2 * q) (ho2_lt : o2 < 2 * q) (ho3_lt : o3 < 2 * q)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3)
    (halpha_mem : alpha ∈ [0, 2, o1, o2, o3])
    (halpha_odd : alpha % 2 = 1) (halpha_lt : alpha < q) :
    HasFourRegularWitness (2 * q) [0, 2, o1, o2, o3] := by
  let n := 2 * q
  let S := [0, 2, o1, o2, o3]
  let a := (q - 2 - alpha) / 2
  have ha_eq : alpha + 1 + 2 * a = q - 1 := by dsimp [a]; omega
  let P1 : Nat → Prop := fun u => u = 2 * q - 1 ∨ u = alpha + 1
  let P2 : Nat → Prop := fun u =>
    (∃ i < a, u = 2 * q - (alpha + 1 + 2 * i)) ∨
    (∃ i < a, u = alpha + 3 + 2 * i)
  have hd5_iff : ∀ u < n, isDeg5Vertex n S u ↔ (u ≠ 0 ∧ u ≠ q ∧ u ≠ 1 ∧ u ≠ q + 1) := by
    intro u hu
    unfold isDeg5Vertex
    rw [even_pair_three_odds_d4_iff q 1 o1 o2 o3 u (by omega) (by omega) (by omega) ho1_odd ho2_odd ho3_odd hu]
    omega
  apply d5_involutive_mate_of_base_and_two_layers n 0 2 o1 o2 o3
    (by omega) (by omega) ho1_lt ho2_lt ho3_lt
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd12 hd13 hd23
    0 alpha 2 (by simp) halpha_mem (by simp) P1 P2
  · intro u hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with ⟨i, hi, hu⟩ | ⟨i, hi, hu⟩ <;> omega
  · intro u hp1
    rcases hp1 with rfl | rfl <;> exact (hd5_iff _ (by omega)).mpr (by omega)
  · intro u hp2
    rcases hp2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact (hd5_iff _ (by omega)).mpr (by omega)
  · intro u hp1
    rcases hp1 with rfl | rfl
    · have : modMate n alpha (2 * q - 1) = alpha + 1 := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inr rfl
    · have : modMate n alpha (alpha + 1) = 2 * q - 1 := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inl rfl
  · intro u hp2
    rcases hp2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have : modMate n 2 (2 * q - (alpha + 1 + 2 * i)) = alpha + 3 + 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inr ⟨i, hi, rfl⟩
    · have : modMate n 2 (alpha + 3 + 2 * i) = 2 * q - (alpha + 1 + 2 * i) := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inl ⟨i, hi, rfl⟩
  · intro u hp1
    rcases hp1 with rfl | rfl <;> (unfold modMate; split <;> (dsimp [n]; omega))
  · intro u hp2
    rcases hp2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> (unfold modMate; split <;> (dsimp [n]; omega))
  · intro u hu5 _ _ heq
    have h2u := (modMate_eq_self_iff n 0 u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  · intro u hu5 hnd5
    rcases (even_pair_three_odds_M0_defect_iff q 1 o1 o2 o3 u (by omega) (by omega) (by omega) (by omega) ho1_odd ho2_odd ho3_odd hu5).mp hnd5
      with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · by_cases ha0 : a = 0
      · have : alpha + 1 = q - 1 := by omega
        exact Or.inl (Or.inr this.symm)
      · exact Or.inr (Or.inr ⟨a - 1, by omega, by omega⟩)
  · intro u hun
    rcases hun with (rfl | rfl) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · left
      have hm : modMate n 0 (2 * q - 1) = 1 := by unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]; intro hd5; have := (hd5_iff 1 (by omega)).mp hd5; omega
    · have hm : modMate n 0 (alpha + 1) = 2 * q - (alpha + 1) := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases ha0 : a = 0
      · left
        have hq1 : 2 * q - (alpha + 1) = q + 1 := by omega
        rw [hq1]; intro hd5; have := (hd5_iff (q + 1) (by omega)).mp hd5; omega
      · right; right; exact Or.inl ⟨0, by omega, by simp⟩
    · have hm : modMate n 0 (2 * q - (alpha + 1 + 2 * i)) = alpha + 1 + 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hi0 : i = 0
      · subst hi0; right; left; exact Or.inr (by simp)
      · right; right; exact Or.inr ⟨i - 1, by omega, by omega⟩
    · have hm : modMate n 0 (alpha + 3 + 2 * i) = 2 * q - (alpha + 3 + 2 * i) := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hil : i + 1 = a
      · left
        have hq1 : 2 * q - (alpha + 3 + 2 * i) = q + 1 := by omega
        rw [hq1]; intro hd5; have := (hd5_iff (q + 1) (by omega)).mp hd5; omega
      · right; right; exact Or.inl ⟨i + 1, by omega, by omega⟩

private theorem mod4_2_normalized_one_good_odd_gt_q2
    (q o1 o2 o3 alpha : Nat)
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (ho1_lt : o1 < 2 * q) (ho2_lt : o2 < 2 * q) (ho3_lt : o3 < 2 * q)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3)
    (halpha_mem : alpha ∈ [0, 2, o1, o2, o3])
    (halpha_odd : alpha % 2 = 1) (halpha_gt : q + 2 < alpha) (halpha_lt : alpha < 2 * q) :
    HasFourRegularWitness (2 * q) [0, 2, o1, o2, o3] := by
  let n := 2 * q
  let S := [0, 2, o1, o2, o3]
  have hq5 : 5 ≤ q := by omega
  let b := (2 * q + 1 - alpha) / 2
  let c := (q - 3) / 2
  have hb_ge1 : 1 ≤ b := by dsimp [b]; omega
  have hb_eq : 2 * b = 2 * q + 1 - alpha := by dsimp [b]; omega
  have hc_ge1 : 1 ≤ c := by dsimp [c]; omega
  have hc_eq : 2 * c = q - 3 := by dsimp [c]; omega
  let P1 : Nat → Prop := fun u => u = alpha - 2 ∨ u = 2
  let P2 : Nat → Prop := fun u =>
    (∃ j < b, u = 2 * q - 1 - 2 * j ∨ u = 3 + 2 * j) ∨
    (∃ i < c, u = 2 * q - 2 - 2 * i ∨ u = 4 + 2 * i)
  have hd5_iff : ∀ u < n, isDeg5Vertex n S u ↔ (u ≠ 0 ∧ u ≠ q ∧ u ≠ 1 ∧ u ≠ q + 1) := by
    intro u hu
    unfold isDeg5Vertex
    rw [even_pair_three_odds_d4_iff q 1 o1 o2 o3 u (by omega) (by omega) (by omega) ho1_odd ho2_odd ho3_odd hu]
    omega
  apply d5_involutive_mate_of_base_and_two_layers n 0 2 o1 o2 o3
    (by omega) (by omega) ho1_lt ho2_lt ho3_lt
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd12 hd13 hd23
    0 alpha 2 (by simp) halpha_mem (by simp) P1 P2
  · intro u hp1 hp2
    rcases hp1 with h1 | h1 <;>
      rcases hp2 with (⟨j, hj, h2 | h2⟩ | ⟨i, hi, h2 | h2⟩) <;> omega
  · intro u hp1
    rcases hp1 with rfl | rfl <;> exact (hd5_iff _ (by omega)).mpr (by omega)
  · intro u hp2
    rcases hp2 with (⟨j, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩) <;>
      exact (hd5_iff _ (by omega)).mpr (by omega)
  · intro u hp1
    rcases hp1 with rfl | rfl
    · have : modMate n alpha (alpha - 2) = 2 := by
        unfold modMate; rw [if_true_eq (by omega)]; omega
      rw [this]; exact Or.inr rfl
    · have : modMate n alpha 2 = alpha - 2 := by
        unfold modMate; rw [if_true_eq (by omega)]
      rw [this]; exact Or.inl rfl
  · intro u hp2
    rcases hp2 with (⟨j, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · have : modMate n 2 (2 * q - 1 - 2 * j) = 3 + 2 * j := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inl ⟨j, hj, Or.inr rfl⟩
    · have : modMate n 2 (3 + 2 * j) = 2 * q - 1 - 2 * j := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inl ⟨j, hj, Or.inl rfl⟩
    · have : modMate n 2 (2 * q - 2 - 2 * i) = 4 + 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inr ⟨i, hi, Or.inr rfl⟩
    · have : modMate n 2 (4 + 2 * i) = 2 * q - 2 - 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [this]; exact Or.inr ⟨i, hi, Or.inl rfl⟩
  · intro u hp1
    rcases hp1 with rfl | rfl <;> (unfold modMate; split <;> (dsimp [n]; omega))
  · intro u hp2
    rcases hp2 with (⟨j, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩) <;>
      (unfold modMate; split <;> (dsimp [n]; omega))
  · intro u hu5 _ _ heq
    have h2u := (modMate_eq_self_iff n 0 u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  · intro u hu5 hnd5
    rcases (even_pair_three_odds_M0_defect_iff q 1 o1 o2 o3 u (by omega) (by omega) (by omega) (by omega) ho1_odd ho2_odd ho3_odd hu5).mp hnd5
      with rfl | rfl
    · exact Or.inr (Or.inl ⟨0, hb_ge1, Or.inl (by simp)⟩)
    · exact Or.inr (Or.inr ⟨c - 1, by omega, Or.inr (by omega)⟩)
  · intro u hun
    rcases hun with (rfl | rfl) | (⟨j, hj, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · have hm : modMate n 0 (alpha - 2) = 2 * q - (alpha - 2) := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      right; right; exact Or.inl ⟨b - 1, by omega, Or.inr (by omega)⟩
    · have hm : modMate n 0 2 = 2 * q - 2 := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      right; right; exact Or.inr ⟨0, hc_ge1, Or.inl (by simp)⟩
    · have hm : modMate n 0 (2 * q - 1 - 2 * j) = 1 + 2 * j := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hj0 : j = 0
      · subst hj0; left
        intro hd5; have := (hd5_iff 1 (by omega)).mp hd5; omega
      · right; right; exact Or.inl ⟨j - 1, by omega, Or.inr (by omega)⟩
    · have hm : modMate n 0 (3 + 2 * j) = 2 * q - 3 - 2 * j := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hjl : j + 1 = b
      · right; left; exact Or.inl (by omega)
      · right; right; exact Or.inl ⟨j + 1, by omega, Or.inl (by omega)⟩
    · have hm : modMate n 0 (2 * q - 2 - 2 * i) = 2 + 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hi0 : i = 0
      · subst hi0; right; left; exact Or.inr (by simp)
      · right; right; exact Or.inr ⟨i - 1, by omega, Or.inr (by omega)⟩
    · have hm : modMate n 0 (4 + 2 * i) = 2 * q - 4 - 2 * i := by
        unfold modMate; rw [if_false_eq (by omega)]; dsimp [n]; omega
      rw [hm]
      by_cases hil : i + 1 = c
      · left
        have hq1 : 2 * q - 4 - 2 * i = q + 1 := by omega
        rw [hq1]; intro hd5; have := (hd5_iff (q + 1) (by omega)).mp hd5; omega
      · right; right; exact Or.inr ⟨i + 1, by omega, Or.inl (by omega)⟩

theorem mod4_2_normalized_single_good_odd_all
    (q o1 o2 o3 : Nat)
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (ho1_lt : o1 < 2 * q) (ho2_lt : o2 < 2 * q) (ho3_lt : o3 < 2 * q)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (2 * q) [0, 2, o1, o2, o3] := by
  have hex : ∃ alpha, alpha ∈ [0, 2, o1, o2, o3] ∧ alpha % 2 = 1 ∧ alpha < 2 * q ∧
      alpha ≠ q ∧ alpha ≠ q + 2 := by
    by_cases h1 : o1 ≠ q ∧ o1 ≠ q + 2
    · exact ⟨o1, by simp, ho1_odd, ho1_lt, h1.1, h1.2⟩
    · by_cases h2 : o2 ≠ q ∧ o2 ≠ q + 2
      · exact ⟨o2, by simp, ho2_odd, ho2_lt, h2.1, h2.2⟩
      · refine ⟨o3, by simp, ho3_odd, ho3_lt, ?_, ?_⟩ <;> omega
  rcases hex with ⟨alpha, hmem, hodd, hlt, _, _⟩
  by_cases hlt_q : alpha < q
  · exact mod4_2_normalized_one_good_odd_lt_q q o1 o2 o3 alpha hq hq_odd
      ho1_lt ho2_lt ho3_lt ho1_odd ho2_odd ho3_odd hd12 hd13 hd23 hmem hodd hlt_q
  · exact mod4_2_normalized_one_good_odd_gt_q2 q o1 o2 o3 alpha hq hq_odd
      ho1_lt ho2_lt ho3_lt ho1_odd ho2_odd ho3_odd hd12 hd13 hd23 hmem hodd (by omega) hlt

theorem mod4_2_coset_g_scaled_single_good_odd
    (g q rho o1 o2 o3 : Nat)
    (hg : 1 ≤ g) (_hg_odd : g % 2 = 1)
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hrho1 : 1 ≤ rho) (hrho2 : rho < q) (hcop_rq : Nat.gcd rho q = 1)
    (ho1_lt : o1 < 2 * (g * q)) (ho2_lt : o2 < 2 * (g * q)) (ho3_lt : o3 < 2 * (g * q))
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3)
    (hdvd1 : o1 % g = 0) (hdvd2 : o2 % g = 0) (hdvd3 : o3 % g = 0) :
    HasFourRegularWitness (2 * (g * q)) [0, 2 * (g * rho), o1, o2, o3] := by
  let c := if rho % 2 = 1 then rho else rho + q
  have hc_pos : 1 ≤ c := by dsimp [c]; split <;> omega
  have hc_odd : c % 2 = 1 := by dsimp [c]; split <;> omega
  have hcop_cq : Nat.gcd c q = 1 := by
    dsimp [c]; split
    · exact hcop_rq
    · rw [Nat.gcd_add_self_left]; exact hcop_rq
  have hcop_c2 : Nat.Coprime c 2 := by
    unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, hc_odd]; exact Nat.gcd_one_left 2
  have hcop_c2q : Nat.gcd c (2 * q) = 1 := Nat.Coprime.mul_right hcop_c2 hcop_cq
  have h2c_mod : (c * 2) % (2 * q) = 2 * rho := by
    dsimp [c]; split
    · rw [show rho * 2 = 2 * rho by omega]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show (rho + q) * 2 = 2 * rho + 2 * q by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rcases (bezout_nat_both (c + 2 * q) c (2 * q) (by omega) hc_pos (by omega) hcop_c2q).1 with ⟨inv_c, qv, hbez⟩
  have hinv_odd : inv_c % 2 = 1 := by
    by_cases he : inv_c % 2 = 0
    · have hl : (inv_c * c) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.zero_mul, Nat.zero_mod]
      have hr : (qv * (2 * q) + 1) % 2 = 1 := by
        rw [Nat.add_mod, show qv * (2 * q) = 2 * (qv * q) by ac_rfl, Nat.mul_mod_right]
      rw [hbez] at hl; omega
    · omega
  have hmul_c_inv : ∀ y < 2 * q, (c * ((inv_c * y) % (2 * q))) % (2 * q) = y := by
    intro y hy
    calc (c * ((inv_c * y) % (2 * q))) % (2 * q)
      _ = (c * (inv_c * y)) % (2 * q) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((inv_c * c) * y) % (2 * q) := by congr 1; ac_rfl
      _ = ((qv * (2 * q) + 1) * y) % (2 * q) := by rw [hbez]
      _ = (y + (2 * q) * (qv * y)) % (2 * q) := by
          rw [Nat.add_mul, Nat.one_mul]; congr 1; ac_rfl
      _ = y % (2 * q) := Nat.add_mul_mod_self_left y (2 * q) (qv * y)
      _ = y := Nat.mod_eq_of_lt hy
  let y1 := o1 / g
  let y2 := o2 / g
  let y3 := o3 / g
  have hy_props : ∀ o, o < 2 * (g * q) → o % 2 = 1 → o % g = 0 →
      o = g * (o / g) ∧ o / g < 2 * q ∧ (o / g) % 2 = 1 := by
    intro o holt hood hodvd
    have heq : o = g * (o / g) := by
      have := (Nat.div_add_mod o g).symm; rw [hodvd, Nat.add_zero] at this; exact this
    have hlt : o / g < 2 * q := by
      by_cases hc : o / g < 2 * q
      · exact hc
      · exfalso
        have := Nat.mul_le_mul_left g (by omega : 2 * q ≤ o / g)
        have : 2 * (g * q) = g * (2 * q) := by ac_rfl
        omega
    have hodd : (o / g) % 2 = 1 := by
      by_cases he : (o / g) % 2 = 0
      · have : (g * (o / g)) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.mul_zero]
        rw [← heq] at this; omega
      · omega
    exact ⟨heq, hlt, hodd⟩
  rcases hy_props o1 ho1_lt ho1_odd hdvd1 with ⟨ho1_eq, hy1_lt, hy1_odd⟩
  rcases hy_props o2 ho2_lt ho2_odd hdvd2 with ⟨ho2_eq, hy2_lt, hy2_odd⟩
  rcases hy_props o3 ho3_lt ho3_odd hdvd3 with ⟨ho3_eq, hy3_lt, hy3_odd⟩
  let a1 := (inv_c * y1) % (2 * q)
  let a2 := (inv_c * y2) % (2 * q)
  let a3 := (inv_c * y3) % (2 * q)
  have ha_odd : ∀ y, y % 2 = 1 → ((inv_c * y) % (2 * q)) % 2 = 1 := by
    intro y hy_o
    rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.mul_mod, hinv_odd, hy_o]
  have ha12 : a1 ≠ a2 := by
    intro h
    have hc : (c * a1) % (2 * q) = (c * a2) % (2 * q) := congrArg (fun z => (c * z) % (2 * q)) h
    dsimp [a1, a2] at hc
    rw [hmul_c_inv y1 hy1_lt, hmul_c_inv y2 hy2_lt] at hc
    exact hd12 (by rw [ho1_eq, ho2_eq]; dsimp [y1, y2] at hc; rw [hc])
  have ha13 : a1 ≠ a3 := by
    intro h
    have hc : (c * a1) % (2 * q) = (c * a3) % (2 * q) := congrArg (fun z => (c * z) % (2 * q)) h
    dsimp [a1, a3] at hc
    rw [hmul_c_inv y1 hy1_lt, hmul_c_inv y3 hy3_lt] at hc
    exact hd13 (by rw [ho1_eq, ho3_eq]; dsimp [y1, y3] at hc; rw [hc])
  have ha23 : a2 ≠ a3 := by
    intro h
    have hc : (c * a2) % (2 * q) = (c * a3) % (2 * q) := congrArg (fun z => (c * z) % (2 * q)) h
    dsimp [a2, a3] at hc
    rw [hmul_c_inv y2 hy2_lt, hmul_c_inv y3 hy3_lt] at hc
    exact hd23 (by rw [ho2_eq, ho3_eq]; dsimp [y2, y3] at hc; rw [hc])
  have hw0 := mod4_2_normalized_single_good_odd_all q a1 a2 a3 hq hq_odd
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (ha_odd y1 hy1_odd) (ha_odd y2 hy2_odd) (ha_odd y3 hy3_odd)
    ha12 ha13 ha23
  have hw1 := unit_mul_subgroup_lift_has_four_regular g (2 * q) c [0, 2, a1, a2, a3]
    hg (by omega) hc_pos hcop_c2q hw0
  rw [show g * (2 * q) = 2 * (g * q) by ac_rfl] at hw1
  refine HasFourRegularWitness_mono ?_ hw1
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · left; simp
  · right; left; rw [h2c_mod]; ac_rfl
  · right; right; left; dsimp [a1]; rw [hmul_c_inv y1 hy1_lt]; exact ho1_eq.symm
  · right; right; right; left; dsimp [a2]; rw [hmul_c_inv y2 hy2_lt]; exact ho2_eq.symm
  · right; right; right; right; dsimp [a3]; rw [hmul_c_inv y3 hy3_lt]; exact ho3_eq.symm

/-- **Complete Closure of `4K2_M1_NON_COPRIME` (`mod4_2_m1_non_coprime_has_four_regular`)**:
    For every `k >= 1`, `1 <= r < 2k + 1` with `g = gcd(r, 2k + 1) >= 3`, and any 3 distinct odd
    generators `o1, o2, o3 < 4k + 2`, `Cay+(Z_{4k+2}, [0, 2r, o1, o2, o3])` has a 4-regular subgraph. -/
theorem mod4_2_m1_non_coprime_has_four_regular
    (k r o1 o2 o3 : Nat) (_hk : 1 ≤ k)
    (hr1 : 1 ≤ r) (hr2 : r < 2 * k + 1)
    (_hg_ge3 : 3 ≤ Nat.gcd r (2 * k + 1))
    (ho1_lt : o1 < 4 * k + 2) (ho2_lt : o2 < 4 * k + 2) (ho3_lt : o3 < 4 * k + 2)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [0, 2 * r, o1, o2, o3] := by
  let m := 2 * k + 1
  rcases gcd_div_left_right m r (by omega) with ⟨hg_pos, _, _, hm_eq, hr_eq, hcop_qr⟩
  have hg_comm : Nat.gcd m r = Nat.gcd r m := Nat.gcd_comm m r
  rw [hg_comm] at hm_eq hr_eq hcop_qr hg_pos
  generalize hg_def : Nat.gcd r m = g at hm_eq hr_eq hcop_qr hg_pos _hg_ge3
  generalize hq_def : m / g = q at hm_eq hcop_qr
  generalize hrho_def : r / g = rho at hr_eq hcop_qr
  have hg_odd : g % 2 = 1 := by
    by_cases he : g % 2 = 0
    · have : (g * q) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.zero_mul, Nat.zero_mod]
      rw [← hm_eq] at this; dsimp [m] at this; omega
    · omega
  have hq_odd : q % 2 = 1 := by
    by_cases he : q % 2 = 0
    · have : (g * q) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.mul_zero, Nat.zero_mod]
      rw [← hm_eq] at this; dsimp [m] at this; omega
    · omega
  have hrho_pos : 1 ≤ rho := by
    cases rho with
    | zero => rw [Nat.mul_zero] at hr_eq; omega
    | succ _ => omega
  have hrho_lt : rho < q := by
    by_cases hlt : rho < q
    · exact hlt
    · exfalso; have := Nat.mul_le_mul_left g (by omega : q ≤ rho); omega
  have hq_ge3 : 3 ≤ q := by omega
  have hn_eq : 4 * k + 2 = 2 * (g * q) := by
    have : 4 * k + 2 = 2 * m := by dsimp [m]; omega
    rw [this, hm_eq]
  rw [hn_eq] at ho1_lt ho2_lt ho3_lt ⊢
  rw [hr_eq]
  have hcop_rq : Nat.gcd rho q = 1 := by rw [Nat.gcd_comm]; exact hcop_qr
  by_cases hd1 : o1 % g ≠ 0
  · exact even_pair_three_odds_odd_quotient_not_dvd_has_four_regular g q rho o1 o2 o3
      (by omega) hq_ge3 hq_odd hrho_pos hrho_lt hcop_rq
      ho1_lt ho2_lt ho3_lt ho1_odd ho2_odd ho3_odd hd12 hd13 hd23 hd1
  · by_cases hd2 : o2 % g ≠ 0
    · have hw := even_pair_three_odds_odd_quotient_not_dvd_has_four_regular g q rho o2 o1 o3
        (by omega) hq_ge3 hq_odd hrho_pos hrho_lt hcop_rq
        ho2_lt ho1_lt ho3_lt ho2_odd ho1_odd ho3_odd hd12.symm hd23 hd13 hd2
      refine HasFourRegularWitness_mono ?_ hw
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · by_cases hd3 : o3 % g ≠ 0
      · have hw := even_pair_three_odds_odd_quotient_not_dvd_has_four_regular g q rho o3 o1 o2
          (by omega) hq_ge3 hq_odd hrho_pos hrho_lt hcop_rq
          ho3_lt ho1_lt ho2_lt ho3_odd ho1_odd ho2_odd hd13.symm hd23.symm hd12 hd3
        refine HasFourRegularWitness_mono ?_ hw
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact mod4_2_coset_g_scaled_single_good_odd g q rho o1 o2 o3
          hg_pos hg_odd hq_ge3 hq_odd hrho_pos hrho_lt hcop_rq
          ho1_lt ho2_lt ho3_lt ho1_odd ho2_odd ho3_odd hd12 hd13 hd23
          (by omega) (by omega) (by omega)

/-- **Universal Closure of ALL `4K2_M1` (`mod4_2_m1_all_has_four_regular`)**:
    For every `k >= 1`, ANY 2 distinct even generators `e1, e2 < 4k + 2` and ANY 3 distinct odd
    generators `o1, o2, o3 < 4k + 2`, `Cay+(Z_{4k+2}, [e1, e2, o1, o2, o3])` has a 4-regular subgraph. -/
theorem mod4_2_m1_all_has_four_regular
    (k e1 e2 o1 o2 o3 : Nat) (hk : 1 ≤ k)
    (he1_lt : e1 < 4 * k + 2) (he2_lt : e2 < 4 * k + 2)
    (ho1_lt : o1 < 4 * k + 2) (ho2_lt : o2 < 4 * k + 2) (ho3_lt : o3 < 4 * k + 2)
    (he1_ev : e1 % 2 = 0) (he2_ev : e2 % 2 = 0)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hde : e1 ≠ e2) (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * k + 2) [e1, e2, o1, o2, o3] := by
  let b := e1 / 2
  let r := ((e2 + (4 * k + 2) - e1) % (4 * k + 2)) / 2
  have hr_pos : 1 ≤ r := by
    dsimp [r]
    by_cases hlt : e1 < e2
    · have hm : (e2 + (4 * k + 2) - e1) % (4 * k + 2) = e2 - e1 := by
        rw [show e2 + (4 * k + 2) - e1 = (e2 - e1) + (4 * k + 2) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm]; omega
    · have hm : (e2 + (4 * k + 2) - e1) % (4 * k + 2) = e2 + (4 * k + 2) - e1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]; omega
  have hr_lt : r < 2 * k + 1 := by
    dsimp [r]
    have := Nat.mod_lt (e2 + (4 * k + 2) - e1) (by omega : 0 < 4 * k + 2); omega
  have h2r_eq : (2 * r + 2 * b) % (4 * k + 2) = e2 := by
    have h2r : 2 * r = (e2 + (4 * k + 2) - e1) % (4 * k + 2) := by
      dsimp [r]
      by_cases hlt : e1 < e2
      · have hm : (e2 + (4 * k + 2) - e1) % (4 * k + 2) = e2 - e1 := by
          rw [show e2 + (4 * k + 2) - e1 = (e2 - e1) + (4 * k + 2) by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm]; omega
      · have hm : (e2 + (4 * k + 2) - e1) % (4 * k + 2) = e2 + (4 * k + 2) - e1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hm]; omega
    rw [h2r, show 2 * b = e1 by dsimp [b]; omega, Nat.mod_add_mod,
        show e2 + (4 * k + 2) - e1 + e1 = e2 + (4 * k + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt he2_lt]
  have ho'_props : ∀ o < 4 * k + 2, o % 2 = 1 →
      (o + (4 * k + 2) - e1) % (4 * k + 2) < 4 * k + 2 ∧
      ((o + (4 * k + 2) - e1) % (4 * k + 2)) % 2 = 1 ∧
      (((o + (4 * k + 2) - e1) % (4 * k + 2)) + 2 * b) % (4 * k + 2) = o := by
    intro o holt hood
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · by_cases hlt : e1 ≤ o
      · have hm : (o + (4 * k + 2) - e1) % (4 * k + 2) = o - e1 := by
          rw [show o + (4 * k + 2) - e1 = (o - e1) + (4 * k + 2) by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm]; omega
      · have hm : (o + (4 * k + 2) - e1) % (4 * k + 2) = o + (4 * k + 2) - e1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hm]; omega
    · rw [show 2 * b = e1 by dsimp [b]; omega, Nat.mod_add_mod,
          show o + (4 * k + 2) - e1 + e1 = o + (4 * k + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt holt]
  let o1' := (o1 + (4 * k + 2) - e1) % (4 * k + 2)
  let o2' := (o2 + (4 * k + 2) - e1) % (4 * k + 2)
  let o3' := (o3 + (4 * k + 2) - e1) % (4 * k + 2)
  rcases ho'_props o1 ho1_lt ho1_odd with ⟨ho1'_lt, ho1'_odd, ho1'_back⟩
  rcases ho'_props o2 ho2_lt ho2_odd with ⟨ho2'_lt, ho2'_odd, ho2'_back⟩
  rcases ho'_props o3 ho3_lt ho3_odd with ⟨ho3'_lt, ho3'_odd, ho3'_back⟩
  have hd12' : o1' ≠ o2' := by
    intro h
    have hc : (o1' + 2 * b) % (4 * k + 2) = (o2' + 2 * b) % (4 * k + 2) := by rw [h]
    dsimp [o1', o2'] at hc
    rw [ho1'_back, ho2'_back] at hc; exact hd12 hc
  have hd13' : o1' ≠ o3' := by
    intro h
    have hc : (o1' + 2 * b) % (4 * k + 2) = (o3' + 2 * b) % (4 * k + 2) := by rw [h]
    dsimp [o1', o3'] at hc
    rw [ho1'_back, ho3'_back] at hc; exact hd13 hc
  have hd23' : o2' ≠ o3' := by
    intro h
    have hc : (o2' + 2 * b) % (4 * k + 2) = (o3' + 2 * b) % (4 * k + 2) := by rw [h]
    dsimp [o2', o3'] at hc
    rw [ho2'_back, ho3'_back] at hc; exact hd23 hc
  have hw_norm : HasFourRegularWitness (4 * k + 2) [0, 2 * r, o1', o2', o3'] := by
    by_cases hg1 : Nat.gcd r (2 * k + 1) = 1
    · have hw1 := mod4_2_coset_g_scaled_single_good_odd 1 (2 * k + 1) r o1' o2' o3'
        (by omega) (by omega) (by omega) (by omega)
        hr_pos hr_lt hg1
        (by omega) (by omega) (by omega) ho1'_odd ho2'_odd ho3'_odd
        hd12' hd13' hd23' (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)
      rw [show 4 * k + 2 = 2 * (1 * (2 * k + 1)) by omega, show 2 * r = 2 * (1 * r) by omega]
      exact hw1
    · have hg_odd : (Nat.gcd r (2 * k + 1)) % 2 = 1 := by
        rcases Nat.gcd_dvd_right r (2 * k + 1) with ⟨c, hc⟩
        by_cases he : (Nat.gcd r (2 * k + 1)) % 2 = 0
        · have : (2 * k + 1) % 2 = 0 := by rw [hc, Nat.mul_mod, he, Nat.zero_mul, Nat.zero_mod]
          omega
        · omega
      have hg_pos : 1 ≤ Nat.gcd r (2 * k + 1) := by
        rcases Nat.gcd_dvd_right r (2 * k + 1) with ⟨c, hc⟩
        by_cases h0 : Nat.gcd r (2 * k + 1) = 0
        · rw [h0, Nat.zero_mul] at hc; omega
        · omega
      have hg_ge3 : 3 ≤ Nat.gcd r (2 * k + 1) := by omega
      exact mod4_2_m1_non_coprime_has_four_regular k r o1' o2' o3' hk hr_pos hr_lt hg_ge3
        ho1'_lt ho2'_lt ho3'_lt ho1'_odd ho2'_odd ho3'_odd hd12' hd13' hd23'
  have hw_tr := HasFourRegularWitness_translate_even (b := b) (by dsimp [b]; omega) hw_norm
  refine HasFourRegularWitness_mono ?_ hw_tr
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · left; rw [Nat.zero_add, show 2 * b = e1 by dsimp [b]; omega, Nat.mod_eq_of_lt he1_lt]
  · right; left; exact h2r_eq
  · right; right; left; exact ho1'_back
  · right; right; right; left; exact ho2'_back
  · right; right; right; right; exact ho3'_back



-- ============================================================================
-- Module Section: Sec2b
-- ============================================================================
private theorem modMate_mul_left_local (d n0 s0 x : Nat) (hd : 1 ≤ d) (_hx : x < n0) (_hs0 : s0 < n0) :
    modMate (d * n0) (d * s0) (d * x) = d * modMate n0 s0 x := by
  unfold modMate
  by_cases hle : x ≤ s0
  · have hdle : d * x ≤ d * s0 := Nat.mul_le_mul_left d hle
    rw [if_true_eq hdle, if_true_eq hle]
    exact (Nat.mul_sub_left_distrib d s0 x).symm
  · have hdgt : ¬ (d * x ≤ d * s0) := by
      intro hc
      have hlt : d * s0 < d * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rw [if_false_eq hdgt, if_false_eq hle, ← Nat.mul_add d s0 n0]
    exact (Nat.mul_sub_left_distrib d (s0 + n0) x).symm

/-- **Bridge-Based Closure of ALL `4DIVN_S5_ODD3` (`div4_even_pair_three_odds_all_has_four_regular`)**:
    Unifies antipodal (`r = m`), `v_2(r) <= v_2(m)` (`q` even, 1-layer), and `v_2(r) > v_2(m)`
    (`q` odd, `even_pair_three_odds_odd_quotient_not_dvd_has_four_regular`) via the new `D_5` layer bridges. -/
theorem div4_even_pair_three_odds_all_has_four_regular
    (m e1 e2 o1 o2 o3 : Nat) (hm : 2 ≤ m)
    (he1_lt : e1 < 4 * m) (he2_lt : e2 < 4 * m)
    (ho1_lt : o1 < 4 * m) (ho2_lt : o2 < 4 * m) (ho3_lt : o3 < 4 * m)
    (he1_ev : e1 % 2 = 0) (he2_ev : e2 % 2 = 0)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (ho3_odd : o3 % 2 = 1)
    (hde : e1 ≠ e2) (hd12 : o1 ≠ o2) (hd13 : o1 ≠ o3) (hd23 : o2 ≠ o3) :
    HasFourRegularWitness (4 * m) [e1, e2, o1, o2, o3] := by
  let b := e1 / 2
  let r := ((e2 + 4 * m - e1) % (4 * m)) / 2
  have hr_pos : 1 ≤ r := by
    dsimp [r]
    by_cases hlt : e1 < e2
    · have hmod : (e2 + 4 * m - e1) % (4 * m) = e2 - e1 := by
        rw [show e2 + 4 * m - e1 = (e2 - e1) + 4 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · have hmod : (e2 + 4 * m - e1) % (4 * m) = e2 + 4 * m - e1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  have hr_lt : r < 2 * m := by
    dsimp [r]
    have := Nat.mod_lt (e2 + 4 * m - e1) (by omega : 0 < 4 * m); omega
  have h2r_eq : (2 * r + 2 * b) % (4 * m) = e2 := by
    have h2r : 2 * r = (e2 + 4 * m - e1) % (4 * m) := by
      dsimp [r]
      by_cases hlt : e1 < e2
      · have hmod : (e2 + 4 * m - e1) % (4 * m) = e2 - e1 := by
          rw [show e2 + 4 * m - e1 = (e2 - e1) + 4 * m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · have hmod : (e2 + 4 * m - e1) % (4 * m) = e2 + 4 * m - e1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    rw [h2r, show 2 * b = e1 by dsimp [b]; omega, Nat.mod_add_mod,
        show e2 + 4 * m - e1 + e1 = e2 + 4 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he2_lt]
  have ho'_props : ∀ o < 4 * m, o % 2 = 1 →
      (o + 4 * m - e1) % (4 * m) < 4 * m ∧
      ((o + 4 * m - e1) % (4 * m)) % 2 = 1 ∧
      (((o + 4 * m - e1) % (4 * m)) + 2 * b) % (4 * m) = o := by
    intro o holt hood
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · by_cases hlt : e1 ≤ o
      · have hmod : (o + 4 * m - e1) % (4 * m) = o - e1 := by
          rw [show o + 4 * m - e1 = (o - e1) + 4 * m by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · have hmod : (o + 4 * m - e1) % (4 * m) = o + 4 * m - e1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    · rw [show 2 * b = e1 by dsimp [b]; omega, Nat.mod_add_mod,
          show o + 4 * m - e1 + e1 = o + 4 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt holt]
  let o1' := (o1 + 4 * m - e1) % (4 * m)
  let o2' := (o2 + 4 * m - e1) % (4 * m)
  let o3' := (o3 + 4 * m - e1) % (4 * m)
  rcases ho'_props o1 ho1_lt ho1_odd with ⟨ho1'_lt, ho1'_odd, ho1'_back⟩
  rcases ho'_props o2 ho2_lt ho2_odd with ⟨ho2'_lt, ho2'_odd, ho2'_back⟩
  rcases ho'_props o3 ho3_lt ho3_odd with ⟨ho3'_lt, ho3'_odd, ho3'_back⟩
  have hd12' : o1' ≠ o2' := by
    intro h
    have hc : (o1' + 2 * b) % (4 * m) = (o2' + 2 * b) % (4 * m) := by rw [h]
    dsimp [o1', o2'] at hc
    rw [ho1'_back, ho2'_back] at hc; exact hd12 hc
  have hd13' : o1' ≠ o3' := by
    intro h
    have hc : (o1' + 2 * b) % (4 * m) = (o3' + 2 * b) % (4 * m) := by rw [h]
    dsimp [o1', o3'] at hc
    rw [ho1'_back, ho3'_back] at hc; exact hd13 hc
  have hd23' : o2' ≠ o3' := by
    intro h
    have hc : (o2' + 2 * b) % (4 * m) = (o3' + 2 * b) % (4 * m) := by rw [h]
    dsimp [o2', o3'] at hc
    rw [ho2'_back, ho3'_back] at hc; exact hd23 hc
  have ho1'_lt2 : o1' < 2 * (2 * m) := by omega
  have ho2'_lt2 : o2' < 2 * (2 * m) := by omega
  have ho3'_lt2 : o3' < 2 * (2 * m) := by omega
  have hw_norm : HasFourRegularWitness (4 * m) [0, 2 * r, o1', o2', o3'] := by
    rw [show 4 * m = 2 * (2 * m) by omega]
    by_cases hant : r = m
    · rw [hant]
      apply d5_involutive_mate_of_base_and_one_layer (2 * (2 * m)) 0 (2 * m) o1' o2' o3'
        (by omega) (by omega) ho1'_lt2 ho2'_lt2 ho3'_lt2
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hd12' hd13' hd23'
        0 0 (by simp) (by simp) (fun _ => False)
        (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
      · intro u hu5 _ heq
        have h2u := (modMate_eq_self_iff (2 * (2 * m)) 0 u hu5.1 (by omega)).mp heq
        exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
      · intro u hu5 hnd5
        have hu_nd4 : ¬ (u = 0 ∨ u = 2 * m ∨ u = m ∨ u = 2 * m + m) := fun c =>
          hu5.2 ((even_pair_three_odds_d4_iff (2 * m) m o1' o2' o3' u (by omega) (by omega) (by omega) ho1'_odd ho2'_odd ho3'_odd hu5.1).mpr c)
        have hu0 : u ≠ 0 := fun c => hu_nd4 (Or.inl c)
        have hmate_eq : modMate (2 * (2 * m)) 0 u = 2 * (2 * m) - u := by
          unfold modMate; rw [if_false_eq (fun hle => hu0 (Nat.eq_zero_of_le_zero hle))]; simp
        exfalso; apply hnd5
        have hm_lt : modMate (2 * (2 * m)) 0 u < 2 * (2 * m) := modMate_lt (2 * (2 * m)) 0 u hu5.1 (by omega)
        refine ⟨hm_lt, fun hd4 => ?_⟩
        have hu_lt := hu5.1
        rcases (even_pair_three_odds_d4_iff (2 * m) m o1' o2' o3' (modMate (2 * (2 * m)) 0 u) (by omega) (by omega) (by omega) ho1'_odd ho2'_odd ho3'_odd hm_lt).mp hd4
          with h | h | h | h <;> (rw [hmate_eq] at h; omega)
      · intro _ h; exact False.elim h
    · rcases gcd_div_left_right (2 * m) r (by omega) with ⟨hd_pos, _, _, hM_eq, hr_eq, hcop_qrho⟩
      generalize hd_def : Nat.gcd (2 * m) r = d at hd_pos hM_eq hr_eq hcop_qrho
      generalize hq_def : (2 * m) / d = q at hM_eq hcop_qrho
      generalize hrho_def : r / d = rho at hr_eq hcop_qrho
      have hrho_pos : 1 ≤ rho := by
        cases rho with
        | zero => rw [Nat.mul_zero] at hr_eq; omega
        | succ _ => omega
      have hrho_lt : rho < q := by
        by_cases hlt : rho < q
        · exact hlt
        · exfalso; have := Nat.mul_le_mul_left d (by omega : q ≤ rho); omega
      by_cases hq_odd : q % 2 = 1
      · have hq_ge3 : 3 ≤ q := by omega
        have hd_even : d % 2 = 0 := by
          by_cases ho : d % 2 = 1
          · have : (d * q) % 2 = 1 := by rw [Nat.mul_mod, ho, hq_odd]
            rw [← hM_eq] at this; omega
          · omega
        have hd_ge2 : 2 ≤ d := by omega
        have ho1'_ndvd : o1' % d ≠ 0 := by
          intro h0
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
          have : o1' % 2 = 0 := by rw [hc, Nat.mul_mod, hd_even, Nat.zero_mul, Nat.zero_mod]
          omega
        have hcop_rq : Nat.gcd rho q = 1 := by rw [Nat.gcd_comm]; exact hcop_qrho
        have hw_gt := even_pair_three_odds_odd_quotient_not_dvd_has_four_regular d q rho o1' o2' o3'
          hd_ge2 hq_ge3 hq_odd hrho_pos hrho_lt hcop_rq
          (by rw [← hM_eq]; exact ho1'_lt2) (by rw [← hM_eq]; exact ho2'_lt2) (by rw [← hM_eq]; exact ho3'_lt2)
          ho1'_odd ho2'_odd ho3'_odd hd12' hd13' hd23' ho1'_ndvd
        rwa [← hM_eq, ← hr_eq] at hw_gt
      · let q0 := q / 2
        have hq_eq : q = 2 * q0 := by dsimp [q0]; omega
        have hq0_pos : 1 ≤ q0 := by omega
        have hrho_odd : rho % 2 = 1 := by
          by_cases he : rho % 2 = 0
          · have h2q : 2 ∣ q := ⟨q0, hq_eq⟩
            have h2r : 2 ∣ rho := Nat.dvd_of_mod_eq_zero he
            have h2g : 2 ∣ Nat.gcd q rho := Nat.dvd_gcd h2q h2r
            rw [hcop_qrho] at h2g; rcases h2g with ⟨c, hc⟩; omega
          · omega
        have hm_eq : m = d * q0 := by
          have : 2 * m = 2 * (d * q0) := by
            calc 2 * m = d * (2 * q0) := by rw [hM_eq, hq_eq]
              _ = 2 * (d * q0) := by ac_rfl
          omega
        have hrho_ne_q0 : rho ≠ q0 := fun h => hant (by rw [hr_eq, hm_eq, h])
        let P1 : Nat → Prop := fun u =>
          isDeg5Vertex (2 * (2 * m)) [0, 2 * r, o1', o2', o3'] u ∧ u % d = 0 ∧ (u / d) % 2 = 1
        have h2r_ne_o : ∀ o, o % 2 = 1 → 2 * r ≠ o := by intro o ho h; omega
        apply d5_involutive_mate_of_base_and_one_layer (2 * (2 * m)) 0 (2 * r) o1' o2' o3'
          (by omega) (by omega) ho1'_lt2 ho2'_lt2 ho3'_lt2
          (by omega) (by omega) (by omega) (by omega)
          (h2r_ne_o o1' ho1'_odd) (h2r_ne_o o2' ho2'_odd) (h2r_ne_o o3' ho3'_odd)
          hd12' hd13' hd23'
          0 (2 * r) (by simp) (by simp) P1
          (fun _ h => h.1)
        · rintro u ⟨hu5, hdiv, hodd_x⟩
          have hu_nd4 : ¬ (u = 0 ∨ u = 2 * m ∨ u = r ∨ u = 2 * m + r) := fun c =>
            hu5.2 ((even_pair_three_odds_d4_iff (2 * m) r o1' o2' o3' u (by omega) hr_pos hr_lt ho1'_odd ho2'_odd ho3'_odd hu5.1).mpr c)
          have hux_raw : u = d * (u / d) := by
            have := (Nat.div_add_mod u d).symm; rw [hdiv, Nat.add_zero] at this; exact this
          generalize hx_def : u / d = x at hodd_x hux_raw
          have hn_d : 2 * (2 * m) = d * (4 * q0) := by rw [hm_eq]; ac_rfl
          have hx_lt : x < 4 * q0 := by
            by_cases hlt : x < 4 * q0
            · exact hlt
            · exfalso
              have := Nat.mul_le_mul_left d (by omega : 4 * q0 ≤ x)
              have := hu5.1; omega
          have hmw : modMate (2 * (2 * m)) (2 * r) u = d * modMate (4 * q0) (2 * rho) x := by
            have h2r_d : 2 * r = d * (2 * rho) := by rw [hr_eq]; ac_rfl
            rw [hn_d, h2r_d, hux_raw]
            exact modMate_mul_left_local d (4 * q0) (2 * rho) x hd_pos hx_lt (by omega)
          have hx_ner1 : x ≠ rho := fun h => hu_nd4 (Or.inr (Or.inr (Or.inl (by rw [hux_raw, hr_eq, h]))))
          have hx_ner2 : x ≠ rho + 2 * q0 := fun h => hu_nd4 (Or.inr (Or.inr (Or.inr (by
            rw [hux_raw, h, Nat.mul_add, ← hr_eq]
            have : d * (2 * q0) = 2 * m := by rw [hM_eq, hq_eq]
            omega))))
          generalize hy_def : modMate (4 * q0) (2 * rho) x = y at hmw
          have hy_lt : y < 4 * q0 := by rw [← hy_def]; exact modMate_lt (4 * q0) (2 * rho) x hx_lt (by omega)
          have hy_cases : (x ≤ 2 * rho ∧ y = 2 * rho - x) ∨ (2 * rho < x ∧ y = 2 * rho + 4 * q0 - x) := by
            rw [← hy_def]; unfold modMate; split <;> omega
          have hy_odd : y % 2 = 1 := by rcases hy_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hy_ner1 : y ≠ rho := by rcases hy_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hy_ner2 : y ≠ rho + 2 * q0 := by rcases hy_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          rw [hmw]
          have hdy_lt : d * y < 2 * (2 * m) := by
            rw [hn_d]; exact Nat.mul_lt_mul_of_pos_left hy_lt (by omega)
          refine ⟨⟨hdy_lt, fun hd4 => ?_⟩, Nat.mul_mod_right d y, ?_⟩
          · rcases (even_pair_three_odds_d4_iff (2 * m) r o1' o2' o3' (d * y) (by omega) hr_pos hr_lt ho1'_odd ho2'_odd ho3'_odd hdy_lt).mp hd4
              with h0 | hM | hr0 | hMr
            · cases y with
              | zero => omega
              | succ y' => have := Nat.mul_le_mul_left d (by omega : 1 ≤ y' + 1); omega
            · have : d * y = d * (2 * q0) := by rw [hM, hM_eq, hq_eq]
              have : y = 2 * q0 := Nat.mul_left_cancel (by omega : 0 < d) this
              omega
            · rw [hr_eq] at hr0
              exact hy_ner1 (Nat.mul_left_cancel (by omega : 0 < d) hr0)
            · have : d * y = d * (rho + 2 * q0) := by
                rw [hMr, hM_eq, hq_eq, hr_eq, Nat.mul_add]; ac_rfl
              exact hy_ner2 (Nat.mul_left_cancel (by omega : 0 < d) this)
          · rw [Nat.mul_div_right y (by omega : 0 < d)]; exact hy_odd
        · rintro u ⟨hu5, _, _⟩ heq
          have h2u := (modMate_eq_self_iff (2 * (2 * m)) (2 * r) u hu5.1 (by omega)).mp heq
          exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
        · intro u hu5 _ heq
          have h2u := (modMate_eq_self_iff (2 * (2 * m)) 0 u hu5.1 (by omega)).mp heq
          exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
        · intro u hu5 hnd5
          have h2r_ne_M : 2 * r ≠ 2 * m := by omega
          rcases (even_pair_three_odds_M0_defect_iff (2 * m) r o1' o2' o3' u (by omega) hr_pos hr_lt h2r_ne_M ho1'_odd ho2'_odd ho3'_odd hu5).mp hnd5
            with rfl | rfl
          · have hrew : 2 * (2 * m) - r = d * (4 * q0 - rho) := by
              rw [show 2 * (2 * m) = d * (4 * q0) by rw [hm_eq]; ac_rfl, hr_eq, ← Nat.mul_sub_left_distrib]
            refine ⟨hu5, ?_, ?_⟩
            · rw [hrew, Nat.mul_mod_right]
            · rw [hrew, Nat.mul_div_right _ (by omega : 0 < d)]
              clear hrew hu5 hnd5; omega
          · have hrew : 2 * m - r = d * (2 * q0 - rho) := by
              rw [hM_eq, hq_eq, hr_eq, ← Nat.mul_sub_left_distrib]
            refine ⟨hu5, ?_, ?_⟩
            · rw [hrew, Nat.mul_mod_right]
            · rw [hrew, Nat.mul_div_right _ (by omega : 0 < d)]
              clear hrew hu5 hnd5; omega
        · rintro u ⟨hu5, hdiv, hodd_x⟩
          by_cases hd5_m : isDeg5Vertex (2 * (2 * m)) [0, 2 * r, o1', o2', o3'] (modMate (2 * (2 * m)) 0 u)
          · right
            have hux_raw : u = d * (u / d) := by
              have := (Nat.div_add_mod u d).symm; rw [hdiv, Nat.add_zero] at this; exact this
            generalize hx_def : u / d = x at hodd_x hux_raw
            have hn_d : 2 * (2 * m) = d * (4 * q0) := by rw [hm_eq]; ac_rfl
            have hx_lt : x < 4 * q0 := by
              by_cases hlt : x < 4 * q0
              · exact hlt
              · exfalso
                have := Nat.mul_le_mul_left d (by omega : 4 * q0 ≤ x)
                have := hu5.1; omega
            have hu_pos : 0 < u := by rw [hux_raw]; exact Nat.mul_pos (by omega) (by omega)
            have hm0_eq : modMate (2 * (2 * m)) 0 u = d * (4 * q0 - x) := by
              unfold modMate; rw [if_false_eq (by omega)]
              simp only [Nat.zero_add]
              rw [hn_d, hux_raw, ← Nat.mul_sub_left_distrib]
            rw [hm0_eq] at hd5_m ⊢
            refine ⟨hd5_m, Nat.mul_mod_right d (4 * q0 - x), ?_⟩
            rw [Nat.mul_div_right _ (by omega : 0 < d)]
            have hpar : (4 * q0 - x) % 2 = 1 := by clear hd5_m hm0_eq hux_raw hn_d hu5; omega
            exact hpar
          · exact Or.inl hd5_m
  have hw_tr := HasFourRegularWitness_translate_even (b := b) (by dsimp [b]; omega) hw_norm
  refine HasFourRegularWitness_mono ?_ hw_tr
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · left; rw [Nat.zero_add, show 2 * b = e1 by dsimp [b]; omega, Nat.mod_eq_of_lt he1_lt]
  · right; left; exact h2r_eq
  · right; right; left; exact ho1'_back
  · right; right; right; left; exact ho2'_back
  · right; right; right; right; exact ho3'_back

private theorem m_even_two_odds_three_odds_witness
    (k t1 t2 t3 t4 t5 : Nat) (hk : 2 ≤ k)
    (h1 : t1 < 2 * k) (h2 : t2 < 2 * k) (h3 : t3 < 2 * k) (h4 : t4 < 2 * k) (h5 : t5 < 2 * k)
    (hd12 : t1 ≠ t2) (_hd13 : t1 ≠ t3) (_hd14 : t1 ≠ t4) (_hd15 : t1 ≠ t5)
    (_hd23 : t2 ≠ t3) (_hd24 : t2 ≠ t4) (_hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5)
    (he1 : t1 % 2 = 0) (he2 : t2 % 2 = 0)
    (ho3 : t3 % 2 = 1) (ho4 : t4 % 2 = 1) (ho5 : t5 % 2 = 1) :
    HasFourRegularWitness (2 * k) [t1, t2, t3, t4, t5] := by
  by_cases hko : k % 2 = 1
  · let k' := k / 2
    have hk'_ge1 : 1 ≤ k' := by dsimp [k']; omega
    have h2k : 2 * k = 4 * k' + 2 := by dsimp [k']; omega
    rw [h2k] at h1 h2 h3 h4 h5 ⊢
    exact mod4_2_m1_all_has_four_regular k' t1 t2 t3 t4 t5 hk'_ge1
      h1 h2 h3 h4 h5 he1 he2 ho3 ho4 ho5 hd12 hd34 hd35 hd45
  · let q := k / 2
    have h2k : 2 * k = 4 * q := by dsimp [q]; omega
    have hq_ge2 : 2 ≤ q := by dsimp [q]; omega
    rw [h2k] at h1 h2 h3 h4 h5 ⊢
    exact div4_even_pair_three_odds_all_has_four_regular q t1 t2 t3 t4 t5 hq_ge2
      h1 h2 h3 h4 h5 he1 he2 ho3 ho4 ho5 hd12 hd34 hd35 hd45

private theorem five_parity_classification
    (t1 t2 t3 t4 t5 : Nat)
    (hd12 : t1 ≠ t2) (hd13 : t1 ≠ t3) (hd14 : t1 ≠ t4) (hd15 : t1 ≠ t5)
    (hd23 : t2 ≠ t3) (hd24 : t2 ≠ t4) (hd25 : t2 ≠ t5)
    (hd34 : t3 ≠ t4) (hd35 : t3 ≠ t5) (hd45 : t4 ≠ t5) :
    (∃ a1 a2 a3 a4,
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0 ∧ a4 % 2 = 0 ∧
      a1 ∈ [t1, t2, t3, t4, t5] ∧ a2 ∈ [t1, t2, t3, t4, t5] ∧
      a3 ∈ [t1, t2, t3, t4, t5] ∧ a4 ∈ [t1, t2, t3, t4, t5]) ∨
    (∃ a1 a2 a3 a4,
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1 ∧ a4 % 2 = 1 ∧
      a1 ∈ [t1, t2, t3, t4, t5] ∧ a2 ∈ [t1, t2, t3, t4, t5] ∧
      a3 ∈ [t1, t2, t3, t4, t5] ∧ a4 ∈ [t1, t2, t3, t4, t5]) ∨
    (∃ e1 e2 o1 o2 o3,
      e1 ≠ e2 ∧ o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
      e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ o1 % 2 = 1 ∧ o2 % 2 = 1 ∧ o3 % 2 = 1 ∧
      ∀ s ∈ [e1, e2, o1, o2, o3], s ∈ [t1, t2, t3, t4, t5]) ∨
    (∃ e1 e2 e3 o1 o2,
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧ o1 ≠ o2 ∧
      e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ o1 % 2 = 1 ∧ o2 % 2 = 1 ∧
      ∀ s ∈ [e1, e2, e3, o1, o2], s ∈ [t1, t2, t3, t4, t5]) := by
  have mem5 : ∀ a b c d e : Nat,
      a ∈ [t1, t2, t3, t4, t5] → b ∈ [t1, t2, t3, t4, t5] → c ∈ [t1, t2, t3, t4, t5] →
      d ∈ [t1, t2, t3, t4, t5] → e ∈ [t1, t2, t3, t4, t5] →
      (∀ s ∈ [a, b, c, d, e], s ∈ [t1, t2, t3, t4, t5]) := by
    intro a b c d e ha hb hc hd he s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  have i1 : t1 ∈ [t1, t2, t3, t4, t5] := by simp
  have i2 : t2 ∈ [t1, t2, t3, t4, t5] := by simp
  have i3 : t3 ∈ [t1, t2, t3, t4, t5] := by simp
  have i4 : t4 ∈ [t1, t2, t3, t4, t5] := by simp
  have i5 : t5 ∈ [t1, t2, t3, t4, t5] := by simp
  by_cases p1 : t1 % 2 = 0 <;> by_cases p2 : t2 % 2 = 0 <;> by_cases p3 : t3 % 2 = 0 <;>
    by_cases p4 : t4 % 2 = 0 <;> by_cases p5 : t5 % 2 = 0
  · exact Or.inl ⟨t1, t2, t3, t4, hd12, hd13, hd14, hd23, hd24, hd34, p1, p2, p3, p4, i1, i2, i3, i4⟩
  · exact Or.inl ⟨t1, t2, t3, t4, hd12, hd13, hd14, hd23, hd24, hd34, p1, p2, p3, p4, i1, i2, i3, i4⟩
  · exact Or.inl ⟨t1, t2, t3, t5, hd12, hd13, hd15, hd23, hd25, hd35, p1, p2, p3, p5, i1, i2, i3, i5⟩
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t2, t3, t4, t5, hd12, hd13, hd23, hd45, p1, p2, p3, by omega, by omega, mem5 _ _ _ _ _ i1 i2 i3 i4 i5⟩))
  · exact Or.inl ⟨t1, t2, t4, t5, hd12, hd14, hd15, hd24, hd25, hd45, p1, p2, p4, p5, i1, i2, i4, i5⟩
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t2, t4, t3, t5, hd12, hd14, hd24, hd35, p1, p2, p4, by omega, by omega, mem5 _ _ _ _ _ i1 i2 i4 i3 i5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t2, t5, t3, t4, hd12, hd15, hd25, hd34, p1, p2, p5, by omega, by omega, mem5 _ _ _ _ _ i1 i2 i5 i3 i4⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t1, t2, t3, t4, t5, hd12, hd34, hd35, hd45, p1, p2, by omega, by omega, by omega, mem5 _ _ _ _ _ i1 i2 i3 i4 i5⟩))
  · exact Or.inl ⟨t1, t3, t4, t5, hd13, hd14, hd15, hd34, hd35, hd45, p1, p3, p4, p5, i1, i3, i4, i5⟩
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t3, t4, t2, t5, hd13, hd14, hd34, hd25, p1, p3, p4, by omega, by omega, mem5 _ _ _ _ _ i1 i3 i4 i2 i5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t3, t5, t2, t4, hd13, hd15, hd35, hd24, p1, p3, p5, by omega, by omega, mem5 _ _ _ _ _ i1 i3 i5 i2 i4⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t1, t3, t2, t4, t5, hd13, hd24, hd25, hd45, p1, p3, by omega, by omega, by omega, mem5 _ _ _ _ _ i1 i3 i2 i4 i5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t1, t4, t5, t2, t3, hd14, hd15, hd45, hd23, p1, p4, p5, by omega, by omega, mem5 _ _ _ _ _ i1 i4 i5 i2 i3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t1, t4, t2, t3, t5, hd14, hd23, hd25, hd35, p1, p4, by omega, by omega, by omega, mem5 _ _ _ _ _ i1 i4 i2 i3 i5⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t1, t5, t2, t3, t4, hd15, hd23, hd24, hd34, p1, p5, by omega, by omega, by omega, mem5 _ _ _ _ _ i1 i5 i2 i3 i4⟩))
  · exact Or.inr (Or.inl ⟨t2, t3, t4, t5, hd23, hd24, hd25, hd34, hd35, hd45, by omega, by omega, by omega, by omega, i2, i3, i4, i5⟩)
  · exact Or.inl ⟨t2, t3, t4, t5, hd23, hd24, hd25, hd34, hd35, hd45, p2, p3, p4, p5, i2, i3, i4, i5⟩
  · exact Or.inr (Or.inr (Or.inr ⟨t2, t3, t4, t1, t5, hd23, hd24, hd34, hd15, p2, p3, p4, by omega, by omega, mem5 _ _ _ _ _ i2 i3 i4 i1 i5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t2, t3, t5, t1, t4, hd23, hd25, hd35, hd14, p2, p3, p5, by omega, by omega, mem5 _ _ _ _ _ i2 i3 i5 i1 i4⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t2, t3, t1, t4, t5, hd23, hd14, hd15, hd45, p2, p3, by omega, by omega, by omega, mem5 _ _ _ _ _ i2 i3 i1 i4 i5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t2, t4, t5, t1, t3, hd24, hd25, hd45, hd13, p2, p4, p5, by omega, by omega, mem5 _ _ _ _ _ i2 i4 i5 i1 i3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t2, t4, t1, t3, t5, hd24, hd13, hd15, hd35, p2, p4, by omega, by omega, by omega, mem5 _ _ _ _ _ i2 i4 i1 i3 i5⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t2, t5, t1, t3, t4, hd25, hd13, hd14, hd34, p2, p5, by omega, by omega, by omega, mem5 _ _ _ _ _ i2 i5 i1 i3 i4⟩))
  · exact Or.inr (Or.inl ⟨t1, t3, t4, t5, hd13, hd14, hd15, hd34, hd35, hd45, by omega, by omega, by omega, by omega, i1, i3, i4, i5⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨t3, t4, t5, t1, t2, hd34, hd35, hd45, hd12, p3, p4, p5, by omega, by omega, mem5 _ _ _ _ _ i3 i4 i5 i1 i2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t3, t4, t1, t2, t5, hd34, hd12, hd15, hd25, p3, p4, by omega, by omega, by omega, mem5 _ _ _ _ _ i3 i4 i1 i2 i5⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t3, t5, t1, t2, t4, hd35, hd12, hd14, hd24, p3, p5, by omega, by omega, by omega, mem5 _ _ _ _ _ i3 i5 i1 i2 i4⟩))
  · exact Or.inr (Or.inl ⟨t1, t2, t4, t5, hd12, hd14, hd15, hd24, hd25, hd45, by omega, by omega, by omega, by omega, i1, i2, i4, i5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t4, t5, t1, t2, t3, hd45, hd12, hd13, hd23, p4, p5, by omega, by omega, by omega, mem5 _ _ _ _ _ i4 i5 i1 i2 i3⟩))
  · exact Or.inr (Or.inl ⟨t1, t2, t3, t5, hd12, hd13, hd15, hd23, hd25, hd35, by omega, by omega, by omega, by omega, i1, i2, i3, i5⟩)
  · exact Or.inr (Or.inl ⟨t1, t2, t3, t4, hd12, hd13, hd14, hd23, hd24, hd34, by omega, by omega, by omega, by omega, i1, i2, i3, i4⟩)
  · exact Or.inr (Or.inl ⟨t1, t2, t3, t4, hd12, hd13, hd14, hd23, hd24, hd34, by omega, by omega, by omega, by omega, i1, i2, i3, i4⟩)

/-- **Complete Unconditional Closure of `4DIVN_S5_ODD0_ALL_EVEN` (`all_even_five_generators_has_four_regular`)**:
    For every `k >= 2`, ANY 5 pairwise distinct even generators `s1..s5 < 4 * k` on `Z_{4k}`
    possess a 4-regular subgraph (`Cay+(Z_{4k}, [s1, s2, s3, s4, s5])`). -/
theorem all_even_five_generators_has_four_regular
    (k s1 s2 s3 s4 s5 : Nat) (hk : 2 ≤ k)
    (hs1 : s1 < 4 * k) (hs2 : s2 < 4 * k) (hs3 : s3 < 4 * k) (hs4 : s4 < 4 * k) (hs5 : s5 < 4 * k)
    (hev1 : s1 % 2 = 0) (hev2 : s2 % 2 = 0) (hev3 : s3 % 2 = 0) (hev4 : s4 % 2 = 0) (hev5 : s5 % 2 = 0)
    (hd12 : s1 ≠ s2) (hd13 : s1 ≠ s3) (hd14 : s1 ≠ s4) (hd15 : s1 ≠ s5)
    (hd23 : s2 ≠ s3) (hd24 : s2 ≠ s4) (hd25 : s2 ≠ s5)
    (hd34 : s3 ≠ s4) (hd35 : s3 ≠ s5) (hd45 : s4 ≠ s5) :
    HasFourRegularWitness (4 * k) [s1, s2, s3, s4, s5] := by
  let t1 := s1 / 2
  let t2 := s2 / 2
  let t3 := s3 / 2
  let t4 := s4 / 2
  let t5 := s5 / 2
  have ht_lt : ∀ t ∈ [t1, t2, t3, t4, t5], t < 2 * k := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> (dsimp [t1, t2, t3, t4, t5]; omega)
  have h2t_mem : ∀ t ∈ [t1, t2, t3, t4, t5], 2 * t ∈ [s1, s2, s3, s4, s5] := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · left; dsimp [t1]; omega
    · right; left; dsimp [t2]; omega
    · right; right; left; dsimp [t3]; omega
    · right; right; right; left; dsimp [t4]; omega
    · right; right; right; right; dsimp [t5]; omega
  rcases five_parity_classification t1 t2 t3 t4 t5
    (by dsimp [t1, t2]; omega) (by dsimp [t1, t3]; omega) (by dsimp [t1, t4]; omega) (by dsimp [t1, t5]; omega)
    (by dsimp [t2, t3]; omega) (by dsimp [t2, t4]; omega) (by dsimp [t2, t5]; omega)
    (by dsimp [t3, t4]; omega) (by dsimp [t3, t5]; omega) (by dsimp [t4, t5]; omega)
    with ⟨a1, a2, a3, a4, d12, d13, d14, d23, d24, d34, p1, p2, p3, p4, m1, m2, m3, m4⟩ |
         ⟨a1, a2, a3, a4, d12, d13, d14, d23, d24, d34, p1, p2, p3, p4, m1, m2, m3, m4⟩ |
         ⟨e1, e2, o1, o2, o3, de, do12, do13, do23, pe1, pe2, po1, po2, po3, hsub⟩ |
         ⟨e1, e2, e3, o1, o2, de12, de13, de23, do12, pe1, pe2, pe3, po1, po2, hsub⟩
  · have l1 := ht_lt a1 m1; have l2 := ht_lt a2 m2; have l3 := ht_lt a3 m3; have l4 := ht_lt a4 m4
    exact coset_four_same_residue_has_four_regular 4 k 0 1 [s1, s2, s3, s4, s5]
      (2 * a1) (2 * a2) (2 * a3) (2 * a4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (h2t_mem a1 m1) (h2t_mem a2 m2) (h2t_mem a3 m3) (h2t_mem a4 m4)
  · have l1 := ht_lt a1 m1; have l2 := ht_lt a2 m2; have l3 := ht_lt a3 m3; have l4 := ht_lt a4 m4
    exact coset_four_same_residue_has_four_regular 4 k 2 0 [s1, s2, s3, s4, s5]
      (2 * a1) (2 * a2) (2 * a3) (2 * a4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (h2t_mem a1 m1) (h2t_mem a2 m2) (h2t_mem a3 m3) (h2t_mem a4 m4)
  · have le1 := ht_lt e1 (hsub e1 (by simp))
    have le2 := ht_lt e2 (hsub e2 (by simp))
    have lo1 := ht_lt o1 (hsub o1 (by simp))
    have lo2 := ht_lt o2 (hsub o2 (by simp))
    have lo3 := ht_lt o3 (hsub o3 (by simp))
    have hw_half := m_even_two_odds_three_odds_witness k e1 e2 o1 o2 o3 hk
      le1 le2 lo1 lo2 lo3 de (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      do12 do13 do23 pe1 pe2 po1 po2 po3
    have hw_lift := even_dilation_even_coset_lift (2 * k) [e1, e2, o1, o2, o3] hw_half
    rw [show 2 * (2 * k) = 4 * k by omega] at hw_lift
    refine HasFourRegularWitness_mono ?_ hw_lift
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact h2t_mem t (hsub t ht)
  · have le1 := ht_lt e1 (hsub e1 (by simp))
    have le2 := ht_lt e2 (hsub e2 (by simp))
    have le3 := ht_lt e3 (hsub e3 (by simp))
    have lo1 := ht_lt o1 (hsub o1 (by simp))
    have lo2 := ht_lt o2 (hsub o2 (by simp))
    let sh : Nat → Nat := fun t => (t + 2 * k - 1) % (2 * k)
    have hsh_props : ∀ t < 2 * k,
        sh t < 2 * k ∧ (sh t) % 2 = 1 - t % 2 ∧ (sh t + 1) % (2 * k) = t := by
      intro t htl
      dsimp [sh]
      refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
      · by_cases ht0 : t = 0
        · subst ht0
          rw [Nat.zero_add]
          have hm : (2 * k - 1) % (2 * k) = 2 * k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm]; omega
        · have hm : (t + 2 * k - 1) % (2 * k) = t - 1 := by
            rw [show t + 2 * k - 1 = (t - 1) + 2 * k by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm]; omega
      · rw [Nat.mod_add_mod, show t + 2 * k - 1 + 1 = t + 2 * k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt htl]
    have hsh_inj : ∀ x y, x < 2 * k → y < 2 * k → sh x = sh y → x = y := by
      intro x y hx hy heq
      have hc : (sh x + 1) % (2 * k) = (sh y + 1) % (2 * k) := congrArg (fun z => (z + 1) % (2 * k)) heq
      rwa [(hsh_props x hx).2.2, (hsh_props y hy).2.2] at hc
    have hw_shifted := m_even_two_odds_three_odds_witness k (sh o1) (sh o2) (sh e1) (sh e2) (sh e3) hk
      (hsh_props o1 lo1).1 (hsh_props o2 lo2).1
      (hsh_props e1 le1).1 (hsh_props e2 le2).1 (hsh_props e3 le3).1
      (fun h => do12 (hsh_inj _ _ lo1 lo2 h))
      (fun h => (by omega : o1 ≠ e1) (hsh_inj _ _ lo1 le1 h))
      (fun h => (by omega : o1 ≠ e2) (hsh_inj _ _ lo1 le2 h))
      (fun h => (by omega : o1 ≠ e3) (hsh_inj _ _ lo1 le3 h))
      (fun h => (by omega : o2 ≠ e1) (hsh_inj _ _ lo2 le1 h))
      (fun h => (by omega : o2 ≠ e2) (hsh_inj _ _ lo2 le2 h))
      (fun h => (by omega : o2 ≠ e3) (hsh_inj _ _ lo2 le3 h))
      (fun h => de12 (hsh_inj _ _ le1 le2 h))
      (fun h => de13 (hsh_inj _ _ le1 le3 h))
      (fun h => de23 (hsh_inj _ _ le2 le3 h))
      (by rw [(hsh_props o1 lo1).2.1, po1])
      (by rw [(hsh_props o2 lo2).2.1, po2])
      (by rw [(hsh_props e1 le1).2.1, pe1])
      (by rw [(hsh_props e2 le2).2.1, pe2])
      (by rw [(hsh_props e3 le3).2.1, pe3])
    have hw_reord : HasFourRegularWitness (2 * k) ([e1, e2, e3, o1, o2].map sh) := by
      refine HasFourRegularWitness_mono ?_ hw_shifted
      intro s hs
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hw_lift := even_dilation_odd_coset_shift_lift (2 * k) [e1, e2, e3, o1, o2] (by omega)
      (fun t ht => ht_lt t (hsub t ht)) hw_reord
    rw [show 2 * (2 * k) = 4 * k by omega] at hw_lift
    refine HasFourRegularWitness_mono ?_ hw_lift
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact h2t_mem t (hsub t ht)

/-! #### Shared `D_5` Matching Theorems on `4K2_M2` and `4DIVN_S5_ODD2` (`n = 2 * M`, 3 Even + 2 Odd) -/

theorem three_evens_two_odds_d4_iff
    (M r1 r2 o1 o2 u : Nat) (hM : 2 ≤ M)
    (_hr1_pos : 1 ≤ r1) (hr1_lt : r1 < M)
    (_hr2_pos : 1 ≤ r2) (hr2_lt : r2 < M)
    (ho1 : o1 % 2 = 1) (ho2 : o2 % 2 = 1)
    (hu : u < 2 * M) :
    isSelfLoopVertex (2 * M) [0, 2 * r1, 2 * r2, o1, o2] u ↔
      (u = 0 ∨ u = M ∨ u = r1 ∨ u = M + r1 ∨ u = r2 ∨ u = M + r2) := by
  unfold isSelfLoopVertex
  have hev : ((2 * u) % (2 * M)) % 2 = 0 := two_mul_mod_two_mul_even M u (by omega) hu
  constructor
  · rintro ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h2 | hc1 | hc2
    · by_cases hlt : u < M
      · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < M
      · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < M
      · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · rw [hc1] at hev; omega
    · rw [hc2] at hev; omega
  · intro hcases
    refine ⟨hu, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
    · left; simp
    · left; exact Nat.mod_self (2 * M)
    · right; left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show 2 * (M + r1) = 2 * r1 + 2 * M by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show 2 * (M + r2) = 2 * r2 + 2 * M by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem even_triple_two_odds_symmetric_has_four_regular
    (M r1 r2 o1 o2 : Nat) (hM : 3 ≤ M)
    (hr1_pos : 1 ≤ r1) (hr2_pos : 1 ≤ r2) (hr12_ne : r1 ≠ r2)
    (hsum : r1 + r2 = M)
    (ho1_lt : o1 < 2 * M) (ho2_lt : o2 < 2 * M)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2) :
    HasFourRegularWitness (2 * M) [0, 2 * r1, 2 * r2, o1, o2] := by
  apply d5_involutive_mate_of_base_and_one_layer (2 * M) 0 (2 * r1) (2 * r2) o1 o2
    (by omega) (by omega) (by omega) ho1_lt ho2_lt
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hdo
    0 0 (by simp) (by simp) (fun _ => False)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
  · intro u hu5 _ heq
    have h2u := (modMate_eq_self_iff (2 * M) 0 u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  · intro u hu5 hnd5
    have hu : u < 2 * M := hu5.1
    have hu_nd4 : ¬ (u = 0 ∨ u = M ∨ u = r1 ∨ u = M + r1 ∨ u = r2 ∨ u = M + r2) := fun c =>
      hu5.2 ((three_evens_two_odds_d4_iff M r1 r2 o1 o2 u (by omega) hr1_pos (by omega) hr2_pos (by omega) ho1_odd ho2_odd hu).mpr c)
    have hmate_eq : modMate (2 * M) 0 u = 2 * M - u := by unfold modMate; rw [if_false_eq (by omega)]; simp
    exfalso; apply hnd5
    refine ⟨by omega, fun hd4 => ?_⟩
    rcases (three_evens_two_odds_d4_iff M r1 r2 o1 o2 (modMate (2 * M) 0 u) (by omega) hr1_pos (by omega) hr2_pos (by omega) ho1_odd ho2_odd (by omega)).mp hd4
      with h | h | h | h | h | h <;> omega
  · intro _ h; exact False.elim h

theorem even_triple_two_odds_one_layer_bridge_has_four_regular
    (M r1 r2 o1 o2 : Nat) (hM : 3 ≤ M)
    (hr1_pos : 1 ≤ r1) (hr1_lt : r1 < M) (h2r1 : 2 * r1 ≠ M)
    (hr2_pos : 1 ≤ r2) (hr2_lt : r2 < M) (h2r2 : 2 * r2 ≠ M)
    (hr12_ne : r1 ≠ r2) (hsum_ne : r1 + r2 ≠ M)
    (ho1_lt : o1 < 2 * M) (ho2_lt : o2 < 2 * M)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2)
    (hbridge : ((2 * M - (r1 + r2)) ∈ [0, 2 * r1, 2 * r2, o1, o2]) ∨
               (((3 * M - (r1 + r2)) % (2 * M)) ∈ [0, 2 * r1, 2 * r2, o1, o2])) :
    HasFourRegularWitness (2 * M) [0, 2 * r1, 2 * r2, o1, o2] := by
  let S := [0, 2 * r1, 2 * r2, o1, o2]
  let P1 : Nat → Prop := fun u =>
    u = 2 * M - r1 ∨ u = M - r1 ∨ u = 2 * M - r2 ∨ u = M - r2
  have hP1_sub : ∀ u, P1 u → isDeg5Vertex (2 * M) S u := by
    intro u hp1
    have hu : u < 2 * M := by rcases hp1 with rfl | rfl | rfl | rfl <;> omega
    refine ⟨hu, fun hd4 => ?_⟩
    have hc := (three_evens_two_odds_d4_iff M r1 r2 o1 o2 u (by omega) hr1_pos hr1_lt hr2_pos hr2_lt ho1_odd ho2_odd hu).mp hd4
    rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hc with h | h | h | h | h | h <;> omega
  have hdef_in : ∀ u, isDeg5Vertex (2 * M) S u → ¬ isDeg5Vertex (2 * M) S (modMate (2 * M) 0 u) → P1 u := by
    intro u hu5 hnd5
    have hu : u < 2 * M := hu5.1
    have hu_nd4 : ¬ (u = 0 ∨ u = M ∨ u = r1 ∨ u = M + r1 ∨ u = r2 ∨ u = M + r2) := fun c =>
      hu5.2 ((three_evens_two_odds_d4_iff M r1 r2 o1 o2 u (by omega) hr1_pos hr1_lt hr2_pos hr2_lt ho1_odd ho2_odd hu).mpr c)
    have hmate_eq : modMate (2 * M) 0 u = 2 * M - u := by unfold modMate; rw [if_false_eq (by omega)]; simp
    by_cases hp1 : P1 u
    · exact hp1
    · exfalso; apply hnd5
      refine ⟨by omega, fun hd4 => ?_⟩
      have hc := (three_evens_two_odds_d4_iff M r1 r2 o1 o2 (modMate (2 * M) 0 u) (by omega) hr1_pos hr1_lt hr2_pos hr2_lt ho1_odd ho2_odd (by omega)).mp hd4
      dsimp [P1] at hp1
      rcases hc with h | h | h | h | h | h <;> omega
  have hs0_cl : ∀ u, P1 u → ¬ isDeg5Vertex (2 * M) S (modMate (2 * M) 0 u) ∨ P1 (modMate (2 * M) 0 u) := by
    intro u hp1; left; intro hd5
    have hmate_eq : modMate (2 * M) 0 u = 2 * M - u := by
      rcases hp1 with rfl | rfl | rfl | rfl <;> (unfold modMate; rw [if_false_eq (by omega)]; simp)
    have hc : modMate (2 * M) 0 u = 0 ∨ modMate (2 * M) 0 u = M ∨ modMate (2 * M) 0 u = r1 ∨
        modMate (2 * M) 0 u = M + r1 ∨ modMate (2 * M) 0 u = r2 ∨ modMate (2 * M) 0 u = M + r2 := by
      rcases hp1 with rfl | rfl | rfl | rfl <;> omega
    exact hd5.2 ((three_evens_two_odds_d4_iff M r1 r2 o1 o2 (modMate (2 * M) 0 u) (by omega) hr1_pos hr1_lt hr2_pos hr2_lt ho1_odd ho2_odd hd5.1).mpr hc)
  rcases hbridge with hgA | hgB
  · let gA := 2 * M - (r1 + r2)
    apply d5_involutive_mate_of_base_and_one_layer (2 * M) 0 (2 * r1) (2 * r2) o1 o2
      (by omega) (by omega) (by omega) ho1_lt ho2_lt
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hdo
      0 gA (by simp) hgA P1 hP1_sub
    · intro u hp1
      rcases hp1 with rfl | rfl | rfl | rfl
      · have : modMate (2 * M) gA (2 * M - r1) = 2 * M - r2 := by
          unfold modMate; dsimp [gA]; split <;> omega
        rw [this]; exact Or.inr (Or.inr (Or.inl rfl))
      · have : modMate (2 * M) gA (M - r1) = M - r2 := by
          unfold modMate; dsimp [gA]; split <;> omega
        rw [this]; exact Or.inr (Or.inr (Or.inr rfl))
      · have : modMate (2 * M) gA (2 * M - r2) = 2 * M - r1 := by
          unfold modMate; dsimp [gA]; split <;> omega
        rw [this]; exact Or.inl rfl
      · have : modMate (2 * M) gA (M - r2) = M - r1 := by
          unfold modMate; dsimp [gA]; split <;> omega
        rw [this]; exact Or.inr (Or.inl rfl)
    · intro u hp1
      rcases hp1 with rfl | rfl | rfl | rfl <;> (unfold modMate; dsimp [gA]; split <;> omega)
    · intro u hu5 _ heq
      have h2u := (modMate_eq_self_iff (2 * M) 0 u hu5.1 (by omega)).mp heq
      exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
    · exact hdef_in
    · exact hs0_cl
  · let gB := (3 * M - (r1 + r2)) % (2 * M)
    have hgB_val : (r1 + r2 < M ∧ gB = M - (r1 + r2)) ∨ (M < r1 + r2 ∧ gB = 3 * M - (r1 + r2)) := by
      dsimp [gB]
      by_cases hlt : r1 + r2 < M
      · left; refine ⟨hlt, ?_⟩
        rw [show 3 * M - (r1 + r2) = (M - (r1 + r2)) + 2 * M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · right; refine ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
    apply d5_involutive_mate_of_base_and_one_layer (2 * M) 0 (2 * r1) (2 * r2) o1 o2
      (by omega) (by omega) (by omega) ho1_lt ho2_lt
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hdo
      0 gB (by simp) hgB P1 hP1_sub
    · intro u hp1
      rcases hp1 with rfl | rfl | rfl | rfl
      · have : modMate (2 * M) gB (2 * M - r1) = M - r2 := by
          unfold modMate; rcases hgB_val with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; split <;> omega)
        rw [this]; exact Or.inr (Or.inr (Or.inr rfl))
      · have : modMate (2 * M) gB (M - r1) = 2 * M - r2 := by
          unfold modMate; rcases hgB_val with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; split <;> omega)
        rw [this]; exact Or.inr (Or.inr (Or.inl rfl))
      · have : modMate (2 * M) gB (2 * M - r2) = M - r1 := by
          unfold modMate; rcases hgB_val with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; split <;> omega)
        rw [this]; exact Or.inr (Or.inl rfl)
      · have : modMate (2 * M) gB (M - r2) = 2 * M - r1 := by
          unfold modMate; rcases hgB_val with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; split <;> omega)
        rw [this]; exact Or.inl rfl
    · intro u hp1
      rcases hp1 with rfl | rfl | rfl | rfl <;>
        (unfold modMate; rcases hgB_val with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; split <;> omega))
    · intro u hu5 _ heq
      have h2u := (modMate_eq_self_iff (2 * M) 0 u hu5.1 (by omega)).mp heq
      exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
    · exact hdef_in
    · exact hs0_cl

theorem mod4_2_m2_symmetric_evens_has_four_regular
    (k r1 r2 o1 o2 : Nat) (hk : 1 ≤ k)
    (hr1_pos : 1 ≤ r1) (hr2_pos : 1 ≤ r2) (hr12_ne : r1 ≠ r2)
    (hsum : r1 + r2 = 2 * k + 1)
    (ho1_lt : o1 < 4 * k + 2) (ho2_lt : o2 < 4 * k + 2)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2) :
    HasFourRegularWitness (4 * k + 2) [0, 2 * r1, 2 * r2, o1, o2] := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega] at ho1_lt ho2_lt ⊢
  exact even_triple_two_odds_symmetric_has_four_regular (2 * k + 1) r1 r2 o1 o2
    (by omega) hr1_pos hr2_pos hr12_ne hsum ho1_lt ho2_lt ho1_odd ho2_odd hdo

theorem mod4_2_m2_one_layer_bridge_has_four_regular
    (k r1 r2 o1 o2 : Nat) (hk : 1 ≤ k)
    (hr1_pos : 1 ≤ r1) (hr1_lt : r1 < 2 * k + 1)
    (hr2_pos : 1 ≤ r2) (hr2_lt : r2 < 2 * k + 1)
    (hr12_ne : r1 ≠ r2) (hsum_ne : r1 + r2 ≠ 2 * k + 1)
    (ho1_lt : o1 < 4 * k + 2) (ho2_lt : o2 < 4 * k + 2)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2)
    (hbridge : ((4 * k + 2 - (r1 + r2)) ∈ [0, 2 * r1, 2 * r2, o1, o2]) ∨
               (((6 * k + 3 - (r1 + r2)) % (4 * k + 2)) ∈ [0, 2 * r1, 2 * r2, o1, o2])) :
    HasFourRegularWitness (4 * k + 2) [0, 2 * r1, 2 * r2, o1, o2] := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega] at ho1_lt ho2_lt hbridge ⊢
  rw [show 6 * k + 3 = 3 * (2 * k + 1) by omega] at hbridge
  exact even_triple_two_odds_one_layer_bridge_has_four_regular (2 * k + 1) r1 r2 o1 o2
    (by omega) hr1_pos hr1_lt (by omega) hr2_pos hr2_lt (by omega) hr12_ne hsum_ne
    ho1_lt ho2_lt ho1_odd ho2_odd hdo hbridge

theorem div4_odd2_symmetric_evens_has_four_regular
    (k r1 r2 o1 o2 : Nat) (hk : 2 ≤ k)
    (hr1_pos : 1 ≤ r1) (hr2_pos : 1 ≤ r2) (hr12_ne : r1 ≠ r2)
    (hsum : r1 + r2 = 2 * k)
    (ho1_lt : o1 < 4 * k) (ho2_lt : o2 < 4 * k)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2) :
    HasFourRegularWitness (4 * k) [0, 2 * r1, 2 * r2, o1, o2] := by
  rw [show 4 * k = 2 * (2 * k) by omega] at ho1_lt ho2_lt ⊢
  exact even_triple_two_odds_symmetric_has_four_regular (2 * k) r1 r2 o1 o2
    (by omega) hr1_pos hr2_pos hr12_ne hsum ho1_lt ho2_lt ho1_odd ho2_odd hdo

theorem div4_odd2_one_layer_bridge_has_four_regular
    (k r1 r2 o1 o2 : Nat) (hk : 2 ≤ k)
    (hr1_pos : 1 ≤ r1) (hr1_lt : r1 < 2 * k) (hr1_ne : r1 ≠ k)
    (hr2_pos : 1 ≤ r2) (hr2_lt : r2 < 2 * k) (hr2_ne : r2 ≠ k)
    (hr12_ne : r1 ≠ r2) (hsum_ne : r1 + r2 ≠ 2 * k)
    (ho1_lt : o1 < 4 * k) (ho2_lt : o2 < 4 * k)
    (ho1_odd : o1 % 2 = 1) (ho2_odd : o2 % 2 = 1) (hdo : o1 ≠ o2)
    (hbridge : ((4 * k - (r1 + r2)) ∈ [0, 2 * r1, 2 * r2, o1, o2]) ∨
               (((6 * k - (r1 + r2)) % (4 * k)) ∈ [0, 2 * r1, 2 * r2, o1, o2])) :
    HasFourRegularWitness (4 * k) [0, 2 * r1, 2 * r2, o1, o2] := by
  rw [show 4 * k = 2 * (2 * k) by omega] at ho1_lt ho2_lt hbridge ⊢
  rw [show 6 * k = 3 * (2 * k) by omega] at hbridge
  exact even_triple_two_odds_one_layer_bridge_has_four_regular (2 * k) r1 r2 o1 o2
    (by omega) hr1_pos hr1_lt (by omega) hr2_pos hr2_lt (by omega) hr12_ne hsum_ne
    ho1_lt ho2_lt ho1_odd ho2_odd hdo hbridge


-- ============================================================================
-- Module Section: Sec3a_top
-- ============================================================================
/-! ### 3. General-`K` `A_3` Non-Spanning Closure via Lemma A (`B = {x0}`) and Two-Defect Quotient Twin-Layer Bridges -/

/-- **Boundary Lemma `K >= 1` (`A3_K_pos_of_mod_ne_zero`)**:
    When `d >= 3` is odd and `x0 % d != 0`, `dp = d / gcd(x0, d) >= 3` is odd, so `K = (dp - 1) / 2 >= 1` (`K = 0` is impossible). -/
theorem A3_K_pos_of_mod_ne_zero
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1) (hx_nd : x0 % d ≠ 0) :
    let g := Nat.gcd x0 d
    let dp := d / g
    let K := (dp - 1) / 2
    1 ≤ g ∧ g % 2 = 1 ∧ dp % 2 = 1 ∧ dp = 2 * K + 1 ∧ 1 ≤ K := by
  dsimp only
  rcases gcd_div_left_right d x0 (by omega) with ⟨hg_pos, _, _, hd_eq, hx_eq, _⟩
  rw [Nat.gcd_comm] at hg_pos hd_eq hx_eq
  generalize hg_def : Nat.gcd x0 d = g at hg_pos hd_eq hx_eq
  generalize hdp_def : d / g = dp at hd_eq
  generalize hxp_def : x0 / g = xp at hx_eq
  have hg_odd : g % 2 = 1 := by
    by_cases he : g % 2 = 0
    · have : (g * dp) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.zero_mul, Nat.zero_mod]
      rw [← hd_eq] at this; omega
    · omega
  have hdp_odd : dp % 2 = 1 := by
    by_cases he : dp % 2 = 0
    · have : (g * dp) % 2 = 0 := by rw [Nat.mul_mod, he, Nat.mul_zero, Nat.zero_mod]
      rw [← hd_eq] at this; omega
    · omega
  have hdp_ge3 : 3 ≤ dp := by
    by_cases h3 : 3 ≤ dp
    · exact h3
    · exfalso
      have hdp1 : dp = 1 := by omega
      rw [hdp1, Nat.mul_one] at hd_eq
      rw [← hd_eq] at hx_eq
      have : x0 % d = 0 := by rw [hx_eq, Nat.mul_mod_right]
      exact hx_nd this
  exact ⟨hg_pos, hg_odd, hdp_odd, by omega, by omega⟩

/-- **Boundary Lemma `K = 1` (`A3_K1_ab_bounds`)**:
    At `K = 1` (`dp = 3`), `x0 % d != 0` and `3 * (x0 % d) != 2 * d` force `(x0 / gcd(x0, d)) % 3 = 1`,
    giving `(a, b) = (0, 1)` with `a <= 1` and `b <= 1`. -/
theorem A3_K1_ab_bounds
    (d x0 : Nat) (hd : 3 ≤ d) (_hd_odd : d % 2 = 1)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d)
    (hK1 : (d / Nat.gcd x0 d - 1) / 2 = 1) :
    let g := Nat.gcd x0 d
    let xp := x0 / g
    xp % 3 = 1 ∧ (xp + 2) % 3 = 0 ∧ (xp + 2) % 3 ≤ 1 ∧ xp % 3 ≤ 1 := by
  dsimp only
  rcases A3_K_pos_of_mod_ne_zero d x0 hd _hd_odd hx_nd with ⟨hg_pos, _, _, hdp_split, _⟩
  rcases gcd_div_left_right d x0 (by omega) with ⟨_, _, _, hd_eq, hx_eq, _⟩
  rw [Nat.gcd_comm] at hd_eq hx_eq
  generalize hg_def : Nat.gcd x0 d = g at hg_pos hdp_split hd_eq hx_eq hK1
  generalize hdp_def : d / g = dp at hdp_split hd_eq hK1
  generalize hxp_def : x0 / g = xp at hx_eq
  have hdp3 : dp = 3 := by omega
  rw [hdp3] at hd_eq
  have hmod_x0 : x0 % d = g * (xp % 3) := by
    rw [hx_eq, hd_eq, Nat.mul_mod_mul_left]
  have hxp_ne0 : xp % 3 ≠ 0 := by
    intro h0; apply hx_nd; rw [hmod_x0, h0, Nat.mul_zero]
  have hxp_ne2 : xp % 3 ≠ 2 := by
    intro h2; apply hx_n2d; rw [hmod_x0, h2, hd_eq]; omega
  have hxp1 : xp % 3 = 1 := by omega
  exact ⟨hxp1, by omega, by omega, by omega⟩

/-- **Boundary Lemma `K >= 2` (`A3_Kge2_ab_bounds`)**:
    When `K >= 2`, `a = (xp + 2) % 3 <= 2 <= K` and `b = xp % 3 <= 2 <= K`. -/
theorem A3_Kge2_ab_bounds (xp K : Nat) (hK : 2 ≤ K) :
    (xp + 2) % 3 ≤ K ∧ xp % 3 ≤ K := by
  omega

def a3UseY (a b K j : Nat) : Bool :=
  if j < a then true else if K ≤ j then if j < K + b then true else false else false

def a3TMid (a b K j : Nat) : Nat :=
  (if j ≤ a then j else a) + (if j ≤ K then 0 else if j - K ≤ b then j - K else b)

def a3Raw (d x0 a b K j : Nat) : Nat :=
  (d + 6 * d - x0) + j * (3 * d + 6 * d - 2 * x0) + a3TMid a b K j * (4 * d)

def a3Cur (d x0 a b K j : Nat) : Nat :=
  (a3Raw d x0 a b K j) % (6 * d)

def a3Val (d x0 y0 a b K j : Nat) : Nat :=
  modMate (6 * d) (if a3UseY a b K j = true then 2 * y0 else 2 * x0) (a3Cur d x0 a b K j)

theorem a3TMid_succ (a b K j : Nat) (ha : a ≤ K) (_hb : b ≤ K) :
    a3TMid a b K (j + 1) = a3TMid a b K j + (if a3UseY a b K j = true then 1 else 0) := by
  unfold a3TMid a3UseY
  by_cases hja : j < a
  · rw [if_true_eq hja, if_true_eq rfl,
        if_true_eq (show j + 1 ≤ a by omega), if_true_eq (show j + 1 ≤ K by omega),
        if_true_eq (show j ≤ a by omega), if_true_eq (show j ≤ K by omega)]
  · rw [if_false_eq hja, if_false_eq (show ¬ j + 1 ≤ a by omega)]
    have hfirst : (if j ≤ a then j else a) = a := by split <;> omega
    rw [hfirst]
    by_cases hjk : K ≤ j
    · rw [if_true_eq hjk, if_false_eq (show ¬ j + 1 ≤ K by omega)]
      have hsec_k : (if j ≤ K then 0 else if j - K ≤ b then j - K else b) =
          (if j - K ≤ b then j - K else b) := by
        split
        · split <;> omega
        · rfl
      rw [hsec_k]
      by_cases hjb : j < K + b
      · rw [if_true_eq hjb, if_true_eq rfl,
            if_true_eq (show j + 1 - K ≤ b by omega), if_true_eq (show j - K ≤ b by omega)]
        omega
      · rw [if_false_eq hjb, if_false_eq (fun h => Bool.noConfusion h),
            if_false_eq (show ¬ j + 1 - K ≤ b by omega)]
        have hjb2 : (if j - K ≤ b then j - K else b) = b := by split <;> omega
        rw [hjb2, Nat.add_zero]
    · rw [if_false_eq hjk, if_false_eq (fun h => Bool.noConfusion h),
          if_true_eq (show j ≤ K by omega), if_true_eq (show j + 1 ≤ K by omega)]

theorem a3Raw_mod_d_identity (d x0 a b K j : Nat) (hx2 : x0 < 3 * d) :
    (2 * j + 1) * x0 + a3Raw d x0 a b K j = d * (7 + 9 * j + 4 * a3TMid a b K j) := by
  unfold a3Raw
  have hj_term : j * (3 * d + 6 * d - 2 * x0) + (2 * j) * x0 = j * (9 * d) := by
    calc j * (3 * d + 6 * d - 2 * x0) + (2 * j) * x0
      _ = j * (9 * d - 2 * x0) + j * (2 * x0) := by
          congr 1
          · congr 1; omega
          · ac_rfl
      _ = j * ((9 * d - 2 * x0) + 2 * x0) := (Nat.mul_add j _ _).symm
      _ = j * (9 * d) := by congr 1; omega
  have h1 : (2 * j + 1) * x0 = (2 * j) * x0 + x0 := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : j * (9 * d) = d * (9 * j) := by ac_rfl
  have h3 : a3TMid a b K j * (4 * d) = d * (4 * a3TMid a b K j) := by ac_rfl
  have h4 : d * (7 + 9 * j + 4 * a3TMid a b K j) = d * 7 + d * (9 * j) + d * (4 * a3TMid a b K j) := by
    rw [Nat.mul_add, Nat.mul_add]
  omega

theorem a3Raw_parity_identity (d x0 a b K j : Nat) (hd_odd : d % 2 = 1) (hx2 : x0 < 3 * d) :
    (a3Raw d x0 a b K j + x0 + j) % 2 = 1 := by
  unfold a3Raw
  have h7d : (d + 6 * d - x0) + x0 = 7 * d := by omega
  have hj_ev : (j * (3 * d + 6 * d - 2 * x0) + j) % 2 = 0 := by
    have hrew : j * (3 * d + 6 * d - 2 * x0) + j = j * ((9 * d + 1) - 2 * x0) := by
      calc j * (3 * d + 6 * d - 2 * x0) + j
        _ = j * (9 * d - 2 * x0) + j * 1 := by rw [Nat.mul_one]; congr 2; omega
        _ = j * ((9 * d - 2 * x0) + 1) := (Nat.mul_add j _ 1).symm
        _ = j * ((9 * d + 1) - 2 * x0) := by congr 1; omega
    have hev2 : ((9 * d + 1) - 2 * x0) % 2 = 0 := by omega
    rw [hrew, Nat.mul_mod, hev2, Nat.mul_zero, Nat.zero_mod]
  have ht_ev : (a3TMid a b K j * (4 * d)) % 2 = 0 := by
    rw [Nat.mul_mod, show (4 * d) % 2 = 0 by omega, Nat.mul_zero, Nat.zero_mod]
  have htot : ((d + 6 * d - x0) + j * (3 * d + 6 * d - 2 * x0) + a3TMid a b K j * (4 * d) + x0 + j) =
      7 * d + (j * (3 * d + 6 * d - 2 * x0) + j) + a3TMid a b K j * (4 * d) := by omega
  rw [htot, Nat.add_mod (7 * d + _), Nat.add_mod (7 * d), hj_ev, ht_ev]
  have h7 : (7 * d) % 2 = 1 := by omega
  rw [h7]

theorem a3_d4_iff (d x0 y0 u : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hy1 : 1 ≤ y0) (hy2 : y0 < 3 * d)
    (hu : u < 6 * d) :
    isSelfLoopVertex (6 * d) [3 * d, 2 * d, 4 * d, 2 * x0, 2 * y0] u ↔
      (u = d ∨ u = 4 * d ∨ u = 2 * d ∨ u = 5 * d ∨
       u = x0 ∨ u = 3 * d + x0 ∨ u = y0 ∨ u = 3 * d + y0) := by
  unfold isSelfLoopVertex
  have hev : ((2 * u) % (6 * d)) % 2 = 0 := by
    by_cases hlt : u < 3 * d
    · have hm : (2 * u) % (6 * d) = 2 * u := Nat.mod_eq_of_lt (by omega)
      rw [hm]; omega
    · have hm : (2 * u) % (6 * d) = 2 * u - 6 * d := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [hm]; omega
  constructor
  · rintro ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h3d | h2d | h4d | h2x | h2y
    · rw [h3d] at hev; omega
    · by_cases hlt : u < 3 * d
      · have hm : (2 * u) % (6 * d) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (6 * d) = 2 * u - 6 * d := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < 3 * d
      · have hm : (2 * u) % (6 * d) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (6 * d) = 2 * u - 6 * d := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < 3 * d
      · have hm : (2 * u) % (6 * d) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (6 * d) = 2 * u - 6 * d := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hlt : u < 3 * d
      · have hm : (2 * u) % (6 * d) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hm : (2 * u) % (6 * d) = 2 * u - 6 * d := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
  · intro hcases
    refine ⟨hu, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
    · right; left; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show 2 * (4 * d) = 2 * d + 6 * d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show 2 * (2 * d) = 4 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show 2 * (5 * d) = 4 * d + 6 * d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; left; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; left; rw [show 2 * (3 * d + x0) = 2 * x0 + 6 * d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; right; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; right; rw [show 2 * (3 * d + y0) = 2 * y0 + 6 * d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem a3_adj_x0_iff (d x0 u : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hu : u < 6 * d) :
    let y0 := (x0 + d) % (3 * d)
    CayleyPlusAdj (6 * d) [3 * d, 2 * d, 4 * d, 2 * x0, 2 * y0] u x0 ↔
      (u = 3 * d - x0 ∨ u = 4 * d - x0 ∨ u = x0 + 2 * d ∨
       u = (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0)) := by
  dsimp only
  have hy_cases : (x0 < 2 * d ∧ (x0 + d) % (3 * d) = x0 + d) ∨
      (2 * d ≤ x0 ∧ (x0 + d) % (3 * d) = x0 - 2 * d) := by
    by_cases hlt : x0 < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hx_ne_d : x0 ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  unfold CayleyPlusAdj
  constructor
  · rintro ⟨_, _, hne, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm1 | hm2 | hm3 | hm4 | hm5
    · rw [add_mod_eq_iff (6 * d) u x0 (3 * d) hu (by omega) (by omega)] at hm1
      exact Or.inl (by omega)
    · rw [add_mod_eq_iff (6 * d) u x0 (2 * d) hu (by omega) (by omega)] at hm2
      right; right; right; split <;> omega
    · rw [add_mod_eq_iff (6 * d) u x0 (4 * d) hu (by omega) (by omega)] at hm3
      exact Or.inr (Or.inl (by omega))
    · rw [add_mod_eq_iff (6 * d) u x0 (2 * x0) hu (by omega) (by omega)] at hm4
      omega
    · rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy, add_mod_eq_iff (6 * d) u x0 (2 * (x0 + d)) hu (by omega) (by omega)] at hm5
        exact Or.inr (Or.inr (Or.inl (by omega)))
      · rw [hy, add_mod_eq_iff (6 * d) u x0 (2 * (x0 - 2 * d)) hu (by omega) (by omega)] at hm5
        exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro hcases
    refine ⟨hu, by omega, ?_, ?_⟩
    · rcases hcases with h | h | h | h
      · omega
      · omega
      · omega
      · split at h <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
      · left; rw [show 3 * d - x0 + x0 = 3 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
      · right; right; left; rw [show 4 * d - x0 + x0 = 4 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
      · right; right; right; right
        rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
        · rw [hy, show x0 + 2 * d + x0 = 2 * (x0 + d) by omega]; exact Nat.mod_eq_of_lt (by omega)
        · rw [hy, show x0 + 2 * d + x0 = 2 * (x0 - 2 * d) + 6 * d by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
      · right; left
        split
        · rw [show 2 * d - x0 + x0 = 2 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
        · rw [show 8 * d - x0 + x0 = 2 * d + 6 * d by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)



-- ============================================================================
-- Module Section: Sec3a_m1
-- ============================================================================
private theorem cancel_add_right_mod (A B C N : Nat) (hmod : (A + C) % N = (B + C) % N) :
    A % N = B % N := by
  have hhalf : ∀ X Y : Nat, X ≤ Y → (X + C) % N = (Y + C) % N → X % N = Y % N := by
    intro X Y hle hm
    have h1 := (Nat.div_add_mod (Y + C) N).symm
    have h2 := (Nat.div_add_mod (X + C) N).symm
    have hmul : N * ((Y + C) / N - (X + C) / N) =
        N * ((Y + C) / N) - N * ((X + C) / N) := Nat.mul_sub_left_distrib _ _ _
    have hY : Y = X + N * ((Y + C) / N - (X + C) / N) := by omega
    rw [hY, Nat.add_mul_mod_self_left]
  by_cases hle : A ≤ B
  · exact hhalf A B hle hmod
  · exact (hhalf B A (by omega) hmod.symm).symm

def a3Y0 (d x0 : Nat) : Nat := (x0 + d) % (3 * d)
def a3S (d x0 : Nat) : List Nat := [3 * d, 2 * d, 4 * d, 2 * x0, 2 * a3Y0 d x0]
def a3K (d x0 : Nat) : Nat := (d / Nat.gcd x0 d - 1) / 2
def a3A (d x0 : Nat) : Nat := (x0 / Nat.gcd x0 d + 2) % 3
def a3B (d x0 : Nat) : Nat := (x0 / Nat.gcd x0 d) % 3

theorem a3_active_iff
    (d x0 u : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d) (hx_nd : x0 % d ≠ 0) :
    activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u ↔
      (u < 6 * d ∧
       u ≠ d ∧ u ≠ 4 * d ∧ u ≠ 2 * d ∧ u ≠ 5 * d ∧
       u ≠ x0 ∧ u ≠ 3 * d + x0 ∧ u ≠ a3Y0 d x0 ∧ u ≠ 3 * d + a3Y0 d x0 ∧
       u ≠ 3 * d - x0 ∧ u ≠ 4 * d - x0 ∧ u ≠ x0 + 2 * d ∧
       u ≠ (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0)) := by
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hy_bounds : 1 ≤ a3Y0 d x0 ∧ a3Y0 d x0 < 3 * d := by
    unfold a3Y0
    by_cases hlt : x0 < 2 * d
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  unfold activeDeg5 isDeg5Vertex a3S
  by_cases hu : u < 6 * d
  · rw [a3_d4_iff d x0 (a3Y0 d x0) u hd hd_odd hx1 hx2 hy_bounds.1 hy_bounds.2 hu]
    constructor
    · rintro ⟨⟨_, hnd4⟩, hnx0, hnadj⟩
      have hna : ¬ (u = 3 * d - x0 ∨ u = 4 * d - x0 ∨ u = x0 + 2 * d ∨
          u = (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0)) :=
        fun c => hnadj x0 rfl ((a3_adj_x0_iff d x0 u hd hd_odd hx1 hx2 hx_nd hu).mpr c)
      exact ⟨hu,
        fun h => hnd4 (Or.inl h),
        fun h => hnd4 (Or.inr (Or.inl h)),
        fun h => hnd4 (Or.inr (Or.inr (Or.inl h))),
        fun h => hnd4 (Or.inr (Or.inr (Or.inr (Or.inl h)))),
        hnx0,
        fun h => hnd4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        fun h => hnd4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        fun h => hnd4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        fun h => hna (Or.inl h),
        fun h => hna (Or.inr (Or.inl h)),
        fun h => hna (Or.inr (Or.inr (Or.inl h))),
        fun h => hna (Or.inr (Or.inr (Or.inr h)))⟩
    · rintro ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨⟨hu, fun hc => by rcases hc with c | c | c | c | c | c | c | c <;> contradiction⟩, h5, ?_⟩
      intro v hv hadj; rw [hv] at hadj
      have hc := (a3_adj_x0_iff d x0 u hd hd_odd hx1 hx2 hx_nd hu).mp hadj
      rcases hc with c | c | c | c <;> contradiction
  · constructor
    · intro h; exact False.elim (hu h.1.1)
    · intro h; exact False.elim (hu h.1)

theorem a3_chain_arithmetic
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    let y0 := a3Y0 d x0
    let K := a3K d x0
    let a := a3A d x0
    let b := a3B d x0
    1 ≤ K ∧
    ((x0 < 2 * d ∧ y0 = x0 + d) ∨ (2 * d ≤ x0 ∧ y0 = x0 - 2 * d)) ∧
    (1 ≤ y0 ∧ y0 < 3 * d ∧ y0 ≠ x0 ∧ y0 % d = x0 % d) ∧
    (∀ m, 1 ≤ m → m < 2 * K + 1 → (m * x0) % d ≠ 0 ∧ ((2 * m) * x0) % d ≠ 0) ∧
    (∀ j, a3Cur d x0 a b K j < 6 * d ∧ a3Val d x0 y0 a b K j < 6 * d) ∧
    (∀ j, (a3Val d x0 y0 a b K j + a3Cur d x0 a b K (j + 1)) % (6 * d) = 3 * d) ∧
    (∀ j, ((2 * j + 1) * x0 + a3Cur d x0 a b K j) % d = 0) ∧
    (∀ j, (a3Val d x0 y0 a b K j) % d = ((2 * j + 3) * x0) % d) ∧
    (∀ j, (a3Cur d x0 a b K j + x0 + j) % 2 = 1 ∧ (a3Val d x0 y0 a b K j + x0 + j) % 2 = 1) ∧
    (a3Cur d x0 a b K K) % (3 * d) = 0 ∧
    (a3Val d x0 y0 a b K (K - 1)) % (3 * d) = 0 ∧
    a3Cur d x0 a b K 0 = (if x0 ≤ d then d - x0 else 7 * d - x0) ∧
    a3Val d x0 y0 a b K (2 * K - 1) = 6 * d - x0 := by
  dsimp only
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hy_cases : (x0 < 2 * d ∧ a3Y0 d x0 = x0 + d) ∨ (2 * d ≤ x0 ∧ a3Y0 d x0 = x0 - 2 * d) := by
    unfold a3Y0
    by_cases hlt : x0 < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hy_bounds : 1 ≤ a3Y0 d x0 ∧ a3Y0 d x0 < 3 * d ∧ a3Y0 d x0 ≠ x0 ∧ (a3Y0 d x0) % d = x0 % d := by
    rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
    · refine ⟨by omega, by omega, by omega, ?_⟩; rw [hy, Nat.add_mod_right]
    · refine ⟨by omega, by omega, by omega, ?_⟩
      let y := a3Y0 d x0
      have hxy : x0 = y + d * 2 := by omega
      change y % d = x0 % d
      rw [hxy, Nat.add_mul_mod_self_left]
  have h2y0_mod6d : (2 * x0 + 2 * d) % (6 * d) = 2 * a3Y0 d x0 := by
    rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy, show 2 * x0 + 2 * d = 2 * (x0 + d) by omega]; exact Nat.mod_eq_of_lt (by omega)
    · rw [hy, show 2 * x0 + 2 * d = 2 * (x0 - 2 * d) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rcases A3_K_pos_of_mod_ne_zero d x0 hd hd_odd hx_nd with ⟨hg_pos, _, hdp_odd, hdp_split, hK_pos⟩
  rcases gcd_div_left_right d x0 (by omega) with ⟨_, _, _, hd_eq, hx_eq, hcop_dpxp⟩
  have hg_comm : Nat.gcd d x0 = Nat.gcd x0 d := Nat.gcd_comm d x0
  rw [hg_comm] at hd_eq hx_eq hcop_dpxp
  have hab_bounds : a3A d x0 ≤ a3K d x0 ∧ a3B d x0 ≤ a3K d x0 := by
    unfold a3A a3B a3K
    by_cases hK1 : (d / Nat.gcd x0 d - 1) / 2 = 1
    · rcases A3_K1_ab_bounds d x0 hd hd_odd hx_nd hx_n2d hK1 with ⟨_, _, ha1, hb1⟩
      rw [hK1]; exact ⟨ha1, hb1⟩
    · exact A3_Kge2_ab_bounds _ _ (by omega)
  unfold a3A a3B a3K at hab_bounds ⊢
  generalize hg_def : Nat.gcd x0 d = g at hg_pos hdp_odd hdp_split hK_pos hd_eq hx_eq hcop_dpxp hab_bounds ⊢
  generalize hdp_def : d / g = dp at hdp_odd hdp_split hK_pos hd_eq hcop_dpxp hab_bounds ⊢
  generalize hxp_def : x0 / g = xp at hx_eq hcop_dpxp hab_bounds ⊢
  generalize hK_def : (dp - 1) / 2 = K at hdp_split hK_pos hab_bounds ⊢
  let a := (xp + 2) % 3
  let b := xp % 3
  let y0 := a3Y0 d x0
  have ha_le : a ≤ K := hab_bounds.1
  have hb_le : b ≤ K := hab_bounds.2
  have hord_both : ∀ m, 1 ≤ m → m < 2 * K + 1 → (m * x0) % d ≠ 0 ∧ ((2 * m) * x0) % d ≠ 0 := by
    intro m hm1 hm2
    rw [← hdp_split] at hm2
    refine ⟨?_, ?_⟩
    · intro h0
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
      have hc1 : g * (m * xp) = g * (dp * c) := by
        calc g * (m * xp) = m * (g * xp) := by ac_rfl
          _ = m * x0 := by rw [← hx_eq]
          _ = d * c := hc
          _ = (g * dp) * c := by rw [← hd_eq]
          _ = g * (dp * c) := by ac_rfl
      exact not_dvd_mul_of_coprime_lt m dp xp hcop_dpxp hm1 hm2
        ⟨c, Nat.mul_left_cancel (by omega : 0 < g) hc1⟩
    · intro h0
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
      have hc1 : g * ((2 * m) * xp) = g * (dp * c) := by
        calc g * ((2 * m) * xp) = (2 * m) * (g * xp) := by ac_rfl
          _ = (2 * m) * x0 := by rw [← hx_eq]
          _ = d * c := hc
          _ = (g * dp) * c := by rw [← hd_eq]
          _ = g * (dp * c) := by ac_rfl
      have hc2 : (2 * m) * xp = dp * c := Nat.mul_left_cancel (by omega : 0 < g) hc1
      have hcop_dp2 : Nat.Coprime dp 2 := by
        unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, hdp_odd]; exact Nat.gcd_one_left 2
      have hcop_dp_2xp : Nat.gcd dp (2 * xp) = 1 := Nat.Coprime.mul_right hcop_dp2 hcop_dpxp
      exact not_dvd_mul_of_coprime_lt m dp (2 * xp) hcop_dp_2xp hm1 hm2
        ⟨c, by calc m * (2 * xp) = (2 * m) * xp := by ac_rfl
                _ = dp * c := hc2⟩
  have hcur_lt : ∀ j, a3Cur d x0 a b K j < 6 * d := fun _ => Nat.mod_lt _ (by omega)
  have hval_lt : ∀ j, a3Val d x0 y0 a b K j < 6 * d := by
    intro j; unfold a3Val
    have hs_lt : (if a3UseY a b K j = true then 2 * y0 else 2 * x0) < 6 * d := by
      have := hy_bounds.2.1; split <;> omega
    exact modMate_lt (6 * d) _ _ (hcur_lt j) hs_lt
  have hcur_val_sum : ∀ j,
      (a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % (6 * d) =
        (if a3UseY a b K j = true then 2 * y0 else 2 * x0) := by
    intro j; unfold a3Val
    have hs_lt : (if a3UseY a b K j = true then 2 * y0 else 2 * x0) < 6 * d := by
      have := hy_bounds.2.1; split <;> omega
    exact modMate_sum (6 * d) _ _ (hcur_lt j) hs_lt
  have hstep_sum_3d : ∀ j,
      (a3Val d x0 y0 a b K j + a3Cur d x0 a b K (j + 1)) % (6 * d) = 3 * d := by
    intro j
    have ht_succ := a3TMid_succ a b K j ha_le hb_le
    by_cases huse : a3UseY a b K j = true
    · rw [if_true_eq huse] at ht_succ
      have hraw_succ : a3Raw d x0 a b K (j + 1) = a3Raw d x0 a b K j + (7 * d - 2 * x0) + 6 * d := by
        unfold a3Raw
        rw [ht_succ, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hcur_succ : a3Cur d x0 a b K (j + 1) = (a3Cur d x0 a b K j + (7 * d - 2 * x0)) % (6 * d) := by
        unfold a3Cur
        rw [hraw_succ, Nat.add_mod_right, Nat.mod_add_mod]
      rw [hcur_succ, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm (a3Val d x0 y0 a b K j),
          ← Nat.mod_add_mod, hcur_val_sum j, if_true_eq huse, ← h2y0_mod6d, Nat.mod_add_mod,
          show (2 * x0 + 2 * d) + (7 * d - 2 * x0) = 3 * d + 6 * d by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_false_eq huse] at ht_succ
      have ht_s : a3TMid a b K (j + 1) = a3TMid a b K j := by omega
      have hraw_succ : a3Raw d x0 a b K (j + 1) = a3Raw d x0 a b K j + (9 * d - 2 * x0) := by
        unfold a3Raw
        rw [ht_s, Nat.add_mul, Nat.one_mul]
        omega
      have hcur_succ : a3Cur d x0 a b K (j + 1) = (a3Cur d x0 a b K j + (9 * d - 2 * x0)) % (6 * d) := by
        unfold a3Cur
        rw [hraw_succ, Nat.mod_add_mod]
      rw [hcur_succ, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm (a3Val d x0 y0 a b K j),
          ← Nat.mod_add_mod, hcur_val_sum j, if_false_eq huse,
          show 2 * x0 + (9 * d - 2 * x0) = 3 * d + 6 * d by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hcur_mod_d : ∀ j, ((2 * j + 1) * x0 + a3Cur d x0 a b K j) % d = 0 := by
    intro j; unfold a3Cur
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨6, by omega⟩, ← Nat.add_mod,
        a3Raw_mod_d_identity d x0 a b K j hx2, Nat.mul_mod_right]
  have hval_mod_d : ∀ j, (a3Val d x0 y0 a b K j) % d = ((2 * j + 3) * x0) % d := by
    intro j
    have hcv_d : (a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % d = (2 * x0) % d := by
      have hc : ((a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % (6 * d)) % d =
          (if a3UseY a b K j = true then 2 * y0 else 2 * x0) % d := by rw [hcur_val_sum j]
      rw [Nat.mod_mod_of_dvd _ ⟨6, by omega⟩] at hc
      rw [hc]; split
      · rw [Nat.mul_mod, hy_bounds.2.2.2, ← Nat.mul_mod]
      · rfl
    have hadd : ((2 * j + 1) * x0 + a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % d =
        ((2 * j + 3) * x0) % d := by
      calc ((2 * j + 1) * x0 + a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % d
        _ = ((2 * j + 1) * x0 + (a3Cur d x0 a b K j + a3Val d x0 y0 a b K j)) % d := by rw [Nat.add_assoc]
        _ = (((2 * j + 1) * x0) % d + ((a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % d)) % d := by rw [Nat.add_mod]
        _ = (((2 * j + 1) * x0) % d + (2 * x0) % d) % d := by rw [hcv_d]
        _ = ((2 * j + 1) * x0 + 2 * x0) % d := by rw [← Nat.add_mod]
        _ = ((2 * j + 3) * x0) % d := by
            rw [← Nat.add_mul]
    rw [Nat.add_mod, hcur_mod_d j, Nat.zero_add, Nat.mod_mod] at hadd
    exact hadd
  have hcur_parity : ∀ j, (a3Cur d x0 a b K j + x0 + j) % 2 = 1 := by
    intro j; unfold a3Cur
    rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨3 * d, by omega⟩, ← Nat.add_mod, ← Nat.add_assoc]
    exact a3Raw_parity_identity d x0 a b K j hd_odd hx2
  have hval_parity : ∀ j, (a3Val d x0 y0 a b K j + x0 + j) % 2 = 1 := by
    intro j
    have hcv2 : (a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % 2 = 0 := by
      have hc : ((a3Cur d x0 a b K j + a3Val d x0 y0 a b K j) % (6 * d)) % 2 =
          (if a3UseY a b K j = true then 2 * y0 else 2 * x0) % 2 := by rw [hcur_val_sum j]
      rw [Nat.mod_mod_of_dvd _ ⟨3 * d, by omega⟩] at hc
      rw [hc]; split <;> exact Nat.mul_mod_right 2 _
    have hc1 := hcur_parity j
    omega
  have hcurK_mod3d : (a3Cur d x0 a b K K) % (3 * d) = 0 := by
    have htK : a3TMid a b K K = a := by unfold a3TMid; split <;> split <;> (try split) <;> omega
    have hdp_x0 : (2 * K + 1) * x0 = d * xp := by
      calc (2 * K + 1) * x0 = dp * (g * xp) := by rw [← hdp_split, ← hx_eq]
        _ = (g * dp) * xp := by ac_rfl
        _ = d * xp := by rw [← hd_eq]
    have h1a_mod3 : (1 + a) % 3 = xp % 3 := by dsimp [a]; omega
    have hrawK : a3Raw d x0 a b K K + d * xp = (3 * d) * (2 + 3 * K + a) + d * (1 + a) := by
      have h1 := a3Raw_mod_d_identity d x0 a b K K hx2
      rw [hdp_x0, htK] at h1
      have h2 : d * (7 + 9 * K + 4 * a) = (3 * d) * (2 + 3 * K + a) + d * (1 + a) := by
        calc d * (7 + 9 * K + 4 * a)
          _ = d * (3 * (2 + 3 * K + a) + (1 + a)) := by congr 1; omega
          _ = (3 * d) * (2 + 3 * K + a) + d * (1 + a) := by rw [Nat.mul_add]; congr 1; ac_rfl
      omega
    have hraw_mod : (a3Raw d x0 a b K K + d * xp) % (3 * d) = (d * xp) % (3 * d) := by
      rw [hrawK, Nat.add_comm ((3 * d) * _), Nat.add_mul_mod_self_left,
          show 3 * d = d * 3 by omega, Nat.mul_mod_mul_left, h1a_mod3, ← Nat.mul_mod_mul_left]
    unfold a3Cur
    rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩]
    have h0 : (0 + d * xp) % (3 * d) = (d * xp) % (3 * d) := by simp
    exact cancel_add_right_mod (a3Raw d x0 a b K K) 0 (d * xp) (3 * d) (hraw_mod.trans h0.symm)
  have hvalKm1_mod3d : (a3Val d x0 y0 a b K (K - 1)) % (3 * d) = 0 := by
    have hs := hstep_sum_3d (K - 1)
    rw [show K - 1 + 1 = K by omega] at hs
    have hc : ((a3Val d x0 y0 a b K (K - 1) + a3Cur d x0 a b K K) % (6 * d)) % (3 * d) = (3 * d) % (3 * d) := by
      rw [hs]
    rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.mod_self, Nat.add_mod, hcurK_mod3d,
        Nat.add_zero, Nat.mod_mod] at hc
    exact hc
  have hcur0_eq : a3Cur d x0 a b K 0 = (if x0 ≤ d then d - x0 else 7 * d - x0) := by
    unfold a3Cur a3Raw
    have ht0 : a3TMid a b K 0 = 0 := by unfold a3TMid; split <;> split <;> (try split) <;> omega
    rw [ht0]; simp
    split
    · rw [show d + 6 * d - x0 = (d - x0) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show d + 6 * d - x0 = 7 * d - x0 by omega]
      exact Nat.mod_eq_of_lt (by omega)
  have hcur2K_eq : a3Cur d x0 a b K (2 * K) = 3 * d + x0 := by
    have ht2K : a3TMid a b K (2 * K) = a + b := by
      unfold a3TMid; split <;> split <;> (try split) <;> omega
    have h2dp_x0 : (2 * (2 * K) + 1) * x0 + x0 = d * (2 * xp) := by
      have h1 : (2 * (2 * K) + 1) * x0 + x0 = (2 * (2 * K + 1)) * x0 := by
        calc (2 * (2 * K) + 1) * x0 + x0
          _ = (2 * (2 * K) + 1) * x0 + 1 * x0 := by rw [Nat.one_mul]
          _ = (2 * (2 * K + 1)) * x0 := by rw [← Nat.add_mul, show 2 * (2 * K) + 1 + 1 = 2 * (2 * K + 1) by omega]
      calc (2 * (2 * K) + 1) * x0 + x0
        _ = (2 * (2 * K + 1)) * x0 := h1
        _ = 2 * dp * (g * xp) := by rw [← hdp_split, ← hx_eq]
        _ = (g * dp) * (2 * xp) := by ac_rfl
        _ = d * (2 * xp) := by rw [← hd_eq]
    have hab_mod6 : (1 + 4 * (a + b)) % 6 = (2 * xp + 3) % 6 := by dsimp [a, b]; omega
    have hraw2K : a3Raw d x0 a b K (2 * K) + d * (2 * xp) =
        (6 * d) * (1 + 3 * K) + x0 + d * (1 + 4 * (a + b)) := by
      have h1 := a3Raw_mod_d_identity d x0 a b K (2 * K) hx2
      rw [ht2K] at h1
      have h2 : d * (7 + 9 * (2 * K) + 4 * (a + b)) =
          (6 * d) * (1 + 3 * K) + d * (1 + 4 * (a + b)) := by
        calc d * (7 + 9 * (2 * K) + 4 * (a + b))
          _ = d * (6 * (1 + 3 * K) + (1 + 4 * (a + b))) := by congr 1; omega
          _ = (6 * d) * (1 + 3 * K) + d * (1 + 4 * (a + b)) := by rw [Nat.mul_add]; congr 1; ac_rfl
      omega
    have hmod_rhs : ((6 * d) * (1 + 3 * K) + x0 + d * (1 + 4 * (a + b))) % (6 * d) =
        ((3 * d + x0) + d * (2 * xp)) % (6 * d) := by
      have hlin : x0 + d * (2 * xp + 3) = (3 * d + x0) + d * (2 * xp) := by
        rw [Nat.mul_add]
        have hd3 : d * 3 = 3 * d := by omega
        rw [hd3]; omega
      rw [Nat.add_assoc ((6 * d) * _), Nat.add_comm ((6 * d) * _), Nat.add_mul_mod_self_left,
          Nat.add_mod x0 (d * (1 + 4 * (a + b))) (6 * d),
          show 6 * d = d * 6 by omega, Nat.mul_mod_mul_left, hab_mod6, ← Nat.mul_mod_mul_left,
          ← show 6 * d = d * 6 by omega, ← Nat.add_mod, hlin]
    rw [← hraw2K] at hmod_rhs
    unfold a3Cur
    rw [cancel_add_right_mod (a3Raw d x0 a b K (2 * K)) (3 * d + x0) (d * (2 * xp)) (6 * d) hmod_rhs]
    exact Nat.mod_eq_of_lt (by omega)
  have hval_last_eq : a3Val d x0 y0 a b K (2 * K - 1) = 6 * d - x0 := by
    have hs := hstep_sum_3d (2 * K - 1)
    rw [show 2 * K - 1 + 1 = 2 * K by omega, hcur2K_eq, Nat.add_comm] at hs
    have hm := (eq_modMate_iff (6 * d) (3 * d) (3 * d + x0) (a3Val d x0 y0 a b K (2 * K - 1))
      (by omega) (hval_lt _) (by omega)).mp hs
    rw [hm]; unfold modMate; rw [if_false_eq (by omega)]; omega
  exact ⟨hK_pos, hy_cases, hy_bounds, hord_both,
    (fun j => ⟨hcur_lt j, hval_lt j⟩), hstep_sum_3d, hcur_mod_d, hval_mod_d,
    (fun j => ⟨hcur_parity j, hval_parity j⟩),
    hcurK_mod3d, hvalKm1_mod3d, hcur0_eq, hval_last_eq⟩


-- ============================================================================
-- Module Section: Sec3a_m2
-- ============================================================================
private theorem sub_mod_d_zero (A B d : Nat) (hle : B ≤ A) (hmod : A % d = B % d) :
    (A - B) % d = 0 := by
  have h1 := (Nat.div_add_mod A d).symm
  have h2 := (Nat.div_add_mod B d).symm
  have hmul : d * (A / d - B / d) = d * (A / d) - d * (B / d) := Nat.mul_sub_left_distrib _ _ _
  have hdiff : A - B = d * (A / d - B / d) := by omega
  rw [hdiff, Nat.mul_mod_right]

theorem a3_chain_active_and_sep
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    let y0 := a3Y0 d x0
    let K := a3K d x0
    let a := a3A d x0
    let b := a3B d x0
    let S := a3S d x0
    let B : Nat → Prop := fun z => z = x0
    let u1 := (5 * d + x0) % (6 * d)
    let u4 := 5 * d - x0
    activeDeg5 (6 * d) S B u1 ∧
    activeDeg5 (6 * d) S B u4 ∧
    (∀ j < 2 * K, activeDeg5 (6 * d) S B (a3Cur d x0 a b K j) ∧
                  activeDeg5 (6 * d) S B (a3Val d x0 y0 a b K j)) ∧
    (∀ j < 2 * K, ∀ i < 2 * K, a3Cur d x0 a b K j ≠ a3Val d x0 y0 a b K i) ∧
    (∀ u, (u = u1 ∨ u = u4) → ∀ j < 2 * K,
      u ≠ a3Cur d x0 a b K j ∧ u ≠ a3Val d x0 y0 a b K j) := by
  dsimp only
  rcases a3_chain_arithmetic d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d with
    ⟨hK_pos, hy_cases, hy_bounds, hord_both, hlt_cv, _, hcur_mod_d, hval_mod_d,
     hpar_cv, hcurK_mod3d, hvalKm1_mod3d, hcur0_eq, hval_last_eq⟩
  generalize hy0_def : a3Y0 d x0 = y0 at hy_cases hy_bounds hlt_cv hval_mod_d hpar_cv hvalKm1_mod3d hval_last_eq
  generalize hK_def : a3K d x0 = K at hK_pos hord_both hlt_cv hcur_mod_d hval_mod_d hpar_cv hcurK_mod3d hvalKm1_mod3d hcur0_eq hval_last_eq ⊢
  generalize ha_def : a3A d x0 = a at hlt_cv hcur_mod_d hval_mod_d hpar_cv hcurK_mod3d hvalKm1_mod3d hcur0_eq hval_last_eq ⊢
  generalize hb_def : a3B d x0 = b at hlt_cv hcur_mod_d hval_mod_d hpar_cv hcurK_mod3d hvalKm1_mod3d hcur0_eq hval_last_eq ⊢
  have hx_ne_d : x0 ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hu1_cases : (x0 < d ∧ (5 * d + x0) % (6 * d) = 5 * d + x0) ∨
      (d < x0 ∧ (5 * d + x0) % (6 * d) = x0 - d) := by
    by_cases hlt : x0 < d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show 5 * d + x0 = (x0 - d) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hu1_d : ((5 * d + x0) % (6 * d)) % d = x0 % d := by
    rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, show 5 * d + x0 = x0 + d * 5 by omega, Nat.add_mul_mod_self_left]
    · let u1 := (5 * d + x0) % (6 * d)
      have hxu : x0 = u1 + d := by omega
      change u1 % d = x0 % d
      rw [hxu, Nat.add_mod_right]
  have h2x0_ne_d : ∀ u, u % d = x0 % d → (u + x0) % d ≠ 0 := by
    intro u hu_d h0
    rw [Nat.add_mod, hu_d, ← Nat.two_mul] at h0
    have hlt2 : 2 * (x0 % d) < 2 * d := by have := Nat.mod_lt x0 (by omega : 0 < d); omega
    by_cases h1 : 2 * (x0 % d) < d
    · rw [Nat.mod_eq_of_lt h1] at h0; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
  have hact_mk : ∀ u < 6 * d,
      u % d ≠ 0 → u % d ≠ x0 % d → (u + x0) % d ≠ 0 →
      activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u := by
    intro u hu hnd hnx hnneg
    rw [a3_active_iff d x0 u hd hd_odd hx1 hx2 hx_nd, hy0_def]
    refine ⟨hu,
      fun h => hnd (by rw [h, Nat.mod_self]),
      fun h => hnd (by rw [h, show 4 * d = d * 4 by omega, Nat.mul_mod_right]),
      fun h => hnd (by rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right]),
      fun h => hnd (by rw [h, show 5 * d = d * 5 by omega, Nat.mul_mod_right]),
      fun h => hnx (by rw [h]),
      fun h => hnx (by rw [h, show 3 * d + x0 = x0 + d * 3 by omega, Nat.add_mul_mod_self_left]),
      fun h => hnx (by rw [h, hy_bounds.2.2.2]),
      fun h => hnx (by rw [h, show 3 * d + y0 = y0 + d * 3 by omega, Nat.add_mul_mod_self_left, hy_bounds.2.2.2]),
      fun h => hnneg (by rw [h, show 3 * d - x0 + x0 = d * 3 by omega, Nat.mul_mod_right]),
      fun h => hnneg (by rw [h, show 4 * d - x0 + x0 = d * 4 by omega, Nat.mul_mod_right]),
      fun h => hnx (by rw [h, show x0 + 2 * d = x0 + d * 2 by omega, Nat.add_mul_mod_self_left]),
      fun h => hnneg (by
        split at h
        · rw [h, show 2 * d - x0 + x0 = d * 2 by omega, Nat.mul_mod_right]
        · rw [h, show 8 * d - x0 + x0 = d * 8 by omega, Nat.mul_mod_right])⟩
  have hact_zero3d : ∀ u < 6 * d, u % (3 * d) = 0 →
      activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u := by
    intro u hu h3d
    rw [a3_active_iff d x0 u hd hd_odd hx1 hx2 hx_nd, hy0_def]
    have hu03 : u = 0 ∨ u = 3 * d := by
      by_cases hlt : u < 3 * d
      · rw [Nat.mod_eq_of_lt hlt] at h3d; exact Or.inl h3d
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3d; exact Or.inr (by omega)
    rcases hu03 with rfl | rfl
    · refine ⟨hu, by omega, by omega, by omega, by omega, by omega, by omega,
        by have := hy_bounds.1; omega, by omega, by omega, by omega, by omega, by split <;> omega⟩
    · refine ⟨hu, by omega, by omega, by omega, by omega, by omega, by omega,
        by have := hy_bounds.2.1; omega, by have := hy_bounds.1; omega,
        by omega, by omega, by omega, by split <;> omega⟩
  have hu1_act : activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) ((5 * d + x0) % (6 * d)) := by
    rw [a3_active_iff d x0 _ hd hd_odd hx1 hx2 hx_nd, hy0_def]
    have hsum_ne0 := h2x0_ne_d _ hu1_d
    refine ⟨Nat.mod_lt _ (by omega),
      fun h => hx_nd (by rw [← hu1_d, h, Nat.mod_self]),
      fun h => hx_nd (by rw [← hu1_d, h, show 4 * d = d * 4 by omega, Nat.mul_mod_right]),
      fun h => hx_nd (by rw [← hu1_d, h, show 2 * d = d * 2 by omega, Nat.mul_mod_right]),
      fun h => hx_nd (by rw [← hu1_d, h, show 5 * d = d * 5 by omega, Nat.mul_mod_right]),
      ?_, ?_, ?_, ?_,
      fun h => hsum_ne0 (by rw [h, show 3 * d - x0 + x0 = d * 3 by omega, Nat.mul_mod_right]),
      fun h => hsum_ne0 (by rw [h, show 4 * d - x0 + x0 = d * 4 by omega, Nat.mul_mod_right]),
      ?_,
      fun h => hsum_ne0 (by
        split at h
        · rw [h, show 2 * d - x0 + x0 = d * 2 by omega, Nat.mul_mod_right]
        · rw [h, show 8 * d - x0 + x0 = d * 8 by omega, Nat.mul_mod_right])⟩
    · rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    · rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    · rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hu4_act : activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (5 * d - x0) := by
    rw [a3_active_iff d x0 _ hd hd_odd hx1 hx2 hx_nd, hy0_def]
    have hu4_sum0 : (5 * d - x0 + x0) % d = 0 := by
      rw [show 5 * d - x0 + x0 = d * 5 by omega, Nat.mul_mod_right]
    have hu4_nd : (5 * d - x0) % d ≠ 0 := by
      intro h0; rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at hu4_sum0; exact hx_nd hu4_sum0
    have hu4_nx0 : (5 * d - x0) % d ≠ x0 % d := fun h => h2x0_ne_d _ h hu4_sum0
    exact ⟨by omega,
      fun h => hu4_nd (by rw [h, Nat.mod_self]),
      fun h => hu4_nd (by rw [h, show 4 * d = d * 4 by omega, Nat.mul_mod_right]),
      fun h => hu4_nd (by rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right]),
      fun h => hu4_nd (by rw [h, show 5 * d = d * 5 by omega, Nat.mul_mod_right]),
      fun h => hu4_nx0 (by rw [h]),
      fun h => hu4_nx0 (by rw [h, show 3 * d + x0 = x0 + d * 3 by omega, Nat.add_mul_mod_self_left]),
      fun h => hu4_nx0 (by rw [h, hy_bounds.2.2.2]),
      fun h => hu4_nx0 (by rw [h, show 3 * d + y0 = y0 + d * 3 by omega, Nat.add_mul_mod_self_left, hy_bounds.2.2.2]),
      by omega, by omega,
      fun h => hu4_nx0 (by rw [h, show x0 + 2 * d = x0 + d * 2 by omega, Nat.add_mul_mod_self_left]),
      by split <;> omega⟩
  have hcur_nx0 : ∀ j < 2 * K, (a3Cur d x0 a b K j) % d ≠ x0 % d := by
    intro j hj hx
    have hm := hcur_mod_d j
    rw [Nat.add_mod, hx, ← Nat.add_mod,
        show (2 * j + 1) * x0 + x0 = (2 * (j + 1)) * x0 by
          calc (2 * j + 1) * x0 + x0 = (2 * j + 1) * x0 + 1 * x0 := by rw [Nat.one_mul]
            _ = (2 * (j + 1)) * x0 := by rw [← Nat.add_mul, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]] at hm
    exact (hord_both (j + 1) (by omega) (by omega)).2 hm
  have hval_nx0 : ∀ j < 2 * K, (a3Val d x0 y0 a b K j) % d ≠ x0 % d := by
    intro j hj hx
    have hm := hval_mod_d j
    rw [hx] at hm
    have hle : x0 ≤ (2 * j + 3) * x0 := by
      have := Nat.mul_le_mul_right x0 (by omega : 1 ≤ 2 * j + 3); simpa using this
    have hsub := sub_mod_d_zero ((2 * j + 3) * x0) x0 d hle hm.symm
    rw [show (2 * j + 3) * x0 - x0 = (2 * (j + 1)) * x0 by
          rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega] at hsub
    exact (hord_both (j + 1) (by omega) (by omega)).2 hsub
  have hdp1_mod_d : ((2 * K + 1) * x0) % d = 0 := by
    rcases gcd_div_left_right d x0 (by omega) with ⟨_, _, _, hd_eq2, hx_eq2, _⟩
    have hg_c : Nat.gcd d x0 = Nat.gcd x0 d := Nat.gcd_comm d x0
    rw [hg_c] at hd_eq2 hx_eq2
    rcases A3_K_pos_of_mod_ne_zero d x0 hd hd_odd hx_nd with ⟨_, _, _, hdp_s2, _⟩
    have hK_eq2 : (d / Nat.gcd x0 d - 1) / 2 = K := hK_def
    rw [hK_eq2] at hdp_s2
    have : (2 * K + 1) * x0 = d * (x0 / Nat.gcd x0 d) := by
      calc (2 * K + 1) * x0 = (d / Nat.gcd x0 d) * (Nat.gcd x0 d * (x0 / Nat.gcd x0 d)) := by
            rw [← hdp_s2, ← hx_eq2]
        _ = (Nat.gcd x0 d * (d / Nat.gcd x0 d)) * (x0 / Nat.gcd x0 d) := by ac_rfl
        _ = d * (x0 / Nat.gcd x0 d) := by rw [← hd_eq2]
    rw [this, Nat.mul_mod_right]
  have hcv_act : ∀ j < 2 * K,
      activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (a3Cur d x0 a b K j) ∧
      activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (a3Val d x0 y0 a b K j) := by
    intro j hj
    refine ⟨?_, ?_⟩
    · by_cases hjK : j = K
      · rw [hjK]; exact hact_zero3d _ (hlt_cv K).1 hcurK_mod3d
      · have hu_nd : (a3Cur d x0 a b K j) % d ≠ 0 := by
          intro h0; have hm := hcur_mod_d j
          rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hm
          by_cases hltK : j < K
          · exact (hord_both (2 * j + 1) (by omega) (by omega)).1 hm
          · rw [show (2 * j + 1) * x0 = (2 * (j - K)) * x0 + (2 * K + 1) * x0 by
                  rw [← Nat.add_mul]; congr 1; omega,
                Nat.add_mod, hdp1_mod_d, Nat.add_zero, Nat.mod_mod] at hm
            exact (hord_both (j - K) (by omega) (by omega)).2 hm
        by_cases hj0 : j = 0
        · subst hj0
          have hnx0 := hcur_nx0 0 hj
          rw [a3_active_iff d x0 _ hd hd_odd hx1 hx2 hx_nd, hy0_def]
          refine ⟨(hlt_cv 0).1,
            fun h => hu_nd (by rw [h, Nat.mod_self]),
            fun h => hu_nd (by rw [h, show 4 * d = d * 4 by omega, Nat.mul_mod_right]),
            fun h => hu_nd (by rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right]),
            fun h => hu_nd (by rw [h, show 5 * d = d * 5 by omega, Nat.mul_mod_right]),
            fun h => hnx0 (by rw [h]),
            fun h => hnx0 (by rw [h, show 3 * d + x0 = x0 + d * 3 by omega, Nat.add_mul_mod_self_left]),
            fun h => hnx0 (by rw [h, hy_bounds.2.2.2]),
            fun h => hnx0 (by rw [h, show 3 * d + y0 = y0 + d * 3 by omega, Nat.add_mul_mod_self_left, hy_bounds.2.2.2]),
            by rw [hcur0_eq]; split <;> omega,
            by rw [hcur0_eq]; split <;> omega,
            fun h => hnx0 (by rw [h, show x0 + 2 * d = x0 + d * 2 by omega, Nat.add_mul_mod_self_left]),
            by rw [hcur0_eq]; split <;> split <;> omega⟩
        · apply hact_mk _ (hlt_cv j).1 hu_nd (hcur_nx0 j hj)
          intro hneg
          have h1 : ((2 * j) * x0 + (a3Cur d x0 a b K j + x0)) % d = 0 := by
            rw [show (2 * j) * x0 + (a3Cur d x0 a b K j + x0) = (2 * j + 1) * x0 + a3Cur d x0 a b K j by
                  rw [Nat.add_mul, Nat.one_mul]; omega]
            exact hcur_mod_d j
          rw [Nat.add_mod, hneg, Nat.add_zero, Nat.mod_mod] at h1
          exact (hord_both j (by omega) (by omega)).2 h1
    · by_cases hjK1 : j = K - 1
      · rw [hjK1]; exact hact_zero3d _ (hlt_cv (K - 1)).2 hvalKm1_mod3d
      · have hv_nd : (a3Val d x0 y0 a b K j) % d ≠ 0 := by
          intro h0; have hm := (hval_mod_d j).symm; rw [h0] at hm
          by_cases hltK1 : j < K - 1
          · exact (hord_both (2 * j + 3) (by omega) (by omega)).1 hm
          · rw [show (2 * j + 3) * x0 = (2 * (j + 1 - K)) * x0 + (2 * K + 1) * x0 by
                  rw [← Nat.add_mul]; congr 1; omega,
                Nat.add_mod, hdp1_mod_d, Nat.add_zero, Nat.mod_mod] at hm
            exact (hord_both (j + 1 - K) (by omega) (by omega)).2 hm
        by_cases hjl : j = 2 * K - 1
        · rw [hjl] at hv_nd ⊢
          have hnx0 := hval_nx0 (2 * K - 1) (by omega)
          rw [a3_active_iff d x0 _ hd hd_odd hx1 hx2 hx_nd, hy0_def]
          exact ⟨(hlt_cv _).2,
            fun h => hv_nd (by rw [h, Nat.mod_self]),
            fun h => hv_nd (by rw [h, show 4 * d = d * 4 by omega, Nat.mul_mod_right]),
            fun h => hv_nd (by rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right]),
            fun h => hv_nd (by rw [h, show 5 * d = d * 5 by omega, Nat.mul_mod_right]),
            fun h => hnx0 (by rw [h]),
            fun h => hnx0 (by rw [h, show 3 * d + x0 = x0 + d * 3 by omega, Nat.add_mul_mod_self_left]),
            fun h => hnx0 (by rw [h, hy_bounds.2.2.2]),
            fun h => hnx0 (by rw [h, show 3 * d + y0 = y0 + d * 3 by omega, Nat.add_mul_mod_self_left, hy_bounds.2.2.2]),
            by rw [hval_last_eq]; omega,
            by rw [hval_last_eq]; omega,
            fun h => hnx0 (by rw [h, show x0 + 2 * d = x0 + d * 2 by omega, Nat.add_mul_mod_self_left]),
            by rw [hval_last_eq]; split <;> omega⟩
        · apply hact_mk _ (hlt_cv j).2 hv_nd (hval_nx0 j hj)
          intro hneg
          rw [Nat.add_mod, hval_mod_d j, ← Nat.add_mod,
              show (2 * j + 3) * x0 + x0 = (2 * (j + 2)) * x0 by
                calc (2 * j + 3) * x0 + x0 = (2 * j + 3) * x0 + 1 * x0 := by rw [Nat.one_mul]
                  _ = (2 * (j + 2)) * x0 := by rw [← Nat.add_mul, show 2 * j + 3 + 1 = 2 * (j + 2) by omega]] at hneg
          exact (hord_both (j + 2) (by omega) (by omega)).2 hneg
  have hcur_ne_val : ∀ j < 2 * K, ∀ i < 2 * K,
      a3Cur d x0 a b K j ≠ a3Val d x0 y0 a b K i := by
    intro j hj i hi heq
    have hp_j := (hpar_cv j).1
    have hp_i := (hpar_cv i).2
    rw [heq] at hp_j
    have hij_even : (i + j) % 2 = 0 := by omega
    have hm_j := hcur_mod_d j
    rw [heq, Nat.add_mod, hval_mod_d i, ← Nat.add_mod,
        show (2 * j + 1) * x0 + (2 * i + 3) * x0 = (2 * (i + j + 2)) * x0 by
          rw [← Nat.add_mul]; congr 1; omega] at hm_j
    by_cases hlt_dp : i + j + 2 < 2 * K + 1
    · exact (hord_both (i + j + 2) (by omega) hlt_dp).2 hm_j
    · by_cases heq_dp : i + j + 2 = 2 * K + 1
      · omega
      · -- Since (2*K + 1) * x0 % d = 0:
        have hdp0 : ((2 * (2 * K + 1)) * x0) % d = 0 := by
          rcases gcd_div_left_right d x0 (by omega) with ⟨_, _, _, hd_eq2, hx_eq2, _⟩
          have hg_c : Nat.gcd d x0 = Nat.gcd x0 d := Nat.gcd_comm d x0
          rw [hg_c] at hd_eq2 hx_eq2
          rcases A3_K_pos_of_mod_ne_zero d x0 hd hd_odd hx_nd with ⟨_, _, _, hdp_s2, _⟩
          have hK_eq2 : (d / Nat.gcd x0 d - 1) / 2 = K := hK_def
          rw [hK_eq2] at hdp_s2
          have : (2 * (2 * K + 1)) * x0 = d * (2 * (x0 / Nat.gcd x0 d)) := by
            calc (2 * (2 * K + 1)) * x0 = 2 * (d / Nat.gcd x0 d) * (Nat.gcd x0 d * (x0 / Nat.gcd x0 d)) := by
                  rw [← hdp_s2, ← hx_eq2]
              _ = (Nat.gcd x0 d * (d / Nat.gcd x0 d)) * (2 * (x0 / Nat.gcd x0 d)) := by ac_rfl
              _ = d * (2 * (x0 / Nat.gcd x0 d)) := by rw [← hd_eq2]
          rw [this, Nat.mul_mod_right]
        have hsplit : (2 * (i + j + 2)) * x0 =
            (2 * (i + j + 2 - (2 * K + 1))) * x0 + (2 * (2 * K + 1)) * x0 := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [hsplit, Nat.add_mod, hdp0, Nat.add_zero, Nat.mod_mod] at hm_j
        exact (hord_both (i + j + 2 - (2 * K + 1)) (by omega) (by omega)).2 hm_j
  have hdisj_P1 : ∀ u, (u = (5 * d + x0) % (6 * d) ∨ u = 5 * d - x0) → ∀ j < 2 * K,
      u ≠ a3Cur d x0 a b K j ∧ u ≠ a3Val d x0 y0 a b K j := by
    intro u hp1 j hj
    rcases hp1 with rfl | rfl
    · exact ⟨fun h => hcur_nx0 j hj (by rw [← h, hu1_d]),
             fun h => hval_nx0 j hj (by rw [← h, hu1_d])⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; rw [hcur0_eq] at h; split at h <;> omega
        · have hm := hcur_mod_d j; rw [← h] at hm
          have h1 : ((2 * j) * x0 + (5 * d - x0 + x0)) % d = 0 := by
            rw [show (2 * j) * x0 + (5 * d - x0 + x0) = (2 * j + 1) * x0 + (5 * d - x0) by
                  rw [Nat.add_mul, Nat.one_mul]; omega]
            exact hm
          rw [show 5 * d - x0 + x0 = d * 5 by omega, Nat.add_mul_mod_self_left] at h1
          exact (hord_both j (by omega) (by omega)).2 h1
      · by_cases hjl : j = 2 * K - 1
        · rw [hjl, hval_last_eq] at h; omega
        · have hm := hval_mod_d j
          have hu4_sum : (5 * d - x0 + x0) % d = 0 := by
            rw [show 5 * d - x0 + x0 = d * 5 by omega, Nat.mul_mod_right]
          rw [h, Nat.add_mod, hm, ← Nat.add_mod,
              show (2 * j + 3) * x0 + x0 = (2 * (j + 2)) * x0 by
                calc (2 * j + 3) * x0 + x0 = (2 * j + 3) * x0 + 1 * x0 := by rw [Nat.one_mul]
                  _ = (2 * (j + 2)) * x0 := by rw [← Nat.add_mul, show 2 * j + 3 + 1 = 2 * (j + 2) by omega]] at hu4_sum
          exact (hord_both (j + 2) (by omega) (by omega)).2 hu4_sum
  exact ⟨hu1_act, hu4_act, hcv_act, hcur_ne_val, hdisj_P1⟩


-- ============================================================================
-- Module Section: Sec3a_m3a
-- ============================================================================
def a3P1 (d x0 u : Nat) : Prop :=
  u = (5 * d + x0) % (6 * d) ∨ u = 5 * d - x0

def a3P2 (d x0 u : Nat) : Prop :=
  ∃ j < 2 * a3K d x0,
    a3UseY (a3A d x0) (a3B d x0) (a3K d x0) j = false ∧
    (u = a3Cur d x0 (a3A d x0) (a3B d x0) (a3K d x0) j ∨
     u = a3Val d x0 (a3Y0 d x0) (a3A d x0) (a3B d x0) (a3K d x0) j)

def a3P3 (d x0 u : Nat) : Prop :=
  ∃ j < 2 * a3K d x0,
    a3UseY (a3A d x0) (a3B d x0) (a3K d x0) j = true ∧
    (u = a3Cur d x0 (a3A d x0) (a3B d x0) (a3K d x0) j ∨
     u = a3Val d x0 (a3Y0 d x0) (a3A d x0) (a3B d x0) (a3K d x0) j)

private theorem sub_mod_d_zero_m3 (A B d : Nat) (hle : B ≤ A) (hmod : A % d = B % d) :
    (A - B) % d = 0 := by
  have h1 := (Nat.div_add_mod A d).symm
  have h2 := (Nat.div_add_mod B d).symm
  have hmul : d * (A / d - B / d) = d * (A / d) - d * (B / d) := Nat.mul_sub_left_distrib _ _ _
  have hdiff : A - B = d * (A / d - B / d) := by omega
  rw [hdiff, Nat.mul_mod_right]

private theorem modMate_3d_le (d w : Nat) (h : w ≤ 3 * d) :
    modMate (6 * d) (3 * d) w = 3 * d - w := by
  unfold modMate; rw [if_true_eq h]

private theorem modMate_3d_gt (d w : Nat) (h : 3 * d < w) :
    modMate (6 * d) (3 * d) w = 9 * d - w := by
  unfold modMate; rw [if_false_eq (by omega)]; omega

private theorem a3_no_d4_adj_x0
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d) (hx_nd : x0 % d ≠ 0) :
    ∀ u, isSelfLoopVertex (6 * d) (a3S d x0) u → ¬ (u = x0) →
      ∀ v, v = x0 → ¬ CayleyPlusAdj (6 * d) (a3S d x0) u v := by
  intro u hd4 hnb v hv hadj
  rw [hv] at hadj
  have hy_cases : (x0 < 2 * d ∧ a3Y0 d x0 = x0 + d) ∨ (2 * d ≤ x0 ∧ a3Y0 d x0 = x0 - 2 * d) := by
    unfold a3Y0
    by_cases hlt : x0 < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hy_bounds : 1 ≤ a3Y0 d x0 ∧ a3Y0 d x0 < 3 * d ∧ (a3Y0 d x0) % d = x0 % d := by
    rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
    · refine ⟨by omega, by omega, ?_⟩; rw [hy, Nat.add_mod_right]
    · refine ⟨by omega, by omega, ?_⟩
      let y := a3Y0 d x0
      have hxy : x0 = y + d * 2 := by omega
      change y % d = x0 % d; rw [hxy, Nat.add_mul_mod_self_left]
  have h2x0_ne_d : ∀ w, w % d = x0 % d → (w + x0) % d ≠ 0 := by
    intro w hw_d h0
    rw [Nat.add_mod, hw_d, ← Nat.two_mul] at h0
    have hlt2 : 2 * (x0 % d) < 2 * d := by have := Nat.mod_lt x0 (by omega : 0 < d); omega
    by_cases h1 : 2 * (x0 % d) < d
    · rw [Nat.mod_eq_of_lt h1] at h0; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
  have hd4_c := (a3_d4_iff d x0 (a3Y0 d x0) u hd hd_odd hx1 hx2 hy_bounds.1 hy_bounds.2.1 hd4.1).mp hd4
  have hadj_c := (a3_adj_x0_iff d x0 u hd hd_odd hx1 hx2 hx_nd hd4.1).mp hadj
  generalize hy_def : a3Y0 d x0 = y0 at hy_cases hy_bounds hd4_c
  have hne_d : ∀ z : Nat, z = 3 * d - x0 ∨ z = 4 * d - x0 ∨
      z = (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0) →
      (z + x0) % d = 0 := by
    rintro z (rfl | rfl | rfl)
    · rw [show 3 * d - x0 + x0 = d * 3 by omega, Nat.mul_mod_right]
    · rw [show 4 * d - x0 + x0 = d * 4 by omega, Nat.mul_mod_right]
    · split
      · rw [show 2 * d - x0 + x0 = d * 2 by omega, Nat.mul_mod_right]
      · rw [show 8 * d - x0 + x0 = d * 8 by omega, Nat.mul_mod_right]
  have hcheck0 : (u + x0) % d = 0 → False := by
    intro hs0
    rcases hd4_c with h | h | h | h | h | h | h | h
    · rw [h, show d + x0 = x0 + d * 1 by omega, Nat.add_mul_mod_self_left] at hs0; exact hx_nd hs0
    · rw [h, show 4 * d + x0 = x0 + d * 4 by omega, Nat.add_mul_mod_self_left] at hs0; exact hx_nd hs0
    · rw [h, show 2 * d + x0 = x0 + d * 2 by omega, Nat.add_mul_mod_self_left] at hs0; exact hx_nd hs0
    · rw [h, show 5 * d + x0 = x0 + d * 5 by omega, Nat.add_mul_mod_self_left] at hs0; exact hx_nd hs0
    · exact hnb h
    · exact h2x0_ne_d u (by rw [h, show 3 * d + x0 = x0 + d * 3 by omega, Nat.add_mul_mod_self_left]) hs0
    · exact h2x0_ne_d u (by rw [h, hy_bounds.2.2]) hs0
    · exact h2x0_ne_d u (by rw [h, show 3 * d + y0 = y0 + d * 3 by omega, Nat.add_mul_mod_self_left, hy_bounds.2.2]) hs0
  rcases hadj_c with hc | hc | hc | hc
  · exact hcheck0 (hne_d u (Or.inl hc))
  · exact hcheck0 (hne_d u (Or.inr (Or.inl hc)))
  · have hud : u % d = x0 % d := by
      rw [hc, show x0 + 2 * d = x0 + d * 2 by omega, Nat.add_mul_mod_self_left]
    rcases hd4_c with h | h | h | h | h | h | h | h
    · rw [h, Nat.mod_self] at hud; exact hx_nd hud.symm
    · rw [h, show 4 * d = d * 4 by omega, Nat.mul_mod_right] at hud; exact hx_nd hud.symm
    · rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hud; exact hx_nd hud.symm
    · rw [h, show 5 * d = d * 5 by omega, Nat.mul_mod_right] at hud; exact hx_nd hud.symm
    · omega
    · omega
    · rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    · rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
  · exact hcheck0 (hne_d u (Or.inr (Or.inr hc)))

private theorem a3_disj23
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    ∀ u, a3P2 d x0 u → ¬ a3P3 d x0 u := by
  have hch := a3_chain_arithmetic d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hord_both := hch.2.2.2.1
  have hcur_mod_d := hch.2.2.2.2.2.2.1
  have hval_mod_d := hch.2.2.2.2.2.2.2.1
  clear hch
  have hsep := a3_chain_active_and_sep d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hcur_ne_val := hsep.2.2.2.1
  clear hsep
  unfold a3P2 a3P3
  generalize hy0_def : a3Y0 d x0 = y0 at hval_mod_d hcur_ne_val ⊢
  generalize hK_def : a3K d x0 = K at hord_both hcur_mod_d hval_mod_d hcur_ne_val ⊢
  generalize ha_def : a3A d x0 = a at hcur_mod_d hval_mod_d hcur_ne_val ⊢
  generalize hb_def : a3B d x0 = b at hcur_mod_d hval_mod_d hcur_ne_val ⊢
  rintro u ⟨j, hj, huse_f, hcur_j | hval_j⟩ ⟨i, hi, huse_t, hcur_i | hval_i⟩
  · have hij_ne : i ≠ j := by intro rfl; rw [huse_f] at huse_t; contradiction
    have heq : a3Cur d x0 a b K j = a3Cur d x0 a b K i := hcur_j.symm.trans hcur_i
    have hm_j := hcur_mod_d j; have hm_i := hcur_mod_d i; rw [heq] at hm_j
    by_cases hlt : i < j
    · have h1 : ((2 * (j - i)) * x0 + ((2 * i + 1) * x0 + a3Cur d x0 a b K i)) % d = 0 := by
        rw [show (2 * (j - i)) * x0 + ((2 * i + 1) * x0 + a3Cur d x0 a b K i) =
              (2 * j + 1) * x0 + a3Cur d x0 a b K i by
              rw [← Nat.add_assoc, ← Nat.add_mul]; congr 2; omega]
        exact hm_j
      rw [Nat.add_mod, hm_i, Nat.add_zero, Nat.mod_mod] at h1
      exact (hord_both (j - i) (by omega) (by omega)).2 h1
    · have h1 : ((2 * (i - j)) * x0 + ((2 * j + 1) * x0 + a3Cur d x0 a b K i)) % d = 0 := by
        rw [show (2 * (i - j)) * x0 + ((2 * j + 1) * x0 + a3Cur d x0 a b K i) =
              (2 * i + 1) * x0 + a3Cur d x0 a b K i by
              rw [← Nat.add_assoc, ← Nat.add_mul]; congr 2; omega]
        exact hm_i
      rw [Nat.add_mod, hm_j, Nat.add_zero, Nat.mod_mod] at h1
      exact (hord_both (i - j) (by omega) (by omega)).2 h1
  · exact hcur_ne_val j hj i hi (hcur_j.symm.trans hval_i)
  · exact hcur_ne_val i hi j hj (hcur_i.symm.trans hval_j)
  · have hij_ne : i ≠ j := by intro rfl; rw [huse_f] at huse_t; contradiction
    have heq : a3Val d x0 y0 a b K j = a3Val d x0 y0 a b K i := hval_j.symm.trans hval_i
    have hm_j := hval_mod_d j; have hm_i := hval_mod_d i; rw [heq, hm_i] at hm_j
    by_cases hlt : i < j
    · have hle : (2 * i + 3) * x0 ≤ (2 * j + 3) * x0 := Nat.mul_le_mul_right x0 (by omega)
      have hsub := sub_mod_d_zero_m3 ((2 * j + 3) * x0) ((2 * i + 3) * x0) d hle hm_j.symm
      rw [show (2 * j + 3) * x0 - (2 * i + 3) * x0 = (2 * (j - i)) * x0 by
            rw [← Nat.sub_mul]; congr 1; omega] at hsub
      exact (hord_both (j - i) (by omega) (by omega)).2 hsub
    · have hle : (2 * j + 3) * x0 ≤ (2 * i + 3) * x0 := Nat.mul_le_mul_right x0 (by omega)
      have hsub := sub_mod_d_zero_m3 ((2 * i + 3) * x0) ((2 * j + 3) * x0) d hle hm_j
      rw [show (2 * i + 3) * x0 - (2 * j + 3) * x0 = (2 * (i - j)) * x0 by
            rw [← Nat.sub_mul]; congr 1; omega] at hsub
      exact (hord_both (i - j) (by omega) (by omega)).2 hsub

private theorem a3_defect_in
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    ∀ u, activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u →
      ¬ activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (modMate (6 * d) (3 * d) u) →
      a3P1 d x0 u ∨ a3P2 d x0 u ∨ a3P3 d x0 u := by
  have hy_cases : (x0 < 2 * d ∧ a3Y0 d x0 = x0 + d) ∨ (2 * d ≤ x0 ∧ a3Y0 d x0 = x0 - 2 * d) := by
    unfold a3Y0
    by_cases hlt : x0 < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  intro u hact hnact
  have hact_u := (a3_active_iff d x0 u hd hd_odd hx1 hx2 hx_nd).mp hact
  have hm_lt : modMate (6 * d) (3 * d) u < 6 * d := modMate_lt (6 * d) (3 * d) u hact_u.1 (by omega)
  have hu_invol : u = modMate (6 * d) (3 * d) (modMate (6 * d) (3 * d) u) :=
    (modMate_invol (6 * d) (3 * d) u hact_u.1 (by omega)).symm
  generalize hw_def : modMate (6 * d) (3 * d) u = w at hm_lt hnact hu_invol
  have hact_w := a3_active_iff d x0 w hd hd_odd hx1 hx2 hx_nd
  generalize hy0_def : a3Y0 d x0 = y0 at hy_cases hact_u hact_w
  have hx_ne_d : x0 ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hu1_cases : (x0 < d ∧ (5 * d + x0) % (6 * d) = 5 * d + x0) ∨
      (d < x0 ∧ (5 * d + x0) % (6 * d) = x0 - d) := by
    by_cases hlt : x0 < d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show 5 * d + x0 = (x0 - d) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rcases hact_u with ⟨_, hnd_c, hn4d_c, hn2d_c, hn5d_c, hnx0_c, _, hny0_c, hn3dy0_c, hn3dmx0_c, _, _, hnif_c⟩
  have hu_4cases : u = (5 * d + x0) % (6 * d) ∨ u = 5 * d - x0 ∨
      u = (if x0 ≤ d then d - x0 else 7 * d - x0) ∨ u = 6 * d - x0 := by
    have hw_bad : w = d ∨ w = 4 * d ∨ w = 2 * d ∨ w = 5 * d ∨
        w = x0 ∨ w = 3 * d + x0 ∨ w = y0 ∨ w = 3 * d + y0 ∨
        w = 3 * d - x0 ∨ w = 4 * d - x0 ∨ w = x0 + 2 * d ∨
        w = (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0) := by
      rcases Classical.em (w = d ∨ w = 4 * d ∨ w = 2 * d ∨ w = 5 * d ∨
          w = x0 ∨ w = 3 * d + x0 ∨ w = y0 ∨ w = 3 * d + y0 ∨
          w = 3 * d - x0 ∨ w = 4 * d - x0 ∨ w = x0 + 2 * d ∨
          w = (if x0 ≤ 2 * d then 2 * d - x0 else 8 * d - x0)) with hwb | hwb
      · exact hwb
      · exfalso; apply hnact; rw [hact_w]
        exact ⟨hm_lt,
          fun h => hwb (Or.inl h),
          fun h => hwb (Or.inr (Or.inl h)),
          fun h => hwb (Or.inr (Or.inr (Or.inl h))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inl h)))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
          fun h => hwb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))⟩
    clear hact hnact hact_w hm_lt
    rcases hw_bad with hw1 | hw2 | hw3 | hw4 | hw5 | hw6 | hw7 | hw8 | hw9 | hw10 | hw11 | hw12
    · exfalso; apply hn2d_c; rw [hu_invol, hw1]; rw [modMate_3d_le d _ (by omega)]; omega
    · exfalso; apply hn5d_c; rw [hu_invol, hw2]; rw [modMate_3d_gt d _ (by omega)]; omega
    · exfalso; apply hnd_c; rw [hu_invol, hw3]; rw [modMate_3d_le d _ (by omega)]; omega
    · exfalso; apply hn4d_c; rw [hu_invol, hw4]; rw [modMate_3d_gt d _ (by omega)]; omega
    · exfalso; apply hn3dmx0_c; rw [hu_invol, hw5]; rw [modMate_3d_le d _ (by omega)]
    · right; right; right; rw [hu_invol, hw6]; rw [modMate_3d_gt d _ (by omega)]; omega
    · rcases hy_cases with ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩
      · exfalso; apply hnif_c
        rw [hu_invol, hw7, hy_eq, if_true_eq (by omega)]; rw [modMate_3d_le d _ (by omega)]; omega
      · right; left; rw [hu_invol, hw7, hy_eq]; rw [modMate_3d_le d _ (by omega)]; omega
    · rcases hy_cases with ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩
      · right; left; rw [hu_invol, hw8, hy_eq]; rw [modMate_3d_gt d _ (by omega)]; omega
      · exfalso; apply hnif_c
        rw [hu_invol, hw8, hy_eq, if_false_eq (by omega)]; rw [modMate_3d_gt d _ (by omega)]; omega
    · exfalso; apply hnx0_c; rw [hu_invol, hw9]; rw [modMate_3d_le d _ (by omega)]; omega
    · left
      rcases hu1_cases with ⟨_, hu1_eq⟩ | ⟨_, hu1_eq⟩
      · rw [hu1_eq, hu_invol, hw10]; rw [modMate_3d_gt d _ (by omega)]; omega
      · rw [hu1_eq, hu_invol, hw10]; rw [modMate_3d_le d _ (by omega)]; omega
    · right; right; left; rw [hu_invol, hw11]; unfold modMate
      by_cases hle : x0 ≤ d
      · rw [if_true_eq hle, if_true_eq (by omega)]; omega
      · rw [if_false_eq hle, if_false_eq (by omega)]; omega
    · rcases hy_cases with ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩
      · exfalso; apply hny0_c
        rw [if_true_eq (by omega)] at hw12
        rw [hu_invol, hw12, hy_eq]; rw [modMate_3d_le d _ (by omega)]; omega
      · exfalso; apply hn3dy0_c
        rw [if_false_eq (by omega)] at hw12
        rw [hu_invol, hw12, hy_eq]; rw [modMate_3d_gt d _ (by omega)]; omega
  have hch := a3_chain_arithmetic d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hK_pos : 1 ≤ a3K d x0 := hch.1
  have hK2 : 0 < 2 * a3K d x0 := by omega
  have hKl : 2 * a3K d x0 - 1 < 2 * a3K d x0 := by omega
  have hcur0_eq := hch.2.2.2.2.2.2.2.2.2.2.2.1
  have hval_last_eq := hch.2.2.2.2.2.2.2.2.2.2.2.2
  clear hch
  unfold a3P1 a3P2 a3P3
  rw [← hcur0_eq, ← hval_last_eq] at hu_4cases
  rcases hu_4cases with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · by_cases huse0 : a3UseY (a3A d x0) (a3B d x0) (a3K d x0) 0 = true
    · exact Or.inr (Or.inr ⟨0, hK2, huse0, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨0, hK2, Bool.eq_false_iff.mpr huse0, Or.inl rfl⟩)
  · by_cases husel : a3UseY (a3A d x0) (a3B d x0) (a3K d x0) (2 * a3K d x0 - 1) = true
    · exact Or.inr (Or.inr ⟨2 * a3K d x0 - 1, hKl, husel, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨2 * a3K d x0 - 1, hKl, Bool.eq_false_iff.mpr husel, Or.inr rfl⟩)

private theorem a3_s0_closed
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    ∀ u, a3P1 d x0 u ∨ a3P2 d x0 u ∨ a3P3 d x0 u →
      ¬ activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (modMate (6 * d) (3 * d) u) ∨
      a3P1 d x0 (modMate (6 * d) (3 * d) u) ∨
      a3P2 d x0 (modMate (6 * d) (3 * d) u) ∨
      a3P3 d x0 (modMate (6 * d) (3 * d) u) := by
  have hm0_eval : modMate (6 * d) (3 * d) (if x0 ≤ d then d - x0 else 7 * d - x0) = x0 + 2 * d := by
    split
    · rw [modMate_3d_le d _ (by omega)]; omega
    · rw [modMate_3d_gt d _ (by omega)]; omega
  have hml_eval : modMate (6 * d) (3 * d) (6 * d - x0) = 3 * d + x0 := by
    rw [modMate_3d_gt d _ (by omega)]; omega
  have hx_ne_d : x0 ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hx_ne_2d : x0 ≠ 2 * d := by
    intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hu1_cases : (x0 < d ∧ (5 * d + x0) % (6 * d) = 5 * d + x0) ∨
      (d < x0 ∧ (5 * d + x0) % (6 * d) = x0 - d) := by
    by_cases hlt : x0 < d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show 5 * d + x0 = (x0 - d) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hm_u1 : modMate (6 * d) (3 * d) ((5 * d + x0) % (6 * d)) = 4 * d - x0 := by
    rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, modMate_3d_gt d _ (by omega)]; omega
    · rw [h]; by_cases hle : x0 - d ≤ 3 * d
      · rw [modMate_3d_le d _ hle]; omega
      · rw [modMate_3d_gt d _ (by omega)]; omega
  have hy_cases0 : (x0 < 2 * d ∧ a3Y0 d x0 = x0 + d) ∨ (2 * d ≤ x0 ∧ a3Y0 d x0 = x0 - 2 * d) := by
    unfold a3Y0
    by_cases hlt : x0 < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x0 + d = (x0 - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hm_u4 : modMate (6 * d) (3 * d) (5 * d - x0) = a3Y0 d x0 ∨
      modMate (6 * d) (3 * d) (5 * d - x0) = 3 * d + a3Y0 d x0 := by
    rcases hy_cases0 with ⟨_, hy⟩ | ⟨_, hy⟩
    · right; rw [hy, modMate_3d_gt d _ (by omega)]; omega
    · left; rw [hy, modMate_3d_le d _ (by omega)]; omega
  have hch := a3_chain_arithmetic d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hK_pos := hch.1
  have hy_cases := hch.2.1
  have hlt_cv := hch.2.2.2.2.1
  have hstep_sum_3d := hch.2.2.2.2.2.1
  have hcur0_eq := hch.2.2.2.2.2.2.2.2.2.2.2.1
  have hval_last_eq := hch.2.2.2.2.2.2.2.2.2.2.2.2
  clear hch
  have hact_iff := fun w => a3_active_iff d x0 w hd hd_odd hx1 hx2 hx_nd
  unfold a3P1 a3P2 a3P3
  generalize hy0_def : a3Y0 d x0 = y0 at hy_cases hm_u4 hlt_cv hstep_sum_3d hval_last_eq hact_iff ⊢
  generalize hK_def : a3K d x0 = K at hK_pos hlt_cv hstep_sum_3d hcur0_eq hval_last_eq ⊢
  generalize ha_def : a3A d x0 = a at hlt_cv hstep_sum_3d hcur0_eq hval_last_eq ⊢
  generalize hb_def : a3B d x0 = b at hlt_cv hstep_sum_3d hcur0_eq hval_last_eq ⊢
  have hin_P23 : ∀ j < 2 * K, (un : Nat) →
      (un = a3Cur d x0 a b K j ∨ un = a3Val d x0 y0 a b K j) →
      (∃ i < 2 * K, a3UseY a b K i = false ∧ (un = a3Cur d x0 a b K i ∨ un = a3Val d x0 y0 a b K i)) ∨
      (∃ i < 2 * K, a3UseY a b K i = true ∧ (un = a3Cur d x0 a b K i ∨ un = a3Val d x0 y0 a b K i)) := by
    intro j hj un hun_eq
    by_cases huse : a3UseY a b K j = true
    · exact Or.inr ⟨j, hj, huse, hun_eq⟩
    · exact Or.inl ⟨j, hj, Bool.eq_false_iff.mpr huse, hun_eq⟩
  have hcur_step : ∀ j < 2 * K,
      ¬ activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (modMate (6 * d) (3 * d) (a3Cur d x0 a b K j)) ∨
      ((modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = (5 * d + x0) % (6 * d) ∨
        modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = 5 * d - x0) ∨
       (∃ i < 2 * K, a3UseY a b K i = false ∧
         (modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = a3Cur d x0 a b K i ∨
          modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = a3Val d x0 y0 a b K i)) ∨
       (∃ i < 2 * K, a3UseY a b K i = true ∧
         (modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = a3Cur d x0 a b K i ∨
          modMate (6 * d) (3 * d) (a3Cur d x0 a b K j) = a3Val d x0 y0 a b K i))) := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]; left; intro hact_m
      have hc := (hact_iff _).mp hact_m
      have hm0 : modMate (6 * d) (3 * d) (a3Cur d x0 a b K 0) = x0 + 2 * d := by
        rw [hcur0_eq]; exact hm0_eval
      exact hc.2.2.2.2.2.2.2.2.2.2.2.1 hm0
    · right
      have hs := hstep_sum_3d (j - 1)
      rw [show j - 1 + 1 = j by omega, Nat.add_comm] at hs
      have hm := (eq_modMate_iff (6 * d) (3 * d) (a3Cur d x0 a b K j)
        (a3Val d x0 y0 a b K (j - 1)) (hlt_cv j).1 (hlt_cv _).2 (by omega)).mp hs
      rw [← hm]
      rcases hin_P23 (j - 1) (by omega) _ (Or.inr rfl) with hp2 | hp3
      · exact Or.inr (Or.inl hp2)
      · exact Or.inr (Or.inr hp3)
  have hval_step : ∀ j < 2 * K,
      ¬ activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) (modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j)) ∨
      ((modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = (5 * d + x0) % (6 * d) ∨
        modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = 5 * d - x0) ∨
       (∃ i < 2 * K, a3UseY a b K i = false ∧
         (modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = a3Cur d x0 a b K i ∨
          modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = a3Val d x0 y0 a b K i)) ∨
       (∃ i < 2 * K, a3UseY a b K i = true ∧
         (modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = a3Cur d x0 a b K i ∨
          modMate (6 * d) (3 * d) (a3Val d x0 y0 a b K j) = a3Val d x0 y0 a b K i))) := by
    intro j hj
    by_cases hjl : j = 2 * K - 1
    · rw [hjl]; left; intro hact_m
      have hc := (hact_iff _).mp hact_m
      rw [hval_last_eq] at hc
      have hml := hml_eval
      exact hc.2.2.2.2.2.2.1 hml
    · right
      have hs := hstep_sum_3d j
      have hm := (eq_modMate_iff (6 * d) (3 * d) (a3Val d x0 y0 a b K j)
        (a3Cur d x0 a b K (j + 1)) (hlt_cv j).2 (hlt_cv _).1 (by omega)).mp hs
      rw [← hm]
      rcases hin_P23 (j + 1) (by omega) _ (Or.inl rfl) with hp2 | hp3
      · exact Or.inr (Or.inl hp2)
      · exact Or.inr (Or.inr hp3)
  intro u hun
  rcases hun with (rfl | rfl) | ⟨j, hj, _, rfl | rfl⟩ | ⟨j, hj, _, rfl | rfl⟩
  · left; intro hact_m
    have hc := (hact_iff _).mp hact_m

    rw [hm_u1] at hc; exact hc.2.2.2.2.2.2.2.2.2.2.1 rfl
  · left; intro hact_m
    have hc := (hact_iff _).mp hact_m

    rcases hm_u4 with h | h
    · exact hc.2.2.2.2.2.2.2.1 h
    · exact hc.2.2.2.2.2.2.2.2.1 h
  · exact hcur_step j hj
  · exact hval_step j hj
  · exact hcur_step j hj
  · exact hval_step j hj

/-- **Closed-Form General-`K` `A_3` `B`-Support Theorem (`mod4_2_m4_A3_direct_valid_b_support`)**:
    For every odd `d >= 3` and every `1 <= x0 < 3 * d` with `x0 % d != 0` and `3 * (x0 % d) != 2 * d`,
    `B = {x0}` is a valid Lemma-A `B`-support on `Cay+(Z_{6d}, [3d, 2d, 4d, 2x0, 2((x0 + d) % (3d))])`. -/
theorem mod4_2_m4_A3_direct_valid_b_support
    (d x0 : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x0) (hx2 : x0 < 3 * d)
    (hx_nd : x0 % d ≠ 0) (hx_n2d : 3 * (x0 % d) ≠ 2 * d) :
    let y0 := (x0 + d) % (3 * d)
    IsValidBSupport (6 * d) [3 * d, 2 * d, 4 * d, 2 * x0, 2 * y0] (fun u => u = x0) := by
  dsimp only
  change IsValidBSupport (6 * d) (a3S d x0) (fun u => u = x0)
  have hch := a3_chain_arithmetic d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hy_bounds := hch.2.2.1
  have hlt_cv := hch.2.2.2.2.1
  clear hch
  have hsep := a3_chain_active_and_sep d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  have hu1_act := hsep.1
  have hu4_act := hsep.2.1
  have hcv_act := hsep.2.2.1
  have hdisj_P1_chain := hsep.2.2.2.2
  clear hsep
  have hx_ne_d : x0 ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hu1_cases : (x0 < d ∧ (5 * d + x0) % (6 * d) = 5 * d + x0) ∨
      (d < x0 ∧ (5 * d + x0) % (6 * d) = x0 - d) := by
    by_cases hlt : x0 < d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show 5 * d + x0 = (x0 - d) + 6 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  apply b_support_of_active_base_and_three_layers (6 * d) (a3S d x0) (fun u => u = x0)
    (fun u hu => by subst hu; omega)
    ⟨0, by omega, by omega⟩
    (a3_no_d4_adj_x0 d x0 hd hd_odd hx1 hx2 hx_nd)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by omega)
    (fun s hs => by
      simp only [a3S, List.mem_cons, List.not_mem_nil, or_false] at hs
      have := hy_bounds.2.1
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega)
    (3 * d) (4 * d) (2 * x0) (2 * a3Y0 d x0)
    (by simp [a3S]) (by simp [a3S]) (by simp [a3S]) (by simp [a3S])
    (a3P1 d x0) (a3P2 d x0) (a3P3 d x0)
  · rintro u hp1 ⟨j, hj, _, hcur | hval⟩
    · exact (hdisj_P1_chain u hp1 j hj).1 hcur
    · exact (hdisj_P1_chain u hp1 j hj).2 hval
  · rintro u hp1 ⟨j, hj, _, hcur | hval⟩
    · exact (hdisj_P1_chain u hp1 j hj).1 hcur
    · exact (hdisj_P1_chain u hp1 j hj).2 hval
  · exact a3_disj23 d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  · rintro u (rfl | rfl)
    · exact hu1_act
    · exact hu4_act
  · rintro u ⟨j, hj, _, rfl | rfl⟩
    · exact (hcv_act j hj).1
    · exact (hcv_act j hj).2
  · rintro u ⟨j, hj, _, rfl | rfl⟩
    · exact (hcv_act j hj).1
    · exact (hcv_act j hj).2
  · have hpair14 : ((5 * d + x0) % (6 * d) + (5 * d - x0)) % (6 * d) = 4 * d := by
      rcases hu1_cases with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h, show 5 * d + x0 + (5 * d - x0) = 4 * d + 6 * d by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [h, show x0 - d + (5 * d - x0) = 4 * d by omega]
        exact Nat.mod_eq_of_lt (by omega)
    rintro u (rfl | rfl)
    · have hm := (eq_modMate_iff (6 * d) (4 * d) _ (5 * d - x0) hu1_act.1.1 hu4_act.1.1 (by omega)).mp hpair14
      rw [← hm]; exact Or.inr rfl
    · rw [Nat.add_comm] at hpair14
      have hm := (eq_modMate_iff (6 * d) (4 * d) (5 * d - x0) _ hu4_act.1.1 hu1_act.1.1 (by omega)).mp hpair14
      rw [← hm]; exact Or.inl rfl
  · rintro u ⟨j, hj, huse, rfl | rfl⟩
    · refine ⟨j, hj, huse, Or.inr ?_⟩
      unfold a3Val; rw [if_false_eq (by rw [huse]; intro h; exact Bool.noConfusion h)]
    · refine ⟨j, hj, huse, Or.inl ?_⟩
      unfold a3Val
      rw [if_false_eq (by rw [huse]; intro h; exact Bool.noConfusion h),
          modMate_invol (6 * d) (2 * x0) _ (hlt_cv j).1 (by omega)]
  · rintro u ⟨j, hj, huse, rfl | rfl⟩
    · refine ⟨j, hj, huse, Or.inr ?_⟩
      unfold a3Val; rw [if_true_eq huse]
    · refine ⟨j, hj, huse, Or.inl ?_⟩
      unfold a3Val
      have := hy_bounds.2.1
      rw [if_true_eq huse, modMate_invol (6 * d) (2 * a3Y0 d x0) _ (hlt_cv j).1 (by omega)]
  · intro u hp1 heq
    have hact : activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u := by
      rcases hp1 with rfl | rfl
      · exact hu1_act
      · exact hu4_act
    have h2u := (modMate_eq_self_iff (6 * d) (4 * d) u hact.1.1 (by omega)).mp heq
    exact hact.1.2 ⟨hact.1.1, by rw [h2u]; simp [a3S]⟩
  · intro u hp2 heq
    rcases hp2 with ⟨j, hj, _, h⟩
    have hact : activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u := by
      rcases h with rfl | rfl
      · exact (hcv_act j hj).1
      · exact (hcv_act j hj).2
    have h2u := (modMate_eq_self_iff (6 * d) (2 * x0) u hact.1.1 (by omega)).mp heq
    exact hact.1.2 ⟨hact.1.1, by rw [h2u]; simp [a3S]⟩
  · intro u hp3 heq
    rcases hp3 with ⟨j, hj, _, h⟩
    have hact : activeDeg5 (6 * d) (a3S d x0) (fun z => z = x0) u := by
      rcases h with rfl | rfl
      · exact (hcv_act j hj).1
      · exact (hcv_act j hj).2
    have := hy_bounds.2.1
    have h2u := (modMate_eq_self_iff (6 * d) (2 * a3Y0 d x0) u hact.1.1 (by omega)).mp heq
    exact hact.1.2 ⟨hact.1.1, by rw [h2u]; simp [a3S]⟩
  · intro u hact _ _ _ heq
    have h2u := (modMate_eq_self_iff (6 * d) (3 * d) u hact.1.1 (by omega)).mp heq
    exact hact.1.2 ⟨hact.1.1, by rw [h2u]; simp [a3S]⟩
  · exact a3_defect_in d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d
  · exact a3_s0_closed d x0 hd hd_odd hx1 hx2 hx_nd hx_n2d


-- ============================================================================
-- Module Section: Sec3a_m3b
-- ============================================================================
/-- **Complete End-to-End Closure of ALL Non-Spanning `A_3` Sets (`mod4_2_m4_A3_all_family_has_four_regular`)**:
    For every odd `d >= 3` and EVERY `1 <= x < 3 * d` with `x % d != 0` (covering both `3 * (x % d) != 2 * d`
    directly and `3 * (x % d) = 2 * d` via `HasFourRegularWitness_negate`),
    `Cay+(Z_{6d}, [3d, 2d, 4d, 2x, 2((x + d) % (3d))])` has a `(6d - 1)`-vertex 4-regular subgraph! -/
theorem mod4_2_m4_A3_all_family_has_four_regular
    (d x : Nat) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (hx1 : 1 ≤ x) (hx2 : x < 3 * d) (hx_nd : x % d ≠ 0) :
    HasFourRegularWitness (6 * d) [3 * d, 2 * d, 4 * d, 2 * x, 2 * ((x + d) % (3 * d))] := by
  let y := (x + d) % (3 * d)
  have hy_cases : (x < 2 * d ∧ y = x + d) ∨ (2 * d ≤ x ∧ y = x - 2 * d) := by
    dsimp [y]
    by_cases hlt : x < 2 * d
    · left; exact ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
    · right; refine ⟨by omega, ?_⟩
      rw [show x + d = (x - 2 * d) + 3 * d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hx_ne_2d : x ≠ 2 * d := by intro h; rw [h, show 2 * d = d * 2 by omega, Nat.mul_mod_right] at hx_nd; exact hx_nd rfl
  have hx_ne_d : x ≠ d := by intro h; rw [h, Nat.mod_self] at hx_nd; exact hx_nd rfl
  have hy_bounds : 1 ≤ y ∧ y < 3 * d ∧ y ≠ x ∧ y ≠ d ∧ y ≠ 2 * d := by
    rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  by_cases hn2d : 3 * (x % d) ≠ 2 * d
  · exact hasFourRegularWitness_of_valid_b_support (6 * d)
      (3 * d) (2 * d) (4 * d) (2 * x) (2 * y)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun u => u = x)
      (mod4_2_m4_A3_direct_valid_b_support d x hd hd_odd hx1 hx2 hx_nd hn2d)
  · have h2d_eq : 3 * (x % d) = 2 * d := by omega
    let x0 := 3 * d - y
    let y0 := 3 * d - x
    have hy0_eq : (x0 + d) % (3 * d) = y0 := by
      dsimp [x0, y0]
      rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy, show 3 * d - (x + d) + d = 3 * d - x by omega]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [hy, show 3 * d - (x - 2 * d) + d = (3 * d - x) + 3 * d by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hy_mod_d : y % d = x % d := by
      rcases hy_cases with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy, Nat.add_mod_right]
      · have : x = y + d * 2 := by omega
        rw [this, Nat.add_mul_mod_self_left]
    have hx0_mod_d : x0 % d = d - x % d := by
      dsimp [x0]
      have hdiv : y = d * (y / d) + y % d := (Nat.div_add_mod y d).symm
      have hrem_lt : y % d < d := Nat.mod_lt y (by omega)
      have hq_lt3 : y / d < 3 := by
        by_cases hc : y / d < 3
        · exact hc
        · exfalso; have := Nat.mul_le_mul_left d (by omega : 3 ≤ y / d); omega
      have hrew : 3 * d - y = (d - y % d) + d * (2 - y / d) := by
        have h3d : 3 * d = d * (2 - y / d) + d * (y / d) + d := by
          calc 3 * d = d * 3 := by omega
            _ = d * ((2 - y / d) + (y / d) + 1) := by congr 1; omega
            _ = d * (2 - y / d) + d * (y / d) + d := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      rw [hrew, Nat.add_mul_mod_self_left, hy_mod_d]
      exact Nat.mod_eq_of_lt (by omega)
    have hx0_nd : x0 % d ≠ 0 := by rw [hx0_mod_d]; omega
    have hx0_n2d : 3 * (x0 % d) ≠ 2 * d := by rw [hx0_mod_d]; omega
    have hw0 : HasFourRegularWitness (6 * d) [3 * d, 2 * d, 4 * d, 2 * x0, 2 * ((x0 + d) % (3 * d))] :=
      hasFourRegularWitness_of_valid_b_support (6 * d)
        (3 * d) (2 * d) (4 * d) (2 * x0) (2 * ((x0 + d) % (3 * d)))
        (by omega) (by omega) (by omega) (by dsimp [x0]; omega) (by rw [hy0_eq]; dsimp [y0]; omega)
        (by omega) (by omega) (by dsimp [x0]; omega) (by rw [hy0_eq]; dsimp [y0]; omega)
        (by omega) (by dsimp [x0]; omega) (by rw [hy0_eq]; dsimp [y0]; omega)
        (by dsimp [x0]; omega) (by rw [hy0_eq]; dsimp [y0]; omega) (by rw [hy0_eq]; dsimp [x0, y0]; omega)
        (fun u => u = x0)
        (mod4_2_m4_A3_direct_valid_b_support d x0 hd hd_odd (by dsimp [x0]; omega) (by dsimp [x0]; omega) hx0_nd hx0_n2d)
    rw [hy0_eq] at hw0
    have hw_neg := HasFourRegularWitness_negate hw0
    refine HasFourRegularWitness_mono ?_ hw_neg
    intro s hs
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · left; rw [show 6 * d - 3 * d = 3 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; left; rw [show 6 * d - 2 * d = 4 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; left; rw [show 6 * d - 4 * d = 2 * d by omega]; exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; right
      dsimp [x0]; rw [show 6 * d - 2 * (3 * d - y) = 2 * y by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · right; right; right; left
      dsimp [y0]; rw [show 6 * d - 2 * (3 * d - x) = 2 * x by omega]
      exact Nat.mod_eq_of_lt (by omega)



-- ============================================================================
-- Module Section: Sec3b
-- ============================================================================
/-! #### Two-Defect (`|(-T') \ T'| = 2`) Quotient Twin-Layer Bridges on `Z_{2m}` (`m = 2k + 1`) -/

theorem mod4_2_m4_two_defect_d4_iff
    (m a b c u : Nat) (_hm : 5 ≤ m) (hm_odd : m % 2 = 1)
    (ha1 : 1 ≤ a) (ha2 : a < m)
    (_hb1 : 1 ≤ b) (_hb2 : b < m)
    (_hc1 : 1 ≤ c) (_hc2 : c < m)
    (hu : u < 2 * m) :
    isSelfLoopVertex (2 * m) [m, 2 * a, 2 * (m - a), 2 * b, 2 * c] u ↔
      (u % m = a ∨ u % m = m - a ∨ u % m = b ∨ u % m = c) := by
  unfold isSelfLoopVertex
  have hev : ((2 * u) % (2 * m)) % 2 = 0 := by
    by_cases hlt : u < m
    · have hmod : (2 * u) % (2 * m) = 2 * u := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · have hmod : (2 * u) % (2 * m) = 2 * u - 2 * m := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  have hum : (u < m ∧ u % m = u) ∨ (m ≤ u ∧ u % m = u - m) := by
    by_cases hlt : u < m
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨_, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | h2a | h2ma | h2b | h2c
    · rw [hm0] at hev; omega
    · rcases hum with ⟨_, hr⟩ | ⟨_, hr⟩
      · have hmod : (2 * u) % (2 * m) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hmod : (2 * u) % (2 * m) = 2 * u - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · rcases hum with ⟨_, hr⟩ | ⟨_, hr⟩
      · have hmod : (2 * u) % (2 * m) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hmod : (2 * u) % (2 * m) = 2 * u - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · rcases hum with ⟨_, hr⟩ | ⟨_, hr⟩
      · have hmod : (2 * u) % (2 * m) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hmod : (2 * u) % (2 * m) = 2 * u - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · rcases hum with ⟨_, hr⟩ | ⟨_, hr⟩
      · have hmod : (2 * u) % (2 * m) = 2 * u := Nat.mod_eq_of_lt (by omega); omega
      · have hmod : (2 * u) % (2 * m) = 2 * u - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        omega
  · intro hcases
    refine ⟨hu, ?_⟩
    have h2um : (2 * u) % (2 * m) = 2 * (u % m) := by
      rcases hum with ⟨_, hr⟩ | ⟨_, hr⟩
      · rw [hr]; exact Nat.mod_eq_of_lt (by omega)
      · rw [hr, show 2 * u = 2 * (u - m) + 2 * m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [h2um]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem modMate_m_mod_m (m u : Nat) (hm : 1 ≤ m) (hu : u < 2 * m) :
    (modMate (2 * m) m u) % m = (m - u % m) % m := by
  have hsum := modMate_sum (2 * m) m u hu (by omega)
  have hc : ((u + modMate (2 * m) m u) % (2 * m)) % m = m % m := by rw [hsum]
  rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.mod_self, Nat.add_mod] at hc
  have hur : u % m < m := Nat.mod_lt u (by omega)
  have hmr : (modMate (2 * m) m u) % m < m := Nat.mod_lt _ (by omega)
  by_cases h0 : u % m = 0
  · rw [h0, Nat.zero_add, Nat.mod_mod] at hc
    rw [h0, Nat.sub_zero, Nat.mod_self, hc]
  · have hwrap : ¬ (u % m + (modMate (2 * m) m u) % m < m) := by
      intro hlt; rw [Nat.mod_eq_of_lt hlt] at hc; omega
    have hsub : (u % m + (modMate (2 * m) m u) % m) % m = u % m + (modMate (2 * m) m u) % m - m := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub] at hc
    have hmr2 : (m - u % m) % m = m - u % m := Nat.mod_eq_of_lt (by omega)
    rw [hmr2]; omega

private theorem modMate_2t_mod_m (m t u : Nat) (hm : 1 ≤ m) (ht : t < m) (hu : u < 2 * m) :
    (modMate (2 * m) (2 * t) u) % m = (2 * t + m - u % m) % m := by
  have hsum := modMate_sum (2 * m) (2 * t) u hu (by omega)
  have hc : ((u + modMate (2 * m) (2 * t) u) % (2 * m)) % m = (2 * t) % m := by rw [hsum]
  rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.add_mod] at hc
  have hur : u % m < m := Nat.mod_lt u (by omega)
  have hmr : (modMate (2 * m) (2 * t) u) % m < m := Nat.mod_lt _ (by omega)
  have h2t : (2 * t) % m < m := Nat.mod_lt _ (by omega)
  have h2t_eq : (2 * t + m) % m = (2 * t) % m := Nat.add_mod_right (2 * t) m
  by_cases hlt : u % m + (modMate (2 * m) (2 * t) u) % m < m
  · rw [Nat.mod_eq_of_lt hlt] at hc
    have : 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m + m * ((2 * t) / m + 1) := by
      have := (Nat.div_add_mod (2 * t) m).symm
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmr]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    have : 2 * t + m - u % m = (modMate (2 * m) (2 * t) u) % m + m * ((2 * t) / m) := by
      have := (Nat.div_add_mod (2 * t) m).symm
      omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmr]

/-- **Quotient Twin-Layer Reduction for Two-Defect `M4` (`mod4_2_m4_two_defect_quotient_two_layers_has_four_regular`)**:
    Lifts any two disjoint quotient subsets `R1, R2 ⊆ Z_m \ {a, m - a, b, c}` closed under `2*t1` and `2*t2`
    that absorb `{m - b, m - c}` and are closed under negation mod `m` (up to `{b, c}`) into a spanning 4-factor
    on `Cay+(Z_{2m}, [m, 2a, 2(m - a), 2b, 2c])` with ZERO walk-injectivity hypotheses! -/
theorem mod4_2_m4_two_defect_quotient_two_layers_has_four_regular
    (m a b c t1 t2 : Nat)
    (hm : 5 ≤ m) (hm_odd : m % 2 = 1)
    (ha1 : 1 ≤ a) (ha2 : a < m)
    (hb1 : 1 ≤ b) (hb2 : b < m)
    (hc1 : 1 ≤ c) (hc2 : c < m)
    (hd_ab : a ≠ b) (hd_ac : a ≠ c) (hd_mab : m - a ≠ b) (hd_mac : m - a ≠ c)
    (hd_bc : b ≠ c) (hbc_nsym : b + c ≠ m)
    (ht1_mem : t1 ∈ [a, m - a, b, c])
    (ht2_mem : t2 ∈ [a, m - a, b, c])
    (R1 R2 : Nat → Prop)
    (hR_disj : ∀ r < m, R1 r → ¬ R2 r)
    (hR1_sub : ∀ r, R1 r → r < m ∧ r ≠ a ∧ r ≠ m - a ∧ r ≠ b ∧ r ≠ c)
    (hR2_sub : ∀ r, R2 r → r < m ∧ r ≠ a ∧ r ≠ m - a ∧ r ≠ b ∧ r ≠ c)
    (hR1_cl : ∀ r, R1 r → R1 ((2 * t1 + m - r) % m))
    (hR2_cl : ∀ r, R2 r → R2 ((2 * t2 + m - r) % m))
    (hDef_mb : R1 (m - b) ∨ R2 (m - b))
    (hDef_mc : R1 (m - c) ∨ R2 (m - c))
    (hNeg_cl : ∀ r, R1 r ∨ R2 r →
      (m - r) % m = b ∨ (m - r) % m = c ∨ R1 ((m - r) % m) ∨ R2 ((m - r) % m)) :
    HasFourRegularWitness (2 * m) [m, 2 * a, 2 * (m - a), 2 * b, 2 * c] := by
  let S := [m, 2 * a, 2 * (m - a), 2 * b, 2 * c]
  let P1 : Nat → Prop := fun u => u < 2 * m ∧ R1 (u % m)
  let P2 : Nat → Prop := fun u => u < 2 * m ∧ R2 (u % m)
  have ht1_lt : t1 < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1_mem
    rcases ht1_mem with rfl | rfl | rfl | rfl <;> omega
  have ht2_lt : t2 < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2_mem
    rcases ht2_mem with rfl | rfl | rfl | rfl <;> omega
  have h2t_in_S : ∀ t ∈ [a, m - a, b, c], 2 * t ∈ S := by
    intro t ht
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hd5_iff : ∀ u < 2 * m, isDeg5Vertex (2 * m) S u ↔
      (u % m ≠ a ∧ u % m ≠ m - a ∧ u % m ≠ b ∧ u % m ≠ c) := by
    intro u hu
    unfold isDeg5Vertex
    rw [mod4_2_m4_two_defect_d4_iff m a b c u hm hm_odd ha1 ha2 hb1 hb2 hc1 hc2 hu]
    constructor
    · intro ⟨_, hn⟩
      exact ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
             fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨hu, fun hc => by rcases hc with c | c | c | c <;> contradiction⟩
  apply d5_involutive_mate_of_base_and_two_layers (2 * m) m (2 * a) (2 * (m - a)) (2 * b) (2 * c)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    m (2 * t1) (2 * t2) (by simp) (h2t_in_S t1 ht1_mem) (h2t_in_S t2 ht2_mem) P1 P2
  · rintro u ⟨hu, hr1⟩ ⟨_, hr2⟩
    exact hR_disj (u % m) (Nat.mod_lt u (by omega)) hr1 hr2
  · rintro u ⟨hu, hr1⟩
    rcases hR1_sub (u % m) hr1 with ⟨_, h1, h2, h3, h4⟩
    exact (hd5_iff u hu).mpr ⟨h1, h2, h3, h4⟩
  · rintro u ⟨hu, hr2⟩
    rcases hR2_sub (u % m) hr2 with ⟨_, h1, h2, h3, h4⟩
    exact (hd5_iff u hu).mpr ⟨h1, h2, h3, h4⟩
  · rintro u ⟨hu, hr1⟩
    refine ⟨modMate_lt (2 * m) (2 * t1) u hu (by omega), ?_⟩
    rw [modMate_2t_mod_m m t1 u (by omega) ht1_lt hu]
    exact hR1_cl (u % m) hr1
  · rintro u ⟨hu, hr2⟩
    refine ⟨modMate_lt (2 * m) (2 * t2) u hu (by omega), ?_⟩
    rw [modMate_2t_mod_m m t2 u (by omega) ht2_lt hu]
    exact hR2_cl (u % m) hr2
  · rintro u ⟨hu, hr1⟩ heq
    rcases hR1_sub (u % m) hr1 with ⟨_, h1, h2, h3, h4⟩
    have hu5 := (hd5_iff u hu).mpr ⟨h1, h2, h3, h4⟩
    have h2u := (modMate_eq_self_iff (2 * m) (2 * t1) u hu (by omega)).mp heq
    exact hu5.2 ⟨hu, by rw [h2u]; exact h2t_in_S t1 ht1_mem⟩
  · rintro u ⟨hu, hr2⟩ heq
    rcases hR2_sub (u % m) hr2 with ⟨_, h1, h2, h3, h4⟩
    have hu5 := (hd5_iff u hu).mpr ⟨h1, h2, h3, h4⟩
    have h2u := (modMate_eq_self_iff (2 * m) (2 * t2) u hu (by omega)).mp heq
    exact hu5.2 ⟨hu, by rw [h2u]; exact h2t_in_S t2 ht2_mem⟩
  · intro u hu5 _ _ heq
    have h2u := (modMate_eq_self_iff (2 * m) m u hu5.1 (by omega)).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  · intro u hu5 hnd5
    have hu := hu5.1
    rcases (hd5_iff u hu).mp hu5 with ⟨hna, hnma, hnb, hnc⟩
    have hm_lt := modMate_lt (2 * m) m u hu (by omega)
    have hmr_eq := modMate_m_mod_m m u (by omega) hu
    have hur_lt : u % m < m := Nat.mod_lt u (by omega)
    have hdef_bc : u % m = m - b ∨ u % m = m - c := by
      by_cases hbc : u % m = m - b ∨ u % m = m - c
      · exact hbc
      · exfalso; apply hnd5
        rw [hd5_iff _ hm_lt, hmr_eq]
        by_cases h0 : u % m = 0
        · rw [h0, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rcases hdef_bc with hmb | hmc
    · rcases hDef_mb with hr1 | hr2
      · exact Or.inl ⟨hu, by rwa [hmb]⟩
      · exact Or.inr ⟨hu, by rwa [hmb]⟩
    · rcases hDef_mc with hr1 | hr2
      · exact Or.inl ⟨hu, by rwa [hmc]⟩
      · exact Or.inr ⟨hu, by rwa [hmc]⟩
  · intro u hun
    have hu : u < 2 * m := by rcases hun with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hun_r : R1 (u % m) ∨ R2 (u % m) := by
      rcases hun with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    have hm_lt := modMate_lt (2 * m) m u hu (by omega)
    have hmr_eq := modMate_m_mod_m m u (by omega) hu
    rcases hNeg_cl (u % m) hun_r with hb_eq | hc_eq | hr1 | hr2
    · left; intro hd5
      have := ((hd5_iff _ hm_lt).mp hd5).2.2.1
      rw [hmr_eq] at this; exact this hb_eq
    · left; intro hd5
      have := ((hd5_iff _ hm_lt).mp hd5).2.2.2
      rw [hmr_eq] at this; exact this hc_eq
    · right; left; exact ⟨hm_lt, by rwa [hmr_eq]⟩
    · right; right; exact ⟨hm_lt, by rwa [hmr_eq]⟩

def quotWalkU (m x t j : Nat) : Nat :=
  (m - ((x + 2 * j * t) % m)) % m

def quotWalkV (m x t j : Nat) : Nat :=
  (x + 2 * (j + 1) * t) % m

def quotArcEnd (m x t L : Nat) : Nat :=
  (m - ((x + 2 * L * t) % m)) % m

private theorem quotWalk_pair_swap (m x t j : Nat) (hm : 1 ≤ m) (ht : t < m) :
    (2 * t + m - quotWalkU m x t j) % m = quotWalkV m x t j ∧
    (2 * t + m - quotWalkV m x t j) % m = quotWalkU m x t j := by
  unfold quotWalkU quotWalkV
  generalize hr_def : (x + 2 * j * t) % m = r
  have hr_lt : r < m := by rw [← hr_def]; exact Nat.mod_lt _ (by omega)
  have hv_eq : (x + 2 * (j + 1) * t) % m = (r + 2 * t) % m := by
    rw [← hr_def, Nat.mod_add_mod]
    congr 1
    have : 2 * (j + 1) * t = 2 * j * t + 2 * t := by
      rw [show 2 * (j + 1) * t = (2 * t) * (j + 1) by ac_rfl, Nat.mul_add, Nat.mul_one]; ac_rfl
    omega
  rw [hv_eq]
  constructor
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.mod_eq_of_lt (by omega : m - r < m),
          show 2 * t + m - (m - r) = r + 2 * t by omega]
  · generalize hs_def : (r + 2 * t) % m = s
    have hs_lt : s < m := by rw [← hs_def]; exact Nat.mod_lt _ (by omega)
    have hdiv : r + 2 * t = m * ((r + 2 * t) / m) + s := by
      have := (Nat.div_add_mod (r + 2 * t) m).symm; rwa [hs_def] at this
    have hq_le2 : (r + 2 * t) / m ≤ 2 := by
      by_cases hc : (r + 2 * t) / m ≤ 2
      · exact hc
      · exfalso; have := Nat.mul_le_mul_left m (by omega : 3 ≤ (r + 2 * t) / m); omega
    generalize hq_def : (r + 2 * t) / m = qv at hdiv hq_le2
    have hq_cases : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
    rcases hq_cases with hq0 | hq1 | hq2
    · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
      rw [show 2 * t + m - s = m - r by omega]
    · rw [hq1, Nat.mul_one] at hdiv
      rw [show 2 * t + m - s = (m - r) + m by omega, Nat.add_mod_right]
    · rw [hq2] at hdiv
      rw [show 2 * t + m - s = (m - r) + m * 2 by omega, Nat.add_mul_mod_self_left]

private theorem quotWalk_neg_V (m x t j : Nat) :
    (m - quotWalkV m x t j) % m = quotWalkU m x t (j + 1) := rfl

private theorem quotWalk_neg_U_succ (m x t j : Nat) (hm : 1 ≤ m) :
    (m - quotWalkU m x t (j + 1)) % m = quotWalkV m x t j := by
  unfold quotWalkU quotWalkV
  generalize hs_def : (x + 2 * (j + 1) * t) % m = s
  have hs_lt : s < m := by rw [← hs_def]; exact Nat.mod_lt _ (by omega)
  by_cases hs0 : s = 0
  · subst hs0; simp
  · rw [Nat.mod_eq_of_lt (by omega : m - s < m),
        show m - (m - s) = s by omega, Nat.mod_eq_of_lt hs_lt]

/-- **Two-Defect Same-Arc Pure-Shift Theorem (`mod4_2_m4_two_defect_same_arc_has_four_regular`)**:
    Closes every two-defect `M4` instance `[m, 2a, 2(m - a), 2b, 2c]` (`0 not in T'`) where a pure
    `2*t`-walk (`t ∈ {a, m - a}`) of length `L >= 1` in `Z_m \ {a, m - a, b, c}` satisfies
    `(b + c + 2 * L * t) % m = 0` (covering `46.5%` of all two-defect sets for `m = 5..25`). -/
theorem mod4_2_m4_two_defect_same_arc_has_four_regular
    (m a b c t L : Nat)
    (hm : 5 ≤ m) (hm_odd : m % 2 = 1)
    (ha1 : 1 ≤ a) (ha2 : a < m)
    (hb1 : 1 ≤ b) (hb2 : b < m)
    (hc1 : 1 ≤ c) (hc2 : c < m)
    (hd_ab : a ≠ b) (hd_ac : a ≠ c) (hd_mab : m - a ≠ b) (hd_mac : m - a ≠ c)
    (hd_bc : b ≠ c) (hbc_nsym : b + c ≠ m)
    (ht_mem : t ∈ [a, m - a]) (hL : 1 ≤ L)
    (hend : (b + c + 2 * L * t) % m = 0)
    (havoid : ∀ j < L,
      quotWalkU m b t j ≠ a ∧ quotWalkU m b t j ≠ m - a ∧
      quotWalkU m b t j ≠ b ∧ quotWalkU m b t j ≠ c ∧
      quotWalkV m b t j ≠ a ∧ quotWalkV m b t j ≠ m - a ∧
      quotWalkV m b t j ≠ b ∧ quotWalkV m b t j ≠ c) :
    HasFourRegularWitness (2 * m) [m, 2 * a, 2 * (m - a), 2 * b, 2 * c] := by
  let R1 : Nat → Prop := fun r =>
    ∃ j < L, r = quotWalkU m b t j ∨ r = quotWalkV m b t j
  have ht_lt : t < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl <;> omega
  have ht_mem4 : t ∈ [a, m - a, b, c] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem ⊢
    rcases ht_mem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hu0_eq : quotWalkU m b t 0 = m - b := by
    unfold quotWalkU
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hb2]
    exact Nat.mod_eq_of_lt (by omega)
  have hvL_eq : quotWalkV m b t (L - 1) = m - c := by
    unfold quotWalkV
    rw [show L - 1 + 1 = L by omega]
    generalize hs_def : (b + 2 * L * t) % m = s
    have hs_lt : s < m := by rw [← hs_def]; exact Nat.mod_lt _ (by omega)
    have hsc0 : (s + c) % m = 0 := by
      rw [← hs_def, Nat.mod_add_mod, show b + 2 * L * t + c = b + c + 2 * L * t by omega]
      exact hend
    by_cases hlt : s + c < m
    · rw [Nat.mod_eq_of_lt hlt] at hsc0; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsc0; omega
  apply mod4_2_m4_two_defect_quotient_two_layers_has_four_regular m a b c t t
    hm hm_odd ha1 ha2 hb1 hb2 hc1 hc2 hd_ab hd_ac hd_mab hd_mac hd_bc hbc_nsym
    ht_mem4 ht_mem4 R1 (fun _ => False)
    (fun _ _ _ h => h)
  · rintro r ⟨j, hj, rfl | rfl⟩
    · rcases havoid j hj with ⟨h1, h2, h3, h4, _⟩
      exact ⟨Nat.mod_lt _ (by omega), h1, h2, h3, h4⟩
    · rcases havoid j hj with ⟨_, _, _, _, h5, h6, h7, h8⟩
      exact ⟨Nat.mod_lt _ (by omega), h5, h6, h7, h8⟩
  · intro _ h; exact False.elim h
  · rintro r ⟨j, hj, rfl | rfl⟩
    · refine ⟨j, hj, Or.inr ?_⟩
      exact (quotWalk_pair_swap m b t j (by omega) ht_lt).1
    · refine ⟨j, hj, Or.inl ?_⟩
      exact (quotWalk_pair_swap m b t j (by omega) ht_lt).2
  · intro _ h; exact False.elim h
  · exact Or.inl ⟨0, hL, Or.inl hu0_eq.symm⟩
  · exact Or.inl ⟨L - 1, by omega, Or.inr hvL_eq.symm⟩
  · rintro r (⟨j, hj, rfl | rfl⟩ | hfalse)
    · by_cases hj0 : j = 0
      · subst hj0; rw [hu0_eq, show m - (m - b) = b by omega, Nat.mod_eq_of_lt hb2]
        exact Or.inl rfl
      · right; right; left
        refine ⟨j - 1, by omega, Or.inr ?_⟩
        have h := quotWalk_neg_U_succ m b t (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at h
    · by_cases hjl : j = L - 1
      · subst hjl; rw [hvL_eq, show m - (m - c) = c by omega, Nat.mod_eq_of_lt hc2]
        exact Or.inr (Or.inl rfl)
      · right; right; left
        exact ⟨j + 1, by omega, Or.inl (quotWalk_neg_V m b t j)⟩
    · exact False.elim hfalse

/-- **Two-Defect Single-`2b/2c`-Bridge Theorem (`mod4_2_m4_two_defect_single_bridge_has_four_regular`)**:
    Closes every two-defect `M4` instance `[m, 2a, 2(m - a), 2b, 2c]` where two `2*t`-arcs (`t ∈ {a, m - a}`)
    of lengths `L1 >= 0` (from `m - b`) and `L2 >= 0` (from `m - c`) meet across a single `2*s` bridge
    (`s ∈ {b, c}`): `(quotArcEnd m b t L1 + quotArcEnd m c t L2) % m = (2 * s) % m`. -/
theorem mod4_2_m4_two_defect_single_bridge_has_four_regular
    (m a b c t s L1 L2 : Nat)
    (hm : 5 ≤ m) (hm_odd : m % 2 = 1)
    (ha1 : 1 ≤ a) (ha2 : a < m)
    (hb1 : 1 ≤ b) (hb2 : b < m)
    (hc1 : 1 ≤ c) (hc2 : c < m)
    (hd_ab : a ≠ b) (hd_ac : a ≠ c) (hd_mab : m - a ≠ b) (hd_mac : m - a ≠ c)
    (hd_bc : b ≠ c) (hbc_nsym : b + c ≠ m)
    (ht_mem : t ∈ [a, m - a]) (hs_mem : s ∈ [b, c])
    (hbridge : (quotArcEnd m b t L1 + quotArcEnd m c t L2) % m = (2 * s) % m)
    (hend1_avoid : quotArcEnd m b t L1 ≠ a ∧ quotArcEnd m b t L1 ≠ m - a ∧
      quotArcEnd m b t L1 ≠ b ∧ quotArcEnd m b t L1 ≠ c)
    (hend2_avoid : quotArcEnd m c t L2 ≠ a ∧ quotArcEnd m c t L2 ≠ m - a ∧
      quotArcEnd m c t L2 ≠ b ∧ quotArcEnd m c t L2 ≠ c)
    (havoid1 : ∀ j < L1,
      quotWalkU m b t j ≠ a ∧ quotWalkU m b t j ≠ m - a ∧
      quotWalkU m b t j ≠ b ∧ quotWalkU m b t j ≠ c ∧
      quotWalkV m b t j ≠ a ∧ quotWalkV m b t j ≠ m - a ∧
      quotWalkV m b t j ≠ b ∧ quotWalkV m b t j ≠ c ∧
      quotWalkU m b t j ≠ quotArcEnd m b t L1 ∧ quotWalkU m b t j ≠ quotArcEnd m c t L2 ∧
      quotWalkV m b t j ≠ quotArcEnd m b t L1 ∧ quotWalkV m b t j ≠ quotArcEnd m c t L2)
    (havoid2 : ∀ j < L2,
      quotWalkU m c t j ≠ a ∧ quotWalkU m c t j ≠ m - a ∧
      quotWalkU m c t j ≠ b ∧ quotWalkU m c t j ≠ c ∧
      quotWalkV m c t j ≠ a ∧ quotWalkV m c t j ≠ m - a ∧
      quotWalkV m c t j ≠ b ∧ quotWalkV m c t j ≠ c ∧
      quotWalkU m c t j ≠ quotArcEnd m b t L1 ∧ quotWalkU m c t j ≠ quotArcEnd m c t L2 ∧
      quotWalkV m c t j ≠ quotArcEnd m b t L1 ∧ quotWalkV m c t j ≠ quotArcEnd m c t L2) :
    HasFourRegularWitness (2 * m) [m, 2 * a, 2 * (m - a), 2 * b, 2 * c] := by
  let e1 := quotArcEnd m b t L1
  let e2 := quotArcEnd m c t L2
  let R1 : Nat → Prop := fun r =>
    (∃ j < L1, r = quotWalkU m b t j ∨ r = quotWalkV m b t j) ∨
    (∃ j < L2, r = quotWalkU m c t j ∨ r = quotWalkV m c t j)
  let R2 : Nat → Prop := fun r => r = e1 ∨ r = e2
  have ht_lt : t < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl <;> omega
  have hs_lt : s < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl <;> omega
  have ht_mem4 : t ∈ [a, m - a, b, c] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem ⊢
    rcases ht_mem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hs_mem4 : s ∈ [a, m - a, b, c] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem ⊢
    rcases hs_mem with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have he1_lt : e1 < m := Nat.mod_lt _ (by omega)
  have he2_lt : e2 < m := Nat.mod_lt _ (by omega)
  have hu0_x : ∀ x < m, 1 ≤ x → quotWalkU m x t 0 = m - x ∧ quotArcEnd m x t 0 = m - x := by
    intro x hx2 hx1
    unfold quotWalkU quotArcEnd
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx2]
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  apply mod4_2_m4_two_defect_quotient_two_layers_has_four_regular m a b c t s
    hm hm_odd ha1 ha2 hb1 hb2 hc1 hc2 hd_ab hd_ac hd_mab hd_mac hd_bc hbc_nsym
    ht_mem4 hs_mem4 R1 R2
  · rintro r _ (⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) (heq1 | heq2)
    · exact (havoid1 j hj).2.2.2.2.2.2.2.2.1 heq1
    · exact (havoid1 j hj).2.2.2.2.2.2.2.2.2.1 heq2
    · exact (havoid1 j hj).2.2.2.2.2.2.2.2.2.2.1 heq1
    · exact (havoid1 j hj).2.2.2.2.2.2.2.2.2.2.2 heq2
    · exact (havoid2 j hj).2.2.2.2.2.2.2.2.1 heq1
    · exact (havoid2 j hj).2.2.2.2.2.2.2.2.2.1 heq2
    · exact (havoid2 j hj).2.2.2.2.2.2.2.2.2.2.1 heq1
    · exact (havoid2 j hj).2.2.2.2.2.2.2.2.2.2.2 heq2
  · rintro r (⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩)
    · have h := havoid1 j hj; exact ⟨Nat.mod_lt _ (by omega), h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · have h := havoid1 j hj; exact ⟨Nat.mod_lt _ (by omega), h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    · have h := havoid2 j hj; exact ⟨Nat.mod_lt _ (by omega), h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · have h := havoid2 j hj; exact ⟨Nat.mod_lt _ (by omega), h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  · rintro r (rfl | rfl)
    · exact ⟨he1_lt, hend1_avoid.1, hend1_avoid.2.1, hend1_avoid.2.2.1, hend1_avoid.2.2.2⟩
    · exact ⟨he2_lt, hend2_avoid.1, hend2_avoid.2.1, hend2_avoid.2.2.1, hend2_avoid.2.2.2⟩
  · rintro r (⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩)
    · exact Or.inl ⟨j, hj, Or.inr (quotWalk_pair_swap m b t j (by omega) ht_lt).1⟩
    · exact Or.inl ⟨j, hj, Or.inl (quotWalk_pair_swap m b t j (by omega) ht_lt).2⟩
    · exact Or.inr ⟨j, hj, Or.inr (quotWalk_pair_swap m c t j (by omega) ht_lt).1⟩
    · exact Or.inr ⟨j, hj, Or.inl (quotWalk_pair_swap m c t j (by omega) ht_lt).2⟩
  · have hswap_e : ∀ x y : Nat, x < m → y < m → (x + y) % m = (2 * s) % m →
        (2 * s + m - x) % m = y := by
      intro x y hx hy hxy
      by_cases hlt : x + y < m
      · rw [Nat.mod_eq_of_lt hlt] at hxy
        have hdiv := (Nat.div_add_mod (2 * s) m).symm
        rw [← hxy] at hdiv
        have : 2 * s + m - x = y + m * ((2 * s) / m + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
        have hdiv := (Nat.div_add_mod (2 * s) m).symm
        rw [← hxy] at hdiv
        have : 2 * s + m - x = y + m * ((2 * s) / m) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    rintro r (rfl | rfl)
    · rw [hswap_e e1 e2 he1_lt he2_lt hbridge]; exact Or.inr rfl
    · rw [Nat.add_comm] at hbridge
      rw [hswap_e e2 e1 he2_lt he1_lt hbridge]; exact Or.inl rfl
  · by_cases hL10 : L1 = 0
    · subst hL10; exact Or.inr (Or.inl (hu0_x b hb2 hb1).2.symm)
    · exact Or.inl (Or.inl ⟨0, by omega, Or.inl (hu0_x b hb2 hb1).1.symm⟩)
  · by_cases hL20 : L2 = 0
    · subst hL20; exact Or.inr (Or.inr (hu0_x c hc2 hc1).2.symm)
    · exact Or.inl (Or.inr ⟨0, by omega, Or.inl (hu0_x c hc2 hc1).1.symm⟩)
  · rintro r ((⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | (rfl | rfl))
    · by_cases hj0 : j = 0
      · subst hj0; rw [(hu0_x b hb2 hb1).1, show m - (m - b) = b by omega, Nat.mod_eq_of_lt hb2]
        exact Or.inl rfl
      · right; right; left; left
        refine ⟨j - 1, by omega, Or.inr ?_⟩
        have h := quotWalk_neg_U_succ m b t (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at h
    · by_cases hjl : j + 1 = L1
      · right; right; right; left
        change (m - quotWalkV m b t j) % m = quotWalkU m b t L1
        rw [← hjl]; exact quotWalk_neg_V m b t j
      · right; right; left; left
        exact ⟨j + 1, by omega, Or.inl (quotWalk_neg_V m b t j)⟩
    · by_cases hj0 : j = 0
      · subst hj0; rw [(hu0_x c hc2 hc1).1, show m - (m - c) = c by omega, Nat.mod_eq_of_lt hc2]
        exact Or.inr (Or.inl rfl)
      · right; right; left; right
        refine ⟨j - 1, by omega, Or.inr ?_⟩
        have h := quotWalk_neg_U_succ m c t (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at h
    · by_cases hjl : j + 1 = L2
      · right; right; right; right
        change (m - quotWalkV m c t j) % m = quotWalkU m c t L2
        rw [← hjl]; exact quotWalk_neg_V m c t j
      · right; right; left; right
        exact ⟨j + 1, by omega, Or.inl (quotWalk_neg_V m c t j)⟩
    · by_cases hL10 : L1 = 0
      · subst hL10
        dsimp [e1]; rw [(hu0_x b hb2 hb1).2, show m - (m - b) = b by omega, Nat.mod_eq_of_lt hb2]
        exact Or.inl rfl
      · right; right; left; left
        refine ⟨L1 - 1, by omega, Or.inr ?_⟩
        dsimp [e1]; unfold quotArcEnd
        have h := quotWalk_neg_U_succ m b t (L1 - 1) (by omega)
        unfold quotWalkU at h
        rwa [show L1 - 1 + 1 = L1 by omega] at h
    · by_cases hL20 : L2 = 0
      · subst hL20
        dsimp [e2]; rw [(hu0_x c hc2 hc1).2, show m - (m - c) = c by omega, Nat.mod_eq_of_lt hc2]
        exact Or.inr (Or.inl rfl)
      · right; right; left; right
        refine ⟨L2 - 1, by omega, Or.inr ?_⟩
        dsimp [e2]; unfold quotArcEnd
        have h := quotWalk_neg_U_succ m c t (L2 - 1) (by omega)
        unfold quotWalkU at h
        rwa [show L2 - 1 + 1 = L2 by omega] at h


-- ============================================================================
-- Module Section: Sec4
-- ============================================================================
/-! ### 4. `4K2_M3` Six-to-Five Odd-Order Reduction, Centered-Symmetric Closure, and `3 | m` Counterexample + `B`-Support Closure -/

/-- **6-to-5 Odd-Order Subset Reduction (`mod4_2_m3_of_odd_five_subset`)**:
    If a 6-element subset `T = [t1..t6]` of `Z_{2k+1}` possesses a 5-element subset `T'` with a
    4-regular subgraph in `Cay+(Z_{2k+1}, T')`, then `Cay+(Z_{4k+2}, 2*T)` has a 4-regular subgraph. -/
theorem mod4_2_m3_of_odd_five_subset
    (k : Nat) (T T' : List Nat)
    (hsub : ∀ t ∈ T', t ∈ T)
    (hw5 : HasFourRegularWitness (2 * k + 1) T') :
    HasFourRegularWitness (4 * k + 2) (T.map (fun t => 2 * t)) := by
  have hw6 : HasFourRegularWitness (2 * k + 1) T := HasFourRegularWitness_mono hsub hw5
  have hw_ev := even_dilation_even_coset_lift (2 * k + 1) T hw6
  rwa [show 2 * (2 * k + 1) = 4 * k + 2 by omega] at hw_ev

/-- Unique modular halving on odd-order `Z_m` (`m = 2k + 1`): `(2 * u) % m = s` iff `u = halfOdd m s`. -/
def halfOdd (m s : Nat) : Nat :=
  if s % 2 = 0 then s / 2 else (s + m) / 2

theorem halfOdd_lt (m s : Nat) (_hm_odd : m % 2 = 1) (hs : s < m) :
    halfOdd m s < m := by
  unfold halfOdd; split <;> omega

theorem two_mul_mod_odd_eq_iff (m s u : Nat) (hm_odd : m % 2 = 1) (hs : s < m) (hu : u < m) :
    (2 * u) % m = s ↔ u = halfOdd m s := by
  unfold halfOdd
  by_cases hlt : 2 * u < m
  · have hm : (2 * u) % m = 2 * u := Nat.mod_eq_of_lt hlt
    rw [hm]; split <;> omega
  · have hm : (2 * u) % m = 2 * u - m := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]; split <;> omega

theorem odd_order_five_d4_iff
    (m s0 s1 s2 s3 s4 u : Nat) (hm_odd : m % 2 = 1)
    (h0 : s0 < m) (h1 : s1 < m) (h2 : s2 < m) (h3 : s3 < m) (h4 : s4 < m)
    (hu : u < m) :
    isSelfLoopVertex m [s0, s1, s2, s3, s4] u ↔
      (u = halfOdd m s0 ∨ u = halfOdd m s1 ∨ u = halfOdd m s2 ∨
       u = halfOdd m s3 ∨ u = halfOdd m s4) := by
  unfold isSelfLoopVertex
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [two_mul_mod_odd_eq_iff m s0 u hm_odd h0 hu,
      two_mul_mod_odd_eq_iff m s1 u hm_odd h1 hu,
      two_mul_mod_odd_eq_iff m s2 u hm_odd h2 hu,
      two_mul_mod_odd_eq_iff m s3 u hm_odd h3 hu,
      two_mul_mod_odd_eq_iff m s4 u hm_odd h4 hu]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- **`M_{s0}` Defect Characterization on Odd-Order `Z_m` (`odd_order_Ms0_defect_iff`)**:
    For `u ∈ D_5` on odd-order `Z_m` with `S = [s0, s1, s2, s3, s4]`, `modMate m s0 u` fails to lie
    in `D_5` iff `u = modMate m s0 (halfOdd m s_i)` for some `i ∈ {1, 2, 3, 4}`. -/
theorem odd_order_Ms0_defect_iff
    (m s0 s1 s2 s3 s4 u : Nat) (hm_odd : m % 2 = 1)
    (h0 : s0 < m) (h1 : s1 < m) (h2 : s2 < m) (h3 : s3 < m) (h4 : s4 < m)
    (hu5 : isDeg5Vertex m [s0, s1, s2, s3, s4] u) :
    ¬ isDeg5Vertex m [s0, s1, s2, s3, s4] (modMate m s0 u) ↔
      (u = modMate m s0 (halfOdd m s1) ∨ u = modMate m s0 (halfOdd m s2) ∨
       u = modMate m s0 (halfOdd m s3) ∨ u = modMate m s0 (halfOdd m s4)) := by
  have hu : u < m := hu5.1
  have hm_lt : modMate m s0 u < m := modMate_lt m s0 u hu h0
  unfold isDeg5Vertex
  rw [odd_order_five_d4_iff m s0 s1 s2 s3 s4 (modMate m s0 u) hm_odd h0 h1 h2 h3 h4 hm_lt]
  have hnot0 : modMate m s0 u ≠ halfOdd m s0 := by
    intro heq
    have hcon := congrArg (modMate m s0) heq
    rw [modMate_invol m s0 u hu h0] at hcon
    have hself : modMate m s0 (halfOdd m s0) = halfOdd m s0 := by
      apply (modMate_eq_self_iff m s0 (halfOdd m s0) (halfOdd_lt m s0 hm_odd h0) h0).mpr
      exact (two_mul_mod_odd_eq_iff m s0 (halfOdd m s0) hm_odd h0 (halfOdd_lt m s0 hm_odd h0)).mpr rfl
    rw [hself] at hcon
    exact hu5.2 ((odd_order_five_d4_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu).mpr (Or.inl hcon))
  have hswap : ∀ s < m, modMate m s0 u = halfOdd m s ↔ u = modMate m s0 (halfOdd m s) := by
    intro s hs
    constructor
    · intro h
      have hc := congrArg (modMate m s0) h
      rwa [modMate_invol m s0 u hu h0] at hc
    · intro h
      rw [h, modMate_invol m s0 _ (halfOdd_lt m s hm_odd hs) h0]
  rw [hswap s1 h1, hswap s2 h2, hswap s3 h3, hswap s4 h4]
  constructor
  · intro h
    by_cases hc : u = modMate m s0 (halfOdd m s1) ∨ u = modMate m s0 (halfOdd m s2) ∨
        u = modMate m s0 (halfOdd m s3) ∨ u = modMate m s0 (halfOdd m s4)
    · exact hc
    · exfalso; apply h
      refine ⟨hm_lt, fun hd => ?_⟩
      rcases hd with h0' | h1' | h2' | h3' | h4'
      · exact hnot0 h0'
      · exact hc (Or.inl h1')
      · exact hc (Or.inr (Or.inl h2'))
      · exact hc (Or.inr (Or.inr (Or.inl h3')))
      · exact hc (Or.inr (Or.inr (Or.inr h4')))
  · intro hc h5
    rcases hc with h1' | h2' | h3' | h4'
    · exact h5.2 (Or.inr (Or.inl h1'))
    · exact h5.2 (Or.inr (Or.inr (Or.inl h2')))
    · exact h5.2 (Or.inr (Or.inr (Or.inr (Or.inl h3'))))
    · exact h5.2 (Or.inr (Or.inr (Or.inr (Or.inr h4'))))

private theorem modMate_halfOdd_eq_halfOdd_of_sum_eq_two_mul
    (m s0 a b : Nat) (hm_odd : m % 2 = 1)
    (h0 : s0 < m) (ha : a < m) (hb : b < m)
    (hsum : (a + b) % m = (2 * s0) % m) :
    modMate m s0 (halfOdd m a) = halfOdd m b := by
  have hha_lt := halfOdd_lt m a hm_odd ha
  have hhb_lt := halfOdd_lt m b hm_odd hb
  have h2a : (2 * halfOdd m a) % m = a :=
    (two_mul_mod_odd_eq_iff m a (halfOdd m a) hm_odd ha hha_lt).mpr rfl
  have h2b : (2 * halfOdd m b) % m = b :=
    (two_mul_mod_odd_eq_iff m b (halfOdd m b) hm_odd hb hhb_lt).mpr rfl
  have hdouble : (2 * ((halfOdd m a + halfOdd m b) % m)) % m = (2 * s0) % m := by
    calc (2 * ((halfOdd m a + halfOdd m b) % m)) % m
      _ = (2 * (halfOdd m a + halfOdd m b)) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2 * halfOdd m a + 2 * halfOdd m b) % m := by rw [Nat.mul_add]
      _ = (((2 * halfOdd m a) % m) + ((2 * halfOdd m b) % m)) % m := by rw [Nat.add_mod]
      _ = (a + b) % m := by rw [h2a, h2b]
      _ = (2 * s0) % m := hsum
  have hsum_s0 : (halfOdd m a + halfOdd m b) % m = s0 := by
    have h1 := (two_mul_mod_odd_eq_iff m ((2 * s0) % m) ((halfOdd m a + halfOdd m b) % m)
      hm_odd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mp hdouble
    have h2 := (two_mul_mod_odd_eq_iff m ((2 * s0) % m) s0
      hm_odd (Nat.mod_lt _ (by omega)) h0).mp rfl
    rw [h1, ← h2]
  exact ((eq_modMate_iff m s0 (halfOdd m a) (halfOdd m b) hha_lt hhb_lt h0).mp hsum_s0).symm

/-- **Universal Centered-Symmetric 5-Generator Closure on Odd-Order `Z_m` (`odd_order_centered_symmetric_five_has_four_regular`)**:
    Whenever `(s1 + s2) % m = (2 * s0) % m` and `(s3 + s4) % m = (2 * s0) % m` on odd-order `Z_m`,
    `D_4` is closed under `modMate m s0`, giving a 0-defect `D_5` spanning 4-factor! -/
theorem odd_order_centered_symmetric_five_has_four_regular
    (m s0 s1 s2 s3 s4 : Nat) (_hm : 5 ≤ m) (hm_odd : m % 2 = 1)
    (h0 : s0 < m) (h1 : s1 < m) (h2 : s2 < m) (h3 : s3 < m) (h4 : s4 < m)
    (d01 : s0 ≠ s1) (d02 : s0 ≠ s2) (d03 : s0 ≠ s3) (d04 : s0 ≠ s4)
    (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d14 : s1 ≠ s4)
    (d23 : s2 ≠ s3) (d24 : s2 ≠ s4) (d34 : s3 ≠ s4)
    (hpair12 : (s1 + s2) % m = (2 * s0) % m)
    (hpair34 : (s3 + s4) % m = (2 * s0) % m) :
    HasFourRegularWitness m [s0, s1, s2, s3, s4] := by
  apply d5_involutive_mate_of_base_and_one_layer m s0 s1 s2 s3 s4
    h0 h1 h2 h3 h4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
    s0 s0 (by simp) (by simp) (fun _ => False)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
  · intro u hu5 _ heq
    have h2u := (modMate_eq_self_iff m s0 u hu5.1 h0).mp heq
    exact hu5.2 ⟨hu5.1, by rw [h2u]; simp⟩
  · intro u hu5 hnd5
    have hdef := (odd_order_Ms0_defect_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu5).mp hnd5
    have hm1 := modMate_halfOdd_eq_halfOdd_of_sum_eq_two_mul m s0 s1 s2 hm_odd h0 h1 h2 hpair12
    have hm2 := modMate_halfOdd_eq_halfOdd_of_sum_eq_two_mul m s0 s2 s1 hm_odd h0 h2 h1
      (by rw [Nat.add_comm]; exact hpair12)
    have hm3 := modMate_halfOdd_eq_halfOdd_of_sum_eq_two_mul m s0 s3 s4 hm_odd h0 h3 h4 hpair34
    have hm4 := modMate_halfOdd_eq_halfOdd_of_sum_eq_two_mul m s0 s4 s3 hm_odd h0 h4 h3
      (by rw [Nat.add_comm]; exact hpair34)
    rcases hdef with hu1 | hu2 | hu3 | hu4
    · rw [hm1] at hu1
      exact hu5.2 ((odd_order_five_d4_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu5.1).mpr
        (Or.inr (Or.inr (Or.inl hu1))))
    · rw [hm2] at hu2
      exact hu5.2 ((odd_order_five_d4_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu5.1).mpr
        (Or.inr (Or.inl hu2)))
    · rw [hm3] at hu3
      exact hu5.2 ((odd_order_five_d4_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu5.1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr hu3)))))
    · rw [hm4] at hu4
      exact hu5.2 ((odd_order_five_d4_iff m s0 s1 s2 s3 s4 u hm_odd h0 h1 h2 h3 h4 hu5.1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl hu4)))))
  · intro _ h; exact False.elim h

/-- **`4K2_M3` Centered-Two-Pairs Universal Closure (`mod4_2_m3_centered_two_pairs_has_four_regular`)**:
    Closes every `|T| = 6` subset of `Z_{2k+1}` containing a center `s0` and two `s0`-symmetric pairs
    (covering all 5-term arithmetic progressions and centered symmetric 5-subsets inside `T`). -/
theorem mod4_2_m3_centered_two_pairs_has_four_regular
    (k : Nat) (T : List Nat) (s0 s1 s2 s3 s4 : Nat) (hk : 2 ≤ k)
    (h0 : s0 < 2 * k + 1) (h1 : s1 < 2 * k + 1) (h2 : s2 < 2 * k + 1)
    (h3 : s3 < 2 * k + 1) (h4 : s4 < 2 * k + 1)
    (d01 : s0 ≠ s1) (d02 : s0 ≠ s2) (d03 : s0 ≠ s3) (d04 : s0 ≠ s4)
    (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d14 : s1 ≠ s4)
    (d23 : s2 ≠ s3) (d24 : s2 ≠ s4) (d34 : s3 ≠ s4)
    (m0 : s0 ∈ T) (m1 : s1 ∈ T) (m2 : s2 ∈ T) (m3 : s3 ∈ T) (m4 : s4 ∈ T)
    (hpair12 : (s1 + s2) % (2 * k + 1) = (2 * s0) % (2 * k + 1))
    (hpair34 : (s3 + s4) % (2 * k + 1) = (2 * s0) % (2 * k + 1)) :
    HasFourRegularWitness (4 * k + 2) (T.map (fun t => 2 * t)) := by
  have hw5 := odd_order_centered_symmetric_five_has_four_regular (2 * k + 1) s0 s1 s2 s3 s4
    (by omega) (by omega) h0 h1 h2 h3 h4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 hpair12 hpair34
  refine mod4_2_m3_of_odd_five_subset k T [s0, s1, s2, s3, s4] ?_ hw5
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! #### Infinite `3 | m` Two-Coset `span4`-Counterexample (`3q` vs `3q - 2` Hall Obstruction) & `B = {q + 1}` Closure -/

def tripleCosetList (d start : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 => start :: (d + start) :: (2 * d + start) :: tripleCosetList d (start + 1) c

theorem tripleCosetList_length (d start c : Nat) :
    (tripleCosetList d start c).length = 3 * c := by
  induction c generalizing start with
  | zero => rfl
  | succ c ih =>
    simp only [tripleCosetList, List.length_cons, ih (start + 1)]
    omega

theorem mem_tripleCosetList_iff (d start c u : Nat) :
    u ∈ tripleCosetList d start c ↔
      ∃ i < c, u = start + i ∨ u = d + start + i ∨ u = 2 * d + start + i := by
  induction c generalizing start with
  | zero =>
    simp only [tripleCosetList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi, _⟩; omega
  | succ c ih =>
    simp only [tripleCosetList, List.mem_cons, ih (start + 1)]
    constructor
    · rintro (rfl | rfl | rfl | ⟨i, hi, h1 | h2 | h3⟩)
      · exact ⟨0, by omega, Or.inl (by omega)⟩
      · exact ⟨0, by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨0, by omega, Or.inr (Or.inr (by omega))⟩
      · exact ⟨i + 1, by omega, Or.inl (by omega)⟩
      · exact ⟨i + 1, by omega, Or.inr (Or.inl (by omega))⟩
      · exact ⟨i + 1, by omega, Or.inr (Or.inr (by omega))⟩
    · rintro ⟨i, hi, h1 | h2 | h3⟩
      · by_cases hi0 : i = 0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, Or.inl (by omega)⟩))
      · by_cases hi0 : i = 0
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, Or.inr (Or.inl (by omega))⟩))
      · by_cases hi0 : i = 0
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, Or.inr (Or.inr (by omega))⟩))

theorem tripleCosetList_pairwise (d start c : Nat) (hbound : start + c ≤ d) :
    (tripleCosetList d start c).Pairwise (· ≠ ·) := by
  induction c generalizing start with
  | zero => exact List.Pairwise.nil
  | succ c ih =>
    have hd_ge1 : 1 ≤ d := by omega
    have hnot1 : ∀ x ∈ (d + start) :: (2 * d + start) :: tripleCosetList d (start + 1) c, start ≠ x := by
      intro x hx
      simp only [List.mem_cons, mem_tripleCosetList_iff] at hx
      rcases hx with rfl | rfl | ⟨i, hi, rfl | rfl | rfl⟩ <;> omega
    have hnot2 : ∀ x ∈ (2 * d + start) :: tripleCosetList d (start + 1) c, d + start ≠ x := by
      intro x hx
      simp only [List.mem_cons, mem_tripleCosetList_iff] at hx
      rcases hx with rfl | ⟨i, hi, rfl | rfl | rfl⟩ <;> omega
    have hnot3 : ∀ x ∈ tripleCosetList d (start + 1) c, 2 * d + start ≠ x := by
      intro x hx
      rw [mem_tripleCosetList_iff] at hx
      rcases hx with ⟨i, hi, rfl | rfl | rfl⟩ <;> omega
    exact List.Pairwise.cons hnot1 (List.Pairwise.cons hnot2 (List.Pairwise.cons hnot3 (ih (start + 1) (by omega))))

def hallSourceIq (q : Nat) : List Nat :=
  tripleCosetList (2 * q + 1) 1 q

def hallTargetJq (q : Nat) : List Nat :=
  (2 * (2 * q + 1) + q + 1) :: tripleCosetList (2 * q + 1) (q + 2) (q - 1)

theorem m3_coset_five_d4_iff (q u : Nat) (hq : 1 ≤ q) (hu : u < 3 * (2 * q + 1)) :
    isSelfLoopVertex (3 * (2 * q + 1)) [0, 2 * q + 1, 2 * (2 * q + 1), 1, (2 * q + 1) + 1] u ↔
      (u = 0 ∨ u = 2 * q + 1 ∨ u = 2 * (2 * q + 1) ∨ u = q + 1 ∨ u = (2 * q + 1) + q + 1) := by
  let d := 2 * q + 1
  let m := 3 * d
  rw [odd_order_five_d4_iff m 0 d (2 * d) 1 (d + 1) u (by dsimp [m, d]; omega)
        (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)
        (by dsimp [m, d]; omega) (by dsimp [m, d]; omega) hu]
  have h0 : halfOdd m 0 = 0 := by unfold halfOdd; simp
  have h1 : halfOdd m d = 2 * d := by
    unfold halfOdd; rw [if_false_eq (by dsimp [d]; omega)]; dsimp [m, d]; omega
  have h2 : halfOdd m (2 * d) = d := by
    unfold halfOdd; rw [if_true_eq (by dsimp [d]; omega)]; dsimp [d]; omega
  have h3 : halfOdd m 1 = d + q + 1 := by
    unfold halfOdd; rw [if_false_eq (by omega)]; dsimp [m, d]; omega
  have h4 : halfOdd m (d + 1) = q + 1 := by
    unfold halfOdd; rw [if_true_eq (by dsimp [d]; omega)]; dsimp [d]; omega
  rw [h0, h1, h2, h3, h4]
  dsimp [d]
  constructor <;> (intro h; omega)

/-- **Infinite `3 | m` Hall-Tutte `+2` Obstruction (`odd_order_m3_coset_five_hall_obstruction`)**:
    Refutes strong `span4` 6-to-5 selection for `T = {0, d, 2d, 1, d+1, 2d+1}` (`m = 3d`, `d = 2q + 1 >= 3` odd):
    every 5-subset is affinely isomorphic to `T' = [0, d, 2d, 1, d+1]`, in which the `3q`-vertex independent
    subset `hallSourceIq q ⊆ D_5` has its entire `G[D_5]`-neighborhood confined to the `(3q - 2)`-vertex
    subset `hallTargetJq q ⊆ D_5`. -/
theorem odd_order_m3_coset_five_hall_obstruction (q : Nat) (hq : 1 ≤ q) :
    let d := 2 * q + 1
    let m := 3 * d
    let T' := [0, d, 2 * d, 1, d + 1]
    (hallSourceIq q).length = 3 * q ∧
    (hallTargetJq q).length + 2 = (hallSourceIq q).length ∧
    (hallSourceIq q).Pairwise (· ≠ ·) ∧
    (hallTargetJq q).Pairwise (· ≠ ·) ∧
    (∀ u ∈ hallSourceIq q, isDeg5Vertex m T' u) ∧
    (∀ v ∈ hallTargetJq q, isDeg5Vertex m T' v) ∧
    (∀ u ∈ hallSourceIq q, ∀ v ∈ hallSourceIq q, ¬ CayleyPlusAdj m T' u v) ∧
    (∀ u ∈ hallSourceIq q, ∀ w, isDeg5Vertex m T' w → CayleyPlusAdj m T' u w → w ∈ hallTargetJq q) := by
  dsimp only
  have hlenI : (hallSourceIq q).length = 3 * q := tripleCosetList_length (2 * q + 1) 1 q
  have hlenJ : (hallTargetJq q).length = 3 * q - 2 := by
    unfold hallTargetJq
    rw [List.length_cons, tripleCosetList_length]
    omega
  have hpairI : (hallSourceIq q).Pairwise (· ≠ ·) :=
    tripleCosetList_pairwise (2 * q + 1) 1 q (by omega)
  have hpairJ : (hallTargetJq q).Pairwise (· ≠ ·) := by
    unfold hallTargetJq
    refine List.Pairwise.cons ?_ (tripleCosetList_pairwise (2 * q + 1) (q + 2) (q - 1) (by omega))
    intro x hx
    rw [mem_tripleCosetList_iff] at hx
    rcases hx with ⟨i, hi, rfl | rfl | rfl⟩ <;> omega
  have hIq_props : ∀ u ∈ hallSourceIq q,
      u < 3 * (2 * q + 1) ∧ 1 ≤ u % (2 * q + 1) ∧ u % (2 * q + 1) ≤ q ∧
      isDeg5Vertex (3 * (2 * q + 1)) [0, 2 * q + 1, 2 * (2 * q + 1), 1, (2 * q + 1) + 1] u := by
    intro u hu
    unfold hallSourceIq at hu
    rw [mem_tripleCosetList_iff] at hu
    rcases hu with ⟨i, hi, rfl | rfl | rfl⟩
    · have hmod : (1 + i) % (2 * q + 1) = 1 + i := Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, by omega, by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (1 + i) hq (by omega)).mp hd4; omega
    · have hmod : (2 * q + 1 + 1 + i) % (2 * q + 1) = 1 + i := by
        rw [show 2 * q + 1 + 1 + i = (1 + i) + (2 * q + 1) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, by omega, by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (2 * q + 1 + 1 + i) hq (by omega)).mp hd4; omega
    · have hmod : (2 * (2 * q + 1) + 1 + i) % (2 * q + 1) = 1 + i := by
        rw [show 2 * (2 * q + 1) + 1 + i = (1 + i) + (2 * q + 1) * 2 by omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, by omega, by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (2 * (2 * q + 1) + 1 + i) hq (by omega)).mp hd4; omega
  have hJq_d5 : ∀ v ∈ hallTargetJq q,
      isDeg5Vertex (3 * (2 * q + 1)) [0, 2 * q + 1, 2 * (2 * q + 1), 1, (2 * q + 1) + 1] v := by
    intro v hv
    unfold hallTargetJq at hv
    simp only [List.mem_cons, mem_tripleCosetList_iff] at hv
    rcases hv with rfl | ⟨i, hi, rfl | rfl | rfl⟩
    · refine ⟨by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (2 * (2 * q + 1) + q + 1) hq (by omega)).mp hd4; omega
    · refine ⟨by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (q + 2 + i) hq (by omega)).mp hd4; omega
    · refine ⟨by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (2 * q + 1 + (q + 2) + i) hq (by omega)).mp hd4; omega
    · refine ⟨by omega, fun hd4 => ?_⟩
      have := (m3_coset_five_d4_iff q (2 * (2 * q + 1) + (q + 2) + i) hq (by omega)).mp hd4; omega
  have hsum_mod_d : ∀ x y : Nat,
      (x + y) % (3 * (2 * q + 1)) ∈ [0, 2 * q + 1, 2 * (2 * q + 1), 1, (2 * q + 1) + 1] →
      (x % (2 * q + 1) + y % (2 * q + 1)) % (2 * q + 1) = 0 ∨
      (x % (2 * q + 1) + y % (2 * q + 1)) % (2 * q + 1) = 1 := by
    intro x y hmem
    have h1 : ((x + y) % (3 * (2 * q + 1))) % (2 * q + 1) =
        (x % (2 * q + 1) + y % (2 * q + 1)) % (2 * q + 1) := by
      rw [Nat.mod_mod_of_dvd _ ⟨3, by omega⟩, Nat.add_mod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] at h1
    · left; simpa using h1.symm
    · left; rw [Nat.mod_self] at h1; exact h1.symm
    · left; rw [show 2 * (2 * q + 1) = (2 * q + 1) * 2 by omega, Nat.mul_mod_right] at h1; exact h1.symm
    · right; rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    · right
      rw [show (2 * q + 1) + 1 = 1 + (2 * q + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1
      exact h1.symm
  refine ⟨hlenI, by omega, hpairI, hpairJ,
    (fun u hu => (hIq_props u hu).2.2.2), hJq_d5, ?_, ?_⟩
  · intro u hu v hv hadj
    rcases hIq_props u hu with ⟨_, hu1, hu2, _⟩
    rcases hIq_props v hv with ⟨_, hv1, hv2, _⟩
    have hlt_d : u % (2 * q + 1) + v % (2 * q + 1) < 2 * q + 1 := by omega
    rcases hsum_mod_d u v hadj.2.2.2 with h0 | h1
    · rw [Nat.mod_eq_of_lt hlt_d] at h0; omega
    · rw [Nat.mod_eq_of_lt hlt_d] at h1; omega
  · intro u hu w hw5 hadj
    rcases hIq_props u hu with ⟨_, hu1, hu2, _⟩
    have hw_lt : w < 3 * (2 * q + 1) := hw5.1
    have hw_nd4 : ¬ (w = 0 ∨ w = 2 * q + 1 ∨ w = 2 * (2 * q + 1) ∨
        w = q + 1 ∨ w = (2 * q + 1) + q + 1) := fun c =>
      hw5.2 ((m3_coset_five_d4_iff q w hq hw_lt).mpr c)
    have hw_rem_lt : w % (2 * q + 1) < 2 * q + 1 := Nat.mod_lt w (by omega)
    have hw_div : w = (2 * q + 1) * (w / (2 * q + 1)) + w % (2 * q + 1) :=
      (Nat.div_add_mod w (2 * q + 1)).symm
    have hw_q_lt3 : w / (2 * q + 1) < 3 := by
      by_cases hc : w / (2 * q + 1) < 3
      · exact hc
      · exfalso
        have := Nat.mul_le_mul_left (2 * q + 1) (by omega : 3 ≤ w / (2 * q + 1))
        omega
    generalize hwq_def : w / (2 * q + 1) = wq at hw_div hw_q_lt3
    have hw_rem_ne0 : w % (2 * q + 1) ≠ 0 := by
      intro h0
      have hq3 : wq = 0 ∨ wq = 1 ∨ wq = 2 := by omega
      rcases hq3 with hq0 | hq1 | hq2
      · rw [hq0, h0] at hw_div; omega
      · rw [hq1, h0] at hw_div; omega
      · rw [hq2, h0] at hw_div; omega
    have hw_rem_range : q + 1 ≤ w % (2 * q + 1) ∧ w % (2 * q + 1) ≤ 2 * q := by
      rcases hsum_mod_d u w hadj.2.2.2 with h0 | h1
      · by_cases hlt : u % (2 * q + 1) + w % (2 * q + 1) < 2 * q + 1
        · rw [Nat.mod_eq_of_lt hlt] at h0; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
      · by_cases hlt : u % (2 * q + 1) + w % (2 * q + 1) < 2 * q + 1
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    unfold hallTargetJq
    simp only [List.mem_cons, mem_tripleCosetList_iff]
    by_cases hrem_q1 : w % (2 * q + 1) = q + 1
    · left
      have hq3 : wq = 0 ∨ wq = 1 ∨ wq = 2 := by omega
      rcases hq3 with hq0 | hq1 | hq2
      · rw [hq0, hrem_q1] at hw_div; omega
      · rw [hq1, hrem_q1] at hw_div; omega
      · rw [hq2, hrem_q1] at hw_div; omega
    · right
      refine ⟨w % (2 * q + 1) - (q + 2), by omega, ?_⟩
      have hq3 : wq = 0 ∨ wq = 1 ∨ wq = 2 := by omega
      rcases hq3 with hq0 | hq1 | hq2
      · rw [hq0] at hw_div; exact Or.inl (by omega)
      · rw [hq1] at hw_div; exact Or.inr (Or.inl (by omega))
      · rw [hq2] at hw_div; exact Or.inr (Or.inr (by omega))

/-- **Non-Spanning `B = {q + 1}` Lemma-A Closure of the `3 | m` `span4`-Counterexample (`odd_order_m3_coset_five_valid_b_support`)**:
    Deleting `B = {q + 1}` (`(3d - 1)` vertices) makes `modMate (3d) 0` a 0-layer perfect matching on `A(B)`. -/
theorem odd_order_m3_coset_five_valid_b_support (q : Nat) (hq : 1 ≤ q) :
    let d := 2 * q + 1
    IsValidBSupport (3 * d) [0, d, 2 * d, 1, d + 1] (fun u => u = q + 1) := by
  dsimp only
  let d := 2 * q + 1
  let m := 3 * d
  let S := [0, d, 2 * d, 1, d + 1]
  let B : Nat → Prop := fun u => u = q + 1
  have hadj_q1_iff : ∀ u < m, CayleyPlusAdj m S u (q + 1) ↔
      (u = q ∨ u = d + q ∨ u = 2 * d + q ∨ u = 2 * d + q + 1) := by
    intro u hu
    unfold CayleyPlusAdj
    constructor
    · rintro ⟨_, _, hne, hmem⟩
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h0 | hd | h2d | h1 | hd1
      · rw [add_mod_eq_iff m u (q + 1) 0 hu (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)] at h0
        dsimp [m, d] at *; omega
      · rw [add_mod_eq_iff m u (q + 1) d hu (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)] at hd
        dsimp [m, d] at *; omega
      · rw [add_mod_eq_iff m u (q + 1) (2 * d) hu (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)] at h2d
        dsimp [m, d] at *; omega
      · rw [add_mod_eq_iff m u (q + 1) 1 hu (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)] at h1
        dsimp [m, d] at *; omega
      · rw [add_mod_eq_iff m u (q + 1) (d + 1) hu (by dsimp [m, d]; omega) (by dsimp [m, d]; omega)] at hd1
        dsimp [m, d] at *; omega
    · intro hcases
      refine ⟨hu, by dsimp [m, d]; omega, by dsimp [d] at *; omega, ?_⟩
      simp only [S, List.mem_cons, List.not_mem_nil, or_false]
      rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq <;> rw [hu_eq]
      · right; left; dsimp [m, d]; rw [show q + (q + 1) = 2 * q + 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      · right; right; left; dsimp [m, d]
        rw [show 2 * q + 1 + q + (q + 1) = 2 * (2 * q + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
      · left; dsimp [m, d]
        rw [show 2 * (2 * q + 1) + q + (q + 1) = 3 * (2 * q + 1) by omega, Nat.mod_self]
      · right; right; right; left; dsimp [m, d]
        rw [show 2 * (2 * q + 1) + q + 1 + (q + 1) = 1 + 3 * (2 * q + 1) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
  have hact_iff : ∀ u, activeDeg5 m S B u ↔
      (u < m ∧ u ≠ 0 ∧ u ≠ d ∧ u ≠ 2 * d ∧ u ≠ q + 1 ∧ u ≠ d + q + 1 ∧
       u ≠ q ∧ u ≠ d + q ∧ u ≠ 2 * d + q ∧ u ≠ 2 * d + q + 1) := by
    intro u
    unfold activeDeg5 isDeg5Vertex B
    by_cases hu : u < m
    · rw [m3_coset_five_d4_iff q u hq hu]
      constructor
      · rintro ⟨⟨_, hnd4⟩, hnq1, hnadj⟩
        have hna : ¬ (u = q ∨ u = d + q ∨ u = 2 * d + q ∨ u = 2 * d + q + 1) :=
          fun c => hnadj (q + 1) rfl ((hadj_q1_iff u hu).mpr c)
        dsimp [m, d] at *; omega
      · intro h
        refine ⟨⟨hu, ?_⟩, h.2.2.2.2.1, ?_⟩
        · dsimp [d] at *; omega
        · intro v hv hadj; subst hv
          have hc := (hadj_q1_iff u hu).mp hadj
          dsimp [d] at *; omega
    · constructor
      · intro h; exact False.elim (hu h.1.1)
      · intro h; exact False.elim (hu h.1)
  apply b_support_of_active_base_and_three_layers m S B
    (fun u hu => by dsimp [B] at hu; subst hu; dsimp [m, d]; omega)
    ⟨0, by dsimp [m, d]; omega, by dsimp [B]; omega⟩
    (fun u hd4 hnb v hv hadj => by
      dsimp [B] at hv hnb; subst hv
      have hd4_c := (m3_coset_five_d4_iff q u hq hd4.1).mp hd4
      have hadj_c := (hadj_q1_iff u hd4.1).mp hadj
      dsimp [d] at *; omega)
    (fun _ _ _ v1 v2 hv1 hv2 _ _ => by dsimp [B] at hv1 hv2; omega)
    (fun s hs => by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> (dsimp [m, d]; omega))
    0 0 0 0 (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
  · intro u hact _ _ _ heq
    have h2u := (modMate_eq_self_iff m 0 u hact.1.1 (by dsimp [m, d]; omega)).mp heq
    exact hact.1.2 ⟨hact.1.1, by rw [h2u]; simp [S]⟩
  · intro u hact hnact
    have hc := (hact_iff u).mp hact
    have hu0 : u ≠ 0 := hc.2.1
    have hm0 : modMate m 0 u = m - u := by
      unfold modMate; rw [if_false_eq (fun hle => hu0 (Nat.eq_zero_of_le_zero hle))]; simp
    exfalso; apply hnact
    rw [hact_iff, hm0]
    dsimp [m, d] at hc ⊢; omega
  · intro _ h
    rcases h with c | c | c <;> exact False.elim c

theorem odd_order_m3_coset_five_has_four_regular (q : Nat) (hq : 1 ≤ q) :
    let d := 2 * q + 1
    HasFourRegularWitness (3 * d) [0, d, 2 * d, 1, d + 1] := by
  dsimp only
  exact hasFourRegularWitness_of_valid_b_support (3 * (2 * q + 1))
    0 (2 * q + 1) (2 * (2 * q + 1)) 1 ((2 * q + 1) + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun u => u = q + 1)
    (odd_order_m3_coset_five_valid_b_support q hq)

/-- **Full Closure of the Infinite `3 | m` Two-Coset `4K2_M3` Counterexample Family (`mod4_2_m3_two_cosets_mod3_has_four_regular`)**:
    Closes `Cay+(Z_{6d}, [0, 2d, 4d, 2, 2d + 2, 4d + 2])` on `6d - 2` vertices for all odd `d = 2q + 1 >= 3`. -/
theorem mod4_2_m3_two_cosets_mod3_has_four_regular (q : Nat) (hq : 1 ≤ q) :
    let d := 2 * q + 1
    HasFourRegularWitness (6 * d) [0, 2 * d, 4 * d, 2, 2 * d + 2, 4 * d + 2] := by
  dsimp only
  have hw5 := odd_order_m3_coset_five_has_four_regular q hq
  have hw_ev := even_dilation_even_coset_lift (3 * (2 * q + 1))
    [0, 2 * q + 1, 2 * (2 * q + 1), 1, (2 * q + 1) + 1] hw5
  rw [show 2 * (3 * (2 * q + 1)) = 6 * (2 * q + 1) by omega] at hw_ev
  refine HasFourRegularWitness_mono ?_ hw_ev
  intro s hs
  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))


end CayleySumTurn5Closures

end

#print axioms CayleySumTurn5Closures.HasFourRegularWitness_negate
#print axioms CayleySumTurn5Closures.four_regular_of_d5_involutive_mate
#print axioms CayleySumTurn5Closures.b_support_of_active_base_and_three_layers
#print axioms CayleySumTurn5Closures.d5_involutive_mate_of_base_and_two_layers
#print axioms CayleySumTurn5Closures.d5_involutive_mate_of_base_and_one_layer
#print axioms CayleySumTurn5Closures.unit_mul_subgroup_lift_has_four_regular
#print axioms CayleySumTurn5Closures.even_pair_three_odds_odd_quotient_not_dvd_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m1_non_coprime_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m1_all_has_four_regular
#print axioms CayleySumTurn5Closures.div4_even_pair_three_odds_all_has_four_regular
#print axioms CayleySumTurn5Closures.all_even_five_generators_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m2_symmetric_evens_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m2_one_layer_bridge_has_four_regular
#print axioms CayleySumTurn5Closures.div4_odd2_symmetric_evens_has_four_regular
#print axioms CayleySumTurn5Closures.div4_odd2_one_layer_bridge_has_four_regular
#print axioms CayleySumTurn5Closures.A3_K1_ab_bounds
#print axioms CayleySumTurn5Closures.A3_Kge2_ab_bounds
#print axioms CayleySumTurn5Closures.mod4_2_m4_A3_direct_valid_b_support
#print axioms CayleySumTurn5Closures.mod4_2_m4_A3_all_family_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m4_two_defect_quotient_two_layers_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m4_two_defect_same_arc_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m4_two_defect_single_bridge_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m3_of_odd_five_subset
#print axioms CayleySumTurn5Closures.odd_order_centered_symmetric_five_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m3_centered_two_pairs_has_four_regular
#print axioms CayleySumTurn5Closures.odd_order_m3_coset_five_hall_obstruction
#print axioms CayleySumTurn5Closures.odd_order_m3_coset_five_valid_b_support
#print axioms CayleySumTurn5Closures.odd_order_m3_coset_five_has_four_regular
#print axioms CayleySumTurn5Closures.mod4_2_m3_two_cosets_mod3_has_four_regular
