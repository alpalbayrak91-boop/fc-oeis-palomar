module

@[expose] public noncomputable section

/-
OEIS-70136 Turn 10: Regime-Independent Finite Tutte 1-Factor Sufficiency (Lovasz 1975),
Non-Singleton Odd-Cut Analysis (Internal G[D5] Refutation + Infinite span4 Family vs.
Full Cayley+ Cut Bounds), Kemperman/Vosper Aperiodic Exclusion, and Unified Master Bridge.

Pure-Init Lean 4.37.1, zero Mathlib imports, constructive structural proofs throughout.
-/

namespace CayleySumTurn10TutteSufficiencyAndCut7Bridge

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

def countPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => countPred P m + (if P m then 1 else 0)

theorem countPred_congr (P Q : Nat → Prop) (m : Nat)
    (h : ∀ x < m, P x ↔ Q x) : countPred P m = countPred Q m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have ih' := ih (fun x hx => h x (by omega))
      have hk := h k (by omega)
      by_cases hpk : P k
      · have hqk : Q k := hk.mp hpk
        simp [countPred, ih', hpk, hqk]
      · have hqk : ¬ Q k := fun hq => hpk (hk.mpr hq)
        simp [countPred, ih', hpk, hqk]

theorem countPred_le_of_imp (P Q : Nat → Prop) (m : Nat)
    (h : ∀ x < m, P x → Q x) : countPred P m ≤ countPred Q m := by
  induction m with
  | zero => simp [countPred]
  | succ k ih =>
      have ih' := ih (fun x hx hp => h x (by omega) hp)
      by_cases hpk : P k
      · have hqk : Q k := h k (by omega) hpk
        simp [countPred, hpk, hqk]; omega
      · by_cases hqk : Q k <;> simp [countPred, hpk, hqk] <;> omega

theorem countPred_eq_zero_of_empty (P : Nat → Prop) (m : Nat)
    (h : ∀ x < m, ¬ P x) : countPred P m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have ih' := ih (fun x hx => h x (by omega))
      have hk : ¬ P k := h k (by omega)
      simp [countPred, ih', hk]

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
        · have ih' := ih (by omega)
          by_cases hpk : P k <;> simp [countPred, hpk] <;> omega

theorem countPred_split (P Q : Nat → Prop) (m : Nat) :
    countPred P m =
      countPred (fun x => P x ∧ Q x) m + countPred (fun x => P x ∧ ¬ Q x) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      by_cases hpk : P k
      · by_cases hqk : Q k <;> simp [countPred, hpk, hqk] <;> omega
      · simp [countPred, hpk]; omega

theorem countPred_disjoint_or (P Q : Nat → Prop) (m : Nat)
    (hdisj : ∀ x < m, P x → ¬ Q x) :
    countPred (fun x => P x ∨ Q x) m = countPred P m + countPred Q m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have ih' := ih (fun x hx => hdisj x (by omega))
      by_cases hpk : P k
      · have hqk : ¬ Q k := hdisj k (by omega) hpk
        simp [countPred, hpk, hqk]; omega
      · by_cases hqk : Q k <;> simp [countPred, hpk, hqk] <;> omega

theorem countPred_singleton (a m : Nat) (ha : a < m) :
    countPred (fun x => x = a) m = 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hak : a = k
      · subst hak
        have hz : countPred (fun x => x = a) a = 0 :=
          countPred_eq_zero_of_empty _ a (fun x hx h => by omega)
        simp [countPred, hz]
      · have ih' := ih (by omega)
        have hne : ¬ (k = a) := fun h => hak h.symm
        simp [countPred, hne, ih']

theorem countPred_drop_one (P : Nat → Prop) (a m : Nat) (ha : a < m) (hpa : P a) :
    countPred (fun x => P x ∧ x ≠ a) m + 1 = countPred P m := by
  have hsp := countPred_split P (fun x => x = a) m
  have h1 : countPred (fun x => P x ∧ x = a) m = countPred (fun x => x = a) m := by
    apply countPred_congr
    intro x _; constructor
    · exact fun h => h.2
    · intro h; subst h; exact ⟨hpa, rfl⟩
  rw [h1, countPred_singleton a m ha] at hsp
  have h2 : countPred (fun x => P x ∧ ¬ (x = a)) m = countPred (fun x => P x ∧ x ≠ a) m := rfl
  omega

theorem countPred_drop_two (P : Nat → Prop) (a b m : Nat)
    (ha : a < m) (hb : b < m) (hab : a ≠ b) (hpa : P a) (hpb : P b) :
    countPred (fun x => P x ∧ x ≠ a ∧ x ≠ b) m + 2 = countPred P m := by
  have h1 := countPred_drop_one P a m ha hpa
  have h2 := countPred_drop_one (fun x => P x ∧ x ≠ a) b m hb ⟨hpb, hab.symm⟩
  have hc : countPred (fun x => (P x ∧ x ≠ a) ∧ x ≠ b) m =
      countPred (fun x => P x ∧ x ≠ a ∧ x ≠ b) m := by
    apply countPred_congr; intro x _; simp [and_assoc]
  omega

theorem exists_min_lt (n : Nat) (P : Nat → Prop) (hex : ∃ x < n, P x) :
    ∃ m < n, P m ∧ ∀ y < m, ¬ P y := by
  induction n with
  | zero => rcases hex with ⟨x, hx, _⟩; omega
  | succ k ih =>
      by_cases hlt : ∃ x < k, P x
      · rcases ih hlt with ⟨m, hm, hpm, hmin⟩
        exact ⟨m, by omega, hpm, hmin⟩
      · rcases hex with ⟨x, hx, hpx⟩
        have hxk : x = k := by
          apply Classical.byContradiction; intro hne
          exact hlt ⟨x, by omega, hpx⟩
        subst hxk
        exact ⟨x, by omega, hpx, fun y hy hpy => hlt ⟨y, hy, hpy⟩⟩

theorem involution_even_count (n : Nat) (A : Nat → Prop) (f : Nat → Nat)
    (hsub : ∀ x, A x → x < n)
    (hclosed : ∀ x, A x → A (f x))
    (hfp : ∀ x, A x → f x ≠ x)
    (hinv : ∀ x, A x → f (f x) = x) :
    countPred A n % 2 = 0 := by
  suffices hmain : ∀ k, ∀ A : Nat → Prop,
      countPred A n = k →
      (∀ x, A x → x < n) →
      (∀ x, A x → A (f x)) →
      (∀ x, A x → f x ≠ x) →
      (∀ x, A x → f (f x) = x) →
      k % 2 = 0 by
    exact hmain (countPred A n) A rfl hsub hclosed hfp hinv
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro A hk hA_sub hA_cl hA_fp hA_inv
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have hpos : 0 < countPred A n := by omega
        rcases (countPred_pos_iff A n).mp hpos with ⟨a, ha_lt, haA⟩
        let b := f a
        have hbA : A b := hA_cl a haA
        have hb_lt : b < n := hA_sub b hbA
        have hab : a ≠ b := fun h => hA_fp a haA h.symm
        let A' : Nat → Prop := fun x => A x ∧ x ≠ a ∧ x ≠ b
        have hdrop : countPred A' n + 2 = countPred A n :=
          countPred_drop_two A a b n ha_lt hb_lt hab haA hbA
        have hk' : countPred A' n = k - 2 := by omega
        have hA'_cl : ∀ x, A' x → A' (f x) := by
          intro x ⟨hxA, hxa, hxb⟩
          refine ⟨hA_cl x hxA, ?_, ?_⟩
          · intro hfxa
            have : f (f x) = f a := congrArg f hfxa
            rw [hA_inv x hxA] at this
            exact hxb this
          · intro hfxb
            have : f (f x) = f b := congrArg f hfxb
            rw [hA_inv x hxA, hA_inv a haA] at this
            exact hxa this
        have hev := ih (k - 2) (by omega) A' hk'
          (fun x hx => hA_sub x hx.1) hA'_cl
          (fun x hx => hA_fp x hx.1) (fun x hx => hA_inv x hx.1)
        omega

/-! ### Finite Graph Reachability, Canonical Odd Component Count, and Tutte Condition -/

inductive GraphReach (V_rem : Nat → Prop) (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl {u : Nat} (hu : V_rem u) : GraphReach V_rem E u u
  | step {u v w : Nat} : GraphReach V_rem E u v → V_rem w → E v w → GraphReach V_rem E u w

theorem graphReach_left {V_rem E u v} (h : GraphReach V_rem E u v) : V_rem u := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

theorem graphReach_right {V_rem E u v} (h : GraphReach V_rem E u v) : V_rem v := by
  induction h with
  | refl hu => exact hu
  | step _ hw _ => exact hw

theorem graphReach_trans {V_rem E u v w}
    (h1 : GraphReach V_rem E u v) (h2 : GraphReach V_rem E v w) :
    GraphReach V_rem E u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hw he ih => exact GraphReach.step ih hw he

theorem graphReach_symm {V_rem E} (hE_symm : ∀ a b, E a b → E b a) {u v}
    (h : GraphReach V_rem E u v) : GraphReach V_rem E v u := by
  induction h with
  | refl hu => exact GraphReach.refl hu
  | step h_uv hw he ih =>
      have hv : V_rem _ := graphReach_right h_uv
      have h_wv : GraphReach V_rem E _ _ := GraphReach.step (GraphReach.refl hw) hv (hE_symm _ _ he)
      exact graphReach_trans h_wv ih

def isOddCompMinRep (n : Nat) (V_rem : Nat → Prop) (E : Nat → Nat → Prop) (u : Nat) : Prop :=
  V_rem u ∧
  (∀ y < u, ¬ GraphReach V_rem E u y) ∧
  countPred (GraphReach V_rem E u) n % 2 = 1

def oddCompCount (n : Nat) (V_rem : Nat → Prop) (E : Nat → Nat → Prop) : Nat :=
  countPred (isOddCompMinRep n V_rem E) n

def SatisfiesTutteCondition (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop) : Prop :=
  ∀ U : Nat → Prop, (∀ u, U u → V u) →
    oddCompCount n (fun x => V x ∧ ¬ U x) E ≤ countPred U n

def HasPerfectMatchingOn (V : Nat → Prop) (E : Nat → Nat → Prop) : Prop :=
  ∃ mate : Nat → Nat,
    (∀ u, V u → V (mate u)) ∧
    (∀ u, V u → mate u ≠ u) ∧
    (∀ u, V u → mate (mate u) = u) ∧
    (∀ u, V u → E u (mate u))

theorem comp_card_eq_of_reach (n : Nat) (V_rem : Nat → Prop) (E : Nat → Nat → Prop)
    (hE_symm : ∀ a b, E a b → E b a) {u v : Nat} (h : GraphReach V_rem E u v) :
    countPred (GraphReach V_rem E u) n = countPred (GraphReach V_rem E v) n := by
  apply countPred_congr
  intro x _
  constructor
  · exact fun hux => graphReach_trans (graphReach_symm hE_symm h) hux
  · exact fun hvx => graphReach_trans h hvx

theorem comp_has_unique_min_rep (n : Nat) (V_rem : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ x, V_rem x → x < n) (hE_symm : ∀ a b, E a b → E b a)
    {u : Nat} (hu : V_rem u) :
    ∃ m < n, V_rem m ∧ GraphReach V_rem E m u ∧
      (∀ y < m, ¬ GraphReach V_rem E m y) ∧
      (∀ m', (∀ y < m', ¬ GraphReach V_rem E m' y) → GraphReach V_rem E m' u → m' = m) := by
  rcases exists_min_lt n (GraphReach V_rem E u) ⟨u, hV u hu, GraphReach.refl hu⟩ with
    ⟨m, hm_lt, hum, hmin_u⟩
  have hm_v : V_rem m := graphReach_right hum
  have hmu : GraphReach V_rem E m u := graphReach_symm hE_symm hum
  have hmin_m : ∀ y < m, ¬ GraphReach V_rem E m y :=
    fun y hy hmy => hmin_u y hy (graphReach_trans hum hmy)
  refine ⟨m, hm_lt, hm_v, hmu, hmin_m, ?_⟩
  intro m' hmin_m' hm'u
  have hmm' : GraphReach V_rem E m m' := graphReach_trans hmu (graphReach_symm hE_symm hm'u)
  have hm'm : GraphReach V_rem E m' m := graphReach_symm hE_symm hmm'
  by_cases h1 : m < m'
  · exact False.elim (hmin_m' m h1 hm'm)
  · by_cases h2 : m' < m
    · exact False.elim (hmin_m m' h2 hmm')
    · omega

/-- Fundamental parity identity of `oddCompCount`: for any finite graph `(V_rem, E)` on `< n`,
`countPred V_rem n % 2 = oddCompCount n V_rem E % 2`. -/
theorem card_mod2_eq_oddCompCount_mod2 (n : Nat) (V_rem : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ x, V_rem x → x < n) (hE_symm : ∀ a b, E a b → E b a) :
    countPred V_rem n % 2 = oddCompCount n V_rem E % 2 := by
  suffices hmain : ∀ k, ∀ W : Nat → Prop,
      countPred W n = k →
      (∀ x, W x → x < n) →
      k % 2 = oddCompCount n W E % 2 by
    exact hmain (countPred V_rem n) V_rem rfl hV
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro W hk hW
      by_cases hk0 : k = 0
      · subst hk0
        have hempW : ∀ x < n, ¬ W x := by
          intro x hx hwx
          have hpos : 0 < countPred W n := (countPred_pos_iff W n).mpr ⟨x, hx, hwx⟩
          omega
        have hz : oddCompCount n W E = 0 := by
          unfold oddCompCount
          apply countPred_eq_zero_of_empty
          intro x hx hrep
          exact hempW x hx hrep.1
        rw [hz]
      · have hpos : 0 < countPred W n := by omega
        rcases (countPred_pos_iff W n).mp hpos with ⟨u0, _, hu0⟩
        rcases comp_has_unique_min_rep n W E hW hE_symm hu0 with
          ⟨m, hm_lt, hmW, _, hmin_m, huniq_m⟩
        let C : Nat → Prop := GraphReach W E m
        let W' : Nat → Prop := fun x => W x ∧ ¬ C x
        have hC_sub : ∀ x, C x → W x := fun _ hx => graphReach_right hx
        have hsplit : countPred W n = countPred C n + countPred W' n := by
          have hs : countPred W n = countPred (fun x => W x ∧ C x) n + countPred W' n :=
            countPred_split W C n
          have hc : countPred (fun x => W x ∧ C x) n = countPred C n := by
            apply countPred_congr; intro x _
            exact ⟨fun h => h.2, fun h => ⟨hC_sub x h, h⟩⟩
          omega
        have hC_pos : 0 < countPred C n :=
          (countPred_pos_iff C n).mpr ⟨m, hm_lt, GraphReach.refl hmW⟩
        have hW'_lt : countPred W' n < k := by omega
        -- Prove GraphReach on W' agrees with GraphReach on W for vertices in W'!
        have hreach_W' : ∀ a b, W' a → (GraphReach W' E a b ↔ GraphReach W E a b) := by
          intro a b ha'
          constructor
          · intro h
            induction h with
            | refl hz => exact GraphReach.refl hz.1
            | step _ hw he ih_step => exact GraphReach.step ih_step hw.1 he
          · intro h
            have hnotC_a : ¬ C a := ha'.2
            induction h with
            | refl _ => exact GraphReach.refl ha'
            | @step v w h_az hw he ih_step =>
                have h_ma_not : ¬ C v := by
                  intro hCz
                  exact hnotC_a (graphReach_trans hCz (graphReach_symm hE_symm h_az))
                have ih' := ih_step
                have hw_not : ¬ C w := by
                  intro hCw
                  exact h_ma_not (graphReach_trans hCw (GraphReach.step (GraphReach.refl hw) (graphReach_right h_az) (hE_symm v w he)))
                exact GraphReach.step ih' ⟨hw, hw_not⟩ he
        -- Compare isOddCompMinRep on W vs W':
        -- Outside C: identical! Inside C: ONLY x = m can satisfy min-rep, iff countPred C n % 2 = 1!
        have hodd_split : oddCompCount n W E =
            oddCompCount n W' E + (if countPred C n % 2 = 1 then 1 else 0) := by
          unfold oddCompCount
          have hs := countPred_split (isOddCompMinRep n W E) C n
          have h_out : countPred (fun x => isOddCompMinRep n W E x ∧ ¬ C x) n =
              countPred (isOddCompMinRep n W' E) n := by
            apply countPred_congr; intro x _
            constructor
            · rintro ⟨⟨hxW, hxmin, hxodd⟩, hnotC⟩
              have hxW' : W' x := ⟨hxW, hnotC⟩
              refine ⟨hxW', ?_, ?_⟩
              · intro y hy hxy'
                exact hxmin y hy ((hreach_W' x y hxW').mp hxy')
              · have hcc : countPred (GraphReach W' E x) n = countPred (GraphReach W E x) n :=
                  countPred_congr _ _ n (fun z _ => hreach_W' x z hxW')
                rw [hcc]; exact hxodd
            · rintro ⟨hxW', hxmin', hxodd'⟩
              refine ⟨⟨hxW'.1, ?_, ?_⟩, hxW'.2⟩
              · intro y hy hxy
                exact hxmin' y hy ((hreach_W' x y hxW').mpr hxy)
              · have hcc : countPred (GraphReach W' E x) n = countPred (GraphReach W E x) n :=
                  countPred_congr _ _ n (fun z _ => hreach_W' x z hxW')
                rw [← hcc]; exact hxodd'
          by_cases hC_odd : countPred C n % 2 = 1
          · have h_in : countPred (fun x => isOddCompMinRep n W E x ∧ C x) n =
                countPred (fun x => x = m) n := by
              apply countPred_congr; intro x _
              constructor
              · rintro ⟨⟨_, hxmin, _⟩, hxC⟩
                have hxm : GraphReach W E x m := graphReach_symm hE_symm hxC
                by_cases h1 : x < m
                · exact False.elim (hmin_m x h1 hxC)
                · by_cases h2 : m < x
                  · exact False.elim (hxmin m h2 hxm)
                  · omega
              · intro hxm; subst hxm
                exact ⟨⟨hmW, hmin_m, hC_odd⟩, GraphReach.refl hmW⟩
            rw [countPred_singleton m n hm_lt] at h_in
            rw [if_true_eq hC_odd]; omega
          · have h_in : countPred (fun x => isOddCompMinRep n W E x ∧ C x) n = 0 := by
              apply countPred_eq_zero_of_empty; intro x _ ⟨⟨_, _, hxodd⟩, hxC⟩
              have hceq : countPred C n = countPred (GraphReach W E x) n :=
                comp_card_eq_of_reach n W E hE_symm hxC
              omega
            rw [if_false_eq hC_odd]; omega
        have ih_res := ih (countPred W' n) hW'_lt W' rfl (fun x hx => hW x hx.1)
        by_cases hC_odd : countPred C n % 2 = 1
        · rw [if_true_eq hC_odd] at hodd_split; omega
        · rw [if_false_eq hC_odd] at hodd_split; omega

theorem tutte_implies_even_card (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ x, V x → x < n) (hE_symm : ∀ a b, E a b → E b a)
    (hTutte : SatisfiesTutteCondition n V E) :
    countPred V n % 2 = 0 := by
  have h0 := hTutte (fun _ => False) (fun _ h => False.elim h)
  have hc0 : countPred (fun _ => False) n = 0 :=
    countPred_eq_zero_of_empty _ n (fun _ _ h => h)
  have hV_eq : oddCompCount n (fun x => V x ∧ ¬ False) E = oddCompCount n V E := by
    unfold oddCompCount
    apply countPred_congr; intro x _
    have hreach : ∀ a b, GraphReach (fun z => V z ∧ ¬ False) E a b ↔ GraphReach V E a b := by
      intro a b; constructor
      · intro h; induction h with
        | refl hz => exact GraphReach.refl hz.1
        | step _ hw he ih => exact GraphReach.step ih hw.1 he
      · intro h; induction h with
        | refl hz => exact GraphReach.refl ⟨hz, not_false⟩
        | step _ hw he ih => exact GraphReach.step ih ⟨hw, not_false⟩ he
    constructor
    · rintro ⟨⟨hxV, _⟩, hmin, hodd⟩
      refine ⟨hxV, fun y hy hxy => hmin y hy ((hreach x y).mpr hxy), ?_⟩
      have hcc := countPred_congr _ _ n (fun z _ => hreach x z)
      omega
    · rintro ⟨hxV, hmin, hodd⟩
      refine ⟨⟨hxV, not_false⟩, fun y hy hxy => hmin y hy ((hreach x y).mp hxy), ?_⟩
      have hcc := countPred_congr _ _ n (fun z _ => hreach x z)
      omega
  have hodd0 : oddCompCount n V E = 0 := by omega
  have hpar := card_mod2_eq_oddCompCount_mod2 n V E hV hE_symm
  omega

/-! ### Edge Addition Monotonicity of `oddCompCount` and `SatisfiesTutteCondition` -/

def addEdge (E : Nat → Nat → Prop) (x y : Nat) (u v : Nat) : Prop :=
  E u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)

theorem addEdge_symm {E : Nat → Nat → Prop} (hE : ∀ a b, E a b → E b a) (x y : Nat) :
    ∀ a b, addEdge E x y a b → addEdge E x y b a := by
  intro a b h
  rcases h with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (hE a b he)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem addEdge_irrefl {E : Nat → Nat → Prop} (hE : ∀ a, ¬ E a a) {x y : Nat} (hxy : x ≠ y) :
    ∀ a, ¬ addEdge E x y a a := by
  intro a h
  rcases h with he | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · exact hE a he
  · exact hxy heq
  · exact hxy heq.symm

theorem oddCompCount_addEdge_le (n : Nat) (W : Nat → Prop) (E : Nat → Nat → Prop) (x y : Nat)
    (hW : ∀ z, W z → z < n) (hE_symm : ∀ a b, E a b → E b a) :
    oddCompCount n W (addEdge E x y) ≤ oddCompCount n W E := by
  let E' := addEdge E x y
  have hE'_symm : ∀ a b, E' a b → E' b a := addEdge_symm hE_symm x y
  have hmono_reach : ∀ a b, GraphReach W E a b → GraphReach W E' a b := by
    intro a b h; induction h with
    | refl hz => exact GraphReach.refl hz
    | step _ hw he ih => exact GraphReach.step ih hw (Or.inl he)
  by_cases hsame : ¬ W x ∨ ¬ W y ∨ GraphReach W E x y
  · have heq_reach : ∀ a b, GraphReach W E' a b ↔ GraphReach W E a b := by
      intro a b; constructor
      · intro h; induction h with
        | refl hz => exact GraphReach.refl hz
        | step h_uv hw he ih =>
            rcases he with he0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact GraphReach.step ih hw he0
            · have hwx : W _ := graphReach_right ih
              rcases hsame with hnx | hny | hxy
              · exact False.elim (hnx hwx)
              · exact False.elim (hny hw)
              · exact graphReach_trans ih hxy
            · have hwy : W _ := graphReach_right ih
              rcases hsame with hnx | hny | hxy
              · exact False.elim (hnx hw)
              · exact False.elim (hny hwy)
              · exact graphReach_trans ih (graphReach_symm hE_symm hxy)
      · exact hmono_reach a b
    have heq_odd : oddCompCount n W E' = oddCompCount n W E := by
      unfold oddCompCount
      apply countPred_congr; intro u _
      unfold isOddCompMinRep
      have hcc := countPred_congr _ _ n (fun z _ => heq_reach u z)
      constructor
      · rintro ⟨hu, hmin, hodd⟩
        exact ⟨hu, fun z hz huz => hmin z hz ((heq_reach u z).mpr huz), by omega⟩
      · rintro ⟨hu, hmin, hodd⟩
        exact ⟨hu, fun z hz huz => hmin z hz ((heq_reach u z).mp huz), by omega⟩
    change oddCompCount n W E' ≤ oddCompCount n W E
    omega
  · have hWx : W x := Classical.byContradiction (fun h => hsame (Or.inl h))
    have hWy : W y := Classical.byContradiction (fun h => hsame (Or.inr (Or.inl h)))
    have hnxy : ¬ GraphReach W E x y := fun h => hsame (Or.inr (Or.inr h))
    let Cx : Nat → Prop := GraphReach W E x
    let Cy : Nat → Prop := GraphReach W E y
    let Cxy : Nat → Prop := fun z => Cx z ∨ Cy z
    have hdisj_xy : ∀ z < n, Cx z → ¬ Cy z := by
      intro z _ hxz hyz
      exact hnxy (graphReach_trans hxz (graphReach_symm hE_symm hyz))
    have hE'_xy : GraphReach W E' x y :=
      GraphReach.step (GraphReach.refl hWx) hWy (Or.inr (Or.inl ⟨rfl, rfl⟩))
    -- Characterize E'-reachability outside Cxy and inside Cxy
    have h_out_reach : ∀ u v, ¬ Cxy u → (GraphReach W E' u v ↔ GraphReach W E u v) := by
      intro u v hnu; constructor
      · intro h; induction h with
        | refl hz => exact GraphReach.refl hz
        | @step mid w _ hw he ih =>
            have hnot_mid : ¬ Cxy mid := by
              rintro (hcx | hcy)
              · exact hnu (Or.inl (graphReach_trans hcx (graphReach_symm hE_symm ih)))
              · exact hnu (Or.inr (graphReach_trans hcy (graphReach_symm hE_symm ih)))
            rcases he with he0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact GraphReach.step ih hw he0
            · exact False.elim (hnot_mid (Or.inl (GraphReach.refl hWx)))
            · exact False.elim (hnot_mid (Or.inr (GraphReach.refl hWy)))
      · exact hmono_reach u v
    have h_in_reach : ∀ u v, Cxy u → (GraphReach W E' u v ↔ Cxy v) := by
      intro u v hu
      have hxu : GraphReach W E' x u := by
        rcases hu with hcx | hcy
        · exact hmono_reach x u hcx
        · exact graphReach_trans hE'_xy (hmono_reach y u hcy)
      constructor
      · intro huv
        have hxv : GraphReach W E' x v := graphReach_trans hxu huv
        have hclosed : ∀ a b, GraphReach W E' a b → Cxy a → Cxy b := by
          intro a b hab; induction hab with
          | refl _ => exact fun h => h
          | step _ hw he ih =>
              intro ha_cxy
              have hmid := ih ha_cxy
              rcases he with he0 | ⟨_, hvy⟩ | ⟨_, hvx⟩
              · rcases hmid with hcx | hcy
                · exact Or.inl (GraphReach.step hcx hw he0)
                · exact Or.inr (GraphReach.step hcy hw he0)
              · rw [hvy]; exact Or.inr (GraphReach.refl hWy)
              · rw [hvx]; exact Or.inl (GraphReach.refl hWx)
        exact hclosed x v hxv (Or.inl (GraphReach.refl hWx))
      · intro hv
        have hxv : GraphReach W E' x v := by
          rcases hv with hcx | hcy
          · exact hmono_reach x v hcx
          · exact graphReach_trans hE'_xy (hmono_reach y v hcy)
        exact graphReach_trans (graphReach_symm hE'_symm hxu) hxv
    -- Split oddCompCount along Cxy
    have h_out_eq : countPred (fun z => isOddCompMinRep n W E' z ∧ ¬ Cxy z) n =
        countPred (fun z => isOddCompMinRep n W E z ∧ ¬ Cxy z) n := by
      apply countPred_congr; intro u _; constructor
      · rintro ⟨⟨huW, hmin, hodd⟩, hnu⟩
        have hcc := countPred_congr _ _ n (fun z _ => h_out_reach u z hnu)
        exact ⟨⟨huW, fun z hz huz => hmin z hz ((h_out_reach u z hnu).mpr huz), by omega⟩, hnu⟩
      · rintro ⟨⟨huW, hmin, hodd⟩, hnu⟩
        have hcc := countPred_congr _ _ n (fun z _ => h_out_reach u z hnu)
        exact ⟨⟨huW, fun z hz huz => hmin z hz ((h_out_reach u z hnu).mp huz), by omega⟩, hnu⟩
    -- Inside Cxy:
    rcases comp_has_unique_min_rep n W E hW hE_symm hWx with ⟨mx, hmx_lt, hmxW, hmx_x, hmin_mx, _⟩
    rcases comp_has_unique_min_rep n W E hW hE_symm hWy with ⟨my, hmy_lt, hmyW, hmy_y, hmin_my, _⟩
    rcases comp_has_unique_min_rep n W E' hW hE'_symm hWx with ⟨mxy, hmxy_lt, hmxyW, hmxy_x, hmin_mxy, _⟩
    have hmxy_cxy : Cxy mxy :=
      (h_in_reach x mxy (Or.inl (GraphReach.refl hWx))).mp (graphReach_symm hE'_symm hmxy_x)
    have hcard_cxy : countPred Cxy n = countPred Cx n + countPred Cy n :=
      countPred_disjoint_or Cx Cy n hdisj_xy
    have hcard_mxy : countPred (GraphReach W E' mxy) n = countPred Cxy n :=
      countPred_congr _ _ n (fun z _ => h_in_reach mxy z hmxy_cxy)
    have hcard_mx : countPred (GraphReach W E mx) n = countPred Cx n :=
      comp_card_eq_of_reach n W E hE_symm hmx_x
    have hcard_my : countPred (GraphReach W E my) n = countPred Cy n :=
      comp_card_eq_of_reach n W E hE_symm hmy_y
    have h_in_E' : countPred (fun z => isOddCompMinRep n W E' z ∧ Cxy z) n ≤
        (countPred Cx n + countPred Cy n) % 2 := by
      by_cases hodd_xy : (countPred Cx n + countPred Cy n) % 2 = 1
      · have hle1 : countPred (fun z => isOddCompMinRep n W E' z ∧ Cxy z) n ≤
            countPred (fun z => z = mxy) n := by
          apply countPred_le_of_imp; intro z _ ⟨⟨_, hzmin, _⟩, hzcxy⟩
          have hz_mxy : GraphReach W E' z mxy := (h_in_reach z mxy hzcxy).mpr hmxy_cxy
          have hmxy_z : GraphReach W E' mxy z := graphReach_symm hE'_symm hz_mxy
          by_cases h1 : z < mxy
          · exact False.elim (hmin_mxy z h1 hmxy_z)
          · by_cases h2 : mxy < z
            · exact False.elim (hzmin mxy h2 hz_mxy)
            · omega
        rw [countPred_singleton mxy n hmxy_lt] at hle1; omega
      · have hz0 : countPred (fun z => isOddCompMinRep n W E' z ∧ Cxy z) n = 0 := by
          apply countPred_eq_zero_of_empty; intro z _ ⟨⟨_, _, hzodd⟩, hzcxy⟩
          have hcc : countPred (GraphReach W E' z) n = countPred Cxy n :=
            countPred_congr _ _ n (fun w _ => h_in_reach z w hzcxy)
          omega
        omega
    -- Lower bound inside Cxy under E:
    have hmx_ne_my : mx ≠ my := by
      intro heq
      have h1 : Cx mx := graphReach_symm hE_symm hmx_x
      have h2 : Cy my := graphReach_symm hE_symm hmy_y
      rw [← heq] at h2
      exact hdisj_xy mx hmx_lt h1 h2
    have h_in_E : (countPred Cx n % 2) + (countPred Cy n % 2) ≤
        countPred (fun z => isOddCompMinRep n W E z ∧ Cxy z) n := by
      have hsplit2 := countPred_disjoint_or
        (fun z => isOddCompMinRep n W E z ∧ Cx z)
        (fun z => isOddCompMinRep n W E z ∧ Cy z) n
        (fun z hz h1 h2 => hdisj_xy z hz h1.2 h2.2)
      have heq_or : countPred (fun z => isOddCompMinRep n W E z ∧ Cxy z) n =
          countPred (fun z => (isOddCompMinRep n W E z ∧ Cx z) ∨ (isOddCompMinRep n W E z ∧ Cy z)) n := by
        apply countPred_congr; intro z _; constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr h2⟩
      have hx_lb : countPred Cx n % 2 ≤ countPred (fun z => isOddCompMinRep n W E z ∧ Cx z) n := by
        by_cases hox : countPred Cx n % 2 = 1
        · have hpos : 0 < countPred (fun z => isOddCompMinRep n W E z ∧ Cx z) n :=
            (countPred_pos_iff _ n).mpr ⟨mx, hmx_lt, ⟨hmxW, hmin_mx, by omega⟩, graphReach_symm hE_symm hmx_x⟩
          omega
        · omega
      have hy_lb : countPred Cy n % 2 ≤ countPred (fun z => isOddCompMinRep n W E z ∧ Cy z) n := by
        by_cases hoy : countPred Cy n % 2 = 1
        · have hpos : 0 < countPred (fun z => isOddCompMinRep n W E z ∧ Cy z) n :=
            (countPred_pos_iff _ n).mpr ⟨my, hmy_lt, ⟨hmyW, hmin_my, by omega⟩, graphReach_symm hE_symm hmy_y⟩
          omega
        · omega
      omega
    have hmod_le : (countPred Cx n + countPred Cy n) % 2 ≤ (countPred Cx n % 2) + (countPred Cy n % 2) := by omega
    have hs1 : oddCompCount n W E' =
        countPred (fun z => isOddCompMinRep n W E' z ∧ Cxy z) n +
        countPred (fun z => isOddCompMinRep n W E' z ∧ ¬ Cxy z) n :=
      countPred_split (isOddCompMinRep n W E') Cxy n
    have hs2 : oddCompCount n W E =
        countPred (fun z => isOddCompMinRep n W E z ∧ Cxy z) n +
        countPred (fun z => isOddCompMinRep n W E z ∧ ¬ Cxy z) n :=
      countPred_split (isOddCompMinRep n W E) Cxy n
    change oddCompCount n W E' ≤ oddCompCount n W E
    omega

theorem satisfiesTutte_addEdge (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop) (x y : Nat)
    (hV : ∀ z, V z → z < n) (hE_symm : ∀ a b, E a b → E b a)
    (hTutte : SatisfiesTutteCondition n V E) :
    SatisfiesTutteCondition n V (addEdge E x y) := by
  intro U hU
  exact Nat.le_trans
    (oddCompCount_addEdge_le n (fun z => V z ∧ ¬ U z) E x y (fun z hz => hV z hz.1) hE_symm)
    (hTutte U hU)

/-! ### Case 1 of Lovasz (1975): Universal Set + Clique Components -/

theorem extend_matching_by_pair (V : Nat → Prop) (E : Nat → Nat → Prop) (a b : Nat)
    (ha : V a) (hb : V b) (hab : a ≠ b) (heab : E a b)
    (hE_symm : ∀ u v, E u v → E v u)
    (hpm' : HasPerfectMatchingOn (fun x => V x ∧ x ≠ a ∧ x ≠ b) E) :
    HasPerfectMatchingOn V E := by
  rcases hpm' with ⟨m', hm'_cl, hm'_fp, hm'_inv, hm'_edge⟩
  let mate : Nat → Nat := fun u => if u = a then b else if u = b then a else m' u
  refine ⟨mate, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hua : u = a
    · rw [hua]; simp [mate, hb]
    · by_cases hub : u = b
      · rw [hub]; simp [mate, hab.symm, ha]
      · simp [mate, hua, hub]; exact (hm'_cl u ⟨hu, hua, hub⟩).1
  · intro u hu
    by_cases hua : u = a
    · rw [hua]; simp [mate]; exact hab.symm
    · by_cases hub : u = b
      · rw [hub]; simp [mate, hab.symm]; exact hab
      · simp [mate, hua, hub]; exact hm'_fp u ⟨hu, hua, hub⟩
  · intro u hu
    by_cases hua : u = a
    · rw [hua]; simp [mate, hab.symm]
    · by_cases hub : u = b
      · rw [hub]; simp [mate, hab.symm]
      · have hm'u := hm'_cl u ⟨hu, hua, hub⟩
        simp [mate, hua, hub, hm'u.2.1, hm'u.2.2, hm'_inv u ⟨hu, hua, hub⟩]
  · intro u hu
    by_cases hua : u = a
    · rw [hua]; simp [mate]; exact heab
    · by_cases hub : u = b
      · rw [hub]; simp [mate, hab.symm]; exact hE_symm a b heab
      · simp [mate, hua, hub]; exact hm'_edge u ⟨hu, hua, hub⟩

theorem universal_clique_components_has_perfect_matching
    (n : Nat) (V U : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ x, V x → x < n)
    (hE_symm : ∀ a b, E a b → E b a)
    (hU_sub : ∀ u, U u → V u)
    (hU_univ : ∀ u v, U u → V v → u ≠ v → E u v)
    (hclique : ∀ x y, (V x ∧ ¬ U x) → (V y ∧ ¬ U y) →
      GraphReach (fun z => V z ∧ ¬ U z) E x y → x ≠ y → E x y)
    (heven : countPred V n % 2 = 0)
    (hodd_le : oddCompCount n (fun z => V z ∧ ¬ U z) E ≤ countPred U n) :
    HasPerfectMatchingOn V E := by
  suffices hmain : ∀ k, ∀ V U : Nat → Prop,
      countPred V n = k →
      (∀ x, V x → x < n) →
      (∀ u, U u → V u) →
      (∀ u v, U u → V v → u ≠ v → E u v) →
      (∀ x y, (V x ∧ ¬ U x) → (V y ∧ ¬ U y) →
        GraphReach (fun z => V z ∧ ¬ U z) E x y → x ≠ y → E x y) →
      k % 2 = 0 →
      oddCompCount n (fun z => V z ∧ ¬ U z) E ≤ countPred U n →
      HasPerfectMatchingOn V E by
    exact hmain (countPred V n) V U rfl hV hU_sub hU_univ hclique heven hodd_le
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro V U hk hV hU_sub hU_univ hclique heven hodd_le
      by_cases hk0 : k = 0
      · refine ⟨fun u => u, fun _ h => h, ?_, fun _ _ => rfl, ?_⟩ <;>
        (intro u hu; have hpos : 0 < countPred V n := (countPred_pos_iff V n).mpr ⟨u, hV u hu, hu⟩; omega)
      · let W : Nat → Prop := fun z => V z ∧ ¬ U z
        have hW : ∀ z, W z → z < n := fun z hz => hV z hz.1
        by_cases hW_empty : countPred W n = 0
        · -- Every vertex of V is in U (so V is an even-sized clique >= 2)
          have hV_in_U : ∀ x, V x → U x := by
            intro x hx
            apply Classical.byContradiction; intro hnu
            have hpos : 0 < countPred W n := (countPred_pos_iff W n).mpr ⟨x, hV x hx, hx, hnu⟩
            omega
          have hk2 : 2 ≤ k := by omega
          rcases (countPred_pos_iff V n).mp (by omega) with ⟨a, ha_lt, haV⟩
          have hpos_b : 0 < countPred (fun x => V x ∧ x ≠ a) n := by
            have hd := countPred_drop_one V a n ha_lt haV; omega
          rcases (countPred_pos_iff _ n).mp hpos_b with ⟨b, hb_lt, hbV, hba⟩
          have hab : a ≠ b := hba.symm
          have heab : E a b := hU_univ a b (hV_in_U a haV) hbV hab
          let V' : Nat → Prop := fun x => V x ∧ x ≠ a ∧ x ≠ b
          let U' : Nat → Prop := fun x => U x ∧ x ≠ a ∧ x ≠ b
          have hd2 : countPred V' n + 2 = countPred V n := countPred_drop_two V a b n ha_lt hb_lt hab haV hbV
          have hW'_zero : oddCompCount n (fun z => V' z ∧ ¬ U' z) E = 0 := by
            unfold oddCompCount
            apply countPred_eq_zero_of_empty; intro z _ hz
            rcases hz.1 with ⟨⟨hzV, hza, hzb⟩, hznU'⟩
            exact hznU' ⟨hV_in_U z hzV, hza, hzb⟩
          have hpm' := ih (k - 2) (by omega) V' U' (by omega)
            (fun x hx => hV x hx.1)
            (fun u hu => ⟨hU_sub u hu.1, hu.2⟩)
            (fun u v hu hv huv => hU_univ u v hu.1 hv.1 huv)
            (fun x _ hx => False.elim (hx.2 ⟨hV_in_U x hx.1.1, hx.1.2⟩))
            (by omega)
            (by omega)
          exact extend_matching_by_pair V E a b haV hbV hab heab hE_symm hpm'
        · -- W is non-empty! Check whether W has an edge (size >= 2 component) or only isolated vertices!
          by_cases hW_edge : ∃ a b, W a ∧ W b ∧ a ≠ b ∧ E a b
          · -- Peel {a, b} inside the same clique component C of W!
            rcases hW_edge with ⟨a, b, haW, hbW, hab, heab⟩
            let V' : Nat → Prop := fun x => V x ∧ x ≠ a ∧ x ≠ b
            have hd2 : countPred V' n + 2 = countPred V n := countPred_drop_two V a b n (hW a haW) (hW b hbW) hab haW.1 hbW.1
            let W' : Nat → Prop := fun z => V' z ∧ ¬ U z
            -- Key fact: Because every component of W is a CLIQUE, removing two adjacent vertices
            -- {a, b} from the clique component C leaves C \ {a, b} either empty or a single clique
            -- of the SAME parity, and leaves all other components of W completely unchanged!
            have hreach_W' : ∀ x y, W' x → W' y → (GraphReach W' E x y ↔ GraphReach W E x y) := by
              intro x y hx' hy'
              have hxW : W x := ⟨hx'.1.1, hx'.2⟩
              have hyW : W y := ⟨hy'.1.1, hy'.2⟩
              constructor
              · intro h
                have haux : ∀ u v, GraphReach W' E u v → GraphReach W E u v := by
                  intro u v huv; induction huv with
                  | refl hz => exact GraphReach.refl ⟨hz.1.1, hz.2⟩
                  | step _ hw he ih_s => exact GraphReach.step ih_s ⟨hw.1.1, hw.2⟩ he
                exact haux x y h
              · intro h
                by_cases hxy_eq : x = y
                · subst hxy_eq; exact GraphReach.refl hx'
                · have hexy : E x y := hclique x y hxW hyW h hxy_eq
                  exact GraphReach.step (GraphReach.refl hx') hy' hexy
            have hodd_W' : oddCompCount n W' E = oddCompCount n W E := by
              -- Use card_mod2 or component bijection? Wait: if |C| = 2, C disappears (was even, 0 odd -> 0 odd).
              -- If |C| >= 3, C \ {a, b} is non-empty and drops in size by 2 (same parity: 1 odd -> 1 odd, 0 odd -> 0 odd)!
              let Ca : Nat → Prop := GraphReach W E a
              have hb_Ca : Ca b := GraphReach.step (GraphReach.refl haW) hbW heab
              unfold oddCompCount
              rw [countPred_split (isOddCompMinRep n W' E) Ca n,
                  countPred_split (isOddCompMinRep n W E) Ca n]
              have h_out : countPred (fun z => isOddCompMinRep n W' E z ∧ ¬ Ca z) n =
                  countPred (fun z => isOddCompMinRep n W E z ∧ ¬ Ca z) n := by
                apply countPred_congr; intro z _
                constructor
                · rintro ⟨⟨hzW', hzmin, hzodd⟩, hnCa⟩
                  have hzW : W z := ⟨hzW'.1.1, hzW'.2⟩
                  have hcc : countPred (GraphReach W' E z) n = countPred (GraphReach W E z) n := by
                    apply countPred_congr; intro w _; constructor
                    · intro hzw'; exact (hreach_W' z w hzW' (graphReach_right hzw')).mp hzw'
                    · intro hzw
                      have hwW : W w := graphReach_right hzw
                      have hwa : w ≠ a := fun h => hnCa (by subst h; exact graphReach_symm hE_symm hzw)
                      have hwb : w ≠ b := fun h => hnCa (by subst h; exact graphReach_trans hb_Ca (graphReach_symm hE_symm hzw))
                      exact (hreach_W' z w hzW' ⟨⟨hwW.1, hwa, hwb⟩, hwW.2⟩).mpr hzw
                  refine ⟨⟨hzW, ?_, by omega⟩, hnCa⟩
                  intro w hw_lt hzw
                  have hwW : W w := graphReach_right hzw
                  have hwa : w ≠ a := fun h => hnCa (by subst h; exact graphReach_symm hE_symm hzw)
                  have hwb : w ≠ b := fun h => hnCa (by subst h; exact graphReach_trans hb_Ca (graphReach_symm hE_symm hzw))
                  exact hzmin w hw_lt ((hreach_W' z w hzW' ⟨⟨hwW.1, hwa, hwb⟩, hwW.2⟩).mpr hzw)
                · rintro ⟨⟨hzW, hzmin, hzodd⟩, hnCa⟩
                  have hza : z ≠ a := fun h => hnCa (by subst h; exact GraphReach.refl haW)
                  have hzb : z ≠ b := fun h => hnCa (by subst h; exact hb_Ca)
                  have hzW' : W' z := ⟨⟨hzW.1, hza, hzb⟩, hzW.2⟩
                  have hcc : countPred (GraphReach W' E z) n = countPred (GraphReach W E z) n := by
                    apply countPred_congr; intro w _; constructor
                    · intro hzw'; exact (hreach_W' z w hzW' (graphReach_right hzw')).mp hzw'
                    · intro hzw
                      have hwW : W w := graphReach_right hzw
                      have hwa : w ≠ a := fun h => hnCa (by subst h; exact graphReach_symm hE_symm hzw)
                      have hwb : w ≠ b := fun h => hnCa (by subst h; exact graphReach_trans hb_Ca (graphReach_symm hE_symm hzw))
                      exact (hreach_W' z w hzW' ⟨⟨hwW.1, hwa, hwb⟩, hwW.2⟩).mpr hzw
                  refine ⟨⟨hzW', ?_, by omega⟩, hnCa⟩
                  intro w hw_lt hzw'
                  exact hzmin w hw_lt ((hreach_W' z w hzW' (graphReach_right hzw')).mp hzw')
              -- Inside Ca: countPred Ca' n + 2 = countPred Ca n!
              let Ca' : Nat → Prop := fun z => Ca z ∧ z ≠ a ∧ z ≠ b
              have hCa_drop : countPred Ca' n + 2 = countPred Ca n :=
                countPred_drop_two Ca a b n (hW a haW) (hW b hbW) hab (GraphReach.refl haW) hb_Ca
              by_cases hCa_odd : countPred Ca n % 2 = 1
              · -- Since countPred Ca n >= 2 and odd, countPred Ca n >= 3, so Ca' is non-empty and odd!
                have hCa'_pos : 0 < countPred Ca' n := by omega
                rcases (countPred_pos_iff Ca' n).mp hCa'_pos with ⟨c0, _, hc0⟩
                have hc0W' : W' c0 := ⟨⟨(graphReach_right hc0.1).1, hc0.2.1, hc0.2.2⟩, (graphReach_right hc0.1).2⟩
                rcases comp_has_unique_min_rep n W E hW hE_symm haW with ⟨m1, hm1_lt, hm1W, hm1_a, hmin1, _⟩
                rcases comp_has_unique_min_rep n W' E (fun z hz => hV z hz.1.1) hE_symm hc0W' with
                  ⟨m2, hm2_lt, hm2W', hm2_c0, hmin2, _⟩
                have hm1_Ca : Ca m1 := graphReach_symm hE_symm hm1_a
                have hm2_Ca : Ca m2 :=
                  graphReach_trans hc0.1 (graphReach_symm hE_symm ((hreach_W' m2 c0 hm2W' hc0W').mp hm2_c0))
                have hcard_m2 : countPred (GraphReach W' E m2) n = countPred Ca' n := by
                  apply countPred_congr; intro w _; constructor
                  · intro hmw'
                    have hwW' := graphReach_right hmw'
                    have hmw := (hreach_W' m2 w hm2W' hwW').mp hmw'
                    exact ⟨graphReach_trans hm2_Ca hmw, hwW'.1.2.1, hwW'.1.2.2⟩
                  · rintro ⟨hwCa, hwa, hwb⟩
                    have hwW := graphReach_right hwCa
                    have hwW' : W' w := ⟨⟨hwW.1, hwa, hwb⟩, hwW.2⟩
                    exact (hreach_W' m2 w hm2W' hwW').mpr (graphReach_trans (graphReach_symm hE_symm hm2_Ca) hwCa)
                have h1_eq : countPred (fun z => isOddCompMinRep n W E z ∧ Ca z) n =
                    countPred (fun z => z = m1) n := by
                  apply countPred_congr; intro z _; constructor
                  · rintro ⟨⟨_, hzmin, _⟩, hzCa⟩
                    have hzm1 : GraphReach W E z m1 := graphReach_trans (graphReach_symm hE_symm hzCa) hm1_Ca
                    have hm1z : GraphReach W E m1 z := graphReach_symm hE_symm hzm1
                    by_cases hlt1 : z < m1
                    · exact False.elim (hmin1 z hlt1 hm1z)
                    · by_cases hlt2 : m1 < z
                      · exact False.elim (hzmin m1 hlt2 hzm1)
                      · omega
                  · intro h; subst h
                    have hcm1 : countPred (GraphReach W E z) n = countPred Ca n :=
                      comp_card_eq_of_reach n W E hE_symm hm1_a
                    exact ⟨⟨hm1W, hmin1, by omega⟩, hm1_Ca⟩
                have h2_eq : countPred (fun z => isOddCompMinRep n W' E z ∧ Ca z) n =
                    countPred (fun z => z = m2) n := by
                  apply countPred_congr; intro z _; constructor
                  · rintro ⟨⟨hzW', hzmin, _⟩, hzCa⟩
                    have hzm2 : GraphReach W' E z m2 :=
                      (hreach_W' z m2 hzW' hm2W').mpr (graphReach_trans (graphReach_symm hE_symm hzCa) hm2_Ca)
                    have hm2z : GraphReach W' E m2 z := graphReach_symm hE_symm hzm2
                    by_cases hlt1 : z < m2
                    · exact False.elim (hmin2 z hlt1 hm2z)
                    · by_cases hlt2 : m2 < z
                      · exact False.elim (hzmin m2 hlt2 hzm2)
                      · omega
                  · intro h; rw [h]
                    exact ⟨⟨hm2W', hmin2, by omega⟩, hm2_Ca⟩
                rw [h1_eq, h2_eq, countPred_singleton m1 n hm1_lt, countPred_singleton m2 n hm2_lt, h_out]
              · -- Ca has even size, so Ca' also has even size: 0 odd reps in both!
                have h1_zero : countPred (fun z => isOddCompMinRep n W E z ∧ Ca z) n = 0 := by
                  apply countPred_eq_zero_of_empty; intro z _ ⟨⟨_, _, hzodd⟩, hzCa⟩
                  have hcc : countPred Ca n = countPred (GraphReach W E z) n :=
                    comp_card_eq_of_reach n W E hE_symm hzCa
                  omega
                have h2_zero : countPred (fun z => isOddCompMinRep n W' E z ∧ Ca z) n = 0 := by
                  apply countPred_eq_zero_of_empty; intro z _ ⟨⟨hzW', _, hzodd⟩, hzCa⟩
                  have hcc : countPred (GraphReach W' E z) n = countPred Ca' n := by
                    apply countPred_congr; intro w _; constructor
                    · intro hzw'
                      have hwW' := graphReach_right hzw'
                      exact ⟨graphReach_trans hzCa ((hreach_W' z w hzW' hwW').mp hzw'), hwW'.1.2.1, hwW'.1.2.2⟩
                    · rintro ⟨hwCa, hwa, hwb⟩
                      have hwW := graphReach_right hwCa
                      have hwW' : W' w := ⟨⟨hwW.1, hwa, hwb⟩, hwW.2⟩
                      exact (hreach_W' z w hzW' hwW').mpr (graphReach_trans (graphReach_symm hE_symm hzCa) hwCa)
                  omega
                rw [h1_zero, h2_zero, h_out]
            have hU_in_V' : ∀ u, U u → V' u := by
              intro u hu
              exact ⟨hU_sub u hu, fun h => haW.2 (h ▸ hu), fun h => hbW.2 (h ▸ hu)⟩
            have hpm' := ih (k - 2) (by omega) V' U (by omega)
              (fun x hx => hV x hx.1)
              hU_in_V'
              (fun u v hu hv huv => hU_univ u v hu hv.1 huv)
              (fun x y hx hy hxy hne =>
                hclique x y ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩ ((hreach_W' x y hx hy).mp hxy) hne)
              (by omega)
              (by change oddCompCount n W' E ≤ countPred U n; rw [hodd_W']; exact hodd_le)
            exact extend_matching_by_pair V E a b haW.1 hbW.1 hab heab hE_symm hpm'
          · -- W is non-empty and has NO edges: every vertex of W is an isolated singleton odd component!
            rcases (countPred_pos_iff W n).mp (by omega) with ⟨a, ha_lt, haW⟩
            have hiso_reach : ∀ x y, W x → (GraphReach W E x y ↔ y = x) := by
              intro x y hxW; constructor
              · intro h
                induction h with
                | refl _ => rfl
                | @step u w _ hw he ih_s =>
                    rw [ih_s] at he
                    by_cases hwx : w = x
                    · exact hwx
                    · exact False.elim (hW_edge ⟨x, w, hxW, hw, fun h => hwx h.symm, he⟩)
              · intro h; rw [h]; exact GraphReach.refl hxW
            have hW_eq_odd : oddCompCount n W E = countPred W n := by
              unfold oddCompCount
              apply countPred_congr; intro x hx_lt
              constructor
              · exact fun h => h.1
              · intro hxW
                refine ⟨hxW, ?_, ?_⟩
                · intro y hy hxy
                  have : y = x := (hiso_reach x y hxW).mp hxy
                  omega
                · have hcc : countPred (GraphReach W E x) n = countPred (fun y => y = x) n :=
                    countPred_congr _ _ n (fun y _ => hiso_reach x y hxW)
                  rw [hcc, countPred_singleton x n hx_lt]
            have hW_odd_le : oddCompCount n W E ≤ countPred U n := hodd_le
            have hU_pos : 0 < countPred U n := by omega
            rcases (countPred_pos_iff U n).mp hU_pos with ⟨u, hu_lt, huU⟩
            have huV : V u := hU_sub u huU
            have hau : a ≠ u := fun h => haW.2 (h ▸ huU)
            have heau : E a u := hE_symm u a (hU_univ u a huU haW.1 hau.symm)
            let V' : Nat → Prop := fun x => V x ∧ x ≠ a ∧ x ≠ u
            let U' : Nat → Prop := fun x => U x ∧ x ≠ u
            have hd2 : countPred V' n + 2 = countPred V n := countPred_drop_two V a u n ha_lt hu_lt hau haW.1 huV
            have hdU : countPred U' n + 1 = countPred U n := countPred_drop_one U u n hu_lt huU
            let W' : Nat → Prop := fun z => V' z ∧ ¬ U' z
            have hW'_iff : ∀ z, W' z ↔ (W z ∧ z ≠ a) := by
              intro z; constructor
              · rintro ⟨⟨hzV, hza, hzu⟩, hznU'⟩
                exact ⟨⟨hzV, fun hzU => hznU' ⟨hzU, hzu⟩⟩, hza⟩
              · rintro ⟨⟨hzV, hznU⟩, hza⟩
                exact ⟨⟨hzV, hza, fun hzu => hznU (hzu ▸ huU)⟩, fun h => hznU h.1⟩
            have hW'_no_edge : ¬ ∃ x y, W' x ∧ W' y ∧ x ≠ y ∧ E x y := by
              rintro ⟨x, y, hx', hy', hxy, hexy⟩
              exact hW_edge ⟨x, y, ((hW'_iff x).mp hx').1, ((hW'_iff y).mp hy').1, hxy, hexy⟩
            have hiso_W' : ∀ x y, W' x → (GraphReach W' E x y ↔ y = x) := by
              intro x y hx'; constructor
              · intro h
                induction h with
                | refl _ => rfl
                | @step u w _ hw he ih_s =>
                    rw [ih_s] at he
                    by_cases hwx : w = x
                    · exact hwx
                    · exact False.elim (hW'_no_edge ⟨x, w, hx', hw, fun h => hwx h.symm, he⟩)
              · intro h; rw [h]; exact GraphReach.refl hx'
            have hW'_odd : oddCompCount n W' E = countPred W' n := by
              unfold oddCompCount
              apply countPred_congr; intro x hx_lt; constructor
              · exact fun h => h.1
              · intro hx'
                refine ⟨hx', ?_, ?_⟩
                · intro y hy hxy
                  have : y = x := (hiso_W' x y hx').mp hxy
                  omega
                · have hcc : countPred (GraphReach W' E x) n = countPred (fun y => y = x) n :=
                    countPred_congr _ _ n (fun y _ => hiso_W' x y hx')
                  rw [hcc, countPred_singleton x n hx_lt]
            have hW'_card : countPred W' n + 1 = countPred W n := by
              have hc : countPred W' n = countPred (fun z => W z ∧ z ≠ a) n :=
                countPred_congr _ _ n (fun z _ => hW'_iff z)
              rw [hc]; exact countPred_drop_one W a n ha_lt haW
            have hpm' := ih (k - 2) (by omega) V' U' (by omega)
              (fun x hx => hV x hx.1)
              (fun x hx => ⟨hU_sub x hx.1, fun h => haW.2 (h ▸ hx.1), hx.2⟩)
              (fun x y hx hy hxy => hU_univ x y hx.1 hy.1 hxy)
              (fun x y hx _ hxy hne => False.elim (hne ((hiso_W' x y hx).mp hxy).symm))
              (by omega)
              (by change oddCompCount n W' E ≤ countPred U' n; omega)
            exact extend_matching_by_pair V E a u haW.1 huV hau heau hE_symm hpm'

/-! ### Case 2 of Lovasz (1975): Chordless P3 Extraction and Alternating-Walk Recombination -/

theorem non_clique_component_has_induced_p3 (W : Nat → Prop) (E : Nat → Nat → Prop)
    {x z : Nat} (hreach : GraphReach W E x z) :
    x ≠ z → ¬ E x z → ∃ a b c, W a ∧ W b ∧ W c ∧ E a b ∧ E b c ∧ a ≠ c ∧ ¬ E a c := by
  induction hreach with
  | refl _ => intro hxz _; exact False.elim (hxz rfl)
  | @step v w h_xv hw he_vw ih =>
      intro hxw hnot
      have hxv_ne : x ≠ v := by
        intro heq; subst heq; exact hnot he_vw
      by_cases he_xv : E x v
      · exact ⟨x, v, w, graphReach_left h_xv, graphReach_right h_xv, hw, he_xv, he_vw, hxw, hnot⟩
      · exact ih hxv_ne he_xv

def walkSeq (M1 M2 : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => if k % 2 = 0 then M1 (walkSeq M1 M2 start k) else M2 (walkSeq M1 M2 start k)

theorem walkSeq_in_V {V : Nat → Prop} {M1 M2 : Nat → Nat}
    (hM1 : ∀ u, V u → V (M1 u)) (hM2 : ∀ u, V u → V (M2 u))
    {s : Nat} (hs : V s) : ∀ k, V (walkSeq M1 M2 s k) := by
  intro k; induction k with
  | zero => exact hs
  | succ t ih =>
      unfold walkSeq
      by_cases ht : t % 2 = 0
      · rw [if_true_eq ht]; exact hM1 _ ih
      · rw [if_false_eq ht]; exact hM2 _ ih

theorem walkSeq_m1_step (M1 M2 : Nat → Nat) (s k : Nat) (hk : k % 2 = 0) :
    walkSeq M1 M2 s (k + 1) = M1 (walkSeq M1 M2 s k) := by
  simp [walkSeq, hk]

theorem walkSeq_m2_step (M1 M2 : Nat → Nat) (s k : Nat) (hk : k % 2 = 1) :
    walkSeq M1 M2 s (k + 1) = M2 (walkSeq M1 M2 s k) := by
  have hne : ¬ (k % 2 = 0) := by omega
  simp [walkSeq, hne]

/-- Injectivity of `walkSeq M1 M2 s` prior to visiting `M2 s`:
Because `M1` and `M2` are fixed-point-free involutions on `V`, `walkSeq M1 M2 s i = walkSeq M1 M2 s j`
(`i < j`) cannot occur as long as `walkSeq M1 M2 s k ≠ M2 s` for all `k < j`. -/
theorem walkSeq_injective_before_m2_start {V : Nat → Prop} {M1 M2 : Nat → Nat}
    (hM1_cl : ∀ u, V u → V (M1 u)) (hM2_cl : ∀ u, V u → V (M2 u))
    (hM1_fp : ∀ u, V u → M1 u ≠ u) (hM2_fp : ∀ u, V u → M2 u ≠ u)
    (hM1_inv : ∀ u, V u → M1 (M1 u) = u) (hM2_inv : ∀ u, V u → M2 (M2 u) = u)
    {s : Nat} (hs : V s) :
    ∀ j, ∀ i, i < j →
      (∀ k < j, walkSeq M1 M2 s k ≠ M2 s) →
      walkSeq M1 M2 s i ≠ walkSeq M1 M2 s j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro i hij hno heq
      have hVi : V (walkSeq M1 M2 s i) := walkSeq_in_V hM1_cl hM2_cl hs i
      have hVj_prev : V (walkSeq M1 M2 s (j - 1)) := walkSeq_in_V hM1_cl hM2_cl hs (j - 1)
      by_cases hi0 : i = 0
      · subst hi0
        -- walkSeq 0 = s = walkSeq j (j >= 1)
        by_cases hj_odd : (j - 1) % 2 = 0
        · -- j = (j-1)+1 with j-1 even: walkSeq j = M1 (walkSeq (j-1)) = s => walkSeq (j-1) = M1 s = walkSeq 1
          have hstep := walkSeq_m1_step M1 M2 s (j - 1) hj_odd
          rw [Nat.sub_add_cancel (by omega)] at hstep
          have hw0s : walkSeq M1 M2 s 0 = s := rfl
          have hm1 : walkSeq M1 M2 s (j - 1) = M1 s := by
            have hjs : walkSeq M1 M2 s j = s := heq.symm.trans hw0s
            have := congrArg M1 (hstep.symm.trans hjs)
            rw [hM1_inv _ hVj_prev] at this
            exact this
          have hw1 : walkSeq M1 M2 s 1 = M1 s := walkSeq_m1_step M1 M2 s 0 rfl
          by_cases hj1 : j = 1
          · subst hj1
            have hms : M1 s = s := hw1.symm.trans (heq.symm.trans hw0s)
            exact hM1_fp s hs hms
          · have h1lt : 1 < j - 1 := by omega
            exact ih (j - 1) (by omega) 1 h1lt
              (fun k hk => hno k (by omega)) (hw1.trans hm1.symm)
        · -- j - 1 is odd: walkSeq j = M2 (walkSeq (j-1)) = s => walkSeq (j-1) = M2 s!
          have hj_o : (j - 1) % 2 = 1 := by omega
          have hstep := walkSeq_m2_step M1 M2 s (j - 1) hj_o
          rw [Nat.sub_add_cancel (by omega)] at hstep
          have hw0s : walkSeq M1 M2 s 0 = s := rfl
          have hm2 : walkSeq M1 M2 s (j - 1) = M2 s := by
            have hjs : walkSeq M1 M2 s j = s := heq.symm.trans hw0s
            have := congrArg M2 (hstep.symm.trans hjs)
            rw [hM2_inv _ hVj_prev] at this
            exact this
          exact hno (j - 1) (by omega) hm2
      · -- Both i >= 1 and j >= 2
        have hVi_prev : V (walkSeq M1 M2 s (i - 1)) := walkSeq_in_V hM1_cl hM2_cl hs (i - 1)
        by_cases hpar : (i - 1) % 2 = (j - 1) % 2
        · -- Same step parity: both come from M1 or both come from M2!
          by_cases hp0 : (i - 1) % 2 = 0
          · have hs1 := walkSeq_m1_step M1 M2 s (i - 1) hp0
            have hs2 := walkSeq_m1_step M1 M2 s (j - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at hs1 hs2
            have heq_prev : walkSeq M1 M2 s (i - 1) = walkSeq M1 M2 s (j - 1) := by
              have := congrArg M1 (hs1.symm.trans (heq.trans hs2))
              rw [hM1_inv _ hVi_prev, hM1_inv _ hVj_prev] at this
              exact this
            exact ih (j - 1) (by omega) (i - 1) (by omega)
              (fun k hk => hno k (by omega)) heq_prev
          · have hp1 : (i - 1) % 2 = 1 := by omega
            have hs1 := walkSeq_m2_step M1 M2 s (i - 1) hp1
            have hs2 := walkSeq_m2_step M1 M2 s (j - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at hs1 hs2
            have heq_prev : walkSeq M1 M2 s (i - 1) = walkSeq M1 M2 s (j - 1) := by
              have := congrArg M2 (hs1.symm.trans (heq.trans hs2))
              rw [hM2_inv _ hVi_prev, hM2_inv _ hVj_prev] at this
              exact this
            exact ih (j - 1) (by omega) (i - 1) (by omega)
              (fun k hk => hno k (by omega)) heq_prev
        · -- Opposite step parity: i and j have opposite parity!
          by_cases hi_even : i % 2 = 0
          · have hj_odd : j % 2 = 1 := by omega
            have hs_i1 := walkSeq_m1_step M1 M2 s i hi_even
            have hs_j := walkSeq_m1_step M1 M2 s (j - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at hs_j
            have h_ij : walkSeq M1 M2 s (i + 1) = walkSeq M1 M2 s (j - 1) := by
              rw [hs_i1, heq, hs_j, hM1_inv _ hVj_prev]
            by_cases hij1 : j = i + 1
            · subst hij1
              rw [hs_i1] at heq
              exact hM1_fp _ hVi heq.symm
            · have hilt : i + 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (i + 1) hilt
                (fun k hk => hno k (by omega)) h_ij
          · have hi_odd : i % 2 = 1 := by omega
            have hj_even : j % 2 = 0 := by omega
            have hs_i1 := walkSeq_m2_step M1 M2 s i hi_odd
            have hs_j := walkSeq_m2_step M1 M2 s (j - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at hs_j
            have h_ij : walkSeq M1 M2 s (i + 1) = walkSeq M1 M2 s (j - 1) := by
              rw [hs_i1, heq, hs_j, hM2_inv _ hVj_prev]
            by_cases hij1 : j = i + 1
            · subst hij1
              rw [hs_i1] at heq
              exact hM2_fp _ hVi heq.symm
            · have hilt : i + 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (i + 1) hilt
                (fun k hk => hno k (by omega)) h_ij

theorem pigeonhole_nat_lt :
    ∀ m : Nat, ∀ f : Nat → Nat,
      (∀ i ≤ m, f i < m) →
      (∀ i j, i < j → j ≤ m → f i ≠ f j) →
      False
  | 0, f, hlt, _ => by have := hlt 0 (by omega); omega
  | m + 1, f, hlt, hinj => by
      by_cases hhit : ∃ i ≤ m, f i = m
      · rcases hhit with ⟨i0, hi0, hfi0⟩
        -- Swap index i0 out by shifting indices >= i0 up by 1
        let g : Nat → Nat := fun i => if i < i0 then f i else f (i + 1)
        have hglt : ∀ i ≤ m, g i < m := by
          intro i hi
          by_cases h1 : i < i0
          · have hfv : f i < m + 1 := hlt i (by omega)
            have hne : f i ≠ m := by
              intro he
              exact hinj i i0 h1 (by omega) (he.trans hfi0.symm)
            simp [g, h1]; omega
          · have hfv : f (i + 1) < m + 1 := hlt (i + 1) (by omega)
            have hne : f (i + 1) ≠ m := by
              intro he
              exact hinj i0 (i + 1) (by omega) (by omega) (hfi0.trans he.symm)
            simp [g, h1]; omega
        have hginj : ∀ i j, i < j → j ≤ m → g i ≠ g j := by
          intro i j hij hjm
          by_cases h1 : i < i0
          · by_cases h2 : j < i0
            · simp [g, h1, h2]; exact hinj i j hij (by omega)
            · simp [g, h1, h2]; exact hinj i (j + 1) (by omega) (by omega)
          · have h2 : ¬ (j < i0) := by omega
            simp [g, h1, h2]; exact hinj (i + 1) (j + 1) (by omega) (by omega)
        exact pigeonhole_nat_lt m g hglt hginj
      · have hglt : ∀ i ≤ m, f i < m := by
          intro i hi
          have hfv : f i < m + 1 := hlt i (by omega)
          have hne : f i ≠ m := fun he => hhit ⟨i, hi, he⟩
          omega
        exact pigeonhole_nat_lt m f hglt (fun i j hij hjm => hinj i j hij (by omega))

/-- The alternating walk `walkSeq M1 M2 d` always reaches `b = M2 d` at a unique minimal
index `T ≤ n`, which is necessarily odd (`T = 2*K + 1`), and `walkSeq M1 M2 d` is strictly
injective on `0 .. T` and closed under both `M1` and `M2`. -/
theorem walkSeq_reaches_m2_start (n : Nat) {V : Nat → Prop} {M1 M2 : Nat → Nat}
    (hV : ∀ u, V u → u < n)
    (hM1_cl : ∀ u, V u → V (M1 u)) (hM2_cl : ∀ u, V u → V (M2 u))
    (hM1_fp : ∀ u, V u → M1 u ≠ u) (hM2_fp : ∀ u, V u → M2 u ≠ u)
    (hM1_inv : ∀ u, V u → M1 (M1 u) = u) (hM2_inv : ∀ u, V u → M2 (M2 u) = u)
    {b d : Nat} (hd : V d) (hM2_bd : M2 b = d) (hM2_db : M2 d = b) :
    ∃ K, 2 * K + 1 ≤ n ∧
      walkSeq M1 M2 d (2 * K + 1) = b ∧
      (∀ i j, i < j → j ≤ 2 * K + 1 → walkSeq M1 M2 d i ≠ walkSeq M1 M2 d j) := by
  have hex_hit : ∃ t < n + 1, walkSeq M1 M2 d t = b := by
    apply Classical.byContradiction; intro hno
    have hnotb : ∀ k ≤ n, walkSeq M1 M2 d k ≠ M2 d := by
      intro k hk heq
      exact hno ⟨k, by omega, heq.trans hM2_db⟩
    have hlt : ∀ i ≤ n, walkSeq M1 M2 d i < n :=
      fun i _ => hV _ (walkSeq_in_V hM1_cl hM2_cl hd i)
    have hinj : ∀ i j, i < j → j ≤ n → walkSeq M1 M2 d i ≠ walkSeq M1 M2 d j := by
      intro i j hij hjn
      exact walkSeq_injective_before_m2_start hM1_cl hM2_cl hM1_fp hM2_fp hM1_inv hM2_inv hd
        j i hij (fun k hk => hnotb k (by omega))
    exact pigeonhole_nat_lt n (walkSeq M1 M2 d) hlt hinj
  rcases exists_min_lt (n + 1) (fun t => walkSeq M1 M2 d t = b) hex_hit with
    ⟨T, hT_lt, hT_eq, hT_min⟩
  have hno_before : ∀ k < T, walkSeq M1 M2 d k ≠ M2 d :=
    fun k hk heq => hT_min k hk (heq.trans hM2_db)
  have hinj_T : ∀ i j, i < j → j ≤ T → walkSeq M1 M2 d i ≠ walkSeq M1 M2 d j := by
    intro i j hij hjT
    exact walkSeq_injective_before_m2_start hM1_cl hM2_cl hM1_fp hM2_fp hM1_inv hM2_inv hd
      j i hij (fun k hk => hno_before k (by omega))
  -- Prove T is odd: T ≠ 0 (since d ≠ b) and if T = 2*m (m >= 1), walkSeq (2m-1) = M2 b = d = walkSeq 0!
  have hT_ne0 : T ≠ 0 := by
    intro h0; subst h0
    have hdb : d = b := hT_eq
    exact hM2_fp d hd (hM2_db.trans hdb.symm)
  have hT_odd : T % 2 = 1 := by
    apply Classical.byContradiction; intro hnot_odd
    have hprev_odd : (T - 1) % 2 = 1 := by omega
    have hstep := walkSeq_m2_step M1 M2 d (T - 1) hprev_odd
    rw [Nat.sub_add_cancel (by omega)] at hstep
    have hVp : V (walkSeq M1 M2 d (T - 1)) := walkSeq_in_V hM1_cl hM2_cl hd (T - 1)
    have hprev_d : walkSeq M1 M2 d (T - 1) = d := by
      have := congrArg M2 (hstep.symm.trans hT_eq)
      rw [hM2_inv _ hVp, hM2_bd] at this
      exact this
    by_cases hT2 : T - 1 = 0
    · omega
    · exact hinj_T 0 (T - 1) (by omega) (by omega) hprev_d.symm
  refine ⟨T / 2, by omega, ?_, ?_⟩
  · have hTeq : 2 * (T / 2) + 1 = T := by omega
    rw [hTeq]; exact hT_eq
  · intro i j hij hj
    have hTeq : 2 * (T / 2) + 1 = T := by omega
    rw [hTeq] at hj
    exact hinj_T i j hij hj

private def findIdxLe (f : Nat → Nat) (u : Nat) : Nat → Option Nat
  | 0 => if f 0 = u then some 0 else none
  | m + 1 =>
      match findIdxLe f u m with
      | some i => some i
      | none => if f (m + 1) = u then some (m + 1) else none

private theorem findIdxLe_some_spec (f : Nat → Nat) (u m i : Nat)
    (h : findIdxLe f u m = some i) : i ≤ m ∧ f i = u := by
  induction m generalizing i with
  | zero =>
      unfold findIdxLe at h
      by_cases h0 : f 0 = u
      · rw [if_true_eq h0] at h; injection h with hi; rw [← hi]; exact ⟨by omega, h0⟩
      · rw [if_false_eq h0] at h; contradiction
  | succ k ih =>
      unfold findIdxLe at h
      cases hfk : findIdxLe f u k with
      | some j =>
          rw [hfk] at h; dsimp at h; injection h with hj; rw [← hj]
          rcases ih j hfk with ⟨hjk, hfj⟩
          exact ⟨by omega, hfj⟩
      | none =>
          rw [hfk] at h; dsimp at h
          by_cases hk1 : f (k + 1) = u
          · rw [if_true_eq hk1] at h; injection h with hi; rw [← hi]; exact ⟨by omega, hk1⟩
          · rw [if_false_eq hk1] at h; contradiction

private theorem findIdxLe_none_spec (f : Nat → Nat) (u m : Nat)
    (h : findIdxLe f u m = none) : ∀ i ≤ m, f i ≠ u := by
  induction m with
  | zero =>
      unfold findIdxLe at h
      by_cases h0 : f 0 = u
      · rw [if_true_eq h0] at h; contradiction
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact h0
  | succ k ih =>
      unfold findIdxLe at h
      cases hfk : findIdxLe f u k with
      | some j => rw [hfk] at h; contradiction
      | none =>
          rw [hfk] at h; dsimp at h
          by_cases hk1 : f (k + 1) = u
          · rw [if_true_eq hk1] at h; contradiction
          · intro i hi
            by_cases hik : i ≤ k
            · exact ih hfk i hik
            · have hik1 : i = k + 1 := by omega
              rw [hik1]; exact hk1

private theorem findIdxLe_of_inj (f : Nat → Nat) (m i : Nat)
    (hi : i ≤ m) (hinj : ∀ x y, x < y → y ≤ m → f x ≠ f y) :
    findIdxLe f (f i) m = some i := by
  cases hres : findIdxLe f (f i) m with
  | none =>
      have hno := findIdxLe_none_spec f (f i) m hres i hi
      exact False.elim (hno rfl)
  | some j =>
      rcases findIdxLe_some_spec f (f i) m j hres with ⟨hjm, hfj⟩
      by_cases h1 : i < j
      · exact False.elim (hinj i j h1 hjm hfj.symm)
      · by_cases h2 : j < i
        · exact False.elim (hinj j i h2 hi hfj)
        · have : j = i := by omega
          subst this; rfl

/-- Core Lovasz (1975) Recombination Lemma:
If `a, b, c, d ∈ V` with `E a b`, `E b c`, `a ≠ c`, `¬ E a c`, `b ≠ d`, `¬ E b d`,
`M1` is a perfect matching of `addEdge E a c`, and `M2` is a perfect matching of `addEdge E b d`,
then `(V, E)` itself admits a perfect matching! -/
theorem lovasz_alternating_recombination
    (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ u, V u → u < n)
    (hE_symm : ∀ u v, E u v → E v u)
    (hE_irrefl : ∀ u, ¬ E u u)
    (a b c d : Nat)
    (ha : V a) (hb : V b) (hc : V c) (hd : V d)
    (he_ab : E a b) (he_bc : E b c)
    (hac : a ≠ c) (hne_ac : ¬ E a c)
    (hbd : b ≠ d) (hne_bd : ¬ E b d)
    (hpm1 : HasPerfectMatchingOn V (addEdge E a c))
    (hpm2 : HasPerfectMatchingOn V (addEdge E b d)) :
    HasPerfectMatchingOn V E := by
  have hab : a ≠ b := fun h => hE_irrefl a (h ▸ he_ab)
  have hbc : b ≠ c := fun h => hE_irrefl b (h ▸ he_bc)
  have had : a ≠ d := fun h => hne_bd (h ▸ hE_symm a b he_ab)
  have hcd : c ≠ d := fun h => hne_bd (h ▸ he_bc)
  rcases hpm1 with ⟨M1, hM1_cl, hM1_fp, hM1_inv, hM1_edge⟩
  rcases hpm2 with ⟨M2, hM2_cl, hM2_fp, hM2_inv, hM2_edge⟩
  -- If M1 does not match a with c, M1 is already in E!
  by_cases hM1_ac : M1 a = c
  · have hM1_ca : M1 c = a := by
      have := congrArg M1 hM1_ac; rw [hM1_inv a ha] at this; exact this.symm
    have hM1_E : ∀ u, V u → u ≠ a → u ≠ c → E u (M1 u) := by
      intro u hu hua huc
      rcases hM1_edge u hu with he | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact he
      · exact False.elim (hua rfl)
      · exact False.elim (huc rfl)
    -- If M2 does not match b with d, M2 is already in E!
    by_cases hM2_bd : M2 b = d
    · have hM2_db : M2 d = b := by
        have := congrArg M2 hM2_bd; rw [hM2_inv b hb] at this; exact this.symm
      have hM2_E : ∀ u, V u → u ≠ b → u ≠ d → E u (M2 u) := by
        intro u hu hub hud
        rcases hM2_edge u hu with he | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact he
        · exact False.elim (hub rfl)
        · exact False.elim (hud rfl)
      -- Extract the single injective alternating walk w_0 = d, ..., w_{2K+1} = b!
      rcases walkSeq_reaches_m2_start n hV hM1_cl hM2_cl hM1_fp hM2_fp hM1_inv hM2_inv
        hd hM2_bd hM2_db with ⟨K, hK_le, hw_end, hw_inj⟩
      let w : Nat → Nat := walkSeq M1 M2 d
      have hw_V : ∀ i, V (w i) := walkSeq_in_V hM1_cl hM2_cl hd
      have hw0 : w 0 = d := rfl
      -- Closure of {w 0 .. w (2K+1)} under M1 and M2:
      have hw_m1_idx : ∀ i ≤ 2 * K + 1, M1 (w i) = w (if i % 2 = 0 then i + 1 else i - 1) := by
        intro i hi
        by_cases h0 : i % 2 = 0
        · rw [if_true_eq h0]; exact (walkSeq_m1_step M1 M2 d i h0).symm
        · rw [if_false_eq h0]
          have hprev : (i - 1) % 2 = 0 := by omega
          have hs := walkSeq_m1_step M1 M2 d (i - 1) hprev
          rw [Nat.sub_add_cancel (by omega)] at hs
          have := congrArg M1 hs
          rw [hM1_inv _ (hw_V (i - 1))] at this
          exact this
      have hw_m2_idx : ∀ i ≤ 2 * K + 1,
          M2 (w i) = w (if i = 0 then 2 * K + 1 else if i = 2 * K + 1 then 0 else if i % 2 = 1 then i + 1 else i - 1) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp [w, hw0, hw_end, hM2_db]
        · by_cases hiend : i = 2 * K + 1
          · subst hiend; rw [if_false_eq hi0, if_true_eq rfl]; change M2 (walkSeq M1 M2 d (2 * K + 1)) = d; rw [hw_end, hM2_bd]
          · rw [if_false_eq hi0, if_false_eq hiend]
            by_cases ho : i % 2 = 1
            · rw [if_true_eq ho]; exact (walkSeq_m2_step M1 M2 d i ho).symm
            · rw [if_false_eq ho]
              have hprev : (i - 1) % 2 = 1 := by omega
              have hs := walkSeq_m2_step M1 M2 d (i - 1) hprev
              rw [Nat.sub_add_cancel (by omega)] at hs
              have := congrArg M2 hs
              rw [hM2_inv _ (hw_V (i - 1))] at this
              exact this
      -- Check whether `a` appears in `{w 0 .. w (2K+1)}`!
      cases hfa : findIdxLe w a (2 * K + 1) with
      | none =>
          -- `a` does not appear on `w 0 .. w (2K+1)`, hence `c = M1 a` also does not appear!
          have hno_a : ∀ i ≤ 2 * K + 1, w i ≠ a := findIdxLe_none_spec w a (2 * K + 1) hfa
          have hno_c : ∀ i ≤ 2 * K + 1, w i ≠ c := by
            intro i hi hwic
            have hm1 := hw_m1_idx i hi
            let j := if i % 2 = 0 then i + 1 else i - 1
            have hj_le : j ≤ 2 * K + 1 := by dsimp [j]; split <;> omega
            have hwja : w j = a := by
              dsimp [j]
              rw [← hm1, hwic, hM1_ca]
            exact hno_a j hj_le hwja
          -- Mate := M1 on {w 0 .. w (2K+1)}, and M2 outside!
          let inW : Nat → Prop := fun u => findIdxLe w u (2 * K + 1) ≠ none
          have hinW_iff : ∀ u, inW u ↔ ∃ i ≤ 2 * K + 1, w i = u := by
            intro u; constructor
            · intro h
              cases hf : findIdxLe w u (2 * K + 1) with
              | none => exact False.elim (h hf)
              | some i => exact ⟨i, findIdxLe_some_spec w u (2 * K + 1) i hf⟩
            · rintro ⟨i, hi, rfl⟩
              dsimp [inW]; rw [findIdxLe_of_inj w (2 * K + 1) i hi hw_inj]; simp
          have hinW_m1 : ∀ u, inW u → inW (M1 u) := by
            intro u hu
            rcases (hinW_iff u).mp hu with ⟨i, hi, rfl⟩
            rw [hw_m1_idx i hi]
            exact (hinW_iff _).mpr ⟨_, by split <;> omega, rfl⟩
          have hnotinW_m2 : ∀ u, V u → ¬ inW u → ¬ inW (M2 u) := by
            intro u hu hnu h_in
            rcases (hinW_iff (M2 u)).mp h_in with ⟨i, hi, hwi⟩
            have hm2i := hw_m2_idx i hi
            have hu_eq : u = M2 (w i) := by
              have := congrArg M2 hwi; rw [hM2_inv u hu] at this; exact this.symm
            rw [hm2i] at hu_eq
            exact hnu ((hinW_iff u).mpr ⟨_, by split <;> try { split <;> try { split <;> omega } <;> omega } <;> omega, hu_eq.symm⟩)
          let mate : Nat → Nat := fun u => if inW u then M1 u else M2 u
          refine ⟨mate, ?_, ?_, ?_, ?_⟩
          · intro u hu; dsimp [mate]; split
            · exact hM1_cl u hu
            · exact hM2_cl u hu
          · intro u hu; dsimp [mate]; split
            · exact hM1_fp u hu
            · exact hM2_fp u hu
          · intro u hu
            by_cases hw_u : inW u
            · have hw_m1u : inW (M1 u) := hinW_m1 u hw_u
              simp [mate, hw_u, hw_m1u, hM1_inv u hu]
            · have hnw_m2u : ¬ inW (M2 u) := hnotinW_m2 u hu hw_u
              simp [mate, hw_u, hnw_m2u, hM2_inv u hu]
          · intro u hu
            by_cases hw_u : inW u
            · simp [mate, hw_u]
              rcases (hinW_iff u).mp hw_u with ⟨i, hi, rfl⟩
              exact hM1_E (w i) hu (hno_a i hi) (hno_c i hi)
            · simp [mate, hw_u]
              have hub : u ≠ b := fun h => hw_u ((hinW_iff u).mpr ⟨2 * K + 1, by omega, hw_end.trans h.symm⟩)
              have hud : u ≠ d := fun h => hw_u ((hinW_iff u).mpr ⟨0, by omega, h.symm⟩)
              exact hM2_E u hu hub hud
      | some ia =>
          -- `a = w ia` IS on the cycle `w 0 .. w (2K+1)`!
          rcases findIdxLe_some_spec w a (2 * K + 1) ia hfa with ⟨hia_le, hw_ia⟩
          -- Let r = ia / 2, so {w (2r), w (2r+1)} = {a, c}!
          let r := ia / 2
          have hr_le : r ≤ K := by omega
          have h2r_set : (w (2 * r) = a ∧ w (2 * r + 1) = c) ∨ (w (2 * r) = c ∧ w (2 * r + 1) = a) := by
            by_cases hia_ev : ia % 2 = 0
            · have h2r_eq : 2 * r = ia := by omega
              left
              refine ⟨by rw [h2r_eq]; exact hw_ia, ?_⟩
              have hs := walkSeq_m1_step M1 M2 d (2 * r) (by omega)
              change w (2 * r + 1) = M1 (w (2 * r)) at hs
              rw [hs, h2r_eq, hw_ia, hM1_ac]
            · have h2r1_eq : 2 * r + 1 = ia := by omega
              right
              have hs := walkSeq_m1_step M1 M2 d (2 * r) (by omega)
              change w (2 * r + 1) = M1 (w (2 * r)) at hs
              have hw2r : w (2 * r) = c := by
                have h1 : M1 (w (2 * r)) = a := hs.symm.trans (by rw [h2r1_eq]; exact hw_ia)
                have := congrArg M1 h1
                rw [hM1_inv _ (hw_V (2 * r)), hM1_ac] at this
                exact this
              exact ⟨hw2r, by rw [h2r1_eq]; exact hw_ia⟩
          -- Note r ≠ 0 (since w 0 = d ∉ {a, c}) and r ≠ K (since w (2K+1) = b ∉ {a, c})!
          have hr_pos : 1 ≤ r := by
            apply Classical.byContradiction; intro h0
            have hr0 : r = 0 := by omega
            rcases h2r_set with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hr0] at h1; simp [w] at h1)
            · exact had h1.symm
            · exact hcd h1.symm
          have hr_ltK : r < K := by
            apply Classical.byContradiction; intro hge
            have hrK : r = K := by omega
            rcases h2r_set with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [hrK] at h2; simp [w] at hw_end h2)
            · exact hbc (hw_end.symm.trans h2)
            · exact hab (h2.symm.trans hw_end)
          -- Index involution `idxMate` on `0 .. 2K+1`:
          -- 0 .. 2r-1: i <-> (if i%2=0 then i+1 else i-1) [M1]
          -- 2r <-> 2K+1 [E between w(2r) ∈ {a,c} and w(2K+1) = b!]
          -- 2r+1 .. 2K: i <-> (if i%2=1 then i+1 else i-1) [M2]
          let idxMate : Nat → Nat := fun i =>
            if i < 2 * r then (if i % 2 = 0 then i + 1 else i - 1)
            else if i = 2 * r then 2 * K + 1
            else if i = 2 * K + 1 then 2 * r
            else (if i % 2 = 1 then i + 1 else i - 1)
          have hidx_le : ∀ i ≤ 2 * K + 1, idxMate i ≤ 2 * K + 1 := by
            intro i hi; dsimp [idxMate]
            split
            · split <;> omega
            · split
              · omega
              · split
                · omega
                · split <;> omega
          have hidx_ne : ∀ i ≤ 2 * K + 1, idxMate i ≠ i := by
            intro i hi; dsimp [idxMate]
            split
            · split <;> omega
            · split
              · omega
              · split
                · omega
                · split <;> omega
          have hidx_inv : ∀ i ≤ 2 * K + 1, idxMate (idxMate i) = i := by
            intro i hi
            by_cases h1 : i < 2 * r
            · by_cases hev : i % 2 = 0
              · have hj : idxMate i = i + 1 := by simp [idxMate, h1, hev]
                rw [hj]
                have h1' : i + 1 < 2 * r := by omega
                have hod : ¬ ((i + 1) % 2 = 0) := by omega
                simp [idxMate, h1', hod]
              · have hj : idxMate i = i - 1 := by simp [idxMate, h1, hev]
                rw [hj]
                have h1' : i - 1 < 2 * r := by omega
                have hev' : (i - 1) % 2 = 0 := by omega
                simp [idxMate, h1', hev']; omega
            · by_cases h2 : i = 2 * r
              · subst h2
                have hj : idxMate (2 * r) = 2 * K + 1 := by simp [idxMate]
                rw [hj]
                have hna : ¬ (2 * K + 1 < 2 * r) := by omega
                have hnb : ¬ (2 * K + 1 = 2 * r) := by omega
                simp [idxMate, hna, hnb]
              · by_cases h3 : i = 2 * K + 1
                · subst h3
                  have hna : ¬ (2 * K + 1 < 2 * r) := by omega
                  have hnb : ¬ (2 * K + 1 = 2 * r) := by omega
                  have hj : idxMate (2 * K + 1) = 2 * r := by simp [idxMate, hna, hnb]
                  rw [hj]; simp [idxMate]
                · -- 2*r + 1 <= i <= 2*K
                  by_cases hod : i % 2 = 1
                  · have hj : idxMate i = i + 1 := by simp [idxMate, h1, h2, h3, hod]
                    rw [hj]
                    have h1' : ¬ (i + 1 < 2 * r) := by omega
                    have h2' : ¬ (i + 1 = 2 * r) := by omega
                    have h3' : ¬ (i + 1 = 2 * K + 1) := by omega
                    have hev' : ¬ ((i + 1) % 2 = 1) := by omega
                    have hj2 : idxMate (i + 1) = (i + 1) - 1 := by
                      dsimp only [idxMate]
                      rw [if_false_eq h1', if_false_eq h2', if_false_eq h3', if_false_eq hev']
                    rw [hj2]; omega
                  · have hj : idxMate i = i - 1 := by simp [idxMate, h1, h2, h3, hod]
                    rw [hj]
                    have h1' : ¬ (i - 1 < 2 * r) := by omega
                    have h2' : ¬ (i - 1 = 2 * r) := by omega
                    have h3' : ¬ (i - 1 = 2 * K + 1) := by omega
                    have hod' : (i - 1) % 2 = 1 := by omega
                    have hj2 : idxMate (i - 1) = (i - 1) + 1 := by
                      dsimp only [idxMate]
                      rw [if_false_eq h1', if_false_eq h2', if_false_eq h3', if_true_eq hod']
                    rw [hj2]; omega
          have hidx_edge : ∀ i ≤ 2 * K + 1, E (w i) (w (idxMate i)) := by
            intro i hi
            by_cases h1 : i < 2 * r
            · -- M1 edge, and i ≠ 2r, 2r+1 so w i ∉ {a, c}!
              have hm1_eq : w (idxMate i) = M1 (w i) := by
                rw [hw_m1_idx i hi]
                simp [idxMate, h1]
              rw [hm1_eq]
              have hna : w i ≠ a := by
                rcases h2r_set with ⟨ha_eq, _⟩ | ⟨_, ha_eq⟩
                · intro h; exact hw_inj i (2 * r) (by omega) (by omega) (h.trans ha_eq.symm)
                · intro h; exact hw_inj i (2 * r + 1) (by omega) (by omega) (h.trans ha_eq.symm)
              have hnc : w i ≠ c := by
                rcases h2r_set with ⟨_, hc_eq⟩ | ⟨hc_eq, _⟩
                · intro h; exact hw_inj i (2 * r + 1) (by omega) (by omega) (h.trans hc_eq.symm)
                · intro h; exact hw_inj i (2 * r) (by omega) (by omega) (h.trans hc_eq.symm)
              exact hM1_E (w i) (hw_V i) hna hnc
            · by_cases h2 : i = 2 * r
              · subst h2
                have hj : idxMate (2 * r) = 2 * K + 1 := by simp [idxMate]
                rw [hj]
                have hwend : w (2 * K + 1) = b := hw_end
                rw [hwend]
                rcases h2r_set with ⟨ha_eq, _⟩ | ⟨hc_eq, _⟩
                · rw [ha_eq]; exact he_ab
                · rw [hc_eq]; exact hE_symm b c he_bc
              · by_cases h3 : i = 2 * K + 1
                · subst h3
                  have hna : ¬ (2 * K + 1 < 2 * r) := by omega
                  have hnb : ¬ (2 * K + 1 = 2 * r) := by omega
                  have hj : idxMate (2 * K + 1) = 2 * r := by simp [idxMate, hna, hnb]
                  rw [hj]
                  have hwend : w (2 * K + 1) = b := hw_end
                  rw [hwend]
                  rcases h2r_set with ⟨ha_eq, _⟩ | ⟨hc_eq, _⟩
                  · rw [ha_eq]; exact hE_symm a b he_ab
                  · rw [hc_eq]; exact he_bc
                · -- 2*r + 1 <= i <= 2*K: M2 edge, and 0 < i < 2K+1 so w i ∉ {d, b}!
                  have hm2_eq : w (idxMate i) = M2 (w i) := by
                    have hi0 : ¬ (i = 0) := by omega
                    rw [hw_m2_idx i hi, if_false_eq hi0, if_false_eq h3]
                    simp [idxMate, h1, h2, h3]
                  rw [hm2_eq]
                  have hnb : w i ≠ b := fun h =>
                    hw_inj i (2 * K + 1) (by omega) (by omega) (h.trans hw_end.symm)
                  have hnd : w i ≠ d := fun h =>
                    hw_inj 0 i (by omega) (by omega) (hw0.trans h.symm)
                  exact hM2_E (w i) (hw_V i) hnb hnd
          -- Build final `mate`: `w (idxMate i)` when `findIdxLe w u (2K+1) = some i`, else `M1 u`!
          let mate : Nat → Nat := fun u =>
            match findIdxLe w u (2 * K + 1) with
            | some i => w (idxMate i)
            | none => M1 u
          have hnotin_m1 : ∀ u, V u → findIdxLe w u (2 * K + 1) = none →
              findIdxLe w (M1 u) (2 * K + 1) = none := by
            intro u hu hnone
            cases hfm : findIdxLe w (M1 u) (2 * K + 1) with
            | none => rfl
            | some i =>
                rcases findIdxLe_some_spec w (M1 u) (2 * K + 1) i hfm with ⟨hi_le, hwi⟩
                have hu_eq : u = M1 (w i) := by
                  have := congrArg M1 hwi; rw [hM1_inv u hu] at this; exact this.symm
                rw [hw_m1_idx i hi_le] at hu_eq
                let j := if i % 2 = 0 then i + 1 else i - 1
                have hj_le : j ≤ 2 * K + 1 := by dsimp [j]; split <;> omega
                have hno := findIdxLe_none_spec w u (2 * K + 1) hnone j hj_le
                exact False.elim (hno hu_eq.symm)
          refine ⟨mate, ?_, ?_, ?_, ?_⟩
          · intro u hu; dsimp [mate]
            cases hf : findIdxLe w u (2 * K + 1) with
            | some i => exact hw_V (idxMate i)
            | none => exact hM1_cl u hu
          · intro u hu; dsimp [mate]
            cases hf : findIdxLe w u (2 * K + 1) with
            | some i =>
                rcases findIdxLe_some_spec w u (2 * K + 1) i hf with ⟨hi_le, rfl⟩
                have hji_ne := hidx_ne i hi_le
                have hj_le := hidx_le i hi_le
                intro heq
                by_cases hlt1 : idxMate i < i
                · exact hw_inj (idxMate i) i hlt1 hi_le heq
                · exact hw_inj i (idxMate i) (by omega) hj_le heq.symm
            | none => exact hM1_fp u hu
          · intro u hu; dsimp [mate]
            cases hf : findIdxLe w u (2 * K + 1) with
            | some i =>
                rcases findIdxLe_some_spec w u (2 * K + 1) i hf with ⟨hi_le, rfl⟩
                have hj_le := hidx_le i hi_le
                have hfj := findIdxLe_of_inj w (2 * K + 1) (idxMate i) hj_le hw_inj
                simp [hfj, hidx_inv i hi_le]
            | none =>
                have hfm := hnotin_m1 u hu hf
                simp [hfm, hM1_inv u hu]
          · intro u hu; dsimp [mate]
            cases hf : findIdxLe w u (2 * K + 1) with
            | some i =>
                rcases findIdxLe_some_spec w u (2 * K + 1) i hf with ⟨hi_le, rfl⟩
                exact hidx_edge i hi_le
            | none =>
                have hno := findIdxLe_none_spec w u (2 * K + 1) hf
                have hua : u ≠ a := by
                  rcases h2r_set with ⟨ha_eq, _⟩ | ⟨_, ha_eq⟩
                  · intro h; exact hno (2 * r) (by omega) (ha_eq.trans h.symm)
                  · intro h; exact hno (2 * r + 1) (by omega) (ha_eq.trans h.symm)
                have huc : u ≠ c := by
                  rcases h2r_set with ⟨_, hc_eq⟩ | ⟨hc_eq, _⟩
                  · intro h; exact hno (2 * r + 1) (by omega) (hc_eq.trans h.symm)
                  · intro h; exact hno (2 * r) (by omega) (hc_eq.trans h.symm)
                exact hM1_E u hu hua huc
    · -- M2 does not match b with d!
      have hM2_all_E : ∀ u, V u → E u (M2 u) := by
        intro u hu
        rcases hM2_edge u hu with he | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact he
        · rw [h1] at h2; exact False.elim (hM2_bd h2)
        · rw [h1] at h2
          have : M2 b = d := by
            have := congrArg M2 h2; rw [hM2_inv d hd] at this; exact this.symm
          exact False.elim (hM2_bd this)
      exact ⟨M2, hM2_cl, hM2_fp, hM2_inv, hM2_all_E⟩
  · -- M1 does not match a with c!
    have hM1_all_E : ∀ u, V u → E u (M1 u) := by
      intro u hu
      rcases hM1_edge u hu with he | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact he
      · rw [h1] at h2; exact False.elim (hM1_ac h2)
      · rw [h1] at h2
        have : M1 a = c := by
          have := congrArg M1 h2; rw [hM1_inv c hc] at this; exact this.symm
        exact False.elim (hM1_ac this)
    exact ⟨M1, hM1_cl, hM1_fp, hM1_inv, hM1_all_E⟩

/-! ### Full Finite Tutte 1-Factor Sufficiency Theorem -/

private def isMissingPair (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop) (p : Nat) : Prop :=
  p / n < p % n ∧ V (p / n) ∧ V (p % n) ∧ ¬ E (p / n) (p % n)

private def missingPairCount (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop) : Nat :=
  countPred (isMissingPair n V E) (n * n)

private theorem encode_pair_div_mod (n u v : Nat) (hu : u < n) (hv : v < n) :
    (u * n + v) < n * n ∧ (u * n + v) / n = u ∧ (u * n + v) % n = v := by
  have hn_pos : 0 < n := by omega
  have hlt : u * n + v < n * n := by
    have h1 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have h2 : u * n + n = (u + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (u * n + v) / n = u := by
    rw [Nat.mul_comm u n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hv]; omega
  have hmod : (u * n + v) % n = v := by
    rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  exact ⟨hlt, hdiv, hmod⟩

private theorem missingPairCount_addEdge_lt (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (x y : Nat) (hx : V x) (hy : V y) (hx_lt : x < n) (hy_lt : y < n)
    (hxy : x ≠ y) (hnot : ¬ E x y) (hE_symm : ∀ a b, E a b → E b a) :
    missingPairCount n V (addEdge E x y) < missingPairCount n V E := by
  let a := if x < y then x else y
  let b := if x < y then y else x
  have hab : a < b := by dsimp [a, b]; split <;> omega
  have haV : V a := by dsimp [a]; split <;> assumption
  have hbV : V b := by dsimp [b]; split <;> assumption
  have ha_lt : a < n := by dsimp [a]; split <;> omega
  have hb_lt : b < n := by dsimp [b]; split <;> omega
  have hnot_ab : ¬ E a b := by
    dsimp [a, b]; split
    · exact hnot
    · exact fun h => hnot (hE_symm y x h)
  have he_add : addEdge E x y a b := by
    dsimp [a, b]; split
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rcases encode_pair_div_mod n a b ha_lt hb_lt with ⟨hp_lt, hp_div, hp_mod⟩
  let p0 := a * n + b
  have hp0_in : isMissingPair n V E p0 := by
    unfold isMissingPair; rw [hp_div, hp_mod]; exact ⟨hab, haV, hbV, hnot_ab⟩
  have hdrop := countPred_drop_one (isMissingPair n V E) p0 (n * n) hp_lt hp0_in
  have hle : missingPairCount n V (addEdge E x y) ≤
      countPred (fun p => isMissingPair n V E p ∧ p ≠ p0) (n * n) := by
    apply countPred_le_of_imp
    intro p _ hp'
    refine ⟨⟨hp'.1, hp'.2.1, hp'.2.2.1, fun he => hp'.2.2.2 (Or.inl he)⟩, ?_⟩
    intro hpp0; subst hpp0
    unfold isMissingPair at hp'
    rw [hp_div, hp_mod] at hp'
    exact hp'.2.2.2 he_add
  unfold missingPairCount at hle ⊢
  omega

/-- Regime-Independent Finite Tutte 1-Factor Sufficiency Theorem:
Any finite simple graph `(V, E)` on `< n` satisfying `SatisfiesTutteCondition n V E`
(`oddCompCount(V \ U) ≤ |U|` for every `U ⊆ V`) admits a fixed-point-free involutive mate. -/
theorem finite_tutte_one_factor_sufficiency
    (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ u, V u → u < n)
    (hE_symm : ∀ u v, E u v → E v u)
    (hE_irrefl : ∀ u, ¬ E u u)
    (hTutte : SatisfiesTutteCondition n V E) :
    HasPerfectMatchingOn V E := by
  suffices hmain : ∀ m, ∀ E : Nat → Nat → Prop,
      missingPairCount n V E = m →
      (∀ u v, E u v → E v u) →
      (∀ u, ¬ E u u) →
      SatisfiesTutteCondition n V E →
      HasPerfectMatchingOn V E by
    exact hmain (missingPairCount n V E) E rfl hE_symm hE_irrefl hTutte
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro E hm hE_symm hE_irrefl hTutte
      let U_univ : Nat → Prop := fun u => V u ∧ ∀ v, V v → u ≠ v → E u v
      let W : Nat → Prop := fun z => V z ∧ ¬ U_univ z
      by_cases hall_cliques : ∀ x y, W x → W y → GraphReach W E x y → x ≠ y → E x y
      · have heven := tutte_implies_even_card n V E hV hE_symm hTutte
        have hodd_le := hTutte U_univ (fun _ hu => hu.1)
        exact universal_clique_components_has_perfect_matching n V U_univ E
          hV hE_symm (fun _ hu => hu.1) (fun u v hu hv huv => hu.2 v hv huv)
          hall_cliques heven hodd_le
      · -- Extract x, z in W in the same component with x ≠ z and ¬ E x z!
        have hex_pair : ∃ x z, W x ∧ W z ∧ GraphReach W E x z ∧ x ≠ z ∧ ¬ E x z := by
          apply Classical.byContradiction; intro hno
          apply hall_cliques
          intro x y hx hy hreach hne
          apply Classical.byContradiction; intro hne_edge
          exact hno ⟨x, y, hx, hy, hreach, hne, hne_edge⟩
        rcases hex_pair with ⟨x, z, _, _, hreach_xz, hxz, hnot_xz⟩
        rcases non_clique_component_has_induced_p3 W E hreach_xz hxz hnot_xz with
          ⟨a, b, c, haW, hbW, hcW, he_ab, he_bc, hac, hnot_ac⟩
        -- Since b ∈ W = V \ U_univ, b is NOT universal in V, so ∃ d ∈ V, b ≠ d ∧ ¬ E b d!
        have hex_d : ∃ d, V d ∧ b ≠ d ∧ ¬ E b d := by
          apply Classical.byContradiction; intro hno
          exact hbW.2 ⟨hbW.1, fun d hd hbd => Classical.byContradiction (fun hne => hno ⟨d, hd, hbd, hne⟩)⟩
        rcases hex_d with ⟨d, hdV, hbd, hnot_bd⟩
        -- Apply inner induction to E1 = addEdge E a c and E2 = addEdge E b d!
        let E1 := addEdge E a c
        let E2 := addEdge E b d
        have hm1_lt : missingPairCount n V E1 < m := by
          rw [← hm]
          exact missingPairCount_addEdge_lt n V E a c haW.1 hcW.1
            (hV a haW.1) (hV c hcW.1) hac hnot_ac hE_symm
        have hm2_lt : missingPairCount n V E2 < m := by
          rw [← hm]
          exact missingPairCount_addEdge_lt n V E b d hbW.1 hdV
            (hV b hbW.1) (hV d hdV) hbd hnot_bd hE_symm
        have hpm1 := ih (missingPairCount n V E1) hm1_lt E1 rfl
          (addEdge_symm hE_symm a c) (addEdge_irrefl hE_irrefl hac)
          (satisfiesTutte_addEdge n V E a c hV hE_symm hTutte)
        have hpm2 := ih (missingPairCount n V E2) hm2_lt E2 rfl
          (addEdge_symm hE_symm b d) (addEdge_irrefl hE_irrefl hbd)
          (satisfiesTutte_addEdge n V E b d hV hE_symm hTutte)
        exact lovasz_alternating_recombination n V E hV hE_symm hE_irrefl
          a b c d haW.1 hbW.1 hcW.1 hdV he_ab he_bc hac hnot_ac hbd hnot_bd hpm1 hpm2

/-! ### Two-Way Finite Tutte 1-Factor Equivalence (Necessity + Lovasz Sufficiency) -/

theorem countPred_inj_le (P Q : Nat → Prop) (n : Nat) (f : Nat → Nat)
    (hmap : ∀ x < n, P x → f x < n ∧ Q (f x))
    (hinj : ∀ x y, x < n → y < n → P x → P y → f x = f y → x = y) :
    countPred P n ≤ countPred Q n := by
  suffices hgen : ∀ m, m ≤ n → ∀ Q' : Nat → Prop,
      (∀ x < m, P x → f x < n ∧ Q' (f x)) →
      countPred P m ≤ countPred Q' n by
    exact hgen n (Nat.le_refl n) Q hmap
  intro m
  induction m with
  | zero => intro _ _ _; simp [countPred]
  | succ k ih =>
      intro hkn Q' hmap'
      by_cases hpk : P k
      · rcases hmap' k (by omega) hpk with ⟨hfk_lt, hQfk⟩
        have hdrop := countPred_drop_one Q' (f k) n hfk_lt hQfk
        have ih' := ih (by omega) (fun z => Q' z ∧ z ≠ f k) (fun x hx hpx => by
          rcases hmap' x (by omega) hpx with ⟨hfx_lt, hQfx⟩
          refine ⟨hfx_lt, hQfx, ?_⟩
          intro heq
          have hxk := hinj x k (by omega) (by omega) hpx hpk heq
          omega)
        simp [countPred, hpk]
        omega
      · have ih' := ih (by omega) Q' (fun x hx hpx => hmap' x (by omega) hpx)
        simp [countPred, hpk]
        exact ih'

/-- Necessity direction of Tutte's 1-factor theorem on any finite graph `(V, E)` on `< n`. -/
theorem hasPerfectMatchingOn_implies_tutte
    (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ u, V u → u < n)
    (hE_symm : ∀ u v, E u v → E v u)
    (hpm : HasPerfectMatchingOn V E) :
    SatisfiesTutteCondition n V E := by
  rcases hpm with ⟨mate, hm_cl, hm_fp, hm_inv, hm_edge⟩
  intro U _hU
  let W : Nat → Prop := fun x => V x ∧ ¬ U x
  let OddRep : Nat → Prop := isOddCompMinRep n W E
  have hex_exit : ∀ u < n, OddRep u →
      ∃ x < n, GraphReach W E u x ∧ U (mate x) := by
    intro u _ ⟨_huW, _humin, huodd⟩
    apply Classical.byContradiction; intro hno
    have hclosed : ∀ x, GraphReach W E u x → GraphReach W E u (mate x) := by
      intro x hx
      have hxW : W x := graphReach_right hx
      have hmV : V (mate x) := hm_cl x hxW.1
      have hnotU : ¬ U (mate x) := fun hUm => hno ⟨x, hV x hxW.1, hx, hUm⟩
      exact GraphReach.step hx ⟨hmV, hnotU⟩ (hm_edge x hxW.1)
    have hev := involution_even_count n (GraphReach W E u) mate
      (fun x hx => hV x (graphReach_right hx).1)
      hclosed
      (fun x hx => hm_fp x (graphReach_right hx).1)
      (fun x hx => hm_inv x (graphReach_right hx).1)
    omega
  let exitPred (u x : Nat) : Prop := GraphReach W E u x ∧ U (mate x)
  let f (u : Nat) : Nat :=
    if h : ∃ x < n, exitPred u x then
      mate (Classical.choose (exists_min_lt n (exitPred u) h))
    else 0
  have hf_spec : ∀ u < n, OddRep u →
      ∃ x < n, GraphReach W E u x ∧ U (mate x) ∧ f u = mate x := by
    intro u hu_lt hrep
    have hex : ∃ x < n, exitPred u x := hex_exit u hu_lt hrep
    let x0 := Classical.choose (exists_min_lt n (exitPred u) hex)
    have hx0 := Classical.choose_spec (exists_min_lt n (exitPred u) hex)
    have hfu : f u = mate x0 := by
      dsimp [f]
      split
      · rfl
      · rename_i hnc; exact False.elim (hnc hex)
    exact ⟨x0, hx0.1, hx0.2.1.1, hx0.2.1.2, hfu⟩
  apply countPred_inj_le OddRep U n f
  · intro u hu_lt hrep
    rcases hf_spec u hu_lt hrep with ⟨x, _, hux, hUmx, hfu⟩
    have hxV : V x := (graphReach_right hux).1
    rw [hfu]
    exact ⟨hV (mate x) (hm_cl x hxV), hUmx⟩
  · intro u1 u2 hu1_lt hu2_lt hrep1 hrep2 hfeq
    rcases hf_spec u1 hu1_lt hrep1 with ⟨x1, _, hux1, _, hf1⟩
    rcases hf_spec u2 hu2_lt hrep2 with ⟨x2, _, hux2, _, hf2⟩
    have hm_eq : mate x1 = mate x2 := hf1.symm.trans (hfeq.trans hf2)
    have hx1V : V x1 := (graphReach_right hux1).1
    have hx2V : V x2 := (graphReach_right hux2).1
    have hx_eq : x1 = x2 := by
      have := congrArg mate hm_eq
      rw [hm_inv x1 hx1V, hm_inv x2 hx2V] at this
      exact this
    subst hx_eq
    have hu12 : GraphReach W E u1 u2 :=
      graphReach_trans hux1 (graphReach_symm hE_symm hux2)
    have hu21 : GraphReach W E u2 u1 := graphReach_symm hE_symm hu12
    by_cases h1 : u1 < u2
    · exact False.elim (hrep2.2.1 u1 h1 hu21)
    · by_cases h2 : u2 < u1
      · exact False.elim (hrep1.2.1 u2 h2 hu12)
      · omega

/-- Full Two-Way Finite Tutte 1-Factor Theorem (`HasPerfectMatchingOn ↔ SatisfiesTutteCondition`). -/
theorem finite_tutte_one_factor_iff
    (n : Nat) (V : Nat → Prop) (E : Nat → Nat → Prop)
    (hV : ∀ u, V u → u < n)
    (hE_symm : ∀ u v, E u v → E v u)
    (hE_irrefl : ∀ u, ¬ E u u) :
    HasPerfectMatchingOn V E ↔ SatisfiesTutteCondition n V E :=
  ⟨hasPerfectMatchingOn_implies_tutte n V E hV hE_symm,
   finite_tutte_one_factor_sufficiency n V E hV hE_symm hE_irrefl⟩

/-! ## Section 1B: Specialization of Finite Tutte Sufficiency to `G[D_5]` and `L = 4` Walk Layers -/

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


def gd5Adj (n : Nat) (S : List Nat) (u v : Nat) : Prop :=
  isDeg5Vertex n S u ∧ isDeg5Vertex n S v ∧ CayleyPlusAdj n S u v

theorem gd5Adj_symm (n : Nat) (S : List Nat) :
    ∀ u v, gd5Adj n S u v → gd5Adj n S v u := by
  intro u v ⟨hu5, hv5, hu_lt, hv_lt, hne, hsum⟩
  refine ⟨hv5, hu5, hv_lt, hu_lt, hne.symm, ?_⟩
  rw [Nat.add_comm]
  exact hsum

theorem gd5Adj_irrefl (n : Nat) (S : List Nat) :
    ∀ u, ¬ gd5Adj n S u u := by
  intro u ⟨_, _, _, _, hne, _⟩
  exact hne rfl

theorem hasPerfectMatching_gd5_iff_d5InvolutiveMate (n : Nat) (S : List Nat) :
    HasPerfectMatchingOn (isDeg5Vertex n S) (gd5Adj n S) ↔
    ∃ mate : Nat → Nat, IsD5InvolutiveMate n S mate := by
  constructor
  · rintro ⟨mate, hcl, hfp, hinv, hedge⟩
    refine ⟨mate, hcl, hfp, hinv, ?_⟩
    intro u hu5
    rcases hedge u hu5 with ⟨_, _, _, _, _, hsum⟩
    exact hsum
  · rintro ⟨mate, hcl, hfp, hinv, hsum⟩
    refine ⟨mate, hcl, hfp, hinv, ?_⟩
    intro u hu5
    have hmu5 := hcl u hu5
    exact ⟨hu5, hmu5, hu5.1, hmu5.1, fun h => hfp u hu5 h.symm, hsum u hu5⟩

/-- Regime-Independent Tutte Equivalence on `G[D_5]`:
`q(U) ≤ |U|` for all `U ⊆ D_5` iff `D_5` admits a fixed-point-free involutive mate. -/
theorem d5_tutte_condition_iff_involutive_mate (n : Nat) (S : List Nat) :
    SatisfiesTutteCondition n (isDeg5Vertex n S) (gd5Adj n S) ↔
    ∃ mate : Nat → Nat, IsD5InvolutiveMate n S mate := by
  have ht := finite_tutte_one_factor_iff n (isDeg5Vertex n S) (gd5Adj n S)
    (fun _ hu => hu.1) (gd5Adj_symm n S) (gd5Adj_irrefl n S)
  exact ht.symm.trans (hasPerfectMatching_gd5_iff_d5InvolutiveMate n S)

theorem d5_tutte_sufficiency_has_involutive_mate (n : Nat) (S : List Nat)
    (hTutte : SatisfiesTutteCondition n (isDeg5Vertex n S) (gd5Adj n S)) :
    ∃ mate : Nat → Nat, IsD5InvolutiveMate n S mate :=
  (d5_tutte_condition_iff_involutive_mate n S).mp hTutte

/-- Exact two-way bridge between Tutte's `q(U) ≤ |U|` condition on `G[D_5]` and `L = 4`
pairwise-disjoint walk layers (`IsValidFourLayerFamily`). -/
theorem d5_tutte_condition_iff_four_layer_walks
    (n s0 g0 g1 g2 g3 : Nat)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3) :
    SatisfiesTutteCondition n (isDeg5Vertex n [s0, g0, g1, g2, g3])
      (gd5Adj n [s0, g0, g1, g2, g3]) ↔
    ∃ P : Nat → Nat → Prop, IsValidFourLayerFamily n s0 g0 g1 g2 g3 P :=
  (d5_tutte_condition_iff_involutive_mate n [s0, g0, g1, g2, g3]).trans
    (d5_involutive_mate_iff_four_layer_walks n s0 g0 g1 g2 g3 hdist hlt)

/-- Regime-Independent Tutte 1-Factor Sufficiency for 4-Regular Subgraphs of `Cay^+(Z_n, S)`:
Whenever `q(U) ≤ |U|` holds on `G[D_5]` for 5 distinct generators `S = [s0, g0, g1, g2, g3]`,
`Cay^+(Z_n, S)` admits a 4-regular subgraph (`HasFourRegularWitness`). -/
theorem d5_tutte_sufficiency_has_four_regular
    (n s0 g0 g1 g2 g3 : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (hTutte : SatisfiesTutteCondition n (isDeg5Vertex n [s0, g0, g1, g2, g3])
      (gd5Adj n [s0, g0, g1, g2, g3])) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  rcases d5_tutte_sufficiency_has_involutive_mate n [s0, g0, g1, g2, g3] hTutte with
    ⟨mate, hmate⟩
  exact d5_involutive_mate_has_four_regular n s0 g0 g1 g2 g3 hn hdist hlt mate hmate

/-! ## Section 2 (Arm 2): Non-Singleton Odd-Cut Analysis (`3 ≤ |C| ≤ |D_5| - 3`) -/

def genExitCount (n s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ ¬ C (modMate n s u)) n

def genInternalD5ExitCount (n : Nat) (S : List Nat) (s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ isDeg5Vertex n S (modMate n s u) ∧ ¬ C (modMate n s u)) n

def genD4LeakCount (n : Nat) (S : List Nat) (s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ ¬ isDeg5Vertex n S (modMate n s u)) n

def fullCayleyCut5 (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop) : Nat :=
  genExitCount n s0 C + genExitCount n s1 C + genExitCount n s2 C +
  genExitCount n s3 C + genExitCount n s4 C

def internalGd5Cut5 (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop) : Nat :=
  genInternalD5ExitCount n [s0, s1, s2, s3, s4] s0 C +
  genInternalD5ExitCount n [s0, s1, s2, s3, s4] s1 C +
  genInternalD5ExitCount n [s0, s1, s2, s3, s4] s2 C +
  genInternalD5ExitCount n [s0, s1, s2, s3, s4] s3 C +
  genInternalD5ExitCount n [s0, s1, s2, s3, s4] s4 C

def d4LeakCut5 (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop) : Nat :=
  genD4LeakCount n [s0, s1, s2, s3, s4] s0 C +
  genD4LeakCount n [s0, s1, s2, s3, s4] s1 C +
  genD4LeakCount n [s0, s1, s2, s3, s4] s2 C +
  genD4LeakCount n [s0, s1, s2, s3, s4] s3 C +
  genD4LeakCount n [s0, s1, s2, s3, s4] s4 C

theorem cayleyPlusAdj_d5_iff_eq_modMate5
    (n s0 s1 s2 s3 s4 u v : Nat)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hu5 : isDeg5Vertex n [s0, s1, s2, s3, s4] u) :
    distinct5 (modMate n s0 u) (modMate n s1 u) (modMate n s2 u) (modMate n s3 u) (modMate n s4 u) ∧
    (CayleyPlusAdj n [s0, s1, s2, s3, s4] u v ↔
      (v = modMate n s0 u ∨ v = modMate n s1 u ∨ v = modMate n s2 u ∨
       v = modMate n s3 u ∨ v = modMate n s4 u)) := by
  let S := [s0, s1, s2, s3, s4]
  rcases hlt with ⟨h0, h1, h2, h3, h4⟩
  rcases hdist with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  refine ⟨⟨modMate_ne_of_ne n s0 s1 u hu5.1 h0 h1 d01,
           modMate_ne_of_ne n s0 s2 u hu5.1 h0 h2 d02,
           modMate_ne_of_ne n s0 s3 u hu5.1 h0 h3 d03,
           modMate_ne_of_ne n s0 s4 u hu5.1 h0 h4 d04,
           modMate_ne_of_ne n s1 s2 u hu5.1 h1 h2 d12,
           modMate_ne_of_ne n s1 s3 u hu5.1 h1 h3 d13,
           modMate_ne_of_ne n s1 s4 u hu5.1 h1 h4 d14,
           modMate_ne_of_ne n s2 s3 u hu5.1 h2 h3 d23,
           modMate_ne_of_ne n s2 s4 u hu5.1 h2 h4 d24,
           modMate_ne_of_ne n s3 s4 u hu5.1 h3 h4 d34⟩, ?_⟩
  constructor
  · rintro ⟨_, hv_lt, _, hsum⟩
    simp at hsum
    rcases hsum with hs | hs | hs | hs | hs
    · exact Or.inl ((eq_modMate_iff n s0 u v hu5.1 hv_lt h0).mp hs)
    · exact Or.inr (Or.inl ((eq_modMate_iff n s1 u v hu5.1 hv_lt h1).mp hs))
    · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s2 u v hu5.1 hv_lt h2).mp hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((eq_modMate_iff n s3 u v hu5.1 hv_lt h3).mp hs))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((eq_modMate_iff n s4 u v hu5.1 hv_lt h4).mp hs))))
  · intro hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hu5.1, modMate_lt n s0 u hu5.1 h0, (modMate_ne_self_of_deg5 n S s0 u (by simp [S]) h0 hu5).symm, by rw [modMate_sum n s0 u hu5.1 h0]; simp⟩
    · exact ⟨hu5.1, modMate_lt n s1 u hu5.1 h1, (modMate_ne_self_of_deg5 n S s1 u (by simp [S]) h1 hu5).symm, by rw [modMate_sum n s1 u hu5.1 h1]; simp⟩
    · exact ⟨hu5.1, modMate_lt n s2 u hu5.1 h2, (modMate_ne_self_of_deg5 n S s2 u (by simp [S]) h2 hu5).symm, by rw [modMate_sum n s2 u hu5.1 h2]; simp⟩
    · exact ⟨hu5.1, modMate_lt n s3 u hu5.1 h3, (modMate_ne_self_of_deg5 n S s3 u (by simp [S]) h3 hu5).symm, by rw [modMate_sum n s3 u hu5.1 h3]; simp⟩
    · exact ⟨hu5.1, modMate_lt n s4 u hu5.1 h4, (modMate_ne_self_of_deg5 n S s4 u (by simp [S]) h4 hu5).symm, by rw [modMate_sum n s4 u hu5.1 h4]; simp⟩

theorem fullCayleyCut5_eq_internalGd5Cut5_add_d4Leak
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u) :
    fullCayleyCut5 n s0 s1 s2 s3 s4 C =
      internalGd5Cut5 n s0 s1 s2 s3 s4 C + d4LeakCut5 n s0 s1 s2 s3 s4 C := by
  have hgen : ∀ s, genExitCount n s C =
      genInternalD5ExitCount n [s0, s1, s2, s3, s4] s C +
      genD4LeakCount n [s0, s1, s2, s3, s4] s C := by
    intro s
    unfold genExitCount genInternalD5ExitCount genD4LeakCount
    have hsp := countPred_split (fun u => C u ∧ ¬ C (modMate n s u))
      (fun u => isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u)) n
    have h1 : countPred (fun u => (C u ∧ ¬ C (modMate n s u)) ∧ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u)) n =
        countPred (fun u => C u ∧ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u) ∧ ¬ C (modMate n s u)) n := by
      apply countPred_congr; intro u _; constructor
      · exact fun h => ⟨h.1.1, h.2, h.1.2⟩
      · exact fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    have h2 : countPred (fun u => (C u ∧ ¬ C (modMate n s u)) ∧ ¬ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u)) n =
        countPred (fun u => C u ∧ ¬ isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u)) n := by
      apply countPred_congr; intro u _; constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, fun hc => h.2 (hC_d5 _ hc)⟩, h.2⟩
    omega
  unfold fullCayleyCut5 internalGd5Cut5 d4LeakCut5
  rw [hgen s0, hgen s1, hgen s2, hgen s3, hgen s4]
  omega

/-! ### Section 2A: Refutation of Internal `G[D_5]` Cut `≥ 7` (`n = 8`, Prime `n = 11`, and Infinite `span4` Family `n ≥ 10`) -/

theorem countPred_pair (a b m : Nat) (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    countPred (fun x => x = a ∨ x = b) m = 2 := by
  have hd := countPred_disjoint_or (fun x => x = a) (fun x => x = b) m
    (fun _ _ h1 h2 => hab (h1.symm.trans h2))
  rw [hd, countPred_singleton a m ha, countPred_singleton b m hb]

theorem countPred_triple (a b c m : Nat) (ha : a < m) (hb : b < m) (hc : c < m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    countPred (fun x => x = a ∨ x = b ∨ x = c) m = 3 := by
  have hd := countPred_disjoint_or (fun x => x = a) (fun x => x = b ∨ x = c) m
    (fun _ _ h1 h2 => by rcases h2 with rfl | rfl <;> omega)
  rw [hd, countPred_singleton a m ha, countPred_pair b c m hb hc hbc]

theorem countPred_six_le (P : Nat → Prop) (a0 a1 a2 b0 b1 b2 m : Nat)
    (ha0 : a0 < m) (ha1 : a1 < m) (ha2 : a2 < m)
    (hb0 : b0 < m) (hb1 : b1 < m) (hb2 : b2 < m)
    (hdistA : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2)
    (hdistB : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2)
    (hdisjAB : ∀ x, (x = a0 ∨ x = a1 ∨ x = a2) → ¬ (x = b0 ∨ x = b1 ∨ x = b2))
    (hPA : P a0 ∧ P a1 ∧ P a2)
    (hPB : P b0 ∧ P b1 ∧ P b2) :
    6 ≤ countPred P m := by
  let QA : Nat → Prop := fun x => x = a0 ∨ x = a1 ∨ x = a2
  let QB : Nat → Prop := fun x => x = b0 ∨ x = b1 ∨ x = b2
  have hcA : countPred QA m = 3 :=
    countPred_triple a0 a1 a2 m ha0 ha1 ha2 hdistA.1 hdistA.2.1 hdistA.2.2
  have hcB : countPred QB m = 3 :=
    countPred_triple b0 b1 b2 m hb0 hb1 hb2 hdistB.1 hdistB.2.1 hdistB.2.2
  have hcAB : countPred (fun x => QA x ∨ QB x) m = 6 := by
    rw [countPred_disjoint_or QA QB m (fun x _ => hdisjAB x), hcA, hcB]
  have hle : countPred (fun x => QA x ∨ QB x) m ≤ countPred P m := by
    apply countPred_le_of_imp
    intro x _ hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact hPA.1
    · exact hPA.2.1
    · exact hPA.2.2
    · exact hPB.1
    · exact hPB.2.1
    · exact hPB.2.2
  omega

/-- Smallest `n` (`n = 8`) `span4` counterexample to `e_{G[D_5]}(C, D_5 \ C) ≥ 7` with
`3 ≤ |C| ≤ |D_5| - 3` (`|C| = 3`, `|D_5| = 6`): `S = [0, 1, 3, 5, 7]`, `C = {1, 2, 7}`,
where `internalGd5Cut5 = 5 < 7`. -/
theorem gd5_internal_cut_smallest_n8_span4_counterexample :
    let S := [0, 1, 3, 5, 7]
    let C : Nat → Prop := fun u => u = 1 ∨ u = 2 ∨ u = 7
    distinct5 0 1 3 5 7 ∧
    allLt5 8 0 1 3 5 7 ∧
    (∀ d, 3 ≤ d → 8 % d = 0 → (0 % d ≠ 1 % d ∧ 0 % d ≠ 3 % d ∧ 1 % d ≠ 3 % d)) ∧
    (∀ u, C u → isDeg5Vertex 8 S u) ∧
    countPred C 8 = 3 ∧
    6 ≤ countPred (isDeg5Vertex 8 S) 8 ∧
    internalGd5Cut5 8 0 1 3 5 7 C = 5 := by
  dsimp only
  refine ⟨by unfold distinct5; omega, by unfold allLt5; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hdvd
    by_cases hgt : 8 < d
    · rw [Nat.mod_eq_of_lt hgt] at hdvd; omega
    · have hle8 : d ≤ 8 := by omega
      match d with
      | 3 | 4 | 5 | 6 | 7 | 8 => omega
  · intro u hu
    rcases hu with rfl | rfl | rfl <;> (unfold isDeg5Vertex; simp)
  · exact countPred_triple 1 2 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · apply countPred_six_le (isDeg5Vertex 8 [0, 1, 3, 5, 7]) 1 2 7 3 5 6 8
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by intro x hx hb; omega)
    · refine ⟨?_, ?_, ?_⟩ <;> (unfold isDeg5Vertex; simp)
    · refine ⟨?_, ?_, ?_⟩ <;> (unfold isDeg5Vertex; simp)
  · have e0 : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 0 (fun u => u = 1 ∨ u = 2 ∨ u = 7) = 1 := by
      have hc : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 0 (fun u => u = 1 ∨ u = 2 ∨ u = 7) =
          countPred (fun u => u = 2) 8 := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc ⊢
        · rintro rfl; simp [isDeg5Vertex, modMate]
      rw [hc, countPred_singleton 2 8 (by omega)]
    have e1 : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 1 (fun u => u = 1 ∨ u = 2 ∨ u = 7) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    have e3 : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 3 (fun u => u = 1 ∨ u = 2 ∨ u = 7) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    have e5 : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 5 (fun u => u = 1 ∨ u = 2 ∨ u = 7) = 2 := by
      have hc : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 5 (fun u => u = 1 ∨ u = 2 ∨ u = 7) =
          countPred (fun u => u = 2 ∨ u = 7) 8 := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc ⊢
        · rintro (rfl | rfl) <;> simp [isDeg5Vertex, modMate]
      rw [hc, countPred_pair 2 7 8 (by omega) (by omega) (by omega)]
    have e7 : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 7 (fun u => u = 1 ∨ u = 2 ∨ u = 7) = 2 := by
      have hc : genInternalD5ExitCount 8 [0, 1, 3, 5, 7] 7 (fun u => u = 1 ∨ u = 2 ∨ u = 7) =
          countPred (fun u => u = 1 ∨ u = 2) 8 := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc ⊢
        · rintro (rfl | rfl) <;> simp [isDeg5Vertex, modMate]
      rw [hc, countPred_pair 1 2 8 (by omega) (by omega) (by omega)]
    unfold internalGd5Cut5
    rw [e0, e1, e3, e5, e7]

/-- Prime-order extremal counterexample (`n = 11`, `25 > c+(11) = 22`, zero proper nontrivial
subgroups): `S = [0, 1, 2, 4, 5]`, `C = {4, 7, 9} ⊆ D_5 = {3, 4, 5, 7, 9, 10}`, where
`3 ≤ |C| ≤ |D_5| - 3` and `internalGd5Cut5 = 2 < 7`. -/
theorem gd5_internal_cut_prime_n11_extremal_counterexample :
    let S := [0, 1, 2, 4, 5]
    let C : Nat → Prop := fun u => u = 4 ∨ u = 7 ∨ u = 9
    distinct5 0 1 2 4 5 ∧
    allLt5 11 0 1 2 4 5 ∧
    (∀ u, C u → isDeg5Vertex 11 S u) ∧
    countPred C 11 = 3 ∧
    6 ≤ countPred (isDeg5Vertex 11 S) 11 ∧
    internalGd5Cut5 11 0 1 2 4 5 C = 2 := by
  dsimp only
  refine ⟨by unfold distinct5; omega, by unfold allLt5; omega, ?_, ?_, ?_, ?_⟩
  · intro u hu; rcases hu with rfl | rfl | rfl <;> (unfold isDeg5Vertex; simp)
  · exact countPred_triple 4 7 9 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · apply countPred_six_le (isDeg5Vertex 11 [0, 1, 2, 4, 5]) 4 7 9 3 5 10 11
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by intro x hx hb; omega)
    · refine ⟨?_, ?_, ?_⟩ <;> (unfold isDeg5Vertex; simp)
    · refine ⟨?_, ?_, ?_⟩ <;> (unfold isDeg5Vertex; simp)
  · have e0 : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 0 (fun u => u = 4 ∨ u = 7 ∨ u = 9) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    have e1 : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 1 (fun u => u = 4 ∨ u = 7 ∨ u = 9) = 2 := by
      have hc : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 1 (fun u => u = 4 ∨ u = 7 ∨ u = 9) =
          countPred (fun u => u = 7 ∨ u = 9) 11 := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc ⊢
        · rintro (rfl | rfl) <;> simp [isDeg5Vertex, modMate]
      rw [hc, countPred_pair 7 9 11 (by omega) (by omega) (by omega)]
    have e2 : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 2 (fun u => u = 4 ∨ u = 7 ∨ u = 9) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    have e4 : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 4 (fun u => u = 4 ∨ u = 7 ∨ u = 9) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    have e5 : genInternalD5ExitCount 11 [0, 1, 2, 4, 5] 5 (fun u => u = 4 ∨ u = 7 ∨ u = 9) = 0 := by
      apply countPred_eq_zero_of_empty
      rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩ <;> simp [isDeg5Vertex, modMate] at hd5 hnc
    unfold internalGd5Cut5
    rw [e0, e1, e2, e4, e5]

/-- Infinite `span4` Counterexample Family Refuting `e_{G[D_5]}(C, D_5 \ C) ≥ 7`:
For EVERY `n ≥ 10`, `S_n = [0, 1, 2, n - 3, n - 1]` and `C_n = {2, n - 2, n - 1}` satisfy:
`span4` mod every `d ≥ 3`, `C_n ⊆ D_5`, `|C_n| = 3 ≤ |D_5| - 3`, `internalGd5Cut5 ≤ 5 < 7`,
and `fullCayleyCut5 = 9 ≥ 7`. -/
theorem gd5_internal_cut_infinite_span4_family_le_five (n : Nat) (hn : 10 ≤ n) :
    let S := [0, 1, 2, n - 3, n - 1]
    let C : Nat → Prop := fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1
    distinct5 0 1 2 (n - 3) (n - 1) ∧
    allLt5 n 0 1 2 (n - 3) (n - 1) ∧
    (∀ d, 3 ≤ d → (0 % d ≠ 1 % d ∧ 0 % d ≠ 2 % d ∧ 1 % d ≠ 2 % d)) ∧
    (∀ u, C u → isDeg5Vertex n S u) ∧
    countPred C n = 3 ∧
    countPred C n + 3 ≤ countPred (isDeg5Vertex n S) n ∧
    internalGd5Cut5 n 0 1 2 (n - 3) (n - 1) C ≤ 5 ∧
    fullCayleyCut5 n 0 1 2 (n - 3) (n - 1) C = 9 := by
  dsimp only
  have h2_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] 2 := by
    refine ⟨by omega, ?_⟩
    have hm : (2 * 2) % n = 4 := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp; omega
  have hnm2_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] (n - 2) := by
    refine ⟨by omega, ?_⟩
    have hm : (2 * (n - 2)) % n = n - 4 := by
      have hge : 2 * (n - 2) ≥ n := by omega
      rw [Nat.mod_eq_sub_mod hge, show 2 * (n - 2) - n = n - 4 by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hm]; simp; omega
  have hnm1_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] (n - 1) := by
    refine ⟨by omega, ?_⟩
    have hm : (2 * (n - 1)) % n = n - 2 := by
      have hge : 2 * (n - 1) ≥ n := by omega
      rw [Nat.mod_eq_sub_mod hge, show 2 * (n - 1) - n = n - 2 by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hm]; simp; omega
  have h3_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] 3 := by
    refine ⟨by omega, ?_⟩
    have hm : (2 * 3) % n = 6 := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp; omega
  have hnm3_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] (n - 3) := by
    refine ⟨by omega, ?_⟩
    have hm : (2 * (n - 3)) % n = n - 6 := by
      have hge : 2 * (n - 3) ≥ n := by omega
      rw [Nat.mod_eq_sub_mod hge, show 2 * (n - 3) - n = n - 6 by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hm]; simp; omega
  have hC_card : countPred (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) n = 3 :=
    countPred_triple 2 (n - 2) (n - 1) n (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hD5_ge6 : 6 ≤ countPred (isDeg5Vertex n [0, 1, 2, n - 3, n - 1]) n := by
    by_cases hn11 : n = 11
    · subst hn11
      have h7_d5 : isDeg5Vertex 11 [0, 1, 2, 11 - 3, 11 - 1] 7 := by
        unfold isDeg5Vertex; simp
      exact countPred_six_le (isDeg5Vertex 11 [0, 1, 2, 11 - 3, 11 - 1]) 2 9 10 3 7 8 11
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro x hx hb; omega)
        ⟨h2_d5, hnm2_d5, hnm1_d5⟩ ⟨h3_d5, h7_d5, hnm3_d5⟩
    · have h4_d5 : isDeg5Vertex n [0, 1, 2, n - 3, n - 1] 4 := by
        refine ⟨by omega, ?_⟩
        by_cases hn10 : n = 10
        · subst hn10; simp
        · have hm : (2 * 4) % n = 8 := Nat.mod_eq_of_lt (by omega)
          rw [hm]; simp; omega
      exact countPred_six_le (isDeg5Vertex n [0, 1, 2, n - 3, n - 1]) 2 (n - 2) (n - 1) 3 4 (n - 3) n
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro x hx hb; omega)
        ⟨h2_d5, hnm2_d5, hnm1_d5⟩ ⟨h3_d5, h4_d5, hnm3_d5⟩
  have h0_not_d5 : ¬ isDeg5Vertex n [0, 1, 2, n - 3, n - 1] 0 := by
    intro ⟨_, hnot⟩; exact hnot (by simp)
  have h1_not_d5 : ¬ isDeg5Vertex n [0, 1, 2, n - 3, n - 1] 1 := by
    intro ⟨_, hnot⟩
    have hm : (2 * 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    exact hnot (by rw [hm]; simp)
  refine ⟨by unfold distinct5; omega, by unfold allLt5; omega, ?_, ?_, hC_card, by omega, ?_, ?_⟩
  · intro d hd
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro u hu
    rcases hu with rfl | rfl | rfl
    · exact h2_d5
    · exact hnm2_d5
    · exact hnm1_d5
  · have i0 : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] 0
        (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 0 := by
      apply countPred_eq_zero_of_empty; rintro u _ ⟨(rfl | rfl | rfl), hd5, hnc⟩
      · exact hnc (Or.inr (Or.inl (by unfold modMate; split <;> omega)))
      · exact hnc (Or.inl (by unfold modMate; split <;> omega))
      · have hm1 : modMate n 0 (n - 1) = 1 := by unfold modMate; split <;> omega
        rw [hm1] at hd5; exact h1_not_d5 hd5
    have i1 : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] 1
        (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ 1 := by
      have hle : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] 1
          (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ countPred (fun u => u = n - 2) n := by
        apply countPred_le_of_imp; rintro u _ ⟨(rfl | rfl | rfl), _, hnc⟩
        · exact False.elim (hnc (Or.inr (Or.inr (by unfold modMate; split <;> omega))))
        · rfl
        · exact False.elim (hnc (Or.inl (by unfold modMate; split <;> omega)))
      rw [countPred_singleton (n - 2) n (by omega)] at hle; exact hle
    have i2 : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] 2
        (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ 2 := by
      have hle : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] 2
          (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ countPred (fun u => u = n - 2 ∨ u = n - 1) n := by
        apply countPred_le_of_imp; rintro u _ ⟨(rfl | rfl | rfl), hd5, _⟩
        · have hm0 : modMate n 2 2 = 0 := by unfold modMate; split <;> omega
          rw [hm0] at hd5; exact False.elim (h0_not_d5 hd5)
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [countPred_pair (n - 2) (n - 1) n (by omega) (by omega) (by omega)] at hle; exact hle
    have i3 : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] (n - 3)
        (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ 1 := by
      have hle : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] (n - 3)
          (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ countPred (fun u => u = 2) n := by
        apply countPred_le_of_imp; rintro u _ ⟨(rfl | rfl | rfl), _, hnc⟩
        · rfl
        · exact False.elim (hnc (Or.inr (Or.inr (by unfold modMate; split <;> omega))))
        · exact False.elim (hnc (Or.inr (Or.inl (by unfold modMate; split <;> omega))))
      rw [countPred_singleton 2 n (by omega)] at hle; exact hle
    have i4 : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] (n - 1)
        (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ 1 := by
      have hle : genInternalD5ExitCount n [0, 1, 2, n - 3, n - 1] (n - 1)
          (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) ≤ countPred (fun u => u = 2) n := by
        apply countPred_le_of_imp; rintro u _ ⟨(rfl | rfl | rfl), hd5, _⟩
        · rfl
        · have hm1 : modMate n (n - 1) (n - 2) = 1 := by unfold modMate; split <;> omega
          rw [hm1] at hd5; exact False.elim (h1_not_d5 hd5)
        · have hm0 : modMate n (n - 1) (n - 1) = 0 := by unfold modMate; split <;> omega
          rw [hm0] at hd5; exact False.elim (h0_not_d5 hd5)
      rw [countPred_singleton 2 n (by omega)] at hle; exact hle
    unfold internalGd5Cut5
    omega
  · have f0 : genExitCount n 0 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 1 := by
      have hc : genExitCount n 0 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) =
          countPred (fun u => u = n - 1) n := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hnc⟩
          · exact False.elim (hnc (Or.inr (Or.inl (by unfold modMate; split <;> omega))))
          · exact False.elim (hnc (Or.inl (by unfold modMate; split <;> omega)))
          · rfl
        · rintro rfl; refine ⟨Or.inr (Or.inr rfl), ?_⟩
          rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
      rw [hc, countPred_singleton (n - 1) n (by omega)]
    have f1 : genExitCount n 1 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 1 := by
      have hc : genExitCount n 1 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) =
          countPred (fun u => u = n - 2) n := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hnc⟩
          · exact False.elim (hnc (Or.inr (Or.inr (by unfold modMate; split <;> omega))))
          · rfl
          · exact False.elim (hnc (Or.inl (by unfold modMate; split <;> omega)))
        · rintro rfl; refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
      rw [hc, countPred_singleton (n - 2) n (by omega)]
    have f2 : genExitCount n 2 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 3 := by
      have hc : genExitCount n 2 (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) =
          countPred (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) n := by
        apply countPred_congr; intro u _; constructor
        · exact fun h => h.1
        · rintro (rfl | rfl | rfl)
          · refine ⟨Or.inl rfl, ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
          · refine ⟨Or.inr (Or.inr rfl), ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
      rw [hc, hC_card]
    have f3 : genExitCount n (n - 3) (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 1 := by
      have hc : genExitCount n (n - 3) (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) =
          countPred (fun u => u = 2) n := by
        apply countPred_congr; intro u _; constructor
        · rintro ⟨(rfl | rfl | rfl), hnc⟩
          · rfl
          · exact False.elim (hnc (Or.inr (Or.inr (by unfold modMate; split <;> omega))))
          · exact False.elim (hnc (Or.inr (Or.inl (by unfold modMate; split <;> omega))))
        · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
          rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
      rw [hc, countPred_singleton 2 n (by omega)]
    have f4 : genExitCount n (n - 1) (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) = 3 := by
      have hc : genExitCount n (n - 1) (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) =
          countPred (fun u => u = 2 ∨ u = n - 2 ∨ u = n - 1) n := by
        apply countPred_congr; intro u _; constructor
        · exact fun h => h.1
        · rintro (rfl | rfl | rfl)
          · refine ⟨Or.inl rfl, ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
          · refine ⟨Or.inr (Or.inr rfl), ?_⟩; rintro (h | h | h) <;> (unfold modMate at h; split at h <;> omega)
      rw [hc, hC_card]
    unfold fullCayleyCut5
    rw [f0, f1, f2, f3, f4]

/-! ### Section 2B: Full `Cay^+(Z_n, S)` Odd-Cut Theorems (`|C| = 3 ⇒ cut ≥ 9`, `cut = 5 ⇒ Kneser ≤ 5`, and Uniform `3*|D_4| - 7` Cap) -/

theorem d5_odd_subset_generator_exit_odd
    (n : Nat) (S : List Nat) (s : Nat) (C : Nat → Prop)
    (hs_mem : s ∈ S) (hs_lt : s < n)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n S u)
    (hC_odd : countPred C n % 2 = 1) :
    genExitCount n s C % 2 = 1 ∧ 1 ≤ genExitCount n s C := by
  have hsp := countPred_split C (fun u => C (modMate n s u)) n
  have hev : countPred (fun u => C u ∧ C (modMate n s u)) n % 2 = 0 := by
    apply involution_even_count n (fun u => C u ∧ C (modMate n s u)) (modMate n s)
    · exact fun x hx => (hC_d5 x hx.1).1
    · intro x hx
      refine ⟨hx.2, ?_⟩
      rw [modMate_invol n s x (hC_d5 x hx.1).1 hs_lt]
      exact hx.1
    · exact fun x hx => modMate_ne_self_of_deg5 n S s x hs_mem hs_lt (hC_d5 x hx.1)
    · exact fun x hx => modMate_invol n s x (hC_d5 x hx.1).1 hs_lt
  unfold genExitCount
  omega

theorem d5_odd_subset_full_cut_odd_and_ge_five
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1) :
    5 ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 C ∧
    fullCayleyCut5 n s0 s1 s2 s3 s4 C % 2 = 1 ∧
    (fullCayleyCut5 n s0 s1 s2 s3 s4 C < 7 ↔
      (genExitCount n s0 C = 1 ∧ genExitCount n s1 C = 1 ∧ genExitCount n s2 C = 1 ∧
       genExitCount n s3 C = 1 ∧ genExitCount n s4 C = 1)) := by
  let S := [s0, s1, s2, s3, s4]
  rcases hlt with ⟨h0, h1, h2, h3, h4⟩
  have o0 := d5_odd_subset_generator_exit_odd n S s0 C (by simp [S]) h0 hC_d5 hC_odd
  have o1 := d5_odd_subset_generator_exit_odd n S s1 C (by simp [S]) h1 hC_d5 hC_odd
  have o2 := d5_odd_subset_generator_exit_odd n S s2 C (by simp [S]) h2 hC_d5 hC_odd
  have o3 := d5_odd_subset_generator_exit_odd n S s3 C (by simp [S]) h3 hC_d5 hC_odd
  have o4 := d5_odd_subset_generator_exit_odd n S s4 C (by simp [S]) h4 hC_d5 hC_odd
  unfold fullCayleyCut5
  refine ⟨by omega, by omega, ?_⟩
  constructor <;> intro h <;> omega

private theorem extract_three_of_countPred_eq_three (C : Nat → Prop) (n : Nat)
    (hC : countPred C n = 3) :
    ∃ a b c, a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ u < n, C u ↔ (u = a ∨ u = b ∨ u = c)) := by
  have hp1 : 0 < countPred C n := by omega
  rcases (countPred_pos_iff C n).mp hp1 with ⟨a, ha_lt, hCa⟩
  have hd1 := countPred_drop_one C a n ha_lt hCa
  have hp2 : 0 < countPred (fun x => C x ∧ x ≠ a) n := by omega
  rcases (countPred_pos_iff (fun x => C x ∧ x ≠ a) n).mp hp2 with ⟨b, hb_lt, hCb, hba⟩
  have hd2 := countPred_drop_one (fun x => C x ∧ x ≠ a) b n hb_lt ⟨hCb, hba⟩
  have hp3 : 0 < countPred (fun x => (C x ∧ x ≠ a) ∧ x ≠ b) n := by omega
  rcases (countPred_pos_iff (fun x => (C x ∧ x ≠ a) ∧ x ≠ b) n).mp hp3 with ⟨c, hc_lt, ⟨hCc, hca⟩, hcb⟩
  have hd3 := countPred_drop_one (fun x => (C x ∧ x ≠ a) ∧ x ≠ b) c n hc_lt ⟨⟨hCc, hca⟩, hcb⟩
  refine ⟨a, b, c, ha_lt, hb_lt, hc_lt, hba.symm, hca.symm, hcb.symm, ?_⟩
  intro u hu_lt
  constructor
  · intro hCu
    apply Classical.byContradiction; intro hnot
    have hna : u ≠ a := fun h => hnot (Or.inl h)
    have hnb : u ≠ b := fun h => hnot (Or.inr (Or.inl h))
    have hnc : u ≠ c := fun h => hnot (Or.inr (Or.inr h))
    have hpos : 0 < countPred (fun x => ((C x ∧ x ≠ a) ∧ x ≠ b) ∧ x ≠ c) n :=
      (countPred_pos_iff _ n).mpr ⟨u, hu_lt, ⟨⟨hCu, hna⟩, hnb⟩, hnc⟩
    omega
  · rintro (rfl | rfl | rfl) <;> assumption

private theorem four_distinct_not_in_three (x0 x1 x2 x3 p1 p2 p3 : Nat)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hx0 : x0 = p1 ∨ x0 = p2 ∨ x0 = p3)
    (hx1 : x1 = p1 ∨ x1 = p2 ∨ x1 = p3)
    (hx2 : x2 = p1 ∨ x2 = p2 ∨ x2 = p3)
    (hx3 : x3 = p1 ∨ x3 = p2 ∨ x3 = p3) : False := by
  omega

private theorem five_distinct_vs_three_targets_lb (s0 s1 s2 s3 s4 p1 p2 p3 : Nat)
    (hdist : distinct5 s0 s1 s2 s3 s4) :
    9 ≤ (if s0 = p1 ∨ s0 = p2 ∨ s0 = p3 then 1 else 3) +
        (if s1 = p1 ∨ s1 = p2 ∨ s1 = p3 then 1 else 3) +
        (if s2 = p1 ∨ s2 = p2 ∨ s2 = p3 then 1 else 3) +
        (if s3 = p1 ∨ s3 = p2 ∨ s3 = p3 then 1 else 3) +
        (if s4 = p1 ∨ s4 = p2 ∨ s4 = p3 then 1 else 3) := by
  rcases hdist with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  by_cases c0 : (s0 = p1 ∨ s0 = p2 ∨ s0 = p3) <;>
  by_cases c1 : (s1 = p1 ∨ s1 = p2 ∨ s1 = p3) <;>
  by_cases c2 : (s2 = p1 ∨ s2 = p2 ∨ s2 = p3) <;>
  by_cases c3 : (s3 = p1 ∨ s3 = p2 ∨ s3 = p3) <;>
  by_cases c4 : (s4 = p1 ∨ s4 = p2 ∨ s4 = p3)
  · exact False.elim (four_distinct_not_in_three s0 s1 s2 s3 p1 p2 p3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3)
  · exact False.elim (four_distinct_not_in_three s0 s1 s2 s3 p1 p2 p3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3)
  · exact False.elim (four_distinct_not_in_three s0 s1 s2 s4 p1 p2 p3 d01 d02 d04 d12 d14 d24 c0 c1 c2 c4)
  · simp [c0, c1, c2, c3, c4]
  · exact False.elim (four_distinct_not_in_three s0 s1 s3 s4 p1 p2 p3 d01 d03 d04 d13 d14 d34 c0 c1 c3 c4)
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · exact False.elim (four_distinct_not_in_three s0 s2 s3 s4 p1 p2 p3 d02 d03 d04 d23 d24 d34 c0 c2 c3 c4)
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · exact False.elim (four_distinct_not_in_three s1 s2 s3 s4 p1 p2 p3 d12 d13 d14 d23 d24 d34 c1 c2 c3 c4)
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]
  · simp [c0, c1, c2, c3, c4]

/-- Unconditional Size-3 Full-Cayley Odd-Cut Theorem:
Every subset `C ⊆ D_5` of size `|C| = 3` has `fullCayleyCut5 ≥ 9` (`≥ 7`) for ANY 5 distinct
generators `S = [s0, s1, s2, s3, s4]` on `Z_n` (even without assuming `non-coset4`!). -/
theorem d5_size3_subset_full_cut_ge_nine
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_card : countPred C n = 3) :
    9 ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 C := by
  let S := [s0, s1, s2, s3, s4]
  rcases hlt with ⟨h0, h1, h2, h3, h4⟩
  rcases extract_three_of_countPred_eq_three C n hC_card with
    ⟨a, b, c, ha_lt, hb_lt, hc_lt, hab, hac, hbc, hC_iff⟩
  let p1 := (a + b) % n
  let p2 := (a + c) % n
  let p3 := (b + c) % n
  let lb (s : Nat) : Nat := if s = p1 ∨ s = p2 ∨ s = p3 then 1 else 3
  have hgen_lb : ∀ s ∈ S, s < n → lb s ≤ genExitCount n s C := by
    intro s hs_mem hs_lt
    have hodd := d5_odd_subset_generator_exit_odd n S s C hs_mem hs_lt hC_d5 (by omega)
    have hsp := countPred_split C (fun u => C (modMate n s u)) n
    dsimp [lb]
    split
    · exact hodd.2
    · rename_i hnot_pair
      apply Classical.byContradiction; intro hlt3
      have hex1 : genExitCount n s C = 1 := by unfold genExitCount at hodd hlt3 ⊢; omega
      have hint_pos : 0 < countPred (fun u => C u ∧ C (modMate n s u)) n := by
        unfold genExitCount at hex1; omega
      rcases (countPred_pos_iff _ n).mp hint_pos with ⟨u, hu_lt, hCu, hCmu⟩
      have hu5 := hC_d5 u hCu
      have hmu_lt := modMate_lt n s u hu_lt hs_lt
      have hmu_ne : modMate n s u ≠ u := modMate_ne_self_of_deg5 n S s u hs_mem hs_lt hu5
      have hsum : (u + modMate n s u) % n = s := modMate_sum n s u hu_lt hs_lt
      have hu_or := (hC_iff u hu_lt).mp hCu
      have hv_or := (hC_iff (modMate n s u) hmu_lt).mp hCmu
      rcases hu_or with rfl | rfl | rfl <;> rcases hv_or with heq | heq | heq
      · exact hmu_ne heq
      · rw [heq] at hsum; exact hnot_pair (Or.inl hsum.symm)
      · rw [heq] at hsum; exact hnot_pair (Or.inr (Or.inl hsum.symm))
      · rw [heq, Nat.add_comm] at hsum; exact hnot_pair (Or.inl hsum.symm)
      · exact hmu_ne heq
      · rw [heq] at hsum; exact hnot_pair (Or.inr (Or.inr hsum.symm))
      · rw [heq, Nat.add_comm] at hsum; exact hnot_pair (Or.inr (Or.inl hsum.symm))
      · rw [heq, Nat.add_comm] at hsum; exact hnot_pair (Or.inr (Or.inr hsum.symm))
      · exact hmu_ne heq
  have l0 := hgen_lb s0 (by simp [S]) h0
  have l1 := hgen_lb s1 (by simp [S]) h1
  have l2 := hgen_lb s2 (by simp [S]) h2
  have l3 := hgen_lb s3 (by simp [S]) h3
  have l4 := hgen_lb s4 (by simp [S]) h4
  have hpigeon := five_distinct_vs_three_targets_lb s0 s1 s2 s3 s4 p1 p2 p3 hdist
  change 9 ≤ lb s0 + lb s1 + lb s2 + lb s3 + lb s4 at hpigeon
  unfold fullCayleyCut5
  omega

/-- Difference set `(S - W) mod n` as a predicate on `[0, n)`. -/
def isDiffSetElem (n : Nat) (S : List Nat) (W : Nat → Prop) (v : Nat) : Prop :=
  v < n ∧ ∃ s ∈ S, ∃ u, W u ∧ v = modMate n s u

private theorem unique_elem_of_countPred_eq_one (P : Nat → Prop) (n : Nat)
    (h1 : countPred P n = 1) :
    ∃ x0 < n, P x0 ∧ ∀ y < n, P y → y = x0 := by
  have hp : 0 < countPred P n := by omega
  rcases (countPred_pos_iff P n).mp hp with ⟨x0, hx0_lt, hPx0⟩
  have hdrop := countPred_drop_one P x0 n hx0_lt hPx0
  refine ⟨x0, hx0_lt, hPx0, ?_⟩
  intro y hy_lt hPy
  apply Classical.byContradiction; intro hne
  have hpos : 0 < countPred (fun x => P x ∧ x ≠ x0) n :=
    (countPred_pos_iff _ n).mpr ⟨y, hy_lt, hPy, hne⟩
  omega

theorem countPred_add_single_le (P : Nat → Prop) (v m : Nat) :
    countPred (fun x => P x ∨ x = v) m ≤ countPred P m + 1 := by
  by_cases hv : v < m
  · by_cases hpv : P v
    · have hc : countPred (fun x => P x ∨ x = v) m = countPred P m := by
        apply countPred_congr; intro x _; constructor
        · rintro (h | rfl); exact h; exact hpv
        · exact Or.inl
      omega
    · have hd := countPred_disjoint_or P (fun x => x = v) m
        (fun x _ hpx hxv => hpv (hxv ▸ hpx))
      rw [hd, countPred_singleton v m hv]
      omega
  · have hc : countPred (fun x => P x ∨ x = v) m = countPred P m := by
      apply countPred_congr; intro x hx; constructor
      · rintro (h | rfl); exact h; omega
      · exact Or.inl
    omega

theorem d5_cut5_implies_diffset_le_card_plus_five
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1)
    (hcut_lt7 : fullCayleyCut5 n s0 s1 s2 s3 s4 C < 7) :
    countPred (isDiffSetElem n [s0, s1, s2, s3, s4] C) n ≤ countPred C n + 5 := by
  have hall1 := (d5_odd_subset_full_cut_odd_and_ge_five n s0 s1 s2 s3 s4 C hlt hC_d5 hC_odd).2.2.mp hcut_lt7
  rcases hall1 with ⟨e0, e1, e2, e3, e4⟩
  rcases unique_elem_of_countPred_eq_one _ n e0 with ⟨u0, _, _, hu0_uniq⟩
  rcases unique_elem_of_countPred_eq_one _ n e1 with ⟨u1, _, _, hu1_uniq⟩
  rcases unique_elem_of_countPred_eq_one _ n e2 with ⟨u2, _, _, hu2_uniq⟩
  rcases unique_elem_of_countPred_eq_one _ n e3 with ⟨u3, _, _, hu3_uniq⟩
  rcases unique_elem_of_countPred_eq_one _ n e4 with ⟨u4, _, _, hu4_uniq⟩
  let v0 := modMate n s0 u0
  let v1 := modMate n s1 u1
  let v2 := modMate n s2 u2
  let v3 := modMate n s3 u3
  let v4 := modMate n s4 u4
  let Q1 : Nat → Prop := fun x => C x ∨ x = v0
  let Q2 : Nat → Prop := fun x => Q1 x ∨ x = v1
  let Q3 : Nat → Prop := fun x => Q2 x ∨ x = v2
  let Q4 : Nat → Prop := fun x => Q3 x ∨ x = v3
  let Q5 : Nat → Prop := fun x => Q4 x ∨ x = v4
  have hsub : countPred (isDiffSetElem n [s0, s1, s2, s3, s4] C) n ≤ countPred Q5 n := by
    apply countPred_le_of_imp
    intro v _ ⟨_, s, hs_mem, u, hCu, hv_eq⟩
    subst hv_eq
    have hu_lt : u < n := (hC_d5 u hCu).1
    by_cases hC_in : C (modMate n s u)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hC_in))))
    · simp at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · have := hu0_uniq u hu_lt ⟨hCu, hC_in⟩; subst this
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      · have := hu1_uniq u hu_lt ⟨hCu, hC_in⟩; subst this
        exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · have := hu2_uniq u hu_lt ⟨hCu, hC_in⟩; subst this
        exact Or.inl (Or.inl (Or.inr rfl))
      · have := hu3_uniq u hu_lt ⟨hCu, hC_in⟩; subst this
        exact Or.inl (Or.inr rfl)
      · have := hu4_uniq u hu_lt ⟨hCu, hC_in⟩; subst this
        exact Or.inr rfl
  have b1 : countPred Q1 n ≤ countPred C n + 1 := countPred_add_single_le C v0 n
  have b2 : countPred Q2 n ≤ countPred Q1 n + 1 := countPred_add_single_le Q1 v1 n
  have b3 : countPred Q3 n ≤ countPred Q2 n + 1 := countPred_add_single_le Q2 v2 n
  have b4 : countPred Q4 n ≤ countPred Q3 n + 1 := countPred_add_single_le Q3 v3 n
  have b5 : countPred Q5 n ≤ countPred Q4 n + 1 := countPred_add_single_le Q4 v4 n
  omega

theorem d5_cut5_kneser_stabilizer_bound
    (n s0 s1 s2 s3 s4 c k_S deficit_H : Nat) (C : Nat → Prop)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1)
    (hcut_lt7 : fullCayleyCut5 n s0 s1 s2 s3 s4 C < 7)
    (hkneser : countPred C n + (k_S - 1) * c + deficit_H ≤
      countPred (isDiffSetElem n [s0, s1, s2, s3, s4] C) n) :
    (k_S - 1) * c + deficit_H ≤ 5 ∧ (3 ≤ k_S → c ≤ 2) := by
  have hdiff := d5_cut5_implies_diffset_le_card_plus_five n s0 s1 s2 s3 s4 C hlt hC_d5 hC_odd hcut_lt7
  have h5 : (k_S - 1) * c + deficit_H ≤ 5 := by omega
  refine ⟨h5, ?_⟩
  intro hk3
  have h2c : 2 * c ≤ (k_S - 1) * c := Nat.mul_le_mul_right c (by omega)
  omega

theorem d5_barrier_nonsingleton_cut7_bounds_r_and_stabilizer
    (q u_card r d4_card c k_S deficit_H total_exit_edges : Nat)
    (hbarrier : u_card + 2 ≤ q)
    (hr_le : r ≤ q)
    (hcut_lb : 5 * (q - r) + 7 * r ≤ total_exit_edges)
    (hcap_ub : total_exit_edges ≤ 5 * u_card + 4 * d4_card)
    (hkneser_master : (k_S - 1) * c + deficit_H ≤ r + d4_card - 2) :
    2 * r + 10 ≤ 4 * d4_card ∧
    (k_S - 1) * c + deficit_H ≤ 3 * d4_card - 7 := by
  omega

/-! ## Section 3: Kemperman/Vosper Aperiodic Branch Exclusion & Unified Master Theorem -/

private theorem add_mod_congr_left {a a' b N : Nat} (h : a % N = a' % N) :
    (a + b) % N = (a' + b) % N := by
  rw [Nat.add_mod a, h, ← Nat.add_mod]

private theorem add_mod_congr_right {a b b' N : Nat} (h : b % N = b' % N) :
    (a + b) % N = (a + b') % N := by
  rw [Nat.add_mod a b, h, ← Nat.add_mod]

private theorem mul_mod_congr_left {a a' b N : Nat} (h : a % N = a' % N) :
    (a * b) % N = (a' * b) % N := by
  rw [Nat.mul_mod a, h, ← Nat.mul_mod]

private theorem mul_mod_congr_right {a b b' N : Nat} (h : b % N = b' % N) :
    (a * b) % N = (a * b') % N := by
  rw [Nat.mul_mod a b, h, ← Nat.mul_mod]

private theorem ap_coprime_antipodal_index_diff
    (m x0 g g_inv u k1 k2 : Nat)
    (hm : 1 ≤ m)
    (hu : u < m)
    (hcop : (g * g_inv) % (2 * m) = 1)
    (hk1 : k1 < 2 * m) (hk2 : k2 < 2 * m)
    (heq1 : (x0 + k1 * g) % (2 * m) = u)
    (heq2 : (x0 + k2 * g) % (2 * m) = u + m) :
    k2 = k1 + m ∨ k1 = k2 + m := by
  have h1_mod : 1 % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
  have hm_mod : m % (2 * m) = m := Nat.mod_eq_of_lt (by omega)
  have hu_mod : u % (2 * m) = u := Nat.mod_eq_of_lt (by omega)
  have hum_mod : (u + m) % (2 * m) = u + m := Nat.mod_eq_of_lt (by omega)
  have hginv_odd : g_inv % 2 = 1 := by
    have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
    have hmod2 : ((g * g_inv) % (2 * m)) % 2 = (g * g_inv) % 2 :=
      Nat.mod_mod_of_dvd (g * g_inv) hdvd
    rw [hcop] at hmod2
    have hprod_odd : (g * g_inv) % 2 = 1 := hmod2.symm
    by_cases hev : g_inv % 2 = 0
    · have : (g * g_inv) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      omega
    · omega
  have hm_ginv : (m * g_inv) % (2 * m) = m := by
    have hsplit : g_inv = 2 * (g_inv / 2) + 1 := by omega
    have hmul : m * g_inv = m + (2 * m) * (g_inv / 2) := by
      calc m * g_inv = m * (2 * (g_inv / 2) + 1) := by rw [← hsplit]
        _ = m * (2 * (g_inv / 2)) + m * 1 := Nat.mul_add m _ 1
        _ = m + (2 * m) * (g_inv / 2) := by
            have ha : m * (2 * (g_inv / 2)) = (2 * m) * (g_inv / 2) := by
              rw [← Nat.mul_assoc, Nat.mul_comm m 2]
            rw [ha, Nat.mul_one, Nat.add_comm]
    rw [hmul, Nat.add_mul_mod_self_left, hm_mod]
  have hcancel : ∀ d < 2 * m, (d * g) % (2 * m) = m → d = m := by
    intro d hd hdg
    have h1 : (d * (g * g_inv)) % (2 * m) = d := by
      rw [mul_mod_congr_right (hcop.trans h1_mod.symm), Nat.mul_one, Nat.mod_eq_of_lt hd]
    have h2 : ((d * g) * g_inv) % (2 * m) = m := by
      rw [mul_mod_congr_left (hdg.trans hm_mod.symm), hm_ginv]
    rw [Nat.mul_assoc] at h2
    exact h1.symm.trans h2
  by_cases hle : k1 ≤ k2
  · left
    let d := k2 - k1
    have hd_lt : d < 2 * m := by omega
    have hk2_eq : k2 = k1 + d := by omega
    have hsum : (x0 + k1 * g + d * g) % (2 * m) = u + m := by
      have : x0 + k2 * g = x0 + k1 * g + d * g := by
        rw [hk2_eq, Nat.add_mul, Nat.add_assoc]
      rw [← this]; exact heq2
    have hudg : (u + d * g) % (2 * m) = u + m := by
      rw [← add_mod_congr_left (heq1.trans hu_mod.symm)]
      exact hsum
    have hdg : (d * g) % (2 * m) = m := by
      have hadd := add_mod_congr_right (a := 2 * m - u) (hudg.trans hum_mod.symm)
      have hl : (2 * m - u) + (u + d * g) = d * g + 2 * m := by omega
      have hr : (2 * m - u) + (u + m) = m + 2 * m := by omega
      rw [hl, hr, Nat.add_mod_right, Nat.add_mod_right, hm_mod] at hadd
      exact hadd
    have hdm := hcancel d hd_lt hdg
    omega
  · right
    let d := k1 - k2
    have hd_lt : d < 2 * m := by omega
    have hk1_eq : k1 = k2 + d := by omega
    have hsum : (x0 + k2 * g + d * g) % (2 * m) = u := by
      have : x0 + k1 * g = x0 + k2 * g + d * g := by
        rw [hk1_eq, Nat.add_mul, Nat.add_assoc]
      rw [← this]; exact heq1
    have hudg : ((u + m) + d * g) % (2 * m) = u := by
      rw [← add_mod_congr_left (heq2.trans hum_mod.symm)]
      exact hsum
    have hdg : (d * g) % (2 * m) = m := by
      have hadd := add_mod_congr_right (a := m - u) (hudg.trans hu_mod.symm)
      have hl : (m - u) + ((u + m) + d * g) = d * g + 2 * m := by omega
      have hr : (m - u) + u = m := by omega
      rw [hl, hr, Nat.add_mod_right, hm_mod] at hadd
      exact hadd
    have hdm := hcancel d hd_lt hdg
    omega

private theorem three_antipodal_indices_contradiction
    (m q u_card r0 r1 r2 : Nat)
    (hm : 3 ≤ m)
    (hbarrier : u_card + 2 ≤ q)
    (hzero_slack : q + 4 ≤ u_card + 6)
    (hd5_cap : q + u_card ≤ 2 * m - 6)
    (hb0 : r0 + m < q + 4)
    (hb1 : r1 + m < q + 4)
    (hb2 : r2 + m < q + 4)
    (hne01 : r0 ≠ r1) (hne02 : r0 ≠ r2) (hne12 : r1 ≠ r2) :
    False := by
  omega

/-- Kemperman/Vosper Zero-Slack Aperiodic (`c = 1`) Exclusion for `|D_4| = 6`
(`4K2_M2` and `4DIVN_S5_ODD2` on `Z_{2m}`, `r = 0`). -/
theorem d5_aperiodic_ap_barrier_d4_eq_6_impossible
    (m q u_card x0 g g_inv u0 u1 u2 : Nat)
    (hm : 3 ≤ m)
    (hbarrier : u_card + 2 ≤ q)
    (hzero_slack : q + 4 ≤ u_card + 6)
    (hd5_cap : q + u_card ≤ 2 * m - 6)
    (hcop : (g * g_inv) % (2 * m) = 1)
    (hu_lt : u0 < m ∧ u1 < m ∧ u2 < m)
    (hu_dist : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2)
    (hit0a : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u0)
    (hit0b : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u0 + m)
    (hit1a : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u1)
    (hit1b : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u1 + m)
    (hit2a : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u2)
    (hit2b : ∃ k < q + 4, (x0 + k * g) % (2 * m) = u2 + m) :
    False := by
  by_cases hlarge : 2 * m ≤ q + 4
  · omega
  · rcases hit0a with ⟨k0a, hk0a, he0a⟩
    rcases hit0b with ⟨k0b, hk0b, he0b⟩
    rcases hit1a with ⟨k1a, hk1a, he1a⟩
    rcases hit1b with ⟨k1b, hk1b, he1b⟩
    rcases hit2a with ⟨k2a, hk2a, he2a⟩
    rcases hit2b with ⟨k2b, hk2b, he2b⟩
    have hd0 := ap_coprime_antipodal_index_diff m x0 g g_inv u0 k0a k0b (by omega) hu_lt.1 hcop
      (by omega) (by omega) he0a he0b
    have hd1 := ap_coprime_antipodal_index_diff m x0 g g_inv u1 k1a k1b (by omega) hu_lt.2.1 hcop
      (by omega) (by omega) he1a he1b
    have hd2 := ap_coprime_antipodal_index_diff m x0 g g_inv u2 k2a k2b (by omega) hu_lt.2.2 hcop
      (by omega) (by omega) he2a he2b
    let r0 := if k0a ≤ k0b then k0a else k0b
    let r1 := if k1a ≤ k1b then k1a else k1b
    let r2 := if k2a ≤ k2b then k2a else k2b
    have hr0_ub : r0 + m < q + 4 := by dsimp [r0]; split <;> omega
    have hr1_ub : r1 + m < q + 4 := by dsimp [r1]; split <;> omega
    have hr2_ub : r2 + m < q + 4 := by dsimp [r2]; split <;> omega
    have hdvd_m : m ∣ 2 * m := ⟨2, by rw [Nat.mul_comm]⟩
    have hr0_mod : (x0 + r0 * g) % m = u0 := by
      have hmm := (Nat.mod_mod_of_dvd (x0 + r0 * g) hdvd_m).symm
      rw [hmm]
      dsimp [r0]; split
      · rw [he0a, Nat.mod_eq_of_lt hu_lt.1]
      · rw [he0b, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt.1]
    have hr1_mod : (x0 + r1 * g) % m = u1 := by
      have hmm := (Nat.mod_mod_of_dvd (x0 + r1 * g) hdvd_m).symm
      rw [hmm]
      dsimp [r1]; split
      · rw [he1a, Nat.mod_eq_of_lt hu_lt.2.1]
      · rw [he1b, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt.2.1]
    have hr2_mod : (x0 + r2 * g) % m = u2 := by
      have hmm := (Nat.mod_mod_of_dvd (x0 + r2 * g) hdvd_m).symm
      rw [hmm]
      dsimp [r2]; split
      · rw [he2a, Nat.mod_eq_of_lt hu_lt.2.2]
      · rw [he2b, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt.2.2]
    have hne01 : r0 ≠ r1 := fun h => hu_dist.1 (hr0_mod.symm.trans (h ▸ hr1_mod))
    have hne02 : r0 ≠ r2 := fun h => hu_dist.2.1 (hr0_mod.symm.trans (h ▸ hr2_mod))
    have hne12 : r1 ≠ r2 := fun h => hu_dist.2.2 (hr1_mod.symm.trans (h ▸ hr2_mod))
    exact three_antipodal_indices_contradiction m q u_card r0 r1 r2
      hm hbarrier hzero_slack hd5_cap hr0_ub hr1_ub hr2_ub hne01 hne02 hne12

/-- Parity Obstruction to Zero-Slack Coprime 5-APs on `|D_4| = 8` (`4DIVN_S5_ODD1` & `4K2_M4`). -/
theorem d5_aperiodic_5ap_g_odd_at_most_three_evens
    (m s_start g : Nat) (_hm : 1 ≤ m) (hg_odd : g % 2 = 1) :
    let s (j : Nat) : Nat := (s_start + j * g) % (2 * m)
    let ev (j : Nat) : Nat := if s j % 2 = 0 then 1 else 0
    ev 0 + ev 1 + ev 2 + ev 3 + ev 4 ≤ 3 := by
  dsimp only
  have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
  have hm0 : ((s_start + 0 * g) % (2 * m)) % 2 = s_start % 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd]; simp
  have hm1 : ((s_start + 1 * g) % (2 * m)) % 2 = (s_start + 1) % 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod, hg_odd]; omega
  have hm2 : ((s_start + 2 * g) % (2 * m)) % 2 = s_start % 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod, hg_odd]; omega
  have hm3 : ((s_start + 3 * g) % (2 * m)) % 2 = (s_start + 1) % 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod, hg_odd]; omega
  have hm4 : ((s_start + 4 * g) % (2 * m)) % 2 = s_start % 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod, hg_odd]; omega
  rw [hm0, hm1, hm2, hm3, hm4]
  split <;> split <;> omega

/-! ### Section 3B: Structural Odd-Component Union Sumset Bound & Unified Master Closure Theorem -/

def d5OddCompUnion (n : Nat) (S : List Nat) (U : Nat → Prop) (x : Nat) : Prop :=
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  ∃ u, isOddCompMinRep n V_rem (gd5Adj n S) u ∧ GraphReach V_rem (gd5Adj n S) u x

theorem d5OddCompRep_sub_union (n : Nat) (S : List Nat) (U : Nat → Prop) :
    ∀ u, isOddCompMinRep n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) u →
      d5OddCompUnion n S U u := by
  intro u hrep
  exact ⟨u, hrep, GraphReach.refl hrep.1⟩

theorem d5_tutte_barrier_odd_union_diffset_bound
    (n : Nat) (S : List Nat) (U W : Nat → Prop)
    (hS_lt : ∀ s ∈ S, s < n)
    (hU_d5 : ∀ u, U u → isDeg5Vertex n S u)
    (hW_sub : ∀ x, W x → d5OddCompUnion n S U x) :
    countPred (isDiffSetElem n S W) n ≤
      countPred (d5OddCompUnion n S U) n + countPred U n +
      countPred (fun z => z < n ∧ ¬ isDeg5Vertex n S z) n := by
  have hconf : ∀ v < n, isDiffSetElem n S W v →
      (d5OddCompUnion n S U v ∨ U v ∨ (v < n ∧ ¬ isDeg5Vertex n S v)) := by
    intro v hv_lt ⟨_, s, hs_mem, x, hWx, hv_eq⟩
    subst hv_eq
    rcases hW_sub x hWx with ⟨u, hrep, hreach_ux⟩
    have hx_rem := graphReach_right hreach_ux
    have hs_lt : s < n := hS_lt s hs_mem
    by_cases hv5 : isDeg5Vertex n S (modMate n s x)
    · by_cases hvU : U (modMate n s x)
      · exact Or.inr (Or.inl hvU)
      · left
        have hedge : gd5Adj n S x (modMate n s x) := by
          refine ⟨hx_rem.1, hv5, hx_rem.1.1, hv5.1, ?_, ?_⟩
          · exact (modMate_ne_self_of_deg5 n S s x hs_mem hs_lt hx_rem.1).symm
          · rw [modMate_sum n s x hx_rem.1.1 hs_lt]; exact hs_mem
        exact ⟨u, hrep, GraphReach.step hreach_ux ⟨hv5, hvU⟩ hedge⟩
    · exact Or.inr (Or.inr ⟨hv_lt, hv5⟩)
  have hle1 : countPred (isDiffSetElem n S W) n ≤
      countPred (fun v => d5OddCompUnion n S U v ∨ (U v ∨ (v < n ∧ ¬ isDeg5Vertex n S v))) n :=
    countPred_le_of_imp _ _ n hconf
  have hd1 := countPred_disjoint_or (d5OddCompUnion n S U)
    (fun v => U v ∨ (v < n ∧ ¬ isDeg5Vertex n S v)) n (by
      intro z _ ⟨_, _, hrz⟩ hUD
      have hz_rem := graphReach_right hrz
      rcases hUD with hzU | hzD4
      · exact hz_rem.2 hzU
      · exact hzD4.2 hz_rem.1)
  have hd2 := countPred_disjoint_or U (fun z => z < n ∧ ¬ isDeg5Vertex n S z) n (by
    intro z _ hzU hzD4
    exact hzD4.2 (hU_d5 z hzU))
  omega

theorem d5_unified_master_closure_from_barrier_exclusion
    (n s0 g0 g1 g2 g3 : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 n s0 g0 g1 g2 g3)
    (hno_barrier : ∀ U : Nat → Prop,
      (∀ u, U u → isDeg5Vertex n [s0, g0, g1, g2, g3] u) →
      countPred U n < oddCompCount n
        (fun z => isDeg5Vertex n [s0, g0, g1, g2, g3] z ∧ ¬ U z)
        (gd5Adj n [s0, g0, g1, g2, g3]) →
      ∃ W : Nat → Prop,
        (∀ x, W x → d5OddCompUnion n [s0, g0, g1, g2, g3] U x) ∧
        countPred (d5OddCompUnion n [s0, g0, g1, g2, g3] U) n + countPred U n +
          countPred (fun z => z < n ∧ ¬ isDeg5Vertex n [s0, g0, g1, g2, g3] z) n <
        countPred (isDiffSetElem n [s0, g0, g1, g2, g3] W) n) :
    HasFourRegularWitness n [s0, g0, g1, g2, g3] := by
  have hS_lt : ∀ s ∈ [s0, g0, g1, g2, g3], s < n := by
    intro s hs; simp at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hlt.1
    · exact hlt.2.1
    · exact hlt.2.2.1
    · exact hlt.2.2.2.1
    · exact hlt.2.2.2.2
  apply d5_tutte_sufficiency_has_four_regular n s0 g0 g1 g2 g3 hn hdist hlt
  intro U hU_d5
  apply Classical.byContradiction; intro hnot_le
  have hgt : countPred U n < oddCompCount n
      (fun x => isDeg5Vertex n [s0, g0, g1, g2, g3] x ∧ ¬ U x)
      (gd5Adj n [s0, g0, g1, g2, g3]) := by
    omega
  rcases hno_barrier U hU_d5 hgt with ⟨W, hW_sub, hexp⟩
  have hub := d5_tutte_barrier_odd_union_diffset_bound n [s0, g0, g1, g2, g3] U W hS_lt hU_d5 hW_sub
  omega

end CayleySumTurn10TutteSufficiencyAndCut7Bridge

/-! ## Kernel Verification of Public Turn-10 Theorems -/

#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.card_mod2_eq_oddCompCount_mod2
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.oddCompCount_addEdge_le
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.universal_clique_components_has_perfect_matching
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.lovasz_alternating_recombination
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.finite_tutte_one_factor_sufficiency
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.hasPerfectMatchingOn_implies_tutte
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.finite_tutte_one_factor_iff
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_tutte_condition_iff_involutive_mate
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_tutte_condition_iff_four_layer_walks
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_tutte_sufficiency_has_four_regular
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.cayleyPlusAdj_d5_iff_eq_modMate5
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.fullCayleyCut5_eq_internalGd5Cut5_add_d4Leak
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.gd5_internal_cut_smallest_n8_span4_counterexample
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.gd5_internal_cut_prime_n11_extremal_counterexample
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.gd5_internal_cut_infinite_span4_family_le_five
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_odd_subset_generator_exit_odd
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_odd_subset_full_cut_odd_and_ge_five
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_size3_subset_full_cut_ge_nine
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_cut5_implies_diffset_le_card_plus_five
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_cut5_kneser_stabilizer_bound
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_barrier_nonsingleton_cut7_bounds_r_and_stabilizer
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_aperiodic_ap_barrier_d4_eq_6_impossible
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_aperiodic_5ap_g_odd_at_most_three_evens
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_tutte_barrier_odd_union_diffset_bound
#print axioms CayleySumTurn10TutteSufficiencyAndCut7Bridge.d5_unified_master_closure_from_barrier_exclusion
