module

/-!
# OEIS-70136 Turn 12: Halka A (`fullCayleyCut5 >= 7`) & Halka B Finite Kneser Window Pure-Init Lean 4.37.1 Closure

Task: `OT-U206-2701010346-c4ef` (`OEIS-c4ef`, Seat `U206`)
Pure-Init Lean 4.37.1 standalone module using kernel induction and `omega` only.

## Main Turn-12 Contributions
1. **Halka A (Unconditional Reflection-Difference & 5-Generator Dichotomy Cut Theorem)**:
   - `d5_unit_exit_reflection_diff_le_two`: Reflection-difference preservation inequality
     `|(C + (s_j - s_i)) \ C| <= 2` whenever `genExitCount n s_i C = 1` and `genExitCount n s_j C = 1`.
   - `d5_three_unit_exits_commutativity_clause`, `d5_four_unit_exits_not_all_distinct_uv`,
     `d5_five_unit_exits_all_share_u_or_all_share_v`: 3-reflection commutativity law
     `R_{s_k} o R_{s_i} o R_{s_j} = R_{s_j} o R_{s_i} o R_{s_k}` forcing all 5 generators of a
     `fullCayleyCut5 = 5` odd subset `C subseteq D_5` (`3 <= |C| <= |D_5| - 3`) to share a single
     exit source `u_star in C` or a single exit target `v_star notin C`.
   - `d5_cut5_forces_coset_five_and_coset_four`, `d5_noncoset4_odd_subset_full_cut_ge_seven`,
     `d5_noncoset4_ge5_odd_subset_full_cut_ge_seven`: Minimal positive shift period `d >= 3` (`d | n`)
     forcing all 5 generators into a single coset mod `d >= 3`, yielding `fullCayleyCut5 >= 7`
     unconditionally under `not HasCosetFourDivisorGe3`.
2. **Halka B (Graph-Level Double-Counting & `|D_4| in {5, 6, 8}` Finite Kneser Windows)**:
   - `d5_barrier_noncoset4_graph_double_count_and_diffset_bound`: Direct edge double-counting on
     `G[D_5] - U` (`5 * s_sing + 7 * r_ns <= fullCayleyCut5 W_all <= 5 * |U| + 4 * |D_4|`) and
     `|U|`-free sumset bound `|S - W_all| <= |W_all| + r_ns + |D_4| - 2 <= |W_all| + 3 * |D_4| - 7`.
   - Exact `|D_4|` cardinalities (`odd_order_five_generators_d4_card_eq_five`,
     `even_order_three_evens_two_odds_d4_card_eq_six`, `even_order_four_evens_one_odd_d4_card_eq_eight`),
     `five_generators_mod_half_order_at_least_three_residues` (`c = 2 => k_S >= 3`), and bindings onto
     `d5_unified_master_closure_from_barrier_exclusion` across `|D_4| = 5` (`4K2_M3`, plus `6 -> 5` even
     dilation lift `mod4_2_m3_halka_b_six_even_master_closure`), `|D_4| = 6` (`4K2_M2`, `ODD2`), and
     `|D_4| = 8` (`ODD1`, `4K2_M4_ASYMMETRIC_REMAINING`).
-/

@[expose] public noncomputable section

namespace CayleySumTurn12HalkaAAndKneserWindow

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


def genExitCount (n s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ ¬ C (modMate n s u)) n

def genInternalD5ExitCount (n : Nat) (S : List Nat) (s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ isDeg5Vertex n S (modMate n s u) ∧ ¬ C (modMate n s u)) n

def genD4LeakCount (n : Nat) (S : List Nat) (s : Nat) (C : Nat → Prop) : Nat :=
  countPred (fun u => C u ∧ ¬ isDeg5Vertex n S (modMate n s u)) n

def fullCayleyCut5 (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop) : Nat :=
  genExitCount n s0 C + genExitCount n s1 C + genExitCount n s2 C +
  genExitCount n s3 C + genExitCount n s4 C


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



/-! ## Section 2C (Halka A): Reflection-Difference Preservation & Unconditional `fullCayleyCut5 >= 7` -/

def HasCosetFourDivisorGe3 (n : Nat) (S : List Nat) : Prop :=
  ∃ d, 3 ≤ d ∧ d ∣ n ∧
    ∃ a b c e, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ e ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      a % d = b % d ∧ a % d = c % d ∧ a % d = e % d

def HasCosetFiveDivisorGe3 (n s0 s1 s2 s3 s4 : Nat) : Prop :=
  ∃ d, 3 ≤ d ∧ d ∣ n ∧
    s0 % d = s1 % d ∧ s0 % d = s2 % d ∧ s0 % d = s3 % d ∧ s0 % d = s4 % d

theorem cosetFive_implies_cosetFour (n s0 s1 s2 s3 s4 : Nat)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (h5 : HasCosetFiveDivisorGe3 n s0 s1 s2 s3 s4) :
    HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4] := by
  rcases h5 with ⟨d, hd3, hdvd, e01, e02, e03, _⟩
  rcases hdist with ⟨d01, d02, d03, _, d12, d13, _, d23, _, _⟩
  refine ⟨d, hd3, hdvd, s0, s1, s2, s3, by simp, by simp, by simp, by simp,
    d01, d02, d03, d12, d13, d23, e01, e02, e03⟩

private theorem add_mod_left (a b n : Nat) : ((a % n) + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n), Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_right_mod (a b n : Nat) : (a + (b % n)) % n = (a + b) % n := by
  rw [Nat.add_mod a (b % n), Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_cancel_left {n a b c : Nat} (hb : b < n) (hc : c < n)
    (heq : (a + b) % n = (a + c) % n) : b = c := by
  have hn : 0 < n := by omega
  have ha_lt : a % n < n := Nat.mod_lt a hn
  have hsum_lt : ((a % n) + b) % n < n := Nat.mod_lt _ hn
  rw [← add_mod_left a b n, ← add_mod_left a c n] at heq
  have h1 := (add_mod_eq_iff n (a % n) b (((a % n) + b) % n) ha_lt hb hsum_lt).mp rfl
  have h2 := (add_mod_eq_iff n (a % n) c (((a % n) + b) % n) ha_lt hc hsum_lt).mp heq.symm
  omega

def diffMod (n sj si : Nat) : Nat :=
  (sj + n - si) % n

theorem diffMod_lt (n sj si : Nat) (hn : 0 < n) : diffMod n sj si < n :=
  Nat.mod_lt _ hn

theorem diffMod_pos_of_ne (n sj si : Nat) (hsj : sj < n) (hsi : si < n) (hne : sj ≠ si) :
    0 < diffMod n sj si ∧ diffMod n sj si < n := by
  unfold diffMod
  by_cases hle : si ≤ sj
  · have h1 : sj + n - si = (sj - si) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 : sj + n - si < n := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega

theorem diffMod_inj_right (n si sj sk : Nat) (hsi : si < n) (hsj : sj < n) (hsk : sk < n)
    (heq : diffMod n sj si = diffMod n sk si) : sj = sk := by
  unfold diffMod at heq
  have h1 : ((si + ((sj + n - si) % n)) % n) = ((si + ((sk + n - si) % n)) % n) := by rw [heq]
  rw [add_mod_right_mod, add_mod_right_mod] at h1
  have e1 : si + (sj + n - si) = sj + n := by omega
  have e2 : si + (sk + n - si) = sk + n := by omega
  rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hsj, Nat.mod_eq_of_lt hsk] at h1
  exact h1

theorem modMate_comp_eq_shift (n si sj u : Nat)
    (hsi : si < n) (hsj : sj < n) (hu : u < n) :
    modMate n sj (modMate n si u) = (u + diffMod n sj si) % n := by
  have hn : 0 < n := by omega
  have hmi_lt := modMate_lt n si u hu hsi
  have hsh_lt : (u + diffMod n sj si) % n < n := Nat.mod_lt _ hn
  symm
  apply (eq_modMate_iff n sj (modMate n si u) ((u + diffMod n sj si) % n) hmi_lt hsh_lt hsj).mp
  rw [add_mod_right_mod]
  unfold diffMod
  rw [← Nat.add_assoc, add_mod_right_mod]
  have h1 : modMate n si u + u + (sj + n - si) = (u + modMate n si u) + (sj + n - si) := by omega
  rw [h1, ← add_mod_left, modMate_sum n si u hu hsi]
  have h2 : si + (sj + n - si) = sj + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hsj]

theorem modMate_three_comm (n si sj sk u : Nat)
    (hsi : si < n) (hsj : sj < n) (hsk : sk < n) (hu : u < n) :
    modMate n sk (modMate n si (modMate n sj u)) =
      modMate n sj (modMate n si (modMate n sk u)) := by
  have hmk := modMate_lt n sk u hu hsk
  have h1 := modMate_comp_eq_shift n sj si u hsj hsi hu
  rw [h1]
  have hsh1_lt : (u + diffMod n si sj) % n < n := Nat.mod_lt _ (by omega)
  have hrhs_lt : modMate n sj (modMate n si (modMate n sk u)) < n :=
    modMate_lt n sj _ (modMate_lt n si _ hmk hsi) hsj
  symm
  apply (eq_modMate_iff n sk ((u + diffMod n si sj) % n) _ hsh1_lt hrhs_lt hsk).mp
  have h3 := modMate_comp_eq_shift n si sj (modMate n sk u) hsi hsj hmk
  rw [h3, add_mod_left, add_mod_right_mod]
  unfold diffMod
  have h4 : u + ((si + n - sj) % n) + (modMate n sk u + ((sj + n - si) % n)) =
      (u + modMate n sk u) + (((si + n - sj) % n) + ((sj + n - si) % n)) := by omega
  rw [h4, Nat.add_mod, modMate_sum n sk u hu hsk]
  have hsum_diff : (((si + n - sj) % n) + ((sj + n - si) % n)) % n = 0 := by
    rw [← Nat.add_mod]
    have h5 : (si + n - sj) + (sj + n - si) = n * 2 := by omega
    rw [h5, Nat.mul_mod_right]
  rw [hsum_diff, Nat.add_zero, Nat.mod_eq_of_lt hsk]

theorem modMate_shift_neg (n s y d : Nat)
    (hs : s < n) (hy : y < n) (hd : d < n) :
    modMate n s ((y + (n - d)) % n) = (modMate n s y + d) % n := by
  have hn : 0 < n := by omega
  have hl_lt : (y + (n - d)) % n < n := Nat.mod_lt _ hn
  have hr_lt : (modMate n s y + d) % n < n := Nat.mod_lt _ hn
  symm
  apply (eq_modMate_iff n s ((y + (n - d)) % n) ((modMate n s y + d) % n) hl_lt hr_lt hs).mp
  rw [add_mod_left, add_mod_right_mod]
  have h1 : y + (n - d) + (modMate n s y + d) = (y + modMate n s y) + n := by omega
  rw [h1, Nat.add_mod_right, modMate_sum n s y hy hs]

/-- Requirement (2) Reflection-Difference Preservation Inequality:
Whenever `genExitCount n si C = 1` and `genExitCount n sj C = 1`, translating `C` by
`s_j - s_i mod n` moves at most `2` elements out of `C`: `|(C + (s_j - s_i)) \\ C| ≤ 2`. -/
theorem d5_unit_exit_reflection_diff_le_two
    (n si sj : Nat) (C : Nat → Prop)
    (hsi : si < n) (hsj : sj < n)
    (hei : genExitCount n si C = 1)
    (hej : genExitCount n sj C = 1) :
    countPred (fun u => C u ∧ ¬ C ((u + diffMod n sj si) % n)) n ≤ 2 := by
  rcases unique_elem_of_countPred_eq_one _ n hei with ⟨ui, _, _, hui_uniq⟩
  rcases unique_elem_of_countPred_eq_one _ n hej with ⟨uj, _, _, huj_uniq⟩
  let wj := modMate n si uj
  let Q1 : Nat → Prop := fun x => (fun _ : Nat => False) x ∨ x = ui
  let Q2 : Nat → Prop := fun x => Q1 x ∨ x = wj
  have hle : countPred (fun u => C u ∧ ¬ C ((u + diffMod n sj si) % n)) n ≤ countPred Q2 n := by
    apply countPred_le_of_imp
    intro u hu_lt ⟨hCu, hnot⟩
    rw [← modMate_comp_eq_shift n si sj u hsi hsj hu_lt] at hnot
    by_cases hmid : C (modMate n si u)
    · have hmid_lt := modMate_lt n si u hu_lt hsi
      have heq := huj_uniq (modMate n si u) hmid_lt ⟨hmid, hnot⟩
      have hu_eq : u = wj := by
        dsimp [wj]; rw [← heq, modMate_invol n si u hu_lt hsi]
      exact Or.inr hu_eq
    · have hu_eq := hui_uniq u hu_lt ⟨hCu, hmid⟩
      exact Or.inl (Or.inr hu_eq)
  have hz : countPred (fun _ : Nat => False) n = 0 :=
    countPred_eq_zero_of_empty _ n (fun _ _ h => h)
  have b1 : countPred Q1 n ≤ countPred (fun _ : Nat => False) n + 1 :=
    countPred_add_single_le _ ui n
  have b2 : countPred Q2 n ≤ countPred Q1 n + 1 :=
    countPred_add_single_le Q1 wj n
  omega

def IsUniqueGenExit (n s u_ex : Nat) (C : Nat → Prop) : Prop :=
  u_ex < n ∧ C u_ex ∧ ¬ C (modMate n s u_ex) ∧
  ∀ u < n, C u → ¬ C (modMate n s u) → u = u_ex

theorem exists_unique_gen_exit (n s : Nat) (C : Nat → Prop)
    (h1 : genExitCount n s C = 1) :
    ∃ u_ex, IsUniqueGenExit n s u_ex C := by
  rcases unique_elem_of_countPred_eq_one _ n h1 with ⟨u0, hu0_lt, ⟨hCu0, hnot⟩, huniq⟩
  exact ⟨u0, hu0_lt, hCu0, hnot, fun u hu_lt hCu hnu => huniq u hu_lt ⟨hCu, hnu⟩⟩

theorem unique_exit_stay {n s u_ex : Nat} {C : Nat → Prop}
    (h : IsUniqueGenExit n s u_ex C) {u : Nat} (hu_lt : u < n) (hCu : C u) (hne : u ≠ u_ex) :
    C (modMate n s u) := by
  apply Classical.byContradiction; intro hnot
  exact hne (h.2.2.2 u hu_lt hCu hnot)

theorem unique_exit_outside_stay {n s u_ex : Nat} {C : Nat → Prop}
    (hs : s < n) (h : IsUniqueGenExit n s u_ex C)
    {y : Nat} (hy_lt : y < n) (hny : ¬ C y) (hne : y ≠ modMate n s u_ex) :
    ¬ C (modMate n s y) := by
  intro hCy
  have hmy_lt := modMate_lt n s y hy_lt hs
  have hback : modMate n s (modMate n s y) = y := modMate_invol n s y hy_lt hs
  have hnot_back : ¬ C (modMate n s (modMate n s y)) := hback.symm ▸ hny
  have heq : modMate n s y = u_ex := h.2.2.2 (modMate n s y) hmy_lt hCy hnot_back
  have hy_eq : y = modMate n s u_ex := by rw [← heq, hback]
  exact hne hy_eq

theorem d5_three_unit_exits_commutativity_clause
    (n si sj sk ui uj uk : Nat) (C : Nat → Prop)
    (hsi : si < n) (hsj : sj < n) (hsk : sk < n)
    (hne_ik : si ≠ sk)
    (hi : IsUniqueGenExit n si ui C)
    (hj : IsUniqueGenExit n sj uj C)
    (hk : IsUniqueGenExit n sk uk C)
    (hne_ujk : uj ≠ uk)
    (hne_vji : modMate n sj uj ≠ modMate n si ui) :
    (ui + uj) % n = sk ∨ (modMate n sj uj + modMate n sk uk) % n = si := by
  have huj_lt : uj < n := hj.1
  have hui_lt : ui < n := hi.1
  have huk_lt : uk < n := hk.1
  let z := modMate n sk uj
  have hz_lt : z < n := modMate_lt n sk uj huj_lt hsk
  have hCz : C z := unique_exit_stay hk huj_lt hj.2.1 hne_ujk
  by_cases hzi : z = ui
  · left
    have hsum : (uj + ui) % n = sk := (eq_modMate_iff n sk uj ui huj_lt hui_lt hsk).mpr hzi.symm
    rw [Nat.add_comm]; exact hsum
  · right
    let t := modMate n si z
    have ht_lt : t < n := modMate_lt n si z hz_lt hsi
    have hCt : C t := unique_exit_stay hi hz_lt hCz hzi
    have ht_ne_uj : t ≠ uj := by
      intro heq
      have hsh : t = (uj + diffMod n si sk) % n := modMate_comp_eq_shift n sk si uj hsk hsi huj_lt
      rw [heq] at hsh
      rcases diffMod_pos_of_ne n si sk hsi hsk hne_ik with ⟨hd_pos, hd_lt⟩
      by_cases hlt_sum : uj + diffMod n si sk < n
      · rw [Nat.mod_eq_of_lt hlt_sum] at hsh; omega
      · have hsub : (uj + diffMod n si sk) % n = uj + diffMod n si sk - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hsh; omega
    have hCrhs : C (modMate n sj t) := unique_exit_stay hj ht_lt hCt ht_ne_uj
    have hcomm := modMate_three_comm n si sj sk uj hsi hsj hsk huj_lt
    have hClhs : C (modMate n sk (modMate n si (modMate n sj uj))) := hcomm.symm ▸ hCrhs
    let vj := modMate n sj uj
    have hvj_lt : vj < n := modMate_lt n sj uj huj_lt hsj
    let y := modMate n si vj
    have hy_lt : y < n := modMate_lt n si vj hvj_lt hsi
    have hny : ¬ C y := unique_exit_outside_stay hsi hi hvj_lt hj.2.2.1 hne_vji
    have hy_eq_vk : y = modMate n sk uk := by
      apply Classical.byContradiction; intro hne_y
      have hnot_lhs := unique_exit_outside_stay hsk hk hy_lt hny hne_y
      exact hnot_lhs hClhs
    exact (eq_modMate_iff n si vj (modMate n sk uk) hvj_lt (modMate_lt n sk uk huk_lt hsk) hsi).mpr hy_eq_vk.symm

theorem d5_four_unit_exits_not_all_distinct_uv
    (n s0 s1 s2 s3 u0 u1 u2 u3 : Nat) (C : Nat → Prop)
    (hs0 : s0 < n) (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n)
    (hdist_s : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3)
    (h0 : IsUniqueGenExit n s0 u0 C)
    (h1 : IsUniqueGenExit n s1 u1 C)
    (h2 : IsUniqueGenExit n s2 u2 C)
    (h3 : IsUniqueGenExit n s3 u3 C)
    (hdist_u : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3)
    (hdist_v : modMate n s0 u0 ≠ modMate n s1 u1 ∧ modMate n s0 u0 ≠ modMate n s2 u2 ∧
               modMate n s0 u0 ≠ modMate n s3 u3 ∧ modMate n s1 u1 ≠ modMate n s2 u2 ∧
               modMate n s1 u1 ≠ modMate n s3 u3 ∧ modMate n s2 u2 ≠ modMate n s3 u3) :
    False := by
  have pair_hit : ∀ (si sj sk sl ui uj uk ul : Nat),
      si < n → sj < n → sk < n → sl < n →
      si ≠ sk → si ≠ sl →
      IsUniqueGenExit n si ui C → IsUniqueGenExit n sj uj C →
      IsUniqueGenExit n sk uk C → IsUniqueGenExit n sl ul C →
      uj ≠ uk → uj ≠ ul →
      modMate n sj uj ≠ modMate n si ui →
      modMate n sk uk ≠ modMate n sl ul →
      ((ui + uj) % n = sk ∨ (ui + uj) % n = sl) := by
    intro si sj sk sl ui uj uk ul hsi hsj hsk hsl hsik hsil hi hj hk hl hujk hujl hvji hvkl
    have c1 := d5_three_unit_exits_commutativity_clause n si sj sk ui uj uk C hsi hsj hsk hsik hi hj hk hujk hvji
    have c2 := d5_three_unit_exits_commutativity_clause n si sj sl ui uj ul C hsi hsj hsl hsil hi hj hl hujl hvji
    rcases c1 with h_sk | hv1
    · exact Or.inl h_sk
    · rcases c2 with h_sl | hv2
      · exact Or.inr h_sl
      · exfalso
        have hv_eq := add_mod_cancel_left (modMate_lt n sk uk hk.1 hsk) (modMate_lt n sl ul hl.1 hsl) (hv1.trans hv2.symm)
        exact hvkl hv_eq
  rcases hdist_s with ⟨s01, s02, s03, s12, s13, s23⟩
  rcases hdist_u with ⟨u01, u02, u03, u12, u13, u23⟩
  rcases hdist_v with ⟨v01, v02, v03, v12, v13, v23⟩
  have p01 := pair_hit s0 s1 s2 s3 u0 u1 u2 u3 hs0 hs1 hs2 hs3 s02 s03 h0 h1 h2 h3 u12 u13 v01.symm v23
  have p02 := pair_hit s0 s2 s1 s3 u0 u2 u1 u3 hs0 hs2 hs1 hs3 s01 s03 h0 h2 h1 h3 u12.symm u23 v02.symm v13
  have p03 := pair_hit s0 s3 s1 s2 u0 u3 u1 u2 hs0 hs3 hs1 hs2 s01 s02 h0 h3 h1 h2 u13.symm u23.symm v03.symm v12
  have p12 := pair_hit s1 s2 s0 s3 u1 u2 u0 u3 hs1 hs2 hs0 hs3 s01.symm s13 h1 h2 h0 h3 u02.symm u23 v12.symm v03
  have p23 := pair_hit s2 s3 s0 s1 u2 u3 u0 u1 hs2 hs3 hs0 hs1 s02.symm s12.symm h2 h3 h0 h1 u03.symm u13.symm v23.symm v01
  have hne_01_02 : (u0 + u1) % n ≠ (u0 + u2) % n := fun h => u12 (add_mod_cancel_left h1.1 h2.1 h)
  have hne_01_03 : (u0 + u1) % n ≠ (u0 + u3) % n := fun h => u13 (add_mod_cancel_left h1.1 h3.1 h)
  have hne_02_03 : (u0 + u2) % n ≠ (u0 + u3) % n := fun h => u23 (add_mod_cancel_left h2.1 h3.1 h)
  have hne_12_02 : (u1 + u2) % n ≠ (u0 + u2) % n := by
    intro h; rw [Nat.add_comm u1, Nat.add_comm u0] at h
    exact u01.symm (add_mod_cancel_left h1.1 h0.1 h)
  have hne_12_01 : (u1 + u2) % n ≠ (u0 + u1) % n := by
    intro h; rw [Nat.add_comm u0 u1] at h
    exact u02.symm (add_mod_cancel_left h2.1 h0.1 h)
  have hne_23_03 : (u2 + u3) % n ≠ (u0 + u3) % n := by
    intro h; rw [Nat.add_comm u2, Nat.add_comm u0] at h
    exact u02.symm (add_mod_cancel_left h2.1 h0.1 h)
  have hne_23_02 : (u2 + u3) % n ≠ (u0 + u2) % n := by
    intro h; rw [Nat.add_comm u0 u2] at h
    exact u03.symm (add_mod_cancel_left h3.1 h0.1 h)
  have hne_12_23 : (u1 + u2) % n ≠ (u2 + u3) % n := by
    intro h; rw [Nat.add_comm u1 u2] at h
    exact u13 (add_mod_cancel_left h1.1 h3.1 h)
  rcases p01 with h01_2 | h01_3
  · have h02_3 : (u0 + u2) % n = s3 := by rcases p02 with h | h; exfalso; omega; exact h
    have h03_1 : (u0 + u3) % n = s1 := by rcases p03 with h | h; exact h; exfalso; omega
    have h12_0 : (u1 + u2) % n = s0 := by rcases p12 with h | h; exact h; exfalso; omega
    have h23_0 : (u2 + u3) % n = s0 := by rcases p23 with h | h; exact h; exfalso; omega
    omega
  · have h03_2 : (u0 + u3) % n = s2 := by rcases p03 with h | h; exfalso; omega; exact h
    have h02_1 : (u0 + u2) % n = s1 := by rcases p02 with h | h; exact h; exfalso; omega
    have h12_0 : (u1 + u2) % n = s0 := by rcases p12 with h | h; exact h; exfalso; omega
    have h23_0 : (u2 + u3) % n = s0 := by rcases p23 with h | h; exact h; exfalso; omega
    omega

private theorem shift_ne_self_of_pos_lt {n x d : Nat} (hx : x < n) (hd0 : 0 < d) (hd : d < n) :
    (x + d) % n ≠ x := by
  by_cases hlt : x + d < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem two_elem_shift_invariant_antipodal
    (n a b d : Nat) (Q : Nat → Prop)
    (ha : a < n) (hb : b < n) (_hab : a ≠ b)
    (hd0 : 0 < d) (hd : d < n)
    (hQ : ∀ y < n, Q y ↔ (y = a ∨ y = b))
    (hinv : ∀ y < n, Q y → Q ((y + d) % n)) :
    2 * d = n ∧ b = (a + d) % n := by
  have hn : 0 < n := by omega
  have hQa : Q a := (hQ a ha).mpr (Or.inl rfl)
  have hQb : Q b := (hQ b hb).mpr (Or.inr rfl)
  have ha_sh_lt : (a + d) % n < n := Nat.mod_lt _ hn
  have hb_sh_lt : (b + d) % n < n := Nat.mod_lt _ hn
  have ha_sh := (hQ _ ha_sh_lt).mp (hinv a ha hQa)
  have hb_sh := (hQ _ hb_sh_lt).mp (hinv b hb hQb)
  have hna := shift_ne_self_of_pos_lt ha hd0 hd
  have hnb := shift_ne_self_of_pos_lt hb hd0 hd
  have hab_eq : (a + d) % n = b := by rcases ha_sh with h | h; exfalso; exact hna h; exact h
  have hba_eq : (b + d) % n = a := by rcases hb_sh with h | h; exact h; exfalso; exact hnb h
  have h1 := (add_mod_eq_iff n a d b ha hd hb).mp hab_eq
  have h2 := (add_mod_eq_iff n b d a hb hd ha).mp hba_eq
  exact ⟨by omega, hab_eq.symm⟩

theorem d5_shared_u_pair_antipodal_and_other_v
    (n si sj sk u_star uk : Nat) (C : Nat → Prop)
    (hsi : si < n) (hsj : sj < n) (hsk : sk < n)
    (hne_ij : si ≠ sj)
    (_hC_sub : ∀ u, C u → u < n)
    (hno_loop_k : modMate n sk u_star ≠ u_star)
    (hi : IsUniqueGenExit n si u_star C)
    (hj : IsUniqueGenExit n sj u_star C)
    (hk : IsUniqueGenExit n sk uk C)
    (hne_uk : uk ≠ u_star) :
    let delta := diffMod n sj si
    2 * delta = n ∧ modMate n sk uk = (u_star + delta) % n := by
  let delta := diffMod n sj si
  rcases diffMod_pos_of_ne n sj si hsj hsi hne_ij.symm with ⟨hd0, hd_lt⟩
  let A : Nat → Prop := fun x => C x ∧ x ≠ u_star
  have hA_refl : ∀ (s : Nat), s < n → IsUniqueGenExit n s u_star C →
      ∀ x < n, A x → A (modMate n s x) := by
    intro s hs hex x hx ⟨hCx, hne⟩
    refine ⟨unique_exit_stay hex hx hCx hne, ?_⟩
    intro heq
    have hx_eq : x = modMate n s u_star := by
      rw [← heq, modMate_invol n s x hx hs]
    exact hex.2.2.1 (hx_eq ▸ hCx)
  have hA_fwd : ∀ x < n, A x → A ((x + delta) % n) := by
    intro x hx hAx
    have h1 := hA_refl si hsi hi x hx hAx
    have h2 := hA_refl sj hsj hj (modMate n si x) (modMate_lt n si x hx hsi) h1
    rwa [modMate_comp_eq_shift n si sj x hsi hsj hx] at h2
  have hA_bwd : ∀ x < n, A x → A ((x + (n - delta)) % n) := by
    intro x hx hAx
    have h1 := hA_refl sj hsj hj x hx hAx
    have h2 := hA_refl si hsi hi (modMate n sj x) (modMate_lt n sj x hx hsj) h1
    rw [modMate_comp_eq_shift n sj si x hsj hsi hx] at h2
    have hsym : diffMod n si sj = n - delta := by
      dsimp [delta]
      unfold diffMod
      by_cases hle : si ≤ sj
      · have a1 : sj + n - si = (sj - si) + n := by omega
        rw [a1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have a2 : si + n - sj = (si - sj) + n := by omega
        rw [a2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rwa [hsym] at h2
  have hA_iff_delta : ∀ x < n, A ((x + delta) % n) ↔ A x := by
    intro x hx; constructor
    · intro hsh
      have hb := hA_bwd ((x + delta) % n) (Nat.mod_lt _ (by omega)) hsh
      rw [add_mod_left] at hb
      have hsum : x + delta + (n - delta) = x + n := by omega
      rwa [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at hb
    · exact hA_fwd x hx
  let vk := modMate n sk uk
  have hvk_lt : vk < n := modMate_lt n sk uk hk.1 hsk
  have hu_lt : u_star < n := hi.1
  have huv_ne : u_star ≠ vk := fun h => hk.2.2.1 (by dsimp [vk] at h; rw [← h]; exact hi.2.1)
  let Q : Nat → Prop := fun y => y < n ∧ A (modMate n sk y) ∧ ¬ A y
  have hQ_iff : ∀ y < n, Q y ↔ (y = u_star ∨ y = vk) := by
    intro y hy; constructor
    · rintro ⟨_, ⟨hCm, hne_m⟩, hnotA⟩
      by_cases hCy : C y
      · have hy_u : y = u_star := Classical.byContradiction (fun hne => hnotA ⟨hCy, hne⟩)
        exact Or.inl hy_u
      · have hmy_lt := modMate_lt n sk y hy hsk
        have hback : modMate n sk (modMate n sk y) = y := modMate_invol n sk y hy hsk
        have hm_eq_uk : modMate n sk y = uk := hk.2.2.2 _ hmy_lt hCm (hback.symm ▸ hCy)
        have hy_vk : y = vk := by dsimp [vk]; rw [← hm_eq_uk, hback]
        exact Or.inr hy_vk
    · rintro (rfl | rfl)
      · refine ⟨hu_lt, ⟨unique_exit_stay hk hu_lt hi.2.1 hne_uk.symm, hno_loop_k⟩, fun h => h.2 rfl⟩
      · refine ⟨hvk_lt, ?_, fun h => hk.2.2.1 h.1⟩
        dsimp [vk]; rw [modMate_invol n sk uk hk.1 hsk]
        exact ⟨hk.2.1, hne_uk⟩
  have hQ_inv : ∀ y < n, Q y → Q ((y + (n - delta)) % n) := by
    intro y hy ⟨_, hAm, hnAy⟩
    have hsh_lt : (y + (n - delta)) % n < n := Nat.mod_lt _ (by omega)
    refine ⟨hsh_lt, ?_, ?_⟩
    · rw [modMate_shift_neg n sk y delta hsk hy hd_lt]
      exact (hA_iff_delta (modMate n sk y) (modMate_lt n sk y hy hsk)).mpr hAm
    · intro hAsh
      have hback := hA_fwd ((y + (n - delta)) % n) hsh_lt hAsh
      rw [add_mod_left] at hback
      have hsum : y + (n - delta) + delta = y + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy] at hback
      exact hnAy hback
  rcases two_elem_shift_invariant_antipodal n u_star vk (n - delta) Q hu_lt hvk_lt huv_ne
      (by omega) (by omega) hQ_iff hQ_inv with ⟨h2nd, hvk_eq⟩
  have h2d : 2 * delta = n := by omega
  have hnd_eq : n - delta = delta := by omega
  rw [hnd_eq] at hvk_eq
  exact ⟨h2d, hvk_eq⟩

theorem d5_shared_v_pair_antipodal_and_other_u
    (n si sj sk ui uj uk : Nat) (C : Nat → Prop)
    (hsi : si < n) (hsj : sj < n) (hsk : sk < n)
    (hne_ij : si ≠ sj)
    (hi : IsUniqueGenExit n si ui C)
    (hj : IsUniqueGenExit n sj uj C)
    (hk : IsUniqueGenExit n sk uk C)
    (hshare_v : modMate n si ui = modMate n sj uj)
    (hne_vk : modMate n sk uk ≠ modMate n si ui) :
    let delta := diffMod n sj si
    2 * delta = n ∧ uk = (modMate n si ui + delta) % n := by
  let v_star := modMate n si ui
  have hv_lt : v_star < n := modMate_lt n si ui hi.1 hsi
  have hnv : ¬ C v_star := hi.2.2.1
  let delta := diffMod n sj si
  rcases diffMod_pos_of_ne n sj si hsj hsi hne_ij.symm with ⟨hd0, hd_lt⟩
  let Ct : Nat → Prop := fun x => x < n ∧ (C x ∨ x = v_star)
  have hCt_refl : ∀ (s u_ex : Nat), s < n → IsUniqueGenExit n s u_ex C →
      modMate n s u_ex = v_star → ∀ x < n, Ct x → Ct (modMate n s x) := by
    intro s u_ex hs hex hv_eq x hx ⟨_, hCxv⟩
    have hmx_lt := modMate_lt n s x hx hs
    refine ⟨hmx_lt, ?_⟩
    rcases hCxv with hCx | rfl
    · by_cases hxu : x = u_ex
      · subst hxu; exact Or.inr hv_eq
      · exact Or.inl (unique_exit_stay hex hx hCx hxu)
    · left
      rw [← hv_eq, modMate_invol n s u_ex hex.1 hs]
      exact hex.2.1
  have hCt_fwd : ∀ x < n, Ct x → Ct ((x + delta) % n) := by
    intro x hx hCtx
    have h1 := hCt_refl si ui hsi hi rfl x hx hCtx
    have h2 := hCt_refl sj uj hsj hj hshare_v.symm (modMate n si x) (modMate_lt n si x hx hsi) h1
    rwa [modMate_comp_eq_shift n si sj x hsi hsj hx] at h2
  have hCt_bwd : ∀ x < n, Ct x → Ct ((x + (n - delta)) % n) := by
    intro x hx hCtx
    have h1 := hCt_refl sj uj hsj hj hshare_v.symm x hx hCtx
    have h2 := hCt_refl si ui hsi hi rfl (modMate n sj x) (modMate_lt n sj x hx hsj) h1
    rw [modMate_comp_eq_shift n sj si x hsj hsi hx] at h2
    have hsym : diffMod n si sj = n - delta := by
      dsimp [delta]; unfold diffMod
      by_cases hle : si ≤ sj
      · have a1 : sj + n - si = (sj - si) + n := by omega
        rw [a1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have a2 : si + n - sj = (si - sj) + n := by omega
        rw [a2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rwa [hsym] at h2
  have hCt_iff_delta : ∀ x < n, Ct ((x + delta) % n) ↔ Ct x := by
    intro x hx; constructor
    · intro hsh
      have hb := hCt_bwd ((x + delta) % n) (Nat.mod_lt _ (by omega)) hsh
      rw [add_mod_left] at hb
      have hsum : x + delta + (n - delta) = x + n := by omega
      rwa [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx] at hb
    · exact hCt_fwd x hx
  -- Look at R(z) = z < n ∧ Ct z ∧ ¬ Ct (modMate n sk z) = {uk, v_star}!
  -- Wait: if modMate n sk v_star = v_star, R(z) would be singleton {uk}! Let's check R_inv under +delta!
  let R : Nat → Prop := fun z => z < n ∧ Ct z ∧ ¬ Ct (modMate n sk z)
  have hR_inv : ∀ z < n, R z → R ((z + delta) % n) := by
    intro z hz ⟨_, hCtz, hnCtm⟩
    have hsh_lt : (z + delta) % n < n := Nat.mod_lt _ (by omega)
    refine ⟨hsh_lt, hCt_fwd z hz hCtz, ?_⟩
    intro hCtm_sh
    have heq_m : modMate n sk ((z + delta) % n) = (modMate n sk z + (n - delta)) % n := by
      have hnd : n - (n - delta) = delta := by omega
      have h := modMate_shift_neg n sk z (n - delta) hsk hz (by omega)
      rwa [hnd] at h
    rw [heq_m] at hCtm_sh
    have hback := hCt_fwd ((modMate n sk z + (n - delta)) % n) (Nat.mod_lt _ (by omega)) hCtm_sh
    rw [add_mod_left] at hback
    have hsum : modMate n sk z + (n - delta) + delta = modMate n sk z + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (modMate_lt n sk z hz hsk)] at hback
    exact hnCtm hback
  have hR_uk : R uk := by
    refine ⟨hk.1, ⟨hk.1, Or.inl hk.2.1⟩, ?_⟩
    rintro ⟨_, hC | heq⟩
    · exact hk.2.2.1 hC
    · exact hne_vk heq
  have hw_not_C : ¬ C (modMate n sk v_star) := unique_exit_outside_stay hsk hk hv_lt hnv hne_vk.symm
  have hw_ne_v : modMate n sk v_star ≠ v_star := by
    intro hloop
    have hR_only_uk : ∀ z < n, R z → z = uk := by
      intro z hz hRz
      rcases hRz with ⟨_, ⟨_, hCtz⟩, hnCtm⟩
      rcases hCtz with hCz | hzv
      · apply hk.2.2.2 z hz hCz
        intro hCm
        exact hnCtm ⟨modMate_lt n sk z hz hsk, Or.inl hCm⟩
      · exfalso; rw [hzv, hloop] at hnCtm; exact hnCtm ⟨hv_lt, Or.inr rfl⟩
    have hsh_uk := hR_only_uk ((uk + delta) % n) (Nat.mod_lt _ (by omega)) (hR_inv uk hk.1 hR_uk)
    exact shift_ne_self_of_pos_lt hk.1 hd0 hd_lt hsh_uk
  have hR_iff : ∀ z < n, R z ↔ (z = v_star ∨ z = uk) := by
    intro z hz; constructor
    · intro hRz
      rcases hRz with ⟨_, ⟨_, hCtz⟩, hnCtm⟩
      rcases hCtz with hCz | hzv
      · right
        apply hk.2.2.2 z hz hCz
        intro hCm; exact hnCtm ⟨modMate_lt n sk z hz hsk, Or.inl hCm⟩
      · exact Or.inl hzv
    · intro hzv_or
      rcases hzv_or with rfl | rfl
      · refine ⟨hv_lt, ⟨hv_lt, Or.inr rfl⟩, ?_⟩
        intro hCtm
        rcases hCtm with ⟨_, hC_or⟩
        rcases hC_or with hC | heq
        · exact hw_not_C hC
        · exact hw_ne_v heq
      · exact hR_uk
  have hv_ne_uk : v_star ≠ uk := fun h => hnv (h ▸ hk.2.1)
  exact two_elem_shift_invariant_antipodal n v_star uk delta R hv_lt hk.1 hv_ne_uk hd0 hd_lt hR_iff hR_inv

private theorem exists_three_other_of_five (i0 j0 : Nat) (hi : i0 < 5) (hj : j0 < 5) :
    ∃ a b c, a < 5 ∧ b < 5 ∧ c < 5 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ i0 ∧ a ≠ j0 ∧ b ≠ i0 ∧ b ≠ j0 ∧ c ≠ i0 ∧ c ≠ j0 := by
  match i0, j0 with
  | 0, 0 | 0, 1 | 1, 0 => exact ⟨2, 3, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 0, 2 | 2, 0 => exact ⟨1, 3, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 0, 3 | 3, 0 => exact ⟨1, 2, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 0, 4 | 4, 0 => exact ⟨1, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 1, 1 | 1, 2 | 2, 1 => exact ⟨0, 3, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 1, 3 | 3, 1 => exact ⟨0, 2, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 1, 4 | 4, 1 => exact ⟨0, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 2, 2 | 2, 3 | 3, 2 => exact ⟨0, 1, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 2, 4 | 4, 2 => exact ⟨0, 1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 3, 3 | 3, 4 | 4, 3 | 4, 4 => exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | n + 5, _ => omega
  | _, n + 5 => omega

theorem d5_five_unit_exits_all_share_u_or_all_share_v
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (he0 : genExitCount n s0 C = 1)
    (he1 : genExitCount n s1 C = 1)
    (he2 : genExitCount n s2 C = 1)
    (he3 : genExitCount n s3 C = 1)
    (he4 : genExitCount n s4 C = 1) :
    (∃ u_star, IsUniqueGenExit n s0 u_star C ∧ IsUniqueGenExit n s1 u_star C ∧
               IsUniqueGenExit n s2 u_star C ∧ IsUniqueGenExit n s3 u_star C ∧
               IsUniqueGenExit n s4 u_star C) ∨
    (∃ u0 u1 u2 u3 u4, IsUniqueGenExit n s0 u0 C ∧ IsUniqueGenExit n s1 u1 C ∧
               IsUniqueGenExit n s2 u2 C ∧ IsUniqueGenExit n s3 u3 C ∧ IsUniqueGenExit n s4 u4 C ∧
               modMate n s1 u1 = modMate n s0 u0 ∧ modMate n s2 u2 = modMate n s0 u0 ∧
               modMate n s3 u3 = modMate n s0 u0 ∧ modMate n s4 u4 = modMate n s0 u0) := by
  rcases exists_unique_gen_exit n s0 C he0 with ⟨u0, h0⟩
  rcases exists_unique_gen_exit n s1 C he1 with ⟨u1, h1⟩
  rcases exists_unique_gen_exit n s2 C he2 with ⟨u2, h2⟩
  rcases exists_unique_gen_exit n s3 C he3 with ⟨u3, h3⟩
  rcases exists_unique_gen_exit n s4 C he4 with ⟨u4, h4⟩
  let sf : Nat → Nat | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
  let uf : Nat → Nat | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
  let vf : Nat → Nat := fun i => modMate n (sf i) (uf i)
  rcases hlt with ⟨l0, l1, l2, l3, l4⟩
  rcases hdist with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  have hsf_lt : ∀ i < 5, sf i < n := by
    intro i hi; match i with | 0 => exact l0 | 1 => exact l1 | 2 => exact l2 | 3 => exact l3 | 4 => exact l4 | k + 5 => omega
  have hsf_mem : ∀ i < 5, sf i ∈ [s0, s1, s2, s3, s4] := by
    intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => simp [sf] | k + 5 => omega
  have hsf_inj : ∀ i < 5, ∀ j < 5, sf i = sf j → i = j := by
    intro i hi j hj heq
    have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl <;> rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> simp [sf] at heq <;> omega
  have hex_i : ∀ i < 5, IsUniqueGenExit n (sf i) (uf i) C := by
    intro i hi
    match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | k + 5 => omega
  have hC_sub : ∀ u, C u → u < n := fun u hu => (hC_d5 u hu).1
  have hpair_uv : (∃ i < 5, ∃ j < 5, i ≠ j ∧ uf i = uf j) ∨ (∃ i < 5, ∃ j < 5, i ≠ j ∧ vf i = vf j) := by
    apply Classical.byContradiction; intro hnone
    have hdu : ∀ i < 5, ∀ j < 5, i ≠ j → uf i ≠ uf j := fun i hi j hj hij heq =>
      hnone (Or.inl ⟨i, hi, j, hj, hij, heq⟩)
    have hdv : ∀ i < 5, ∀ j < 5, i ≠ j → vf i ≠ vf j := fun i hi j hj hij heq =>
      hnone (Or.inr ⟨i, hi, j, hj, hij, heq⟩)
    exact d5_four_unit_exits_not_all_distinct_uv n s0 s1 s2 s3 u0 u1 u2 u3 C l0 l1 l2 l3
      ⟨d01, d02, d03, d12, d13, d23⟩ h0 h1 h2 h3
      ⟨hdu 0 (by omega) 1 (by omega) (by omega), hdu 0 (by omega) 2 (by omega) (by omega),
       hdu 0 (by omega) 3 (by omega) (by omega), hdu 1 (by omega) 2 (by omega) (by omega),
       hdu 1 (by omega) 3 (by omega) (by omega), hdu 2 (by omega) 3 (by omega) (by omega)⟩
      ⟨hdv 0 (by omega) 1 (by omega) (by omega), hdv 0 (by omega) 2 (by omega) (by omega),
       hdv 0 (by omega) 3 (by omega) (by omega), hdv 1 (by omega) 2 (by omega) (by omega),
       hdv 1 (by omega) 3 (by omega) (by omega), hdv 2 (by omega) 3 (by omega) (by omega)⟩
  have three_v_forces_all : ∀ a b c, a < 5 → b < 5 → c < 5 → a ≠ b → a ≠ c → b ≠ c →
      vf a = vf b → vf a = vf c → ∀ m < 5, vf m = vf a := by
    intro a b c ha hb hc hab hac hbc hvab hvac m hm
    apply Classical.byContradiction; intro hne_m
    have h1_ant := (d5_shared_v_pair_antipodal_and_other_u n (sf a) (sf b) (sf m) (uf a) (uf b) (uf m) C
      (hsf_lt a ha) (hsf_lt b hb) (hsf_lt m hm) (fun h => hab (hsf_inj a ha b hb h))
      (hex_i a ha) (hex_i b hb) (hex_i m hm) hvab hne_m).1
    have h2_ant := (d5_shared_v_pair_antipodal_and_other_u n (sf a) (sf c) (sf m) (uf a) (uf c) (uf m) C
      (hsf_lt a ha) (hsf_lt c hc) (hsf_lt m hm) (fun h => hac (hsf_inj a ha c hc h))
      (hex_i a ha) (hex_i c hc) (hex_i m hm) hvac hne_m).1
    have hdiff_eq : diffMod n (sf b) (sf a) = diffMod n (sf c) (sf a) := by omega
    have hsf_bc := diffMod_inj_right n (sf a) (sf b) (sf c) (hsf_lt a ha) (hsf_lt b hb) (hsf_lt c hc) hdiff_eq
    exact hbc (hsf_inj b hb c hc hsf_bc)
  have three_u_forces_all : ∀ a b c, a < 5 → b < 5 → c < 5 → a ≠ b → a ≠ c → b ≠ c →
      uf a = uf b → uf a = uf c → ∀ m < 5, uf m = uf a := by
    intro a b c ha hb hc hab hac hbc huab huac m hm
    apply Classical.byContradiction; intro hne_m
    have hno_loop_m : modMate n (sf m) (uf a) ≠ uf a :=
      modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] (sf m) (uf a) (hsf_mem m hm) (hsf_lt m hm) (hC_d5 _ (hex_i a ha).2.1)
    have h1_ant := (d5_shared_u_pair_antipodal_and_other_v n (sf a) (sf b) (sf m) (uf a) (uf m) C
      (hsf_lt a ha) (hsf_lt b hb) (hsf_lt m hm) (fun h => hab (hsf_inj a ha b hb h))
      hC_sub hno_loop_m (hex_i a ha) (huab ▸ hex_i b hb) (hex_i m hm) hne_m).1
    have h2_ant := (d5_shared_u_pair_antipodal_and_other_v n (sf a) (sf c) (sf m) (uf a) (uf m) C
      (hsf_lt a ha) (hsf_lt c hc) (hsf_lt m hm) (fun h => hac (hsf_inj a ha c hc h))
      hC_sub hno_loop_m (hex_i a ha) (huac ▸ hex_i c hc) (hex_i m hm) hne_m).1
    have hdiff_eq : diffMod n (sf b) (sf a) = diffMod n (sf c) (sf a) := by omega
    have hsf_bc := diffMod_inj_right n (sf a) (sf b) (sf c) (hsf_lt a ha) (hsf_lt b hb) (hsf_lt c hc) hdiff_eq
    exact hbc (hsf_inj b hb c hc hsf_bc)
  rcases hpair_uv with ⟨i0, hi0, j0, hj0, hij0, hu_ij⟩ | ⟨i0, hi0, j0, hj0, hij0, hv_ij⟩
  · by_cases hall_u : ∀ m < 5, uf m = uf i0
    · left
      refine ⟨uf i0, ?_, ?_, ?_, ?_, ?_⟩
      · have hu_eq : u0 = uf i0 := hall_u 0 (by omega); rw [← hu_eq]; exact h0
      · have hu_eq : u1 = uf i0 := hall_u 1 (by omega); rw [← hu_eq]; exact h1
      · have hu_eq : u2 = uf i0 := hall_u 2 (by omega); rw [← hu_eq]; exact h2
      · have hu_eq : u3 = uf i0 := hall_u 3 (by omega); rw [← hu_eq]; exact h3
      · have hu_eq : u4 = uf i0 := hall_u 4 (by omega); rw [← hu_eq]; exact h4
    · right
      have hex_k0 : ∃ k0 < 5, uf k0 ≠ uf i0 := by
        apply Classical.byContradiction; intro hno
        exact hall_u (fun m hm => Classical.byContradiction (fun hne => hno ⟨m, hm, hne⟩))
      rcases hex_k0 with ⟨k0, hk0, hne_k0⟩
      rcases exists_three_other_of_five i0 j0 hi0 hj0 with
        ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hai, haj, hbi, hbj, hci, hcj⟩
      have hua_ne : uf a ≠ uf i0 := fun heq =>
        hne_k0 (three_u_forces_all i0 j0 a hi0 hj0 ha hij0 hai.symm haj.symm hu_ij heq.symm k0 hk0)
      have hub_ne : uf b ≠ uf i0 := fun heq =>
        hne_k0 (three_u_forces_all i0 j0 b hi0 hj0 hb hij0 hbi.symm hbj.symm hu_ij heq.symm k0 hk0)
      have huc_ne : uf c ≠ uf i0 := fun heq =>
        hne_k0 (three_u_forces_all i0 j0 c hi0 hj0 hc hij0 hci.symm hcj.symm hu_ij heq.symm k0 hk0)
      have hloop_a := modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] (sf a) (uf i0) (hsf_mem a ha) (hsf_lt a ha) (hC_d5 _ (hex_i i0 hi0).2.1)
      have hloop_b := modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] (sf b) (uf i0) (hsf_mem b hb) (hsf_lt b hb) (hC_d5 _ (hex_i i0 hi0).2.1)
      have hloop_c := modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] (sf c) (uf i0) (hsf_mem c hc) (hsf_lt c hc) (hC_d5 _ (hex_i i0 hi0).2.1)
      have hva := (d5_shared_u_pair_antipodal_and_other_v n (sf i0) (sf j0) (sf a) (uf i0) (uf a) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt a ha) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        hC_sub hloop_a (hex_i i0 hi0) (hu_ij ▸ hex_i j0 hj0) (hex_i a ha) hua_ne).2
      have hvb := (d5_shared_u_pair_antipodal_and_other_v n (sf i0) (sf j0) (sf b) (uf i0) (uf b) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt b hb) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        hC_sub hloop_b (hex_i i0 hi0) (hu_ij ▸ hex_i j0 hj0) (hex_i b hb) hub_ne).2
      have hvc := (d5_shared_u_pair_antipodal_and_other_v n (sf i0) (sf j0) (sf c) (uf i0) (uf c) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt c hc) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        hC_sub hloop_c (hex_i i0 hi0) (hu_ij ▸ hex_i j0 hj0) (hex_i c hc) huc_ne).2
      have hall_v := three_v_forces_all a b c ha hb hc hab hac hbc (hva.trans hvb.symm) (hva.trans hvc.symm)
      have hv0 := hall_v 0 (by omega)
      have hv1 := (hall_v 1 (by omega)).trans hv0.symm
      have hv2 := (hall_v 2 (by omega)).trans hv0.symm
      have hv3 := (hall_v 3 (by omega)).trans hv0.symm
      have hv4 := (hall_v 4 (by omega)).trans hv0.symm
      simp [vf, sf, uf] at hv1 hv2 hv3 hv4
      exact ⟨u0, u1, u2, u3, u4, h0, h1, h2, h3, h4, hv1, hv2, hv3, hv4⟩
  · by_cases hall_v : ∀ m < 5, vf m = vf i0
    · right
      have hv0 := hall_v 0 (by omega)
      have hv1 := (hall_v 1 (by omega)).trans hv0.symm
      have hv2 := (hall_v 2 (by omega)).trans hv0.symm
      have hv3 := (hall_v 3 (by omega)).trans hv0.symm
      have hv4 := (hall_v 4 (by omega)).trans hv0.symm
      simp [vf, sf, uf] at hv1 hv2 hv3 hv4
      exact ⟨u0, u1, u2, u3, u4, h0, h1, h2, h3, h4, hv1, hv2, hv3, hv4⟩
    · left
      have hex_k0 : ∃ k0 < 5, vf k0 ≠ vf i0 := by
        apply Classical.byContradiction; intro hno
        exact hall_v (fun m hm => Classical.byContradiction (fun hne => hno ⟨m, hm, hne⟩))
      rcases hex_k0 with ⟨k0, hk0, hne_k0⟩
      rcases exists_three_other_of_five i0 j0 hi0 hj0 with
        ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hai, haj, hbi, hbj, hci, hcj⟩
      have hva_ne : vf a ≠ vf i0 := fun heq =>
        hne_k0 (three_v_forces_all i0 j0 a hi0 hj0 ha hij0 hai.symm haj.symm hv_ij heq.symm k0 hk0)
      have hvb_ne : vf b ≠ vf i0 := fun heq =>
        hne_k0 (three_v_forces_all i0 j0 b hi0 hj0 hb hij0 hbi.symm hbj.symm hv_ij heq.symm k0 hk0)
      have hvc_ne : vf c ≠ vf i0 := fun heq =>
        hne_k0 (three_v_forces_all i0 j0 c hi0 hj0 hc hij0 hci.symm hcj.symm hv_ij heq.symm k0 hk0)
      have hua := (d5_shared_v_pair_antipodal_and_other_u n (sf i0) (sf j0) (sf a) (uf i0) (uf j0) (uf a) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt a ha) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        (hex_i i0 hi0) (hex_i j0 hj0) (hex_i a ha) hv_ij hva_ne).2
      have hub := (d5_shared_v_pair_antipodal_and_other_u n (sf i0) (sf j0) (sf b) (uf i0) (uf j0) (uf b) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt b hb) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        (hex_i i0 hi0) (hex_i j0 hj0) (hex_i b hb) hv_ij hvb_ne).2
      have huc := (d5_shared_v_pair_antipodal_and_other_u n (sf i0) (sf j0) (sf c) (uf i0) (uf j0) (uf c) C
        (hsf_lt i0 hi0) (hsf_lt j0 hj0) (hsf_lt c hc) (fun h => hij0 (hsf_inj i0 hi0 j0 hj0 h))
        (hex_i i0 hi0) (hex_i j0 hj0) (hex_i c hc) hv_ij hvc_ne).2
      have hall_u := three_u_forces_all a b c ha hb hc hab hac hbc (hua.trans hub.symm) (hua.trans huc.symm)
      refine ⟨uf a, ?_, ?_, ?_, ?_, ?_⟩
      · have hu_eq : u0 = uf a := hall_u 0 (by omega); rw [← hu_eq]; exact h0
      · have hu_eq : u1 = uf a := hall_u 1 (by omega); rw [← hu_eq]; exact h1
      · have hu_eq : u2 = uf a := hall_u 2 (by omega); rw [← hu_eq]; exact h2
      · have hu_eq : u3 = uf a := hall_u 3 (by omega); rw [← hu_eq]; exact h3
      · have hu_eq : u4 = uf a := hall_u 4 (by omega); rw [← hu_eq]; exact h4

def isShiftPeriod (n : Nat) (X : Nat → Prop) (h : Nat) : Prop :=
  ∀ x < n, X x ↔ X ((x + h) % n)

private theorem isShiftPeriod_mul {n d : Nat} {X : Nat → Prop}
    (hn : 0 < n) (hd : isShiftPeriod n X d) : ∀ q, isShiftPeriod n X (d * q) := by
  intro q
  induction q with
  | zero => intro x hx; simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
      intro x hx
      have h1 := ih x hx
      have h2 := hd ((x + d * k) % n) (Nat.mod_lt _ hn)
      rw [add_mod_left] at h2
      have heq : x + d * k + d = x + d * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
      rw [heq] at h2
      exact h1.trans h2

private theorem countPred_all_true (n : Nat) : countPred (fun _ => True) n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [countPred, ih]

private theorem countPred_parity_coset (m p : Nat) (hp : p = 0 ∨ p = 1) :
    countPred (fun x => x % 2 = p) (2 * m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep]
      simp only [countPred]
      rw [ih]
      rcases hp with rfl | rfl <;> (split <;> split <;> omega)

private theorem d5_periodic_invariant_set_forces_coset5
    (n s0 s1 s2 s3 s4 : Nat) (X : Nat → Prop)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hX_lb : 2 ≤ countPred X n)
    (hX_ub : countPred X n + 2 ≤ n)
    (hX_even : countPred X n % 2 = 0)
    (hX_refl : ∀ s ∈ [s0, s1, s2, s3, s4], ∀ x < n, X x → X (modMate n s x))
    (hX_no_two_self : ∀ s ∈ [s0, s1, s2, s3, s4],
      ¬ (∃ y1 y2, y1 < n ∧ y2 < n ∧ y1 ≠ y2 ∧ X y1 ∧ X y2 ∧ (2 * y1) % n = s ∧ (2 * y2) % n = s)) :
    HasCosetFiveDivisorGe3 n s0 s1 s2 s3 s4 := by
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let S := [s0, s1, s2, s3, s4]
  have hS_lt : ∀ s ∈ S, s < n := by
    intro s hs; simp [S] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hlt.1
    · exact hlt.2.1
    · exact hlt.2.2.1
    · exact hlt.2.2.2.1
    · exact hlt.2.2.2.2
  have hper_diff : ∀ sa ∈ S, ∀ sb ∈ S, isShiftPeriod n X (diffMod n sb sa) := by
    intro sa hsa sb hsb x hx
    have hsa_lt := hS_lt sa hsa
    have hsb_lt := hS_lt sb hsb
    have hfwd : X x → X ((x + diffMod n sb sa) % n) := by
      intro hXx
      have h1 := hX_refl sa hsa x hx hXx
      have h2 := hX_refl sb hsb (modMate n sa x) (modMate_lt n sa x hx hsa_lt) h1
      rwa [modMate_comp_eq_shift n sa sb x hsa_lt hsb_lt hx] at h2
    constructor
    · exact hfwd
    · intro hXsh
      have h1 := hX_refl sb hsb ((x + diffMod n sb sa) % n) (Nat.mod_lt _ hn0) hXsh
      have h2 := hX_refl sa hsa _ (modMate_lt n sb _ (Nat.mod_lt _ hn0) hsb_lt) h1
      rw [modMate_comp_eq_shift n sb sa _ hsb_lt hsa_lt (Nat.mod_lt _ hn0), add_mod_left] at h2
      unfold diffMod at h2
      have hsum : (x + ((sb + n - sa) % n) + ((sa + n - sb) % n)) % n = x := by
        rw [Nat.add_assoc, ← add_mod_right_mod x (((sb + n - sa) % n) + ((sa + n - sb) % n)) n]
        rw [← Nat.add_mod (sb + n - sa)]
        have h2n : (sb + n - sa) + (sa + n - sb) = n * 2 := by omega
        rw [h2n, Nat.mul_mod_right, Nat.add_zero, Nat.mod_eq_of_lt hx]
      rwa [hsum] at h2
  have hper_n : isShiftPeriod n X n := by
    intro x hx; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rcases exists_min_lt (n + 1) (fun d => 1 ≤ d ∧ isShiftPeriod n X d) ⟨n, by omega, by omega, hper_n⟩ with
    ⟨d, hd_lt1, ⟨hd1, hper_d⟩, hd_min⟩
  have hper_mod_zero : ∀ h, isShiftPeriod n X h → h % d = 0 := by
    intro h hper_h
    apply Classical.byContradiction; intro hrem_ne
    let r := h % d
    have hr_pos : 1 ≤ r := by omega
    have hr_lt : r < d := Nat.mod_lt h (by omega)
    have hper_r : isShiftPeriod n X r := by
      intro x hx
      have hmul := isShiftPeriod_mul hn0 hper_d (h / d) ((x + r) % n) (Nat.mod_lt _ hn0)
      rw [add_mod_left] at hmul
      have hdiv : x + r + d * (h / d) = x + h := by
        have := Nat.div_add_mod h d
        omega
      rw [hdiv] at hmul
      exact (hper_h x hx).trans hmul.symm
    exact hd_min r hr_lt ⟨hr_pos, hper_r⟩
  have hn_mod_d : n % d = 0 := hper_mod_zero n hper_n
  have hd_dvd_n : d ∣ n := Nat.dvd_of_mod_eq_zero hn_mod_d
  have hs_cong : ∀ s ∈ S, s % d = s0 % d := by
    intro s hs_mem
    have hdm : diffMod n s s0 % d = 0 := hper_mod_zero _ (hper_diff s0 (by simp [S]) s hs_mem)
    unfold diffMod at hdm
    rw [Nat.mod_mod_of_dvd _ hd_dvd_n] at hdm
    have hadd : ((s + n - s0) % d + s0 % d) % d = s0 % d := by
      rw [hdm, Nat.zero_add, Nat.mod_mod]
    rw [← Nat.add_mod] at hadd
    have hs0_lt := hlt.1
    have heq : s + n - s0 + s0 = s + d * (n / d) := by
      have := Nat.div_add_mod n d; omega
    rw [heq, Nat.add_mul_mod_self_left] at hadd
    exact hadd
  have hd_ne_one : d ≠ 1 := by
    intro hd_eq1; subst hd_eq1
    have hall_eq0 : ∀ x < n, X x ↔ X 0 := by
      intro x
      induction x with
      | zero => intro _; exact Iff.rfl
      | succ k ih =>
          intro hk1
          have hstep := hper_d k (by omega)
          rw [Nat.mod_eq_of_lt hk1] at hstep
          exact hstep.symm.trans (ih (by omega))
    by_cases hX0 : X 0
    · have hc : countPred X n = countPred (fun _ => True) n := by
        apply countPred_congr; intro x hx; simp [(hall_eq0 x hx).mpr hX0]
      rw [hc, countPred_all_true] at hX_ub; omega
    · have hc : countPred X n = 0 :=
        countPred_eq_zero_of_empty X n (fun x hx hXx => hX0 ((hall_eq0 x hx).mp hXx))
      omega
  by_cases hd3 : 3 ≤ d
  · exact ⟨d, hd3, hd_dvd_n,
      (hs_cong s1 (by simp [S])).symm, (hs_cong s2 (by simp [S])).symm,
      (hs_cong s3 (by simp [S])).symm, (hs_cong s4 (by simp [S])).symm⟩
  · have hd2 : d = 2 := by omega
    subst hd2
    have hall_mod2 : ∀ x < n, X x ↔ X (x % 2) := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ih =>
          intro hx
          by_cases hx2 : x < 2
          · have hm : x % 2 = x := Nat.mod_eq_of_lt hx2
            rw [hm]
          · have hstep := hper_d (x - 2) (by omega)
            have hsub : (x - 2 + 2) % n = x := by
              rw [show x - 2 + 2 = x by omega, Nat.mod_eq_of_lt hx]
            rw [hsub] at hstep
            have hmod : (x - 2) % 2 = x % 2 := by omega
            exact hstep.symm.trans ((ih (x - 2) (by omega) (by omega)).trans (by rw [hmod]))
    have hnot_both : ¬ (X 0 ∧ X 1) := by
      rintro ⟨h0, h1⟩
      have hc : countPred X n = countPred (fun _ => True) n := by
        apply countPred_congr; intro x hx
        have hm := hall_mod2 x hx
        have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hpar with he | ho
        · rw [he] at hm; simp [hm, h0]
        · rw [ho] at hm; simp [hm, h1]
      rw [hc, countPred_all_true] at hX_ub; omega
    have hnot_neither : ¬ (¬ X 0 ∧ ¬ X 1) := by
      rintro ⟨h0, h1⟩
      have hc : countPred X n = 0 := by
        apply countPred_eq_zero_of_empty; intro x hx hXx
        have hm := (hall_mod2 x hx).mp hXx
        have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hpar with he | ho
        · rw [he] at hm; exact h0 hm
        · rw [ho] at hm; exact h1 hm
      omega
    have hex_p : ∃ p, (p = 0 ∨ p = 1) ∧ ∀ x < n, X x ↔ x % 2 = p := by
      by_cases h0 : X 0
      · have hn1 : ¬ X 1 := fun h1 => hnot_both ⟨h0, h1⟩
        refine ⟨0, Or.inl rfl, fun x hx => (hall_mod2 x hx).trans ?_⟩
        have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hpar with he | ho
        · rw [he]; simp [h0]
        · rw [ho]; simp [hn1]
      · have h1 : X 1 := Classical.byContradiction (fun hn1 => hnot_neither ⟨h0, hn1⟩)
        refine ⟨1, Or.inr rfl, fun x hx => (hall_mod2 x hx).trans ?_⟩
        have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hpar with he | ho
        · rw [he]; simp [h0]
        · rw [ho]; simp [h1]
    rcases hex_p with ⟨p, hp01, hX_p⟩
    let m := n / 2
    have hn_2m : n = 2 * m := by omega
    have hX_card : countPred X n = m := by
      have hc : countPred X n = countPred (fun x => x % 2 = p) n := by
        apply countPred_congr; exact hX_p
      rw [hc, hn_2m, countPred_parity_coset m p hp01]
    have hm_even : m % 2 = 0 := by omega
    have hn_mod4 : n % 4 = 0 := by omega
    have h4_dvd_n : 4 ∣ n := Nat.dvd_of_mod_eq_zero hn_mod4
    have hall_mod4 : ∀ s ∈ S, s % 4 = 2 - 2 * p := by
      intro s hs_mem
      have hs_lt := hS_lt s hs_mem
      have hp_lt : p < n := by omega
      have hXp : X p := (hX_p p hp_lt).mpr (by rcases hp01 with rfl | rfl <;> rfl)
      have hXmp : X (modMate n s p) := hX_refl s hs_mem p hp_lt hXp
      have hmp_lt := modMate_lt n s p hp_lt hs_lt
      have hmp_p : (modMate n s p) % 2 = p := (hX_p _ hmp_lt).mp hXmp
      have hsum_s : (p + modMate n s p) % n = s := modMate_sum n s p hp_lt hs_lt
      have hs_even : s % 2 = 0 := by
        have hm2 := Nat.mod_mod_of_dvd (p + modMate n s p) hd_dvd_n
        rw [hsum_s] at hm2
        omega
      have hs_not_2p : s % 4 ≠ 2 * p := by
        intro hs_2p
        let y1 := s / 2
        let y2 := s / 2 + m
        have hy1_lt : y1 < n := by omega
        have hy2_lt : y2 < n := by omega
        have hy_ne : y1 ≠ y2 := by omega
        have hy1_p : y1 % 2 = p := by omega
        have hy2_p : y2 % 2 = p := by omega
        have h2y1 : (2 * y1) % n = s := by
          rw [show 2 * y1 = s by omega, Nat.mod_eq_of_lt hs_lt]
        have h2y2 : (2 * y2) % n = s := by
          rw [show 2 * y2 = s + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        exact hX_no_two_self s hs_mem
          ⟨y1, y2, hy1_lt, hy2_lt, hy_ne, (hX_p y1 hy1_lt).mpr hy1_p, (hX_p y2 hy2_lt).mpr hy2_p, h2y1, h2y2⟩
      omega
    have c0 := hall_mod4 s0 (by simp [S])
    have c1 := hall_mod4 s1 (by simp [S])
    have c2 := hall_mod4 s2 (by simp [S])
    have c3 := hall_mod4 s3 (by simp [S])
    have c4 := hall_mod4 s4 (by simp [S])
    exact ⟨4, by omega, h4_dvd_n, by omega, by omega, by omega, by omega⟩

theorem d5_cut5_forces_coset_five_and_coset_four
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1)
    (hC_lb : 3 ≤ countPred C n)
    (hC_ub : countPred C n + 3 ≤ countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n)
    (hcut_lt7 : fullCayleyCut5 n s0 s1 s2 s3 s4 C < 7) :
    HasCosetFiveDivisorGe3 n s0 s1 s2 s3 s4 ∧
    HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4] := by
  have hd5_le_n : countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n ≤ n := by
    have h1 : countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n ≤ countPred (fun _ => True) n :=
      countPred_le_of_imp _ _ n (fun _ _ _ => trivial)
    rwa [countPred_all_true] at h1
  have hall1 := (d5_odd_subset_full_cut_odd_and_ge_five n s0 s1 s2 s3 s4 C hlt hC_d5 hC_odd).2.2.mp hcut_lt7
  rcases hall1 with ⟨he0, he1, he2, he3, he4⟩
  have hdich := d5_five_unit_exits_all_share_u_or_all_share_v n s0 s1 s2 s3 s4 C hdist hlt hC_d5 he0 he1 he2 he3 he4
  have hcos5 : HasCosetFiveDivisorGe3 n s0 s1 s2 s3 s4 := by
    rcases hdich with ⟨u_star, h0, h1, h2, h3, h4⟩ |
      ⟨u0, u1, u2, u3, u4, h0, h1, h2, h3, h4, hv1, hv2, hv3, hv4⟩
    · have hdrop := countPred_drop_one C u_star n h0.1 h0.2.1
      apply d5_periodic_invariant_set_forces_coset5 n s0 s1 s2 s3 s4 (fun x => C x ∧ x ≠ u_star) hlt (by omega) (by omega) (by omega)
      · intro s hs_mem x hx ⟨hCx, hne⟩
        have hex_s : s < n ∧ IsUniqueGenExit n s u_star C := by
          simp at hs_mem
          rcases hs_mem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hlt.1, h0⟩
          · exact ⟨hlt.2.1, h1⟩
          · exact ⟨hlt.2.2.1, h2⟩
          · exact ⟨hlt.2.2.2.1, h3⟩
          · exact ⟨hlt.2.2.2.2, h4⟩
        refine ⟨unique_exit_stay hex_s.2 hx hCx hne, ?_⟩
        intro heq
        have hx_eq : x = modMate n s u_star := by rw [← heq, modMate_invol n s x hx hex_s.1]
        exact hex_s.2.2.2.1 (hx_eq ▸ hCx)
      · intro s hs_mem ⟨y1, _, _, _, _, ⟨hCy1, _⟩, _, h2y1, _⟩
        exact (hC_d5 y1 hCy1).2 (h2y1 ▸ hs_mem)
    · let v_star := modMate n s0 u0
      have hv_lt : v_star < n := modMate_lt n s0 u0 h0.1 hlt.1
      have hnv : ¬ C v_star := h0.2.2.1
      have hdisj := countPred_disjoint_or C (fun x => x = v_star) n (fun x _ hCx hxv => hnv (hxv ▸ hCx))
      have hX_card : countPred (fun x => C x ∨ x = v_star) n = countPred C n + 1 := by
        rw [hdisj, countPred_singleton v_star n hv_lt]
      apply d5_periodic_invariant_set_forces_coset5 n s0 s1 s2 s3 s4 (fun x => C x ∨ x = v_star) hlt (by omega) (by omega) (by omega)
      · intro s hs_mem x hx hXx
        have hex_s : ∃ u_ex, s < n ∧ IsUniqueGenExit n s u_ex C ∧ modMate n s u_ex = v_star := by
          simp at hs_mem
          rcases hs_mem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨u0, hlt.1, h0, rfl⟩
          · exact ⟨u1, hlt.2.1, h1, hv1⟩
          · exact ⟨u2, hlt.2.2.1, h2, hv2⟩
          · exact ⟨u3, hlt.2.2.2.1, h3, hv3⟩
          · exact ⟨u4, hlt.2.2.2.2, h4, hv4⟩
        rcases hex_s with ⟨u_ex, hs_lt, hex, hv_eq⟩
        rcases hXx with hCx | rfl
        · by_cases hxu : x = u_ex
          · subst hxu; exact Or.inr hv_eq
          · exact Or.inl (unique_exit_stay hex hx hCx hxu)
        · left
          rw [← hv_eq, modMate_invol n s u_ex hex.1 hs_lt]
          exact hex.2.1
      · intro s hs_mem ⟨y1, y2, _, _, hne12, hXy1, hXy2, h2y1, h2y2⟩
        rcases hXy1 with hCy1 | rfl
        · exact (hC_d5 y1 hCy1).2 (h2y1 ▸ hs_mem)
        · rcases hXy2 with hCy2 | rfl
          · exact (hC_d5 y2 hCy2).2 (h2y2 ▸ hs_mem)
          · exact hne12 rfl
  exact ⟨hcos5, cosetFive_implies_cosetFour n s0 s1 s2 s3 s4 hdist hcos5⟩

theorem d5_noncoset4_odd_subset_full_cut_ge_seven
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4])
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1)
    (hC_lb : 3 ≤ countPred C n)
    (hC_ub : countPred C n + 3 ≤ countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n) :
    7 ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 C := by
  apply Classical.byContradiction; intro hnot
  have hlt7 : fullCayleyCut5 n s0 s1 s2 s3 s4 C < 7 := by omega
  exact hnoncoset4 (d5_cut5_forces_coset_five_and_coset_four n s0 s1 s2 s3 s4 C
    hdist hlt hC_d5 hC_odd hC_lb hC_ub hlt7).2

theorem d5_noncoset4_ge5_odd_subset_full_cut_ge_seven
    (n s0 s1 s2 s3 s4 : Nat) (C : Nat → Prop)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4])
    (hC_d5 : ∀ u, C u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hC_odd : countPred C n % 2 = 1)
    (hC_lb5 : 5 ≤ countPred C n)
    (hC_ub : countPred C n + 3 ≤ countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n) :
    7 ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 C :=
  d5_noncoset4_odd_subset_full_cut_ge_seven n s0 s1 s2 s3 s4 C
    hdist hlt hnoncoset4 hC_d5 hC_odd (by omega) hC_ub

/-! ## Section 3 (Halka B): Graph-Level Exit Double-Counting, `|D_4| ∈ {5, 6, 8}` Finite Kneser Windows, and Master Closure Bindings -/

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

theorem mod4_2_m3_of_odd_five_subset
    (k : Nat) (T T' : List Nat)
    (hsub : ∀ t ∈ T', t ∈ T)
    (hw5 : HasFourRegularWitness (2 * k + 1) T') :
    HasFourRegularWitness (4 * k + 2) (T.map (fun t => 2 * t)) := by
  have hw6 : HasFourRegularWitness (2 * k + 1) T :=
    HasFourRegularWitness_mono (2 * k + 1) T' T hsub hw5
  have hw_ev := even_dilation_even_coset_lift (2 * k + 1) T hw6
  rwa [show 2 * (2 * k + 1) = 4 * k + 2 by omega] at hw_ev

theorem d4_add_d5_eq_n (n : Nat) (S : List Nat) :
    countPred (isDeg4Vertex n S) n + countPred (isDeg5Vertex n S) n = n := by
  have hsp := countPred_split (fun _ => True) (fun u => ((2 * u) % n) ∈ S) n
  have c4 : countPred (fun u => True ∧ ((2 * u) % n) ∈ S) n = countPred (isDeg4Vertex n S) n := by
    apply countPred_congr; intro u hu; simp [isDeg4Vertex, hu]
  have c5 : countPred (fun u => True ∧ ¬ (((2 * u) % n) ∈ S)) n = countPred (isDeg5Vertex n S) n := by
    apply countPred_congr; intro u hu; simp [isDeg5Vertex, hu]
  rw [countPred_all_true, c4, c5] at hsp
  omega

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

private theorem countPred_five (a0 a1 a2 a3 a4 m : Nat)
    (h0 : a0 < m) (h1 : a1 < m) (h2 : a2 < m) (h3 : a3 < m) (h4 : a4 < m)
    (hd : distinct5 a0 a1 a2 a3 a4) :
    countPred (fun x => x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4) m = 5 := by
  rcases hd with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  let P3 : Nat → Prop := fun x => x = a0 ∨ x = a1 ∨ x = a2
  let P2 : Nat → Prop := fun x => x = a3 ∨ x = a4
  have hc : countPred (fun x => x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4) m =
      countPred (fun x => P3 x ∨ P2 x) m := by
    apply countPred_congr; intro x _; dsimp [P3, P2]; constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rw [hc, countPred_disjoint_or P3 P2 m (by
    intro x _ h3p h2p; dsimp [P3, P2] at h3p h2p
    rcases h3p with rfl | rfl | rfl <;> rcases h2p with heq | heq <;> omega)]
  rw [countPred_triple a0 a1 a2 m h0 h1 h2 d01 d02 d12, countPred_pair a3 a4 m h3 h4 d34]

theorem odd_order_five_generators_d4_card_eq_five
    (m s0 s1 s2 s3 s4 : Nat) (hm_odd : m % 2 = 1)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 m s0 s1 s2 s3 s4) :
    countPred (isDeg4Vertex m [s0, s1, s2, s3, s4]) m = 5 := by
  rcases hlt with ⟨l0, l1, l2, l3, l4⟩
  rcases hdist with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  let h0 := halfOdd m s0
  let h1 := halfOdd m s1
  let h2 := halfOdd m s2
  let h3 := halfOdd m s3
  let h4 := halfOdd m s4
  have hl0 := halfOdd_lt m s0 hm_odd l0
  have hl1 := halfOdd_lt m s1 hm_odd l1
  have hl2 := halfOdd_lt m s2 hm_odd l2
  have hl3 := halfOdd_lt m s3 hm_odd l3
  have hl4 := halfOdd_lt m s4 hm_odd l4
  have hinj : ∀ a b, a < m → b < m → halfOdd m a = halfOdd m b → a = b := by
    intro a b ha hb heq
    have e1 := (two_mul_mod_odd_eq_iff m a (halfOdd m a) hm_odd ha (halfOdd_lt m a hm_odd ha)).mpr rfl
    have e2 := (two_mul_mod_odd_eq_iff m b (halfOdd m a) hm_odd hb (halfOdd_lt m a hm_odd ha)).mpr heq
    exact e1.symm.trans e2
  have hd_h : distinct5 h0 h1 h2 h3 h4 := ⟨
    fun h => d01 (hinj s0 s1 l0 l1 h), fun h => d02 (hinj s0 s2 l0 l2 h),
    fun h => d03 (hinj s0 s3 l0 l3 h), fun h => d04 (hinj s0 s4 l0 l4 h),
    fun h => d12 (hinj s1 s2 l1 l2 h), fun h => d13 (hinj s1 s3 l1 l3 h),
    fun h => d14 (hinj s1 s4 l1 l4 h), fun h => d23 (hinj s2 s3 l2 l3 h),
    fun h => d24 (hinj s2 s4 l2 l4 h), fun h => d34 (hinj s3 s4 l3 l4 h)⟩
  have hcongr : countPred (isDeg4Vertex m [s0, s1, s2, s3, s4]) m =
      countPred (fun u => u = h0 ∨ u = h1 ∨ u = h2 ∨ u = h3 ∨ u = h4) m := by
    apply countPred_congr; intro u hu; unfold isDeg4Vertex; simp [hu]
    rw [two_mul_mod_odd_eq_iff m s0 u hm_odd l0 hu,
        two_mul_mod_odd_eq_iff m s1 u hm_odd l1 hu,
        two_mul_mod_odd_eq_iff m s2 u hm_odd l2 hu,
        two_mul_mod_odd_eq_iff m s3 u hm_odd l3 hu,
        two_mul_mod_odd_eq_iff m s4 u hm_odd l4 hu]
  rw [hcongr]
  exact countPred_five h0 h1 h2 h3 h4 m hl0 hl1 hl2 hl3 hl4 hd_h

private theorem two_mul_mod_two_mul_eq_iff (M s u : Nat) (_hM : 1 ≤ M) (hs : s < 2 * M) (hu : u < 2 * M) :
    (2 * u) % (2 * M) = s ↔ (s % 2 = 0 ∧ (u = s / 2 ∨ u = s / 2 + M)) := by
  by_cases hlt : u < M
  · have hm : (2 * u) % (2 * M) = 2 * u := Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega
  · have hm : (2 * u) % (2 * M) = 2 * u - 2 * M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm]; omega

theorem even_order_three_evens_two_odds_d4_card_eq_six
    (M e0 e1 e2 o0 o1 : Nat) (hM : 1 ≤ M)
    (hdist : distinct5 e0 e1 e2 o0 o1)
    (hlt : allLt5 (2 * M) e0 e1 e2 o0 o1)
    (he : e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0)
    (ho : o0 % 2 = 1 ∧ o1 % 2 = 1) :
    countPred (isDeg4Vertex (2 * M) [e0, e1, e2, o0, o1]) (2 * M) = 6 := by
  rcases hlt with ⟨le0, le1, le2, lo0, lo1⟩
  rcases hdist with ⟨de01, de02, _, _, de12, _, _, _, _, _⟩
  let P_a : Nat → Prop := fun u => u = e0 / 2 ∨ u = e0 / 2 + M
  let P_b : Nat → Prop := fun u => u = e1 / 2 ∨ u = e1 / 2 + M
  let P_c : Nat → Prop := fun u => u = e2 / 2 ∨ u = e2 / 2 + M
  have hc : countPred (isDeg4Vertex (2 * M) [e0, e1, e2, o0, o1]) (2 * M) =
      countPred (fun u => P_a u ∨ (P_b u ∨ P_c u)) (2 * M) := by
    apply countPred_congr; intro u hu; unfold isDeg4Vertex; simp [hu]
    rw [two_mul_mod_two_mul_eq_iff M e0 u hM le0 hu,
        two_mul_mod_two_mul_eq_iff M e1 u hM le1 hu,
        two_mul_mod_two_mul_eq_iff M e2 u hM le2 hu,
        two_mul_mod_two_mul_eq_iff M o0 u hM lo0 hu,
        two_mul_mod_two_mul_eq_iff M o1 u hM lo1 hu]
    dsimp [P_a, P_b, P_c]
    simp [he.1, he.2.1, he.2.2, ho.1, ho.2, or_assoc]
  rw [hc]
  have hd1 := countPred_disjoint_or P_a (fun u => P_b u ∨ P_c u) (2 * M) (by
    intro u _ ha hbc; dsimp [P_a, P_b, P_c] at ha hbc; omega)
  have hd2 := countPred_disjoint_or P_b P_c (2 * M) (by
    intro u _ hb hcp; dsimp [P_b, P_c] at hb hcp; omega)
  rw [hd1, hd2,
      countPred_pair (e0 / 2) (e0 / 2 + M) (2 * M) (by omega) (by omega) (by omega),
      countPred_pair (e1 / 2) (e1 / 2 + M) (2 * M) (by omega) (by omega) (by omega),
      countPred_pair (e2 / 2) (e2 / 2 + M) (2 * M) (by omega) (by omega) (by omega)]

theorem even_order_four_evens_one_odd_d4_card_eq_eight
    (M e0 e1 e2 e3 o0 : Nat) (hM : 1 ≤ M)
    (hdist : distinct5 e0 e1 e2 e3 o0)
    (hlt : allLt5 (2 * M) e0 e1 e2 e3 o0)
    (he : e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0)
    (ho : o0 % 2 = 1) :
    countPred (isDeg4Vertex (2 * M) [e0, e1, e2, e3, o0]) (2 * M) = 8 := by
  rcases hlt with ⟨le0, le1, le2, le3, lo0⟩
  rcases hdist with ⟨de01, de02, de03, _, de12, de13, _, de23, _, _⟩
  let P_a : Nat → Prop := fun u => u = e0 / 2 ∨ u = e0 / 2 + M
  let P_b : Nat → Prop := fun u => u = e1 / 2 ∨ u = e1 / 2 + M
  let P_c : Nat → Prop := fun u => u = e2 / 2 ∨ u = e2 / 2 + M
  let P_d : Nat → Prop := fun u => u = e3 / 2 ∨ u = e3 / 2 + M
  have hc : countPred (isDeg4Vertex (2 * M) [e0, e1, e2, e3, o0]) (2 * M) =
      countPred (fun u => (P_a u ∨ P_b u) ∨ (P_c u ∨ P_d u)) (2 * M) := by
    apply countPred_congr; intro u hu; unfold isDeg4Vertex; simp [hu]
    rw [two_mul_mod_two_mul_eq_iff M e0 u hM le0 hu,
        two_mul_mod_two_mul_eq_iff M e1 u hM le1 hu,
        two_mul_mod_two_mul_eq_iff M e2 u hM le2 hu,
        two_mul_mod_two_mul_eq_iff M e3 u hM le3 hu,
        two_mul_mod_two_mul_eq_iff M o0 u hM lo0 hu]
    dsimp [P_a, P_b, P_c, P_d]
    simp [he.1, he.2.1, he.2.2.1, he.2.2.2, ho, or_assoc]
  rw [hc]
  have hd1 := countPred_disjoint_or (fun u => P_a u ∨ P_b u) (fun u => P_c u ∨ P_d u) (2 * M) (by
    intro u _ hab hcd; dsimp [P_a, P_b, P_c, P_d] at hab hcd; omega)
  have hd2 := countPred_disjoint_or P_a P_b (2 * M) (by
    intro u _ ha hb; dsimp [P_a, P_b] at ha hb; omega)
  have hd3 := countPred_disjoint_or P_c P_d (2 * M) (by
    intro u _ hcp hdp; dsimp [P_c, P_d] at hcp hdp; omega)
  rw [hd1, hd2, hd3,
      countPred_pair (e0 / 2) (e0 / 2 + M) (2 * M) (by omega) (by omega) (by omega),
      countPred_pair (e1 / 2) (e1 / 2 + M) (2 * M) (by omega) (by omega) (by omega),
      countPred_pair (e2 / 2) (e2 / 2 + M) (2 * M) (by omega) (by omega) (by omega),
      countPred_pair (e3 / 2) (e3 / 2 + M) (2 * M) (by omega) (by omega) (by omega)]

theorem d5_card_always_even
    (n s0 s1 s2 s3 s4 : Nat) (hn : 0 < n)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4) :
    countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n % 2 = 0 := by
  by_cases hev : n % 2 = 0
  · let M := n / 2
    have hn_2M : n = 2 * M := by omega
    have hM_pos : 1 ≤ M := by omega
    let f : Nat → Nat := fun u => (u + M) % n
    apply involution_even_count n (isDeg5Vertex n [s0, s1, s2, s3, s4]) f
    · exact fun x hx => hx.1
    · intro x ⟨hx_lt, hnot⟩
      refine ⟨Nat.mod_lt _ hn, ?_⟩
      dsimp [f]
      have h2f : (2 * ((x + M) % n)) % n = (2 * x) % n := by
        rw [Nat.mul_mod 2 ((x + M) % n), Nat.mod_mod, ← Nat.mul_mod]
        have hmul : 2 * (x + M) = 2 * x + n := by omega
        rw [hmul, Nat.add_mod_right]
      rwa [h2f]
    · intro x ⟨hx_lt, _⟩
      dsimp [f]
      by_cases hlt_M : x + M < n
      · rw [Nat.mod_eq_of_lt hlt_M]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · intro x ⟨hx_lt, _⟩
      dsimp [f]
      rw [Nat.add_mod ((x + M) % n), Nat.mod_mod, ← Nat.add_mod]
      have h2M : x + M + M = x + n := by omega
      rw [h2M, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
  · have hodd : n % 2 = 1 := by omega
    have hd4 := odd_order_five_generators_d4_card_eq_five n s0 s1 s2 s3 s4 hodd hdist hlt
    have hsum := d4_add_d5_eq_n n [s0, s1, s2, s3, s4]
    omega

theorem d5_tutte_violation_gap_ge_two
    (n s0 s1 s2 s3 s4 : Nat) (U : Nat → Prop) (hn : 0 < n)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hU_d5 : ∀ u, U u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hviol : countPred U n < oddCompCount n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4])) :
    countPred U n + 2 ≤ oddCompCount n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4]) := by
  let S := [s0, s1, s2, s3, s4]
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  have hev := d5_card_always_even n s0 s1 s2 s3 s4 hn hdist hlt
  have hsp := countPred_split (isDeg5Vertex n S) U n
  have hU_eq : countPred (fun z => isDeg5Vertex n S z ∧ U z) n = countPred U n := by
    apply countPred_congr; intro x _; constructor
    · exact fun h => h.2
    · exact fun h => ⟨hU_d5 x h, h⟩
  have hpar := card_mod2_eq_oddCompCount_mod2 n V_rem (gd5Adj n S)
    (fun x hx => hx.1.1) (gd5Adj_symm n S)
  change countPred U n < oddCompCount n V_rem (gd5Adj n S) at hviol
  change countPred U n + 2 ≤ oddCompCount n V_rem (gd5Adj n S)
  dsimp only [S, V_rem] at hsp hU_eq hpar hviol ⊢
  omega

private theorem min_rep_disjoint_reach {n : Nat} {V_rem : Nat → Prop} {E : Nat → Nat → Prop}
    (hE_symm : ∀ a b, E a b → E b a)
    {r1 r2 x : Nat}
    (hr1 : isOddCompMinRep n V_rem E r1)
    (hr2 : isOddCompMinRep n V_rem E r2)
    (hne : r1 ≠ r2)
    (h1 : GraphReach V_rem E r1 x)
    (h2 : GraphReach V_rem E r2 x) : False := by
  have h12 : GraphReach V_rem E r1 r2 := graphReach_trans h1 (graphReach_symm hE_symm h2)
  have h21 : GraphReach V_rem E r2 r1 := graphReach_symm hE_symm h12
  by_cases hlt : r1 < r2
  · exact hr2.2.1 r1 hlt h21
  · exact hr1.2.1 r2 (by omega) h12

theorem d5_barrier_nonsingleton_odd_comp_cut_ge_seven
    (n s0 s1 s2 s3 s4 u0 : Nat) (U : Nat → Prop) (hn : 0 < n)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4])
    (hU_d5 : ∀ u, U u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hU_pos : 1 ≤ countPred U n)
    (hviol : countPred U n < oddCompCount n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4]))
    (hrep : isOddCompMinRep n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4]) u0)
    (hns : 3 ≤ countPred (GraphReach
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4]) u0) n) :
    let V_rem := fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z
    let C := GraphReach V_rem (gd5Adj n [s0, s1, s2, s3, s4]) u0
    countPred C n + 3 ≤ countPred (isDeg5Vertex n [s0, s1, s2, s3, s4]) n ∧
    7 ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 C := by
  dsimp only
  let S := [s0, s1, s2, s3, s4]
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  let C := GraphReach V_rem (gd5Adj n S) u0
  have hgap := d5_tutte_violation_gap_ge_two n s0 s1 s2 s3 s4 U hn hdist hlt hU_d5 hviol
  change countPred U n + 2 ≤ oddCompCount n V_rem (gd5Adj n S) at hgap
  have hq_ge3 : 3 ≤ countPred (isOddCompMinRep n V_rem (gd5Adj n S)) n := by
    unfold oddCompCount at hgap; omega
  rcases (countPred_pos_iff U n).mp (by omega) with ⟨zu, hzu_lt, hUzu⟩
  have hu0_lt : u0 < n := hrep.1.1.1
  have hd1 := countPred_drop_one (isOddCompMinRep n V_rem (gd5Adj n S)) u0 n hu0_lt hrep
  rcases (countPred_pos_iff (fun x => isOddCompMinRep n V_rem (gd5Adj n S) x ∧ x ≠ u0) n).mp (by omega) with
    ⟨r1, hr1_lt, hr1_rep, hr1_ne0⟩
  have hd2 := countPred_drop_one (fun x => isOddCompMinRep n V_rem (gd5Adj n S) x ∧ x ≠ u0) r1 n hr1_lt ⟨hr1_rep, hr1_ne0⟩
  rcases (countPred_pos_iff (fun x => (isOddCompMinRep n V_rem (gd5Adj n S) x ∧ x ≠ u0) ∧ x ≠ r1) n).mp (by omega) with
    ⟨r2, hr2_lt, ⟨hr2_rep, hr2_ne0⟩, hr2_ne1⟩
  let T3 : Nat → Prop := fun x => x = zu ∨ x = r1 ∨ x = r2
  have hzu_n1 : zu ≠ r1 := fun h => hr1_rep.1.2 (h ▸ hUzu)
  have hzu_n2 : zu ≠ r2 := fun h => hr2_rep.1.2 (h ▸ hUzu)
  have hT3_card : countPred T3 n = 3 :=
    countPred_triple zu r1 r2 n hzu_lt hr1_lt hr2_lt hzu_n1 hzu_n2 hr2_ne1.symm
  have hdisj_CT : ∀ x < n, C x → ¬ T3 x := by
    intro x _ hCx hTx
    rcases hTx with rfl | rfl | rfl
    · exact (graphReach_right hCx).2 hUzu
    · exact min_rep_disjoint_reach (gd5Adj_symm n S) hrep hr1_rep hr1_ne0.symm hCx (GraphReach.refl hr1_rep.1)
    · exact min_rep_disjoint_reach (gd5Adj_symm n S) hrep hr2_rep hr2_ne0.symm hCx (GraphReach.refl hr2_rep.1)
  have hCT_le : countPred (fun x => C x ∨ T3 x) n ≤ countPred (isDeg5Vertex n S) n := by
    apply countPred_le_of_imp
    intro x _ hCT
    rcases hCT with hCx | (hx | hx | hx)
    · exact (graphReach_right hCx).1
    · rw [hx]; exact hU_d5 zu hUzu
    · rw [hx]; exact hr1_rep.1.1
    · rw [hx]; exact hr2_rep.1.1
  rw [countPred_disjoint_or C T3 n hdisj_CT, hT3_card] at hCT_le
  have hcut7 := d5_noncoset4_odd_subset_full_cut_ge_seven n s0 s1 s2 s3 s4 C
    hdist hlt hnoncoset4 (fun u hu => (graphReach_right hu).1) hrep.2.2 hns hCT_le
  dsimp only [S, V_rem, C] at hCT_le hcut7
  exact ⟨hCT_le, hcut7⟩

def isSingletonOddRep (n : Nat) (S : List Nat) (U : Nat → Prop) (rep : Nat) : Prop :=
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  isOddCompMinRep n V_rem (gd5Adj n S) rep ∧
  countPred (GraphReach V_rem (gd5Adj n S) rep) n = 1

def isNonSingletonOddRep (n : Nat) (S : List Nat) (U : Nat → Prop) (rep : Nat) : Prop :=
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  isOddCompMinRep n V_rem (gd5Adj n S) rep ∧
  3 ≤ countPred (GraphReach V_rem (gd5Adj n S) rep) n

def d5SingletonOddUnion (n : Nat) (S : List Nat) (U : Nat → Prop) (x : Nat) : Prop :=
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  ∃ rep, isSingletonOddRep n S U rep ∧ GraphReach V_rem (gd5Adj n S) rep x

def d5NonSingletonOddUnion (n : Nat) (S : List Nat) (U : Nat → Prop) (x : Nat) : Prop :=
  let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
  ∃ rep, isNonSingletonOddRep n S U rep ∧ GraphReach V_rem (gd5Adj n S) rep x

private theorem odd_comp_card_one_or_ge_three (n : Nat) (S : List Nat) (U : Nat → Prop) (rep : Nat)
    (hrep : isOddCompMinRep n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) rep) :
    countPred (GraphReach (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) rep) n = 1 ∨
    3 ≤ countPred (GraphReach (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) rep) n := by
  have hpos : 0 < countPred (GraphReach (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) rep) n :=
    (countPred_pos_iff _ n).mpr ⟨rep, hrep.1.1.1, GraphReach.refl hrep.1⟩
  have hodd := hrep.2.2
  omega

private theorem singleton_odd_reach_eq_self (n : Nat) (S : List Nat) (U : Nat → Prop) (rep x : Nat)
    (hsing : isSingletonOddRep n S U rep)
    (hreach : GraphReach (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) rep x) :
    x = rep := by
  rcases unique_elem_of_countPred_eq_one _ n hsing.2 with ⟨x0, _, hx0_r, hx0_uniq⟩
  have h1 := hx0_uniq rep hsing.1.1.1.1 (GraphReach.refl hsing.1.1)
  have h2 := hx0_uniq x (graphReach_right hreach).1.1 hreach
  exact h2.trans h1.symm

private theorem countPred_succ_le (P : Nat → Prop) (k : Nat) :
    countPred P (k + 1) ≤ countPred P k + 1 := by
  simp only [countPred]; split <;> omega

private theorem countPred_succ_true (P : Nat → Prop) (k : Nat) (h : P k) :
    countPred P (k + 1) = countPred P k + 1 := by
  simp only [countPred]; split
  · rfl
  · rename_i hnot; exact False.elim (hnot h)

private theorem countPred_succ_false (P : Nat → Prop) (k : Nat) (h : ¬ P k) :
    countPred P (k + 1) = countPred P k := by
  simp only [countPred]; split
  · rename_i hp; exact False.elim (h hp)
  · omega

private theorem d4_five_gen_nonloop_sum_le_four
    (n s0 s1 s2 s3 s4 m : Nat) :
    countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s0) m +
      countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s1) m +
      countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s2) m +
      countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s3) m +
      countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s4) m ≤
    4 * countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) m := by
  induction m with
  | zero => simp [countPred]
  | succ k ih =>
      have b0 := countPred_succ_le (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s0) k
      have b1 := countPred_succ_le (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s1) k
      have b2 := countPred_succ_le (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s2) k
      have b3 := countPred_succ_le (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s3) k
      have b4 := countPred_succ_le (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s4) k
      by_cases hk4 : isDeg4Vertex n [s0, s1, s2, s3, s4] k
      · have hk4_t := countPred_succ_true (isDeg4Vertex n [s0, s1, s2, s3, s4]) k hk4
        have hmem := hk4.2
        simp at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4
        · have z0 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s0) k (fun h => h.2 h0)
          omega
        · have z1 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s1) k (fun h => h.2 h1)
          omega
        · have z2 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s2) k (fun h => h.2 h2)
          omega
        · have z3 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s3) k (fun h => h.2 h3)
          omega
        · have z4 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s4) k (fun h => h.2 h4)
          omega
      · have hk4_f := countPred_succ_false (isDeg4Vertex n [s0, s1, s2, s3, s4]) k hk4
        have z0 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s0) k (fun h => hk4 h.1)
        have z1 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s1) k (fun h => hk4 h.1)
        have z2 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s2) k (fun h => hk4 h.1)
        have z3 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s3) k (fun h => hk4 h.1)
        have z4 := countPred_succ_false (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s4) k (fun h => hk4 h.1)
        omega

private theorem d5_barrier_odd_comp_and_union_split
    (n : Nat) (S : List Nat) (U : Nat → Prop) :
    oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) =
      countPred (isSingletonOddRep n S U) n + countPred (isNonSingletonOddRep n S U) n ∧
    countPred (d5OddCompUnion n S U) n =
      countPred (isSingletonOddRep n S U) n + countPred (d5NonSingletonOddUnion n S U) n := by
  constructor
  · unfold oddCompCount
    have hcongr : countPred (isOddCompMinRep n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S)) n =
        countPred (fun r => isSingletonOddRep n S U r ∨ isNonSingletonOddRep n S U r) n := by
      apply countPred_congr; intro r _; constructor
      · intro hr
        rcases odd_comp_card_one_or_ge_three n S U r hr with h1 | h3
        · exact Or.inl ⟨hr, h1⟩
        · exact Or.inr ⟨hr, h3⟩
      · rintro (h | h) <;> exact h.1
    rw [hcongr, countPred_disjoint_or (isSingletonOddRep n S U) (isNonSingletonOddRep n S U) n
      (fun r _ hs hns => by have h1 := hs.2; have h3 := hns.2; omega)]
  · have hc1 : countPred (d5OddCompUnion n S U) n =
        countPred (fun x => d5SingletonOddUnion n S U x ∨ d5NonSingletonOddUnion n S U x) n := by
      apply countPred_congr; intro x _; constructor
      · rintro ⟨rep, hrep, hrx⟩
        rcases odd_comp_card_one_or_ge_three n S U rep hrep with h1 | h3
        · exact Or.inl ⟨rep, ⟨hrep, h1⟩, hrx⟩
        · exact Or.inr ⟨rep, ⟨hrep, h3⟩, hrx⟩
      · rintro (⟨rep, h, hrx⟩ | ⟨rep, h, hrx⟩) <;> exact ⟨rep, h.1, hrx⟩
    have hdisj_W : ∀ x < n, d5SingletonOddUnion n S U x → ¬ d5NonSingletonOddUnion n S U x := by
      rintro x _ ⟨r1, hs1, hr1x⟩ ⟨r2, hn2, hr2x⟩
      by_cases heq : r1 = r2
      · subst heq; have h1 := hs1.2; have h3 := hn2.2; omega
      · exact min_rep_disjoint_reach (gd5Adj_symm n S) hs1.1 hn2.1 heq hr1x hr2x
    have hc_sing : countPred (d5SingletonOddUnion n S U) n = countPred (isSingletonOddRep n S U) n := by
      apply countPred_congr; intro x _; constructor
      · rintro ⟨rep, hsing, hrx⟩
        have hxr := singleton_odd_reach_eq_self n S U rep x hsing hrx
        exact hxr ▸ hsing
      · intro hsing; exact ⟨x, hsing, GraphReach.refl hsing.1.1⟩
    rw [hc1, countPred_disjoint_or _ _ n hdisj_W, hc_sing]

private theorem d5_barrier_noncoset4_cut_lower_bound
    (n s0 s1 s2 s3 s4 : Nat) (U : Nat → Prop) (hn : 0 < n)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4])
    (hU_d5 : ∀ u, U u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hU_pos : 1 ≤ countPred U n)
    (hviol : countPred U n < oddCompCount n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4])) :
    5 * countPred (isSingletonOddRep n [s0, s1, s2, s3, s4] U) n +
      7 * countPred (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) n ≤
      fullCayleyCut5 n s0 s1 s2 s3 s4 (d5OddCompUnion n [s0, s1, s2, s3, s4] U) := by
  have hS_lt : ∀ s ∈ [s0, s1, s2, s3, s4], s < n := by
    intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hlt.1
    · exact hlt.2.1
    · exact hlt.2.2.1
    · exact hlt.2.2.2.1
    · exact hlt.2.2.2.2
  let W_upto (m x : Nat) : Prop :=
    ∃ rep < m,
      isOddCompMinRep n (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep ∧
      GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep x
  have exit_comp_iff_wall : ∀ (s : Nat), s ∈ [s0, s1, s2, s3, s4] →
      ∀ rep, isOddCompMinRep n (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep →
      ∀ u < n,
        (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep u ∧
          ¬ GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep (modMate n s u)) ↔
        (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep u ∧
          ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) := by
    intro s hs_mem rep hrep u hu_lt; constructor
    · rintro ⟨hru, hnot_c⟩
      refine ⟨hru, ?_⟩
      rintro ⟨rep2, _, hr2v⟩
      have hv_rem := graphReach_right hr2v
      have hu_rem := graphReach_right hru
      have hs_lt := hS_lt s hs_mem
      have hedge : gd5Adj n [s0, s1, s2, s3, s4] u (modMate n s u) :=
        ⟨hu_rem.1, hv_rem.1, hu_lt, hv_rem.1.1,
         (modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] s u hs_mem hs_lt hu_rem.1).symm,
         by rw [modMate_sum n s u hu_lt hs_lt]; exact hs_mem⟩
      exact hnot_c (GraphReach.step hru hv_rem hedge)
    · rintro ⟨hru, hnot_w⟩
      exact ⟨hru, fun hrc => hnot_w ⟨rep, hrep, hrc⟩⟩
  have hlb_step : ∀ m ≤ n,
      5 * countPred (isSingletonOddRep n [s0, s1, s2, s3, s4] U) m +
      7 * countPred (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) m ≤
        countPred (fun u => W_upto m u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s0 u)) n +
        countPred (fun u => W_upto m u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s1 u)) n +
        countPred (fun u => W_upto m u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s2 u)) n +
        countPred (fun u => W_upto m u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s3 u)) n +
        countPred (fun u => W_upto m u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s4 u)) n := by
    intro m
    induction m with
    | zero =>
        intro _; simp [countPred]
    | succ k ih =>
        intro hkn
        have ih' := ih (by omega)
        by_cases hk_rep : isOddCompMinRep n (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k
        · have hgen_split : ∀ s ∈ [s0, s1, s2, s3, s4],
              countPred (fun u => W_upto (k + 1) u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n =
              countPred (fun u => W_upto k u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n +
              genExitCount n s (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k) := by
            intro s hs_mem
            have hc_eq : countPred (fun u => W_upto (k + 1) u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n =
                countPred (fun u =>
                  (W_upto k u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) ∨
                  (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k u ∧
                    ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u))) n := by
              apply countPred_congr; intro u _; constructor
              · rintro ⟨⟨rep, hrep_lt, hrep_ok, hru⟩, hnw⟩
                by_cases hrk : rep = k
                · subst hrk; exact Or.inr ⟨hru, hnw⟩
                · exact Or.inl ⟨⟨rep, by omega, hrep_ok, hru⟩, hnw⟩
              · rintro (⟨⟨rep, hrep_lt, hrep_ok, hru⟩, hnw⟩ | ⟨hku, hnw⟩)
                · exact ⟨⟨rep, by omega, hrep_ok, hru⟩, hnw⟩
                · exact ⟨⟨k, by omega, hk_rep, hku⟩, hnw⟩
            have hdisj_k : ∀ u < n,
                (W_upto k u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) →
                ¬ (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k u ∧
                  ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) := by
              rintro u _ ⟨⟨rep, hrep_lt, hrep_ok, hru⟩, _⟩ ⟨hku, _⟩
              exact min_rep_disjoint_reach (gd5Adj_symm n [s0, s1, s2, s3, s4]) hrep_ok hk_rep (by omega) hru hku
            have hCk_ex : countPred (fun u =>
                GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k u ∧
                  ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n =
                genExitCount n s (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k) := by
              unfold genExitCount
              apply countPred_congr; intro u hu_lt
              exact (exit_comp_iff_wall s hs_mem k hk_rep u hu_lt).symm
            rw [hc_eq, countPred_disjoint_or _ _ n hdisj_k, hCk_ex]
          rw [hgen_split s0 (by simp), hgen_split s1 (by simp), hgen_split s2 (by simp),
              hgen_split s3 (by simp), hgen_split s4 (by simp)]
          rcases odd_comp_card_one_or_ge_three n [s0, s1, s2, s3, s4] U k hk_rep with h1 | h3
          · have hs_t := countPred_succ_true (isSingletonOddRep n [s0, s1, s2, s3, s4] U) k ⟨hk_rep, h1⟩
            have hn_f := countPred_succ_false (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) k (fun h => by have h3 := h.2; omega)
            have hcut5 := (d5_odd_subset_full_cut_odd_and_ge_five n s0 s1 s2 s3 s4
              (GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) k) hlt
              (fun u hu => (graphReach_right hu).1) hk_rep.2.2).1
            unfold fullCayleyCut5 at hcut5
            rw [hs_t, hn_f]; omega
          · have hs_f := countPred_succ_false (isSingletonOddRep n [s0, s1, s2, s3, s4] U) k (fun h => by have h1 := h.2; omega)
            have hn_t := countPred_succ_true (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) k ⟨hk_rep, h3⟩
            have hcut7 := (d5_barrier_nonsingleton_odd_comp_cut_ge_seven n s0 s1 s2 s3 s4 k U hn
              hdist hlt hnoncoset4 hU_d5 hU_pos hviol hk_rep h3).2
            unfold fullCayleyCut5 at hcut7
            rw [hs_f, hn_t]; omega
        · have hs_f := countPred_succ_false (isSingletonOddRep n [s0, s1, s2, s3, s4] U) k (fun h => hk_rep h.1)
          have hn_f := countPred_succ_false (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) k (fun h => hk_rep h.1)
          have hsame : ∀ s, countPred (fun u => W_upto (k + 1) u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n =
              countPred (fun u => W_upto k u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n := by
            intro s; apply countPred_congr; intro u _; constructor
            · rintro ⟨⟨rep, hlt_r, hrep_ok, hru⟩, hnw⟩
              have hne_rk : rep ≠ k := fun h => hk_rep (h ▸ hrep_ok)
              exact ⟨⟨rep, by omega, hrep_ok, hru⟩, hnw⟩
            · rintro ⟨⟨rep, hlt_r, hrep_ok, hru⟩, hnw⟩
              exact ⟨⟨rep, by omega, hrep_ok, hru⟩, hnw⟩
          rw [hsame s0, hsame s1, hsame s2, hsame s3, hsame s4, hs_f, hn_f]
          exact ih'
  have hWn_eq : ∀ s, countPred (fun u => W_upto n u ∧ ¬ d5OddCompUnion n [s0, s1, s2, s3, s4] U (modMate n s u)) n =
      genExitCount n s (d5OddCompUnion n [s0, s1, s2, s3, s4] U) := by
    intro s; unfold genExitCount; apply countPred_congr; intro u _; constructor
    · rintro ⟨⟨rep, _, hrep, hru⟩, hnw⟩; exact ⟨⟨rep, hrep, hru⟩, hnw⟩
    · rintro ⟨⟨rep, hrep, hru⟩, hnw⟩; exact ⟨⟨rep, hrep.1.1.1, hrep, hru⟩, hnw⟩
  have h := hlb_step n (Nat.le_refl n)
  rw [hWn_eq s0, hWn_eq s1, hWn_eq s2, hWn_eq s3, hWn_eq s4] at h
  unfold fullCayleyCut5; exact h

private theorem d5_barrier_cut_upper_and_diffset_ns
    (n s0 s1 s2 s3 s4 : Nat) (U : Nat → Prop)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hU_d5 : ∀ u, U u → isDeg5Vertex n [s0, s1, s2, s3, s4] u) :
    fullCayleyCut5 n s0 s1 s2 s3 s4 (d5OddCompUnion n [s0, s1, s2, s3, s4] U) ≤
      5 * countPred U n + 4 * countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) n ∧
    countPred (isDiffSetElem n [s0, s1, s2, s3, s4] (d5OddCompUnion n [s0, s1, s2, s3, s4] U)) n ≤
      countPred (d5NonSingletonOddUnion n [s0, s1, s2, s3, s4] U) n +
      countPred U n + countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) n := by
  have hS_lt : ∀ s ∈ [s0, s1, s2, s3, s4], s < n := by
    intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hlt.1
    · exact hlt.2.1
    · exact hlt.2.2.1
    · exact hlt.2.2.2.1
    · exact hlt.2.2.2.2
  constructor
  · have hgen_ub : ∀ s ∈ [s0, s1, s2, s3, s4],
        genExitCount n s (d5OddCompUnion n [s0, s1, s2, s3, s4] U) ≤
          countPred U n + countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s) n := by
      intro s hs_mem
      have hs_lt := hS_lt s hs_mem
      let Qs (v : Nat) : Prop := U v ∨ (isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s)
      have hinj_le : genExitCount n s (d5OddCompUnion n [s0, s1, s2, s3, s4] U) ≤ countPred Qs n := by
        unfold genExitCount
        apply countPred_inj_le _ Qs n (modMate n s)
        · intro u hu_lt ⟨⟨rep, hrep, hru⟩, hnw⟩
          have hu_rem := graphReach_right hru
          have hv_lt := modMate_lt n s u hu_lt hs_lt
          refine ⟨hv_lt, ?_⟩
          by_cases hv4 : ((2 * modMate n s u) % n) ∈ [s0, s1, s2, s3, s4]
          · right
            refine ⟨⟨hv_lt, hv4⟩, ?_⟩
            intro h2v_eq
            have hfix := (modMate_eq_self_iff n s (modMate n s u) hv_lt hs_lt).mpr h2v_eq
            rw [modMate_invol n s u hu_lt hs_lt] at hfix
            exact modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] s u hs_mem hs_lt hu_rem.1 hfix.symm
          · left
            have hv5 : isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s u) := ⟨hv_lt, hv4⟩
            apply Classical.byContradiction; intro hnotU
            have hedge : gd5Adj n [s0, s1, s2, s3, s4] u (modMate n s u) :=
              ⟨hu_rem.1, hv5, hu_lt, hv_lt,
               (modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] s u hs_mem hs_lt hu_rem.1).symm,
               by rw [modMate_sum n s u hu_lt hs_lt]; exact hs_mem⟩
            exact hnw ⟨rep, hrep, GraphReach.step hru ⟨hv5, hnotU⟩ hedge⟩
        · intro x y hx hy _ _ heq
          have h1 := modMate_invol n s x hx hs_lt
          have h2 := modMate_invol n s y hy hs_lt
          rw [← h1, heq, h2]
      have hdisj_Qs : countPred Qs n =
          countPred U n + countPred (fun v => isDeg4Vertex n [s0, s1, s2, s3, s4] v ∧ (2 * v) % n ≠ s) n := by
        apply countPred_disjoint_or
        intro v _ hUv ⟨hv4, _⟩
        exact (hU_d5 v hUv).2 hv4.2
      omega
    have u0_ub := hgen_ub s0 (by simp)
    have u1_ub := hgen_ub s1 (by simp)
    have u2_ub := hgen_ub s2 (by simp)
    have u3_ub := hgen_ub s3 (by simp)
    have u4_ub := hgen_ub s4 (by simp)
    have hd4_sum := d4_five_gen_nonloop_sum_le_four n s0 s1 s2 s3 s4 n
    unfold fullCayleyCut5; omega
  · have hle : countPred (isDiffSetElem n [s0, s1, s2, s3, s4] (d5OddCompUnion n [s0, s1, s2, s3, s4] U)) n ≤
        countPred (fun v => d5NonSingletonOddUnion n [s0, s1, s2, s3, s4] U v ∨
          (U v ∨ isDeg4Vertex n [s0, s1, s2, s3, s4] v)) n := by
      apply countPred_le_of_imp
      intro v hv_lt ⟨_, s, hs_mem, x, ⟨rep, hrep, hrx⟩, hv_eq⟩
      subst hv_eq
      have hx_rem := graphReach_right hrx
      have hs_lt := hS_lt s hs_mem
      by_cases hv4 : ((2 * modMate n s x) % n) ∈ [s0, s1, s2, s3, s4]
      · exact Or.inr (Or.inr ⟨hv_lt, hv4⟩)
      · have hv5 : isDeg5Vertex n [s0, s1, s2, s3, s4] (modMate n s x) := ⟨hv_lt, hv4⟩
        by_cases hvU : U (modMate n s x)
        · exact Or.inr (Or.inl hvU)
        · left
          have hne_vx : modMate n s x ≠ x := modMate_ne_self_of_deg5 n [s0, s1, s2, s3, s4] s x hs_mem hs_lt hx_rem.1
          have hedge : gd5Adj n [s0, s1, s2, s3, s4] x (modMate n s x) :=
            ⟨hx_rem.1, hv5, hx_rem.1.1, hv5.1, hne_vx.symm,
             by rw [modMate_sum n s x hx_rem.1.1 hs_lt]; exact hs_mem⟩
          have hrv : GraphReach (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z) (gd5Adj n [s0, s1, s2, s3, s4]) rep (modMate n s x) :=
            GraphReach.step hrx ⟨hv5, hvU⟩ hedge
          rcases odd_comp_card_one_or_ge_three n [s0, s1, s2, s3, s4] U rep hrep with h1 | h3
          · exfalso
            have hx_rep := singleton_odd_reach_eq_self n [s0, s1, s2, s3, s4] U rep x ⟨hrep, h1⟩ hrx
            have hv_rep := singleton_odd_reach_eq_self n [s0, s1, s2, s3, s4] U rep (modMate n s x) ⟨hrep, h1⟩ hrv
            exact hne_vx (hv_rep.trans hx_rep.symm)
          · exact ⟨rep, ⟨hrep, h3⟩, hrv⟩
    have hd_1 := countPred_disjoint_or (d5NonSingletonOddUnion n [s0, s1, s2, s3, s4] U)
      (fun v => U v ∨ isDeg4Vertex n [s0, s1, s2, s3, s4] v) n (by
        rintro z _ ⟨_, _, hrz⟩ (hzU | hz4)
        · exact (graphReach_right hrz).2 hzU
        · exact (graphReach_right hrz).1.2 hz4.2)
    have hd_2 := countPred_disjoint_or U (isDeg4Vertex n [s0, s1, s2, s3, s4]) n (by
      intro z _ hzU hz4; exact (hU_d5 z hzU).2 hz4.2)
    omega

/-- Graph-Level Double-Counting & `|U|`-Free Sumset Upper Bound Theorem (Halka B Core):
Directly on `G[D_5] - U` (`1 ≤ |U| < q(U)`, `¬ HasCosetFourDivisorGe3`), proves:
1. `oddCompCount = s_sing + r_ns` and `|W_all| = s_sing + |W_ns|`,
2. `5 * s_sing + 7 * r_ns ≤ fullCayleyCut5 ... W_all ≤ 5 * |U| + 4 * |D_4|`,
3. `2 * r_ns + 10 ≤ 4 * |D_4|`, and
4. `|S - W_all| ≤ |W_all| + r_ns + |D_4| - 2 ≤ |W_all| + 3 * |D_4| - 7`. -/
theorem d5_barrier_noncoset4_graph_double_count_and_diffset_bound
    (n s0 s1 s2 s3 s4 : Nat) (U : Nat → Prop) (hn : 0 < n)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 n s0 s1 s2 s3 s4)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 n [s0, s1, s2, s3, s4])
    (hU_d5 : ∀ u, U u → isDeg5Vertex n [s0, s1, s2, s3, s4] u)
    (hU_pos : 1 ≤ countPred U n)
    (hviol : countPred U n < oddCompCount n
      (fun z => isDeg5Vertex n [s0, s1, s2, s3, s4] z ∧ ¬ U z)
      (gd5Adj n [s0, s1, s2, s3, s4])) :
    let S := [s0, s1, s2, s3, s4]
    let V_rem := fun z => isDeg5Vertex n S z ∧ ¬ U z
    let s_sing := countPred (isSingletonOddRep n S U) n
    let r_ns := countPred (isNonSingletonOddRep n S U) n
    let W_all := d5OddCompUnion n S U
    let W_ns := d5NonSingletonOddUnion n S U
    let d4_card := countPred (isDeg4Vertex n S) n
    oddCompCount n V_rem (gd5Adj n S) = s_sing + r_ns ∧
    countPred W_all n = s_sing + countPred W_ns n ∧
    5 * s_sing + 7 * r_ns ≤ fullCayleyCut5 n s0 s1 s2 s3 s4 W_all ∧
    fullCayleyCut5 n s0 s1 s2 s3 s4 W_all ≤ 5 * countPred U n + 4 * d4_card ∧
    2 * r_ns + 10 ≤ 4 * d4_card ∧
    countPred (isDiffSetElem n S W_all) n ≤ countPred W_all n + r_ns + d4_card - 2 ∧
    countPred (isDiffSetElem n S W_all) n ≤ countPred W_all n + 3 * d4_card - 7 := by
  dsimp only
  rcases d5_barrier_odd_comp_and_union_split n [s0, s1, s2, s3, s4] U with ⟨hq_split, hW_split⟩
  have hcut_lb := d5_barrier_noncoset4_cut_lower_bound n s0 s1 s2 s3 s4 U hn hdist hlt hnoncoset4 hU_d5 hU_pos hviol
  rcases d5_barrier_cut_upper_and_diffset_ns n s0 s1 s2 s3 s4 U hlt hU_d5 with ⟨hcut_ub, hdiff_ns⟩
  have hgap := d5_tutte_violation_gap_ge_two n s0 s1 s2 s3 s4 U hn hdist hlt hU_d5 hviol
  have hr_cap : 2 * countPred (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) n + 10 ≤
      4 * countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) n := by omega
  have hd1 : countPred (isDiffSetElem n [s0, s1, s2, s3, s4] (d5OddCompUnion n [s0, s1, s2, s3, s4] U)) n ≤
      countPred (d5OddCompUnion n [s0, s1, s2, s3, s4] U) n +
      countPred (isNonSingletonOddRep n [s0, s1, s2, s3, s4] U) n +
      countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) n - 2 := by omega
  have hd2 : countPred (isDiffSetElem n [s0, s1, s2, s3, s4] (d5OddCompUnion n [s0, s1, s2, s3, s4] U)) n ≤
      countPred (d5OddCompUnion n [s0, s1, s2, s3, s4] U) n +
      3 * countPred (isDeg4Vertex n [s0, s1, s2, s3, s4]) n - 7 := by omega
  exact ⟨hq_split, hW_split, hcut_lb, hcut_ub, hr_cap, hd1, hd2⟩

private theorem three_same_mod_half_false
    (M a b c r : Nat) (la : a < 2 * M) (lb : b < 2 * M) (lc : c < 2 * M)
    (dab : a ≠ b) (dac : a ≠ c) (dbc : b ≠ c)
    (ha : a % M = r) (hb : b % M = r) (hc : c % M = r) : False := by
  have hval : ∀ x < 2 * M, x % M = r → x = r ∨ x = r + M := by
    intro x hx hxm
    by_cases h : x < M
    · rw [Nat.mod_eq_of_lt h] at hxm; exact Or.inl hxm
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxm; omega
  rcases hval a la ha with ha' | ha' <;>
  rcases hval b lb hb with hb' | hb' <;>
  rcases hval c lc hc with hc' | hc' <;>
  omega

/-- Pigeonhole Exclusion of `c = 2, k_S ≤ 2` on `Z_{2M}`:
Five distinct generators `< 2 * M` cannot lie in at most 2 residue classes modulo `M`,
so any `|H| = 2` (`H = {0, M}`) stabilizer satisfies `3 ≤ k_S`. -/
theorem five_generators_mod_half_order_at_least_three_residues
    (M s0 s1 s2 s3 s4 r1 r2 : Nat) (_hM : 1 ≤ M)
    (hdist : distinct5 s0 s1 s2 s3 s4)
    (hlt : allLt5 (2 * M) s0 s1 s2 s3 s4)
    (hcov : ∀ s ∈ [s0, s1, s2, s3, s4], s % M = r1 ∨ s % M = r2) :
    False := by
  rcases hlt with ⟨l0, l1, l2, l3, l4⟩
  rcases hdist with ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩
  rcases hcov s0 (by simp) with c0 | c0 <;>
  rcases hcov s1 (by simp) with c1 | c1 <;>
  rcases hcov s2 (by simp) with c2 | c2
  · exact three_same_mod_half_false M s0 s1 s2 r1 l0 l1 l2 d01 d02 d12 c0 c1 c2
  · rcases hcov s3 (by simp) with c3 | c3
    · exact three_same_mod_half_false M s0 s1 s3 r1 l0 l1 l3 d01 d03 d13 c0 c1 c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s0 s1 s4 r1 l0 l1 l4 d01 d04 d14 c0 c1 c4
      · exact three_same_mod_half_false M s2 s3 s4 r2 l2 l3 l4 d23 d24 d34 c2 c3 c4
  · rcases hcov s3 (by simp) with c3 | c3
    · exact three_same_mod_half_false M s0 s2 s3 r1 l0 l2 l3 d02 d03 d23 c0 c2 c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s0 s2 s4 r1 l0 l2 l4 d02 d04 d24 c0 c2 c4
      · exact three_same_mod_half_false M s1 s3 s4 r2 l1 l3 l4 d13 d14 d34 c1 c3 c4
  · rcases hcov s3 (by simp) with c3 | c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s0 s3 s4 r1 l0 l3 l4 d03 d04 d34 c0 c3 c4
      · exact three_same_mod_half_false M s1 s2 s4 r2 l1 l2 l4 d12 d14 d24 c1 c2 c4
    · exact three_same_mod_half_false M s1 s2 s3 r2 l1 l2 l3 d12 d13 d23 c1 c2 c3
  · rcases hcov s3 (by simp) with c3 | c3
    · exact three_same_mod_half_false M s1 s2 s3 r1 l1 l2 l3 d12 d13 d23 c1 c2 c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s1 s2 s4 r1 l1 l2 l4 d12 d14 d24 c1 c2 c4
      · exact three_same_mod_half_false M s0 s3 s4 r2 l0 l3 l4 d03 d04 d34 c0 c3 c4
  · rcases hcov s3 (by simp) with c3 | c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s1 s3 s4 r1 l1 l3 l4 d13 d14 d34 c1 c3 c4
      · exact three_same_mod_half_false M s0 s2 s4 r2 l0 l2 l4 d02 d04 d24 c0 c2 c4
    · exact three_same_mod_half_false M s0 s2 s3 r2 l0 l2 l3 d02 d03 d23 c0 c2 c3
  · rcases hcov s3 (by simp) with c3 | c3
    · rcases hcov s4 (by simp) with c4 | c4
      · exact three_same_mod_half_false M s2 s3 s4 r1 l2 l3 l4 d23 d24 d34 c2 c3 c4
      · exact three_same_mod_half_false M s0 s1 s4 r2 l0 l1 l4 d01 d04 d14 c0 c1 c4
    · exact three_same_mod_half_false M s0 s1 s3 r2 l0 l1 l3 d01 d03 d13 c0 c1 c3
  · exact three_same_mod_half_false M s0 s1 s2 r2 l0 l1 l2 d01 d02 d12 c0 c1 c2

/-- Halka B Regime 1 (`|D_4| = 5`, `4K2_M3` on odd `m = 2k + 1`):
1. Every `|U| ≥ 1` Tutte barrier of a `non-coset4` 5-set on odd `m` has `r_ns ≤ 5` and
   `countPred (isDiffSetElem m S W_all) m ≤ countPred W_all m + r_ns + 3 ≤ countPred W_all m + 8`,
   confining any Kneser stabilizer `(c, k_S, deficit_H)` (`c ∣ m`, `1 ≤ c`) to the odd finite table:
   `c = 1` (`1 ≤ r_ns ≤ 5`), `c = 3` (`3 ∣ m`, `k_S = 2` or `k_S = 3 ∧ 3 ≤ r_ns`),
   `c = 5` (`5 ∣ m`, `k_S = 2 ∧ 2 ≤ r_ns`), or `c = 7` (`7 ∣ m`, `k_S = 2 ∧ 4 ≤ r_ns`).
2. Binds directly onto `d5_unified_master_closure_from_barrier_exclusion` to yield `HasFourRegularWitness`. -/
theorem d5_halka_b_d4_eq_5_m3_window_classification
    (m s0 g0 g1 g2 g3 c k_S deficit_H : Nat) (U : Nat → Prop)
    (hm_odd : m % 2 = 1)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 m s0 g0 g1 g2 g3)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 m [s0, g0, g1, g2, g3])
    (hU_d5 : ∀ u, U u → isDeg5Vertex m [s0, g0, g1, g2, g3] u)
    (hU_pos : 1 ≤ countPred U m)
    (hviol : countPred U m < oddCompCount m
      (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ U z)
      (gd5Adj m [s0, g0, g1, g2, g3]))
    (hc_pos : 1 ≤ c) (hc_dvd : c ∣ m)
    (hkS_rules : (c = 1 → k_S = 5) ∧ (2 ≤ c → 2 ≤ k_S))
    (hkneser : countPred (d5OddCompUnion m [s0, g0, g1, g2, g3] U) m + (k_S - 1) * c + deficit_H ≤
      countPred (isDiffSetElem m [s0, g0, g1, g2, g3] (d5OddCompUnion m [s0, g0, g1, g2, g3] U)) m) :
    let r_ns := countPred (isNonSingletonOddRep m [s0, g0, g1, g2, g3] U) m
    c % 2 = 1 ∧ r_ns ≤ 5 ∧ (k_S - 1) * c + deficit_H ≤ 8 ∧
    ((c = 1 ∧ k_S = 5 ∧ 1 ≤ r_ns ∧ r_ns ≤ 5) ∨
     (c = 3 ∧ 3 ∣ m ∧ (k_S = 2 ∨ (k_S = 3 ∧ 3 ≤ r_ns ∧ r_ns ≤ 5))) ∨
     (c = 5 ∧ 5 ∣ m ∧ k_S = 2 ∧ 2 ≤ r_ns ∧ r_ns ≤ 5) ∨
     (c = 7 ∧ 7 ∣ m ∧ k_S = 2 ∧ 4 ≤ r_ns ∧ r_ns ≤ 5)) := by
  have hm_pos : 0 < m := by omega
  have hd4 := odd_order_five_generators_d4_card_eq_five m s0 g0 g1 g2 g3 hm_odd hdist hlt
  have hcore := d5_barrier_noncoset4_graph_double_count_and_diffset_bound m s0 g0 g1 g2 g3 U
    hm_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol
  rcases hcore with ⟨_, _, _, _, hr_cap, hdiff_r, hdiff_8⟩
  rw [hd4] at hr_cap hdiff_r hdiff_8
  have hc_odd : c % 2 = 1 := by
    rcases hc_dvd with ⟨q, hq⟩
    by_cases hce : c % 2 = 0
    · have : m % 2 = 0 := by rw [hq, Nat.mul_mod, hce]; simp
      omega
    · omega
  let r_ns := countPred (isNonSingletonOddRep m [s0, g0, g1, g2, g3] U) m
  change 2 * r_ns + 10 ≤ 4 * 5 at hr_cap
  have hr_le5 : r_ns ≤ 5 := by omega
  have hwin_r : (k_S - 1) * c + deficit_H ≤ r_ns + 3 := by omega
  have hwin_8 : (k_S - 1) * c + deficit_H ≤ 8 := by omega
  refine ⟨hc_odd, hr_le5, hwin_8, ?_⟩
  by_cases hc1 : c = 1
  · left
    have hk5 := hkS_rules.1 hc1
    subst hc1; subst hk5
    exact ⟨rfl, rfl, by omega, hr_le5⟩
  · have hc_ge2 : 2 ≤ c := by omega
    have hk_ge2 : 2 ≤ k_S := hkS_rules.2 hc_ge2
    have hc_le8 : c ≤ 8 := by
      have hmul : 1 * c ≤ (k_S - 1) * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hc_357 : c = 3 ∨ c = 5 ∨ c = 7 := by omega
    rcases hc_357 with rfl | rfl | rfl
    · right; left
      have hk_23 : k_S = 2 ∨ k_S = 3 := by
        have : (k_S - 1) * 3 ≤ 8 := by omega
        omega
      rcases hk_23 with hk2 | hk3
      · exact ⟨rfl, hc_dvd, Or.inl hk2⟩
      · subst hk3; exact ⟨rfl, hc_dvd, Or.inr ⟨rfl, by omega, hr_le5⟩⟩
    · right; right; left
      have hk2 : k_S = 2 := by
        have : (k_S - 1) * 5 ≤ 8 := by omega
        omega
      subst hk2
      exact ⟨rfl, hc_dvd, rfl, by omega, hr_le5⟩
    · right; right; right
      have hk2 : k_S = 2 := by
        have : (k_S - 1) * 7 ≤ 8 := by omega
        omega
      subst hk2
      exact ⟨rfl, hc_dvd, rfl, by omega, hr_le5⟩

theorem d5_halka_b_d4_eq_5_m3_master_closure
    (m s0 g0 g1 g2 g3 : Nat)
    (hm_odd : m % 2 = 1)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 m s0 g0 g1 g2 g3)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 m [s0, g0, g1, g2, g3])
    (hno_empty_barrier :
      ¬ (0 < oddCompCount m (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ (fun _ => False) z)
          (gd5Adj m [s0, g0, g1, g2, g3])))
    (hwindow_excluded : ∀ U : Nat → Prop,
      (∀ u, U u → isDeg5Vertex m [s0, g0, g1, g2, g3] u) →
      1 ≤ countPred U m →
      countPred U m < oddCompCount m
        (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ U z)
        (gd5Adj m [s0, g0, g1, g2, g3]) →
      let r_ns := countPred (isNonSingletonOddRep m [s0, g0, g1, g2, g3] U) m
      r_ns ≤ 5 →
      countPred (isDiffSetElem m [s0, g0, g1, g2, g3] (d5OddCompUnion m [s0, g0, g1, g2, g3] U)) m ≤
        countPred (d5OddCompUnion m [s0, g0, g1, g2, g3] U) m + r_ns + 3 →
      False) :
    HasFourRegularWitness m [s0, g0, g1, g2, g3] := by
  have hm_pos : 0 < m := by omega
  apply d5_unified_master_closure_from_barrier_exclusion m s0 g0 g1 g2 g3 hm_pos hdist hlt
  intro U hU_d5 hviol
  exfalso
  by_cases hU0 : countPred U m = 0
  · have hemp : ∀ z < m, ¬ U z := by
      intro z hz hUz
      have hpos : 0 < countPred U m := (countPred_pos_iff U m).mpr ⟨z, hz, hUz⟩
      omega
    have hcongr : oddCompCount m (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ U z)
        (gd5Adj m [s0, g0, g1, g2, g3]) =
        oddCompCount m (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ (fun _ => False) z)
        (gd5Adj m [s0, g0, g1, g2, g3]) := by
      unfold oddCompCount
      apply countPred_congr; intro u _; unfold isOddCompMinRep
      have hreach_eq : ∀ a b,
          GraphReach (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ U z) (gd5Adj m [s0, g0, g1, g2, g3]) a b ↔
          GraphReach (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ (fun _ => False) z) (gd5Adj m [s0, g0, g1, g2, g3]) a b := by
        intro a b; constructor
        · intro hr; induction hr with
          | refl h => exact GraphReach.refl ⟨h.1, fun f => f⟩
          | step _ hw he ih => exact GraphReach.step ih ⟨hw.1, fun f => f⟩ he
        · intro hr; induction hr with
          | refl h => exact GraphReach.refl ⟨h.1, hemp _ h.1.1⟩
          | step _ hw he ih => exact GraphReach.step ih ⟨hw.1, hemp _ hw.1.1⟩ he
      have hc_card : countPred (GraphReach (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ U z) (gd5Adj m [s0, g0, g1, g2, g3]) u) m =
          countPred (GraphReach (fun z => isDeg5Vertex m [s0, g0, g1, g2, g3] z ∧ ¬ (fun _ => False) z) (gd5Adj m [s0, g0, g1, g2, g3]) u) m := by
        apply countPred_congr; intro x _; exact hreach_eq u x
      rw [hc_card]
      constructor
      · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
        exact ⟨⟨hu5, fun f => f⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mpr hr), hodd⟩
      · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
        exact ⟨⟨hu5, hemp u hu5.1⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mp hr), hodd⟩
    rw [hU0, hcongr] at hviol
    exact hno_empty_barrier hviol
  · have hU_pos : 1 ≤ countPred U m := by omega
    have hd4 := odd_order_five_generators_d4_card_eq_five m s0 g0 g1 g2 g3 hm_odd hdist hlt
    rcases d5_barrier_noncoset4_graph_double_count_and_diffset_bound m s0 g0 g1 g2 g3 U
      hm_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol with ⟨_, _, _, _, hr_cap, hdiff_r, _⟩
    rw [hd4] at hr_cap hdiff_r
    exact hwindow_excluded U hU_d5 hU_pos hviol (by omega) (by omega)

theorem mod4_2_m3_halka_b_six_even_master_closure
    (k s0 g0 g1 g2 g3 : Nat) (T : List Nat)
    (hsub : ∀ t ∈ [s0, g0, g1, g2, g3], t ∈ T)
    (hdist : distinct5 s0 g0 g1 g2 g3)
    (hlt : allLt5 (2 * k + 1) s0 g0 g1 g2 g3)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 (2 * k + 1) [s0, g0, g1, g2, g3])
    (hno_empty_barrier :
      ¬ (0 < oddCompCount (2 * k + 1)
          (fun z => isDeg5Vertex (2 * k + 1) [s0, g0, g1, g2, g3] z ∧ ¬ (fun _ => False) z)
          (gd5Adj (2 * k + 1) [s0, g0, g1, g2, g3])))
    (hwindow_excluded : ∀ U : Nat → Prop,
      (∀ u, U u → isDeg5Vertex (2 * k + 1) [s0, g0, g1, g2, g3] u) →
      1 ≤ countPred U (2 * k + 1) →
      countPred U (2 * k + 1) < oddCompCount (2 * k + 1)
        (fun z => isDeg5Vertex (2 * k + 1) [s0, g0, g1, g2, g3] z ∧ ¬ U z)
        (gd5Adj (2 * k + 1) [s0, g0, g1, g2, g3]) →
      let r_ns := countPred (isNonSingletonOddRep (2 * k + 1) [s0, g0, g1, g2, g3] U) (2 * k + 1)
      r_ns ≤ 5 →
      countPred (isDiffSetElem (2 * k + 1) [s0, g0, g1, g2, g3] (d5OddCompUnion (2 * k + 1) [s0, g0, g1, g2, g3] U)) (2 * k + 1) ≤
        countPred (d5OddCompUnion (2 * k + 1) [s0, g0, g1, g2, g3] U) (2 * k + 1) + r_ns + 3 →
      False) :
    HasFourRegularWitness (4 * k + 2) (T.map (fun t => 2 * t)) :=
  mod4_2_m3_of_odd_five_subset k T [s0, g0, g1, g2, g3] hsub
    (d5_halka_b_d4_eq_5_m3_master_closure (2 * k + 1) s0 g0 g1 g2 g3 (by omega)
      hdist hlt hnoncoset4 hno_empty_barrier hwindow_excluded)

/-- Halka B Regime 2 (`|D_4| = 6`, `4K2_M2` and `4DIVN_S5_ODD2` on `n = 2M`, 3 even + 2 odd):
Proves `|D_4| = 6`, `r_ns ≤ 7`, `(k_S - 1) * c + deficit_H ≤ 11`, `c = 2 ⇒ 3 ≤ k_S`,
and binds directly onto `d5_unified_master_closure_from_barrier_exclusion`. -/
theorem d5_halka_b_d4_eq_6_m2_and_odd2_window_and_master_closure
    (M e0 e1 e2 o0 o1 : Nat) (hM : 1 ≤ M)
    (hdist : distinct5 e0 e1 e2 o0 o1)
    (hlt : allLt5 (2 * M) e0 e1 e2 o0 o1)
    (he : e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0)
    (ho : o0 % 2 = 1 ∧ o1 % 2 = 1)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 (2 * M) [e0, e1, e2, o0, o1]) :
    let n := 2 * M
    let S := [e0, e1, e2, o0, o1]
    (∀ U : Nat → Prop,
      (∀ u, U u → isDeg5Vertex n S u) →
      1 ≤ countPred U n →
      countPred U n < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) →
      let r_ns := countPred (isNonSingletonOddRep n S U) n
      r_ns ≤ 7 ∧
      countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
        countPred (d5OddCompUnion n S U) n + r_ns + 4 ∧
      countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
        countPred (d5OddCompUnion n S U) n + 11 ∧
      (∀ c k_S deficit_H,
        countPred (d5OddCompUnion n S U) n + (k_S - 1) * c + deficit_H ≤
          countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n →
        (k_S - 1) * c + deficit_H ≤ 11 ∧ (3 ≤ k_S → c ≤ 5))) ∧
    ((¬ (0 < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ (fun _ => False) z) (gd5Adj n S))) →
     (∀ U : Nat → Prop,
       (∀ u, U u → isDeg5Vertex n S u) →
       1 ≤ countPred U n →
       countPred U n < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) →
       let r_ns := countPred (isNonSingletonOddRep n S U) n
       r_ns ≤ 7 →
       countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
         countPred (d5OddCompUnion n S U) n + r_ns + 4 →
       False) →
     HasFourRegularWitness n S) := by
  have hn_pos : 0 < 2 * M := by omega
  have hd4 := even_order_three_evens_two_odds_d4_card_eq_six M e0 e1 e2 o0 o1 hM hdist hlt he ho
  refine ⟨?_, ?_⟩
  · intro U hU_d5 hU_pos hviol
    rcases d5_barrier_noncoset4_graph_double_count_and_diffset_bound (2 * M) e0 e1 e2 o0 o1 U
      hn_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol with ⟨_, _, _, _, hr_cap, hdiff_r, hdiff_11⟩
    rw [hd4] at hr_cap hdiff_r hdiff_11
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro c k_S deficit_H hkneser
    have h11 : (k_S - 1) * c + deficit_H ≤ 11 := by omega
    refine ⟨h11, ?_⟩
    intro hk3
    have h2c : 2 * c ≤ (k_S - 1) * c := Nat.mul_le_mul_right c (by omega)
    omega
  · intro hno_empty hwin_excl
    apply d5_unified_master_closure_from_barrier_exclusion (2 * M) e0 e1 e2 o0 o1 hn_pos hdist hlt
    intro U hU_d5 hviol
    exfalso
    by_cases hU0 : countPred U (2 * M) = 0
    · have hemp : ∀ z < 2 * M, ¬ U z := by
        intro z hz hUz
        have hpos : 0 < countPred U (2 * M) := (countPred_pos_iff U (2 * M)).mpr ⟨z, hz, hUz⟩
        omega
      have hcongr : oddCompCount (2 * M) (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ U z)
          (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) =
          oddCompCount (2 * M) (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ (fun _ => False) z)
          (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) := by
        unfold oddCompCount
        apply countPred_congr; intro u _; unfold isOddCompMinRep
        have hreach_eq : ∀ a b,
            GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ U z) (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) a b ↔
            GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ (fun _ => False) z) (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) a b := by
          intro a b; constructor
          · intro hr; induction hr with
            | refl h => exact GraphReach.refl ⟨h.1, fun f => f⟩
            | step _ hw he_step ih => exact GraphReach.step ih ⟨hw.1, fun f => f⟩ he_step
          · intro hr; induction hr with
            | refl h => exact GraphReach.refl ⟨h.1, hemp _ h.1.1⟩
            | step _ hw he_step ih => exact GraphReach.step ih ⟨hw.1, hemp _ hw.1.1⟩ he_step
        have hc_card : countPred (GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ U z) (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) u) (2 * M) =
            countPred (GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, o0, o1] z ∧ ¬ (fun _ => False) z) (gd5Adj (2 * M) [e0, e1, e2, o0, o1]) u) (2 * M) := by
          apply countPred_congr; intro x _; exact hreach_eq u x
        rw [hc_card]
        constructor
        · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
          exact ⟨⟨hu5, fun f => f⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mpr hr), hodd⟩
        · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
          exact ⟨⟨hu5, hemp u hu5.1⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mp hr), hodd⟩
      rw [hU0, hcongr] at hviol
      exact hno_empty hviol
    · have hU_pos : 1 ≤ countPred U (2 * M) := by omega
      rcases d5_barrier_noncoset4_graph_double_count_and_diffset_bound (2 * M) e0 e1 e2 o0 o1 U
        hn_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol with ⟨_, _, _, _, hr_cap, hdiff_r, _⟩
      rw [hd4] at hr_cap hdiff_r
      exact hwin_excl U hU_d5 hU_pos hviol (by omega) (by omega)

/-- Halka B Regime 3 (`|D_4| = 8`, `4DIVN_S5_ODD1` and `4K2_M4_ASYMMETRIC_REMAINING` on `n = 2M`, 4 even + 1 odd):
Proves `|D_4| = 8`, `r_ns ≤ 11`, `(k_S - 1) * c + deficit_H ≤ 17`, `c = 2 ⇒ 3 ≤ k_S`,
and binds directly onto `d5_unified_master_closure_from_barrier_exclusion`. -/
theorem d5_halka_b_d4_eq_8_odd1_and_m4_window_and_master_closure
    (M e0 e1 e2 e3 o0 : Nat) (hM : 1 ≤ M)
    (hdist : distinct5 e0 e1 e2 e3 o0)
    (hlt : allLt5 (2 * M) e0 e1 e2 e3 o0)
    (he : e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0)
    (ho : o0 % 2 = 1)
    (hnoncoset4 : ¬ HasCosetFourDivisorGe3 (2 * M) [e0, e1, e2, e3, o0]) :
    let n := 2 * M
    let S := [e0, e1, e2, e3, o0]
    (∀ U : Nat → Prop,
      (∀ u, U u → isDeg5Vertex n S u) →
      1 ≤ countPred U n →
      countPred U n < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) →
      let r_ns := countPred (isNonSingletonOddRep n S U) n
      r_ns ≤ 11 ∧
      countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
        countPred (d5OddCompUnion n S U) n + r_ns + 6 ∧
      countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
        countPred (d5OddCompUnion n S U) n + 17 ∧
      (∀ c k_S deficit_H,
        countPred (d5OddCompUnion n S U) n + (k_S - 1) * c + deficit_H ≤
          countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n →
        (k_S - 1) * c + deficit_H ≤ 17 ∧ (3 ≤ k_S → c ≤ 8))) ∧
    ((¬ (0 < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ (fun _ => False) z) (gd5Adj n S))) →
     (∀ U : Nat → Prop,
       (∀ u, U u → isDeg5Vertex n S u) →
       1 ≤ countPred U n →
       countPred U n < oddCompCount n (fun z => isDeg5Vertex n S z ∧ ¬ U z) (gd5Adj n S) →
       let r_ns := countPred (isNonSingletonOddRep n S U) n
       r_ns ≤ 11 →
       countPred (isDiffSetElem n S (d5OddCompUnion n S U)) n ≤
         countPred (d5OddCompUnion n S U) n + r_ns + 6 →
       False) →
     HasFourRegularWitness n S) := by
  have hn_pos : 0 < 2 * M := by omega
  have hd4 := even_order_four_evens_one_odd_d4_card_eq_eight M e0 e1 e2 e3 o0 hM hdist hlt he ho
  refine ⟨?_, ?_⟩
  · intro U hU_d5 hU_pos hviol
    rcases d5_barrier_noncoset4_graph_double_count_and_diffset_bound (2 * M) e0 e1 e2 e3 o0 U
      hn_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol with ⟨_, _, _, _, hr_cap, hdiff_r, hdiff_17⟩
    rw [hd4] at hr_cap hdiff_r hdiff_17
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro c k_S deficit_H hkneser
    have h17 : (k_S - 1) * c + deficit_H ≤ 17 := by omega
    refine ⟨h17, ?_⟩
    intro hk3
    have h2c : 2 * c ≤ (k_S - 1) * c := Nat.mul_le_mul_right c (by omega)
    omega
  · intro hno_empty hwin_excl
    apply d5_unified_master_closure_from_barrier_exclusion (2 * M) e0 e1 e2 e3 o0 hn_pos hdist hlt
    intro U hU_d5 hviol
    exfalso
    by_cases hU0 : countPred U (2 * M) = 0
    · have hemp : ∀ z < 2 * M, ¬ U z := by
        intro z hz hUz
        have hpos : 0 < countPred U (2 * M) := (countPred_pos_iff U (2 * M)).mpr ⟨z, hz, hUz⟩
        omega
      have hcongr : oddCompCount (2 * M) (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ U z)
          (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) =
          oddCompCount (2 * M) (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ (fun _ => False) z)
          (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) := by
        unfold oddCompCount
        apply countPred_congr; intro u _; unfold isOddCompMinRep
        have hreach_eq : ∀ a b,
            GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ U z) (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) a b ↔
            GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ (fun _ => False) z) (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) a b := by
          intro a b; constructor
          · intro hr; induction hr with
            | refl h => exact GraphReach.refl ⟨h.1, fun f => f⟩
            | step _ hw he_step ih => exact GraphReach.step ih ⟨hw.1, fun f => f⟩ he_step
          · intro hr; induction hr with
            | refl h => exact GraphReach.refl ⟨h.1, hemp _ h.1.1⟩
            | step _ hw he_step ih => exact GraphReach.step ih ⟨hw.1, hemp _ hw.1.1⟩ he_step
        have hc_card : countPred (GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ U z) (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) u) (2 * M) =
            countPred (GraphReach (fun z => isDeg5Vertex (2 * M) [e0, e1, e2, e3, o0] z ∧ ¬ (fun _ => False) z) (gd5Adj (2 * M) [e0, e1, e2, e3, o0]) u) (2 * M) := by
          apply countPred_congr; intro x _; exact hreach_eq u x
        rw [hc_card]
        constructor
        · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
          exact ⟨⟨hu5, fun f => f⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mpr hr), hodd⟩
        · rintro ⟨⟨hu5, _⟩, hmin, hodd⟩
          exact ⟨⟨hu5, hemp u hu5.1⟩, fun y hy hr => hmin y hy ((hreach_eq u y).mp hr), hodd⟩
      rw [hU0, hcongr] at hviol
      exact hno_empty hviol
    · have hU_pos : 1 ≤ countPred U (2 * M) := by omega
      rcases d5_barrier_noncoset4_graph_double_count_and_diffset_bound (2 * M) e0 e1 e2 e3 o0 U
        hn_pos hdist hlt hnoncoset4 hU_d5 hU_pos hviol with ⟨_, _, _, _, hr_cap, hdiff_r, _⟩
      rw [hd4] at hr_cap hdiff_r
      exact hwin_excl U hU_d5 hU_pos hviol (by omega) (by omega)

end CayleySumTurn12HalkaAAndKneserWindow

/-! ## Kernel Verification of Public Turn-12 Theorems -/

#print axioms CayleySumTurn12HalkaAAndKneserWindow.finite_tutte_one_factor_sufficiency
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_tutte_sufficiency_has_four_regular
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_unified_master_closure_from_barrier_exclusion
#print axioms CayleySumTurn12HalkaAAndKneserWindow.cosetFive_implies_cosetFour
#print axioms CayleySumTurn12HalkaAAndKneserWindow.diffMod_lt
#print axioms CayleySumTurn12HalkaAAndKneserWindow.diffMod_pos_of_ne
#print axioms CayleySumTurn12HalkaAAndKneserWindow.diffMod_inj_right
#print axioms CayleySumTurn12HalkaAAndKneserWindow.modMate_comp_eq_shift
#print axioms CayleySumTurn12HalkaAAndKneserWindow.modMate_three_comm
#print axioms CayleySumTurn12HalkaAAndKneserWindow.modMate_shift_neg
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_unit_exit_reflection_diff_le_two
#print axioms CayleySumTurn12HalkaAAndKneserWindow.exists_unique_gen_exit
#print axioms CayleySumTurn12HalkaAAndKneserWindow.unique_exit_stay
#print axioms CayleySumTurn12HalkaAAndKneserWindow.unique_exit_outside_stay
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_three_unit_exits_commutativity_clause
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_four_unit_exits_not_all_distinct_uv
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_shared_u_pair_antipodal_and_other_v
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_shared_v_pair_antipodal_and_other_u
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_five_unit_exits_all_share_u_or_all_share_v
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_cut5_forces_coset_five_and_coset_four
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_noncoset4_odd_subset_full_cut_ge_seven
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_noncoset4_ge5_odd_subset_full_cut_ge_seven
#print axioms CayleySumTurn12HalkaAAndKneserWindow.even_dilation_even_coset_lift
#print axioms CayleySumTurn12HalkaAAndKneserWindow.mod4_2_m3_of_odd_five_subset
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d4_add_d5_eq_n
#print axioms CayleySumTurn12HalkaAAndKneserWindow.halfOdd_lt
#print axioms CayleySumTurn12HalkaAAndKneserWindow.two_mul_mod_odd_eq_iff
#print axioms CayleySumTurn12HalkaAAndKneserWindow.odd_order_five_generators_d4_card_eq_five
#print axioms CayleySumTurn12HalkaAAndKneserWindow.even_order_three_evens_two_odds_d4_card_eq_six
#print axioms CayleySumTurn12HalkaAAndKneserWindow.even_order_four_evens_one_odd_d4_card_eq_eight
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_card_always_even
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_tutte_violation_gap_ge_two
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_barrier_nonsingleton_odd_comp_cut_ge_seven
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_barrier_noncoset4_graph_double_count_and_diffset_bound
#print axioms CayleySumTurn12HalkaAAndKneserWindow.five_generators_mod_half_order_at_least_three_residues
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_halka_b_d4_eq_5_m3_window_classification
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_halka_b_d4_eq_5_m3_master_closure
#print axioms CayleySumTurn12HalkaAAndKneserWindow.mod4_2_m3_halka_b_six_even_master_closure
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_halka_b_d4_eq_6_m2_and_odd2_window_and_master_closure
#print axioms CayleySumTurn12HalkaAAndKneserWindow.d5_halka_b_d4_eq_8_odd1_and_m4_window_and_master_closure
