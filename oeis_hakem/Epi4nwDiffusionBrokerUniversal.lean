namespace Epi4nwDiffusionBrokerUniversal

inductive Walk {V : Type u} (adj : V -> V -> Prop) : V -> V -> Prop where
  | refl (u : V) : Walk adj u u
  | step {u v w : V} : adj u v -> Walk adj v w -> Walk adj u w

inductive WalkAvoiding {V : Type u} (adj : V -> V -> Prop) (forbid : V) : V -> V -> Prop where
  | refl (u : V) : u ≠ forbid -> WalkAvoiding adj forbid u u
  | step {u v w : V} :
      adj u v -> u ≠ forbid -> WalkAvoiding adj forbid v w -> WalkAvoiding adj forbid u w

theorem WalkAvoiding.ne_left {V : Type u} {adj : V -> V -> Prop} {c u w : V}
    (h : WalkAvoiding adj c u w) : u ≠ c := by
  cases h with
  | refl _ hne => exact hne
  | step _ hne _ => exact hne

theorem WalkAvoiding.ne_right {V : Type u} {adj : V -> V -> Prop} {c u w : V}
    (h : WalkAvoiding adj c u w) : w ≠ c := by
  induction h with
  | refl _ hne => exact hne
  | step _ _ _ ih => exact ih

theorem WalkAvoiding.toWalk {V : Type u} {adj : V -> V -> Prop} {c u w : V}
    (h : WalkAvoiding adj c u w) : Walk adj u w := by
  induction h with
  | refl u _ => exact Walk.refl u
  | step huv _ _ ih => exact Walk.step huv ih

theorem Walk.trans {V : Type u} {adj : V -> V -> Prop} {u v w : V}
    (h1 : Walk adj u v) (h2 : Walk adj v w) : Walk adj u w := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact Walk.step hxy (ih h2)

theorem WalkAvoiding.trans {V : Type u} {adj : V -> V -> Prop} {c u v w : V}
    (h1 : WalkAvoiding adj c u v) (h2 : WalkAvoiding adj c v w) :
    WalkAvoiding adj c u w := by
  induction h1 with
  | refl _ _ => exact h2
  | step hxy hne _ ih => exact WalkAvoiding.step hxy hne (ih h2)

theorem WalkAvoiding.snoc {V : Type u} {adj : V -> V -> Prop} {c u v w : V}
    (h1 : WalkAvoiding adj c u v) (hvw : adj v w) (hw : w ≠ c) :
    WalkAvoiding adj c u w :=
  WalkAvoiding.trans h1
    (WalkAvoiding.step hvw (WalkAvoiding.ne_right h1) (WalkAvoiding.refl w hw))

theorem WalkAvoiding.symm {V : Type u} {adj : V -> V -> Prop}
    (hsym : ∀ x y, adj x y -> adj y x) {c u w : V}
    (h : WalkAvoiding adj c u w) : WalkAvoiding adj c w u := by
  induction h with
  | refl u hne => exact WalkAvoiding.refl u hne
  | step huv hune _ ih => exact WalkAvoiding.snoc ih (hsym _ _ huv) hune

theorem walk_hits_separator {V : Type u} [DecidableEq V] {adj : V -> V -> Prop} {c u w : V}
    (hw : Walk adj u w) (hsep : ¬ WalkAvoiding adj c u w) : Walk adj u c := by
  induction hw with
  | refl x =>
    if hxc : x = c then
      rw [hxc]; exact Walk.refl c
    else
      exact False.elim (hsep (WalkAvoiding.refl x hxc))
  | @step x y z hxy _ ih =>
    if hxc : x = c then
      rw [hxc]; exact Walk.refl c
    else if hyc : y = c then
      rw [← hyc]; exact Walk.step hxy (Walk.refl y)
    else
      have hnot_yz : ¬ WalkAvoiding adj c y z := fun hyz =>
        hsep (WalkAvoiding.step hxy hxc hyz)
      exact Walk.step hxy (ih hnot_yz)

def StrictBroker {V : Type u} (adj : V -> V -> Prop) (r c : V) : Prop :=
  c ≠ r ∧ ∃ w : V, w ≠ r ∧ w ≠ c ∧ ¬ WalkAvoiding adj c r w

def NonRootArticulation {V : Type u} (adj : V -> V -> Prop) (r c : V) : Prop :=
  c ≠ r ∧ ∃ u v : V, u ≠ c ∧ v ≠ c ∧ ¬ WalkAvoiding adj c u v

theorem strictBroker_iff_nonroot_articulation {V : Type u}
    {adj : V -> V -> Prop} (hsym : ∀ x y, adj x y -> adj y x)
    (r c : V) (hdec : ∀ u : V, Decidable (WalkAvoiding adj c r u)) :
    StrictBroker adj r c ↔ NonRootArticulation adj r c := by
  constructor
  · intro hsb
    rcases hsb with ⟨hcr, w, _, hwc, hnow⟩
    exact ⟨hcr, r, w, Ne.symm hcr, hwc, hnow⟩
  · intro hart
    rcases hart with ⟨hcr, u, v, huc, hvc, hnouv⟩
    refine ⟨hcr, ?_⟩
    cases hdec u with
    | isFalse hnoru =>
      have hur : u ≠ r := fun heq => by
        rw [heq] at hnoru
        exact hnoru (WalkAvoiding.refl r (Ne.symm hcr))
      exact ⟨u, hur, huc, hnoru⟩
    | isTrue hru =>
      cases hdec v with
      | isFalse hnorv =>
        have hvr : v ≠ r := fun heq => by
          rw [heq] at hnorv
          exact hnorv (WalkAvoiding.refl r (Ne.symm hcr))
        exact ⟨v, hvr, hvc, hnorv⟩
      | isTrue hrv =>
        have huv : WalkAvoiding adj c u v :=
          WalkAvoiding.trans (WalkAvoiding.symm hsym hru) hrv
        exact False.elim (hnouv huv)

theorem no_strictBroker_of_root_wedge {V : Type u} {ι : Type v}
    {adj : V -> V -> Prop} {r : V} (block : ι -> V -> Prop)
    (hcover : ∀ w : V, ∃ i : ι, block i w)
    (hblock2conn : ∀ (i : ι) (c w : V), c ≠ r -> block i w -> w ≠ c -> WalkAvoiding adj c r w) :
    ∀ c : V, ¬ StrictBroker adj r c := by
  intro c hsb
  rcases hsb with ⟨hcr, w, _, hwc, hnow⟩
  rcases hcover w with ⟨i, hbi⟩
  exact hnow (hblock2conn i c w hcr hbi hwc)

theorem walkAvoiding_into_pendant_eq {V : Type u} {adj : V -> V -> Prop} {c u w : V}
    (hsole : ∀ x : V, adj x w -> x = c) (hw : WalkAvoiding adj c u w) : u = w := by
  induction hw with
  | refl _ _ => rfl
  | @step x _ _ hxy hxc _ ih =>
    rw [ih hsole] at hxy
    exact False.elim (hxc (hsole x hxy))

theorem pendant_leaf_forces_strictBroker {V : Type u} {adj : V -> V -> Prop}
    {r c w : V} (hcr : c ≠ r) (hwr : w ≠ r) (hwc : w ≠ c)
    (hsole : ∀ x : V, adj x w -> x = c) :
    StrictBroker adj r c := by
  refine ⟨hcr, w, hwr, hwc, ?_⟩
  intro hrw
  have hreq : r = w := walkAvoiding_into_pendant_eq hsole hrw
  exact hwr (Eq.symm hreq)

theorem walkAvoiding_from_gateway_eq {V : Type u} {adj : V -> V -> Prop} {r c u w : V}
    (hgateway : ∀ y : V, adj r y -> y = c)
    (hw : WalkAvoiding adj c u w) (hur : u = r) : w = r := by
  induction hw with
  | refl _ _ => exact hur
  | @step _ y _ hxy _ hyz _ =>
    rw [hur] at hxy
    have hyc : y = c := hgateway y hxy
    exact False.elim (WalkAvoiding.ne_left hyz hyc)

theorem seller_gateway_monopoly {V : Type u} {adj : V -> V -> Prop}
    {r c w : V} (hcr : c ≠ r) (hwr : w ≠ r) (hwc : w ≠ c)
    (hgateway : ∀ y : V, adj r y -> y = c) :
    StrictBroker adj r c := by
  refine ⟨hcr, w, hwr, hwc, ?_⟩
  intro hrw
  exact hwr (walkAvoiding_from_gateway_eq hgateway hrw rfl)

theorem epi4nw_partition_conservation (total r2c : Nat) (hle : r2c ≤ total) :
    (total - r2c) + r2c = total :=
  Nat.sub_add_cancel hle

theorem bimodal_boundary_double_weight (n c_n : Nat) (hn : 1 ≤ n) :
    n * (n - 1) * c_n + n * c_n = (n * n) * c_n := by
  have h1 : n * (n - 1) + n = n * ((n - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [← Nat.add_mul, h1, h2]

#print axioms walk_hits_separator
#print axioms strictBroker_iff_nonroot_articulation
#print axioms no_strictBroker_of_root_wedge
#print axioms pendant_leaf_forces_strictBroker
#print axioms seller_gateway_monopoly
#print axioms epi4nw_partition_conservation
#print axioms bimodal_boundary_double_weight

end Epi4nwDiffusionBrokerUniversal
