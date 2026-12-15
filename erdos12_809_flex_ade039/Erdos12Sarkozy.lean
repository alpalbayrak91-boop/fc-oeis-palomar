module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Filter Set

namespace Erdos12Sarkozy

abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b → a < c → b = c

def block (M L : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2 * M)).filter (fun x => x % L = 1)

lemma mem_block_iff {M L x : ℕ} :
    x ∈ block M L ↔ M < x ∧ x ≤ 2 * M ∧ x % L = 1 := by
  simp [block, Finset.mem_Ioc, and_assoc]

lemma block_card_ge (M L : ℕ) (hL : 2 ≤ L) (hML : 3 * L ≤ M) :
    M / L - 1 ≤ (block M L).card := by
  set q := M / L with hq_def
  have hq3 : 3 ≤ q := by
    have : 3 * L / L ≤ M / L := Nat.div_le_div_right hML
    simpa [hq_def, Nat.mul_div_cancel _ (by omega : 0 < L)] using this
  have hqL_le : q * L ≤ M := Nat.div_mul_le_self M L
  have hM_lt : M < (q + 1) * L := by
    have hdiv : L * q + M % L = M := by
      rw [hq_def]
      exact Nat.div_add_mod M L
    have hmod : M % L < L := Nat.mod_lt M (by omega : 0 < L)
    have hmul : (q + 1) * L = L * q + L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  let g : ℕ → ℕ := fun j => (q + j) * L + 1
  have hinj : Set.InjOn g (Finset.Ico 1 q : Set ℕ) := by
    intro j₁ _ j₂ _ h
    dsimp [g] at h
    have h1 : (q + j₁) * L = (q + j₂) * L := by omega
    have h2 : q + j₁ = q + j₂ := Nat.eq_of_mul_eq_mul_right (by omega) h1
    omega
  have hsub : (Finset.Ico 1 q).image g ⊆ block M L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    rw [mem_block_iff]
    dsimp [g]
    refine ⟨?_, ?_, ?_⟩
    · have : (q + 1) * L ≤ (q + j) * L := Nat.mul_le_mul_right L (by omega)
      omega
    · have h1 : (q + j) * L ≤ (2 * q - 1) * L := Nat.mul_le_mul_right L (by omega)
      have h2 : (2 * q - 1) * L + L = 2 * (q * L) := by
        have hq1 : 1 ≤ 2 * q := by omega
        calc (2 * q - 1) * L + L
            = (2 * q - 1 + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
          _ = (2 * q) * L := by rw [Nat.sub_add_cancel hq1]
          _ = 2 * (q * L) := Nat.mul_assoc 2 q L
      omega
    · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
  exact hcard

noncomputable def nextM (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (B L : ℕ) : ℕ :=
  let N₀ := Classical.choose (Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (4 * L)))
  max (B + 1) (max 3 (max (3 * L) N₀))

lemma nextM_gt (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (B L : ℕ) :
    B < nextM f hf B L := by
  dsimp [nextM]
  omega

lemma nextM_ge_three (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (B L : ℕ) :
    3 ≤ nextM f hf B L := by
  dsimp [nextM]
  omega

lemma nextM_ge_three_mul (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (B L : ℕ) :
    3 * L ≤ nextM f hf B L := by
  dsimp [nextM]
  omega

lemma f_two_mul_nextM_ge (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (B L : ℕ) :
    4 * L ≤ f (2 * nextM f hf B L) := by
  dsimp [nextM]
  have hspec := Classical.choose_spec (Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (4 * L)))
  apply hspec
  omega

noncomputable def step (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) : ℕ → ℕ × ℕ
  | 0 => (nextM f hf 0 2, 2)
  | k + 1 =>
    let p := step f hf k
    let L' := p.2 * (block p.1 p.2).prod id
    (nextM f hf (2 * p.1) L', L')

noncomputable def Mseq (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) : ℕ :=
  (step f hf k).1

noncomputable def Lseq (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) : ℕ :=
  (step f hf k).2

lemma Lseq_zero (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) :
    Lseq f hf 0 = 2 := rfl

lemma Lseq_succ (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    Lseq f hf (k + 1) = Lseq f hf k * (block (Mseq f hf k) (Lseq f hf k)).prod id := rfl

lemma Mseq_ge_three (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    3 ≤ Mseq f hf k := by
  cases k with
  | zero => exact nextM_ge_three f hf 0 2
  | succ k => exact nextM_ge_three f hf _ _

lemma Mseq_ge_three_mul_Lseq (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    3 * Lseq f hf k ≤ Mseq f hf k := by
  cases k with
  | zero => exact nextM_ge_three_mul f hf 0 2
  | succ k => exact nextM_ge_three_mul f hf _ _

lemma Mseq_two_mul_lt_succ (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    2 * Mseq f hf k < Mseq f hf (k + 1) := by
  exact nextM_gt f hf (2 * Mseq f hf k) _

lemma Mseq_strictMono (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) :
    StrictMono (Mseq f hf) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have h1 := Mseq_two_mul_lt_succ f hf k
  have h2 := Mseq_ge_three f hf k
  omega

lemma two_dvd_Lseq (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    2 ∣ Lseq f hf k := by
  induction k with
  | zero => simp [Lseq_zero]
  | succ k ih =>
    rw [Lseq_succ]
    exact dvd_mul_of_dvd_left ih _

lemma finset_prod_id_pos (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) : 0 < s.prod id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    apply Nat.mul_pos (hs a (Finset.mem_insert_self a t))
    exact ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))

lemma Lseq_pos (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    0 < Lseq f hf k := by
  induction k with
  | zero => simp [Lseq_zero]
  | succ k ih =>
    rw [Lseq_succ]
    apply Nat.mul_pos ih
    apply finset_prod_id_pos
    intro x hx
    rw [mem_block_iff] at hx
    have := Mseq_ge_three f hf k
    omega

lemma Lseq_ge_two (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    2 ≤ Lseq f hf k := by
  exact Nat.le_of_dvd (Lseq_pos f hf k) (two_dvd_Lseq f hf k)

lemma Lseq_dvd_of_le (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) {i k : ℕ} (h : i ≤ k) :
    Lseq f hf i ∣ Lseq f hf k := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    rw [Lseq_succ]
    exact dvd_mul_of_dvd_left ih _

lemma mem_block_dvd_Lseq_of_lt (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop)
    {i k a : ℕ} (hik : i < k) (ha : a ∈ block (Mseq f hf i) (Lseq f hf i)) :
    a ∣ Lseq f hf k := by
  have h1 : a ∣ (block (Mseq f hf i) (Lseq f hf i)).prod id :=
    Finset.dvd_prod_of_mem id ha
  have h2 : (block (Mseq f hf i) (Lseq f hf i)).prod id ∣ Lseq f hf (i + 1) := by
    rw [Lseq_succ]
    exact dvd_mul_left _ _
  have h3 : Lseq f hf (i + 1) ∣ Lseq f hf k := Lseq_dvd_of_le f hf hik
  exact dvd_trans (dvd_trans h1 h2) h3

lemma mem_block_lt_of_lt (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop)
    {i k x y : ℕ} (hik : i < k)
    (hx : x ∈ block (Mseq f hf i) (Lseq f hf i))
    (hy : y ∈ block (Mseq f hf k) (Lseq f hf k)) :
    x < y := by
  rw [mem_block_iff] at hx hy
  have h1 : 2 * Mseq f hf i < Mseq f hf (i + 1) := Mseq_two_mul_lt_succ f hf i
  have h2 : Mseq f hf (i + 1) ≤ Mseq f hf k := (Mseq_strictMono f hf).monotone hik
  omega

lemma block_nonempty (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) (k : ℕ) :
    (block (Mseq f hf k) (Lseq f hf k)).Nonempty := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro h
  have hc := block_card_ge (Mseq f hf k) (Lseq f hf k) (Lseq_ge_two f hf k) (Mseq_ge_three_mul_Lseq f hf k)
  rw [h, Finset.card_empty] at hc
  have hL : 0 < Lseq f hf k := Lseq_pos f hf k
  have h3 : 3 ≤ Mseq f hf k / Lseq f hf k := by
    have := Nat.div_le_div_right (c := Lseq f hf k) (Mseq_ge_three_mul_Lseq f hf k)
    simpa [Nat.mul_div_cancel _ hL] using this
  omega

lemma infinite_of_unbounded {S : Set ℕ} (h : ∀ B : ℕ, ∃ x ∈ S, B < x) : S.Infinite := by
  intro hfin
  let B := hfin.toFinset.sup id
  obtain ⟨x, hxS, hBx⟩ := h B
  have hx_mem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hxS
  have hx_le : x ≤ B := Finset.le_sup (f := id) hx_mem
  omega

lemma no_div_sum_helper (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop)
    {i j k a b c : ℕ}
    (ha : a ∈ block (Mseq f hf i) (Lseq f hf i))
    (hb : b ∈ block (Mseq f hf j) (Lseq f hf j))
    (hc : c ∈ block (Mseq f hf k) (Lseq f hf k))
    (hab : a < b) (hac : a < c) (hjk : j ≤ k) :
    ¬ (a ∣ b + c) := by
  intro hdvd
  have hij : i ≤ j := by
    by_contra hlt
    push Not at hlt
    have := mem_block_lt_of_lt f hf hlt hb ha
    omega
  have ha_ge4 : 4 ≤ a := by
    rw [mem_block_iff] at ha
    have := Mseq_ge_three f hf i
    omega
  have ha_odd : a % 2 = 1 := by
    rw [mem_block_iff] at ha
    have h2 : 2 ∣ Lseq f hf i := two_dvd_Lseq f hf i
    have hmod : a % 2 = (a % Lseq f hf i) % 2 := (Nat.mod_mod_of_dvd a h2).symm
    rw [hmod, ha.2.2]
  by_cases hij_eq : i = j
  · subst hij_eq
    by_cases hik_eq : i = k
    · subst hik_eq
      rw [mem_block_iff] at ha hb hc
      have hb_odd : b % 2 = 1 := by
        have h2 : 2 ∣ Lseq f hf i := two_dvd_Lseq f hf i
        have hmod : b % 2 = (b % Lseq f hf i) % 2 := (Nat.mod_mod_of_dvd b h2).symm
        rw [hmod, hb.2.2]
      have hc_odd : c % 2 = 1 := by
        have h2 : 2 ∣ Lseq f hf i := two_dvd_Lseq f hf i
        have hmod : c % 2 = (c % Lseq f hf i) % 2 := (Nat.mod_mod_of_dvd c h2).symm
        rw [hmod, hc.2.2]
      rcases hdvd with ⟨t, ht⟩
      have ht_ge3 : 3 ≤ t := by
        by_contra hlt
        have hle : t ≤ 2 := by omega
        have : a * t ≤ a * 2 := Nat.mul_le_mul_left a hle
        omega
      have ht_le3 : t ≤ 3 := by
        by_contra hgt
        have hge : 4 ≤ t := by omega
        have : a * 4 ≤ a * t := Nat.mul_le_mul_left a hge
        omega
      have ht3 : t = 3 := by omega
      subst ht3
      omega
    · have hik : i < k := lt_of_le_of_ne hjk hik_eq
      have ha_dvd_Lk : a ∣ Lseq f hf k := mem_block_dvd_Lseq_of_lt f hf hik ha
      have hc_mod : c % a = 1 := by
        rw [mem_block_iff] at hc
        have hmod : c % a = (c % Lseq f hf k) % a := (Nat.mod_mod_of_dvd c ha_dvd_Lk).symm
        rw [hmod, hc.2.2, Nat.mod_eq_of_lt (by omega)]
      have hbc_mod : (b + c) % a = (b + 1) % a := by
        rw [Nat.add_mod, hc_mod, Nat.mod_add_mod]
      have hdvd_b1 : a ∣ b + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
        rw [← hbc_mod, hdvd]
      rw [mem_block_iff] at ha hb
      rcases hdvd_b1 with ⟨t, ht⟩
      have ht_ge2 : 2 ≤ t := by
        by_contra hlt
        have hle : t ≤ 1 := by omega
        have : a * t ≤ a * 1 := Nat.mul_le_mul_left a hle
        omega
      have : a * 2 ≤ a * t := Nat.mul_le_mul_left a ht_ge2
      omega
  · have hij_lt : i < j := lt_of_le_of_ne hij hij_eq
    have hik_lt : i < k := lt_of_lt_of_le hij_lt hjk
    have ha_dvd_Lj : a ∣ Lseq f hf j := mem_block_dvd_Lseq_of_lt f hf hij_lt ha
    have ha_dvd_Lk : a ∣ Lseq f hf k := mem_block_dvd_Lseq_of_lt f hf hik_lt ha
    have hb_mod : b % a = 1 := by
      rw [mem_block_iff] at hb
      have hmod : b % a = (b % Lseq f hf j) % a := (Nat.mod_mod_of_dvd b ha_dvd_Lj).symm
      rw [hmod, hb.2.2, Nat.mod_eq_of_lt (by omega)]
    have hc_mod : c % a = 1 := by
      rw [mem_block_iff] at hc
      have hmod : c % a = (c % Lseq f hf k) % a := (Nat.mod_mod_of_dvd c ha_dvd_Lk).symm
      rw [hmod, hc.2.2, Nat.mod_eq_of_lt (by omega)]
    have hbc_mod : (b + c) % a = 2 := by
      rw [Nat.add_mod, hb_mod, hc_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd
    omega

theorem erdos_12_variants_erdos_sarkozy (f : ℕ → ℕ) (hf : atTop.Tendsto f atTop) :
    ∃ A, IsGood A ∧ {N : ℕ | (N : ℝ) / f N < (A ∩ Icc 1 N).ncard}.Infinite := by
  let A : Set ℕ := ⋃ k : ℕ, (block (Mseq f hf k) (Lseq f hf k) : Set ℕ)
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · refine infinite_of_unbounded (fun B => ?_)
    obtain ⟨x, hx⟩ := block_nonempty f hf B
    refine ⟨x, Set.mem_iUnion.mpr ⟨B, hx⟩, ?_⟩
    rw [mem_block_iff] at hx
    have hB_le : B ≤ Mseq f hf B := (Mseq_strictMono f hf).id_le B
    omega
  · intro a ha b hb c hc hdvd hab hac
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hc with ⟨k, hk⟩
    exfalso
    rcases le_total j k with hjk | hkj
    · exact no_div_sum_helper f hf hi hj hk hab hac hjk hdvd
    · rw [add_comm] at hdvd
      exact no_div_sum_helper f hf hi hk hj hac hab hkj hdvd
  · refine infinite_of_unbounded (fun B => ?_)
    let k := B
    let N := 2 * Mseq f hf k
    refine ⟨N, ?_, ?_⟩
    · show (N : ℝ) / f N < (A ∩ Icc 1 N).ncard
      have hL_ge2 : 2 ≤ Lseq f hf k := Lseq_ge_two f hf k
      have hL_pos : 0 < Lseq f hf k := Lseq_pos f hf k
      have hML : 3 * Lseq f hf k ≤ Mseq f hf k := Mseq_ge_three_mul_Lseq f hf k
      have hcard_blk : Mseq f hf k / Lseq f hf k - 1 ≤ (block (Mseq f hf k) (Lseq f hf k)).card :=
        block_card_ge (Mseq f hf k) (Lseq f hf k) hL_ge2 hML
      have hsub : (block (Mseq f hf k) (Lseq f hf k) : Set ℕ) ⊆ A ∩ Icc 1 N := by
        intro x hx
        refine ⟨Set.mem_iUnion.mpr ⟨k, hx⟩, ?_⟩
        rw [Finset.mem_coe, mem_block_iff] at hx
        have := Mseq_ge_three f hf k
        exact ⟨by omega, hx.2.1⟩
      have hfin : (A ∩ Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
      have hncard : (block (Mseq f hf k) (Lseq f hf k)).card ≤ (A ∩ Icc 1 N).ncard := by
        have := Set.ncard_le_ncard hsub hfin
        simpa [Set.ncard_coe_finset] using this
      have hf_ge : 4 * Lseq f hf k ≤ f N := by
        dsimp [N]
        cases k with
        | zero => exact f_two_mul_nextM_ge f hf 0 2
        | succ k' => exact f_two_mul_nextM_ge f hf _ _
      have hf_pos : (0 : ℝ) < f N := by
        have : 0 < f N := by omega
        exact_mod_cast this
      rw [div_lt_iff₀ hf_pos]
      have hq3 : 3 ≤ Mseq f hf k / Lseq f hf k := by
        have := Nat.div_le_div_right (c := Lseq f hf k) hML
        simpa [Nat.mul_div_cancel _ hL_pos] using this
      have hM_lt : Mseq f hf k < (Mseq f hf k / Lseq f hf k + 1) * Lseq f hf k := by
        have hdiv : Lseq f hf k * (Mseq f hf k / Lseq f hf k) + Mseq f hf k % Lseq f hf k = Mseq f hf k :=
          Nat.div_add_mod (Mseq f hf k) (Lseq f hf k)
        have hmod := Nat.mod_lt (Mseq f hf k) hL_pos
        have hmul : (Mseq f hf k / Lseq f hf k + 1) * Lseq f hf k =
            Lseq f hf k * (Mseq f hf k / Lseq f hf k) + Lseq f hf k := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hnat : N < (Mseq f hf k / Lseq f hf k - 1) * (4 * Lseq f hf k) := by
        dsimp [N]
        have h1 : 2 * (Mseq f hf k / Lseq f hf k + 1) ≤ 4 * (Mseq f hf k / Lseq f hf k - 1) := by omega
        have h2 : 2 * ((Mseq f hf k / Lseq f hf k + 1) * Lseq f hf k) ≤
            (4 * (Mseq f hf k / Lseq f hf k - 1)) * Lseq f hf k := by
          have := Nat.mul_le_mul_right (Lseq f hf k) h1
          rw [Nat.mul_assoc] at this
          exact this
        have h3 : (4 * (Mseq f hf k / Lseq f hf k - 1)) * Lseq f hf k =
            (Mseq f hf k / Lseq f hf k - 1) * (4 * Lseq f hf k) := by
          rw [Nat.mul_comm 4, Nat.mul_assoc]
        omega
      have hnat2 : N < (A ∩ Icc 1 N).ncard * f N := by
        have hle1 : Mseq f hf k / Lseq f hf k - 1 ≤ (A ∩ Icc 1 N).ncard := le_trans hcard_blk hncard
        calc N < (Mseq f hf k / Lseq f hf k - 1) * (4 * Lseq f hf k) := hnat
          _ ≤ (A ∩ Icc 1 N).ncard * f N := Nat.mul_le_mul hle1 hf_ge
      exact_mod_cast hnat2
    · have hB_le : B ≤ Mseq f hf B := (Mseq_strictMono f hf).id_le B
      have hM3 : 3 ≤ Mseq f hf B := Mseq_ge_three f hf B
      dsimp [N, k]
      omega

#print axioms erdos_12_variants_erdos_sarkozy

end Erdos12Sarkozy
