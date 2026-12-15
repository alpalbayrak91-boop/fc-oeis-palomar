module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Erdos12ResidueExclusion

abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b → a < c → b = c

theorem isGood_not_dvd_add {A : Set ℕ} (hA : IsGood A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a < b) (hac : a < c) (hbc : b ≠ c) :
    ¬ (a ∣ b + c) := by
  intro hdvd
  exact hbc (hA.2 a ha b hb c hc hdvd hab hac)

theorem isGood_complementary_residue_disjoint {A : Set ℕ} (hA : IsGood A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a < b) (hac : a < c) (hbc : b ≠ c) :
    b % a + c % a ≠ a := by
  intro hsum
  have hdvd : a ∣ b + c := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum, Nat.mod_self]
  exact isGood_not_dvd_add hA ha hb hc hab hac hbc hdvd

/-- Modular complementary-residue exclusion for any `IsGood` set `A`:
for any `a ∈ A` with `2 ≤ a` and any finite `S ⊆ A ∩ (a, ∞)`, the residue set
`R = S.image (· % a)` satisfies `2 * R.card ≤ a + 2` (i.e. `R.card ≤ a / 2 + 1`).
This is the core local modular obstruction behind Erdős–Sárközy (1970). -/
theorem isGood_residue_card_le_half {A : Set ℕ} (hA : IsGood A)
    {a : ℕ} (ha : a ∈ A) (ha2 : 2 ≤ a)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ A ∧ a < x) :
    2 * (S.image (· % a)).card ≤ a + 2 := by
  classical
  set R := S.image (· % a)
  set Rnz := R.erase 0 with hRnz_def
  set Rsym := Rnz.image (fun r => a - r)
  have hRnz_bounds : ∀ r ∈ Rnz, 1 ≤ r ∧ r < a := by
    intro r hr
    have hne : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hrR : r ∈ R := (Finset.mem_erase.mp hr).2
    rcases Finset.mem_image.mp hrR with ⟨x, _, rfl⟩
    exact ⟨by omega, Nat.mod_lt x (by omega)⟩
  have hRsym_bounds : ∀ r ∈ Rsym, 1 ≤ r ∧ r < a := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    have hub := hRnz_bounds u hu
    omega
  have h_union_sub : Rnz ∪ Rsym ⊆ Finset.Ico 1 a := by
    intro r hr
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hr with h1 | h2
    · exact hRnz_bounds r h1
    · exact hRsym_bounds r h2
  have h_union_card : (Rnz ∪ Rsym).card ≤ a - 1 := by
    have := Finset.card_le_card h_union_sub
    simpa [Nat.card_Ico] using this
  have h_inter_sub : Rnz ∩ Rsym ⊆ {a / 2} := by
    intro r hr
    rw [Finset.mem_singleton]
    have hr1 : r ∈ Rnz := (Finset.mem_inter.mp hr).1
    have hr2 : r ∈ Rsym := (Finset.mem_inter.mp hr).2
    have hr_lt : r < a := (hRnz_bounds r hr1).2
    rcases Finset.mem_image.mp hr2 with ⟨u, hu, hru⟩
    have hu_b := hRnz_bounds u hu
    by_cases heq : r = u
    · omega
    · exfalso
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hr1).2 with ⟨b, hbS, hbmod⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hu).2 with ⟨c, hcS, hcmod⟩
      have hbc : b ≠ c := by
        intro h
        subst h
        exact heq (by omega)
      have hsum : b % a + c % a = a := by omega
      exact isGood_complementary_residue_disjoint hA ha (hS b hbS).1 (hS c hcS).1
        (hS b hbS).2 (hS c hcS).2 hbc hsum
  have h_inter_card : (Rnz ∩ Rsym).card ≤ 1 := by
    have := Finset.card_le_card h_inter_sub
    simpa using this
  have h_sym_card : Rsym.card = Rnz.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxb := hRnz_bounds x hx
    have hyb := hRnz_bounds y hy
    dsimp at hxy
    omega
  have h_add := Finset.card_union_add_card_inter Rnz Rsym
  have h_R_le : R.card ≤ Rnz.card + 1 := by
    by_cases h0 : (0 : ℕ) ∈ R
    · have h1 : (R.erase 0).card + 1 = R.card := Finset.card_erase_add_one h0
      rw [← hRnz_def] at h1
      omega
    · have h1 : R.erase 0 = R := Finset.erase_eq_of_notMem h0
      rw [← hRnz_def] at h1
      rw [h1]
      omega
  omega

#print axioms isGood_not_dvd_add
#print axioms isGood_complementary_residue_disjoint
#print axioms isGood_residue_card_le_half

end Erdos12ResidueExclusion
