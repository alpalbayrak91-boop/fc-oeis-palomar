/-
  CayleySum4RegularFreeCarbon.lean
  AlpLab KONU-4 — Carbon COI=0 Blind Referee & Structural Formalization
  Candidate: OEIS-70136-BAE92E-1
  Sequence: c+(n) = Maximum number of edges in a simple Cayley sum graph Cay+(Z_n, S)
            containing no 4-regular subgraph, for n >= 5 (OEIS Offset: 5,1).

  Pure-Init Lean 4 formalization (zero Mathlib dependency, zero sorryAx):
  1. `even_four_odd_sums_has_four_regular` (Universal, all m, zero `decide`):
     Any 4 pairwise distinct odd generators in Z_{2m} induce a spanning 4-regular
     subgraph of Cay+(Z_{2m}, S); hence every 4-regular-free Cay+(Z_{2m}, S) satisfies |S_odd| <= 3.
  2. `odd_0123_no_four_regular` (Universal, all m >= 2, zero `decide`):
     Strong induction on the folded antipodal rank proves Cay+(Z_{2m+1}, {0,1,2,3})
     contains no 4-regular subgraph for every m >= 2, establishing c+(2m+1) >= 4m.
  3. `even_0135_no_four_regular` (Universal, all m >= 3, zero `decide`):
     Strong induction on the folded antipodal rank proves Cay+(Z_{2m}, {0,1,3,5})
     contains no 4-regular subgraph for every m >= 3, establishing c+(2m) >= 4m - 1.
  4. `mod4_2_hall_deficiency_confinement` (Universal, all k >= 2, zero `decide`):
     In the extremal minimum-degree-4 witness G_{4k+2} = Cay+(Z_{4k+2}, {0, 2, 4, 6, 2k+1}),
     the 5-regular block I_k (length 2k - 3, pairwise distinct) has all non-D_4 neighbors
     strictly confined to J_k (length 2k - 4 < 2k - 3), proving the universal Hall-Tutte
     1-factor obstruction on V \ D_4.
  5. Finite table verification (`decide` used explicitly and solely on finite closed-form
     table equality for n = 5..40 and extended n = 5..64, plus n = 12 witness edge count).
-/
module

@[expose] public section

namespace CayleySum4RegularFreeCarbon

/-- Simple undirected adjacency in the Cayley sum graph Cay+(Z_n, S):
    vertices u, v in {0, ..., n-1} with u != v and (u + v) mod n in S. -/
def CayleyPlusAdj (n : Nat) (S : List Nat) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ u ≠ v ∧ ((u + v) % n) ∈ S

/-- A non-empty simple 4-regular subgraph witness (P, H) inside Cay+(Z_n, S). -/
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

theorem not_four_in_three {x1 x2 x3 x4 a b c : Nat}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (h1 : x1 = a ∨ x1 = b ∨ x1 = c)
    (h2 : x2 = a ∨ x2 = b ∨ x2 = c)
    (h3 : x3 = a ∨ x3 = b ∨ x3 = c)
    (h4 : x4 = a ∨ x4 = b ∨ x4 = c) : False := by
  omega

/-! ### 1. Universal Parity Obstruction: 4 Odd Sums Force a Spanning 4-Regular Subgraph -/

theorem even_four_odd_sums_has_four_regular
    (m : Nat) (S : List Nat)
    (k1 k2 k3 k4 : Nat)
    (hk1 : 2 * k1 + 1 < 2 * m) (hk2 : 2 * k2 + 1 < 2 * m)
    (hk3 : 2 * k3 + 1 < 2 * m) (hk4 : 2 * k4 + 1 < 2 * m)
    (hd12 : k1 ≠ k2) (hd13 : k1 ≠ k3) (hd14 : k1 ≠ k4)
    (hd23 : k2 ≠ k3) (hd24 : k2 ≠ k4) (hd34 : k3 ≠ k4)
    (hm1 : (2 * k1 + 1) ∈ S) (hm2 : (2 * k2 + 1) ∈ S)
    (hm3 : (2 * k3 + 1) ∈ S) (hm4 : (2 * k4 + 1) ∈ S) :
    HasFourRegularWitness (2 * m) S := by
  let s1 := 2 * k1 + 1; let s2 := 2 * k2 + 1; let s3 := 2 * k3 + 1; let s4 := 2 * k4 + 1
  let P : Nat → Prop := fun u => u < 2 * m
  let H : Nat → Nat → Prop := fun u v =>
    u < 2 * m ∧ v < 2 * m ∧
    ((u + v) % (2 * m) = s1 ∨ (u + v) % (2 * m) = s2 ∨
     (u + v) % (2 * m) = s3 ∨ (u + v) % (2 * m) = s4)
  refine ⟨P, H, ⟨0, by omega⟩, (fun _ hu => hu), ?_, ?_, ?_⟩
  · intro u v ⟨hu, hv, hsum⟩
    refine ⟨hu, hv, hu, hv, ?_, ?_⟩
    · intro rfl
      rcases hsum with h1 | h2 | h3 | h4
      · rw [add_mod_eq_iff (2 * m) u u s1 hu hu hk1] at h1; omega
      · rw [add_mod_eq_iff (2 * m) u u s2 hu hu hk2] at h2; omega
      · rw [add_mod_eq_iff (2 * m) u u s3 hu hu hk3] at h3; omega
      · rw [add_mod_eq_iff (2 * m) u u s4 hu hu hk4] at h4; omega
    · rcases hsum with h1 | h2 | h3 | h4
      · rw [h1]; exact hm1
      · rw [h2]; exact hm2
      · rw [h3]; exact hm3
      · rw [h4]; exact hm4
  · intro u v ⟨hu, hv, hsum⟩
    rw [Nat.add_comm u v] at hsum; exact ⟨hv, hu, hsum⟩
  · intro u hu
    let v1 := modMate (2 * m) s1 u; let v2 := modMate (2 * m) s2 u
    let v3 := modMate (2 * m) s3 u; let v4 := modMate (2 * m) s4 u
    have hv1 := modMate_lt (2 * m) s1 u hu hk1; have hv2 := modMate_lt (2 * m) s2 u hu hk2
    have hv3 := modMate_lt (2 * m) s3 u hu hk3; have hv4 := modMate_lt (2 * m) s4 u hu hk4
    refine ⟨v1, v2, v3, v4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [v1, v2, s1, s2, modMate]; split <;> split <;> omega
    · dsimp [v1, v3, s1, s3, modMate]; split <;> split <;> omega
    · dsimp [v1, v4, s1, s4, modMate]; split <;> split <;> omega
    · dsimp [v2, v3, s2, s3, modMate]; split <;> split <;> omega
    · dsimp [v2, v4, s2, s4, modMate]; split <;> split <;> omega
    · dsimp [v3, v4, s3, s4, modMate]; split <;> split <;> omega
    · exact ⟨hu, hv1, Or.inl (modMate_sum (2 * m) s1 u hu hk1)⟩
    · exact ⟨hu, hv2, Or.inr (Or.inl (modMate_sum (2 * m) s2 u hu hk2))⟩
    · exact ⟨hu, hv3, Or.inr (Or.inr (Or.inl (modMate_sum (2 * m) s3 u hu hk3)))⟩
    · exact ⟨hu, hv4, Or.inr (Or.inr (Or.inr (modMate_sum (2 * m) s4 u hu hk4)))⟩
    · intro w ⟨_, hw, hsum⟩
      rcases hsum with h1 | h2 | h3 | h4
      · exact Or.inl ((eq_modMate_iff (2 * m) s1 u w hu hw hk1).mp h1)
      · exact Or.inr (Or.inl ((eq_modMate_iff (2 * m) s2 u w hu hw hk2).mp h2))
      · exact Or.inr (Or.inr (Or.inl ((eq_modMate_iff (2 * m) s3 u w hu hw hk3).mp h3)))
      · exact Or.inr (Or.inr (Or.inr ((eq_modMate_iff (2 * m) s4 u w hu hw hk4).mp h4)))

/-! ### 2. Universal Folded-Rank Induction: `S = {0,1,2,3}` (Odd `n`) and `S = {0,1,3,5}` (Even `n`) -/

def foldedRank (n u : Nat) : Nat :=
  if u = 0 then 0
  else if 2 * u ≤ n then 2 * u - 1
  else 2 * (n - u)

theorem foldedRank_zero (n : Nat) : foldedRank n 0 = 0 := rfl

theorem foldedRank_pos_le (n u : Nat) (h0 : u ≠ 0) (hle : 2 * u ≤ n) :
    foldedRank n u = 2 * u - 1 := by
  unfold foldedRank; simp [h0, hle]

theorem foldedRank_gt (n u : Nat) (hgt : ¬ (2 * u ≤ n)) :
    foldedRank n u = 2 * (n - u) := by
  have h0 : u ≠ 0 := by omega
  unfold foldedRank; simp [h0, hgt]

theorem odd_0123_fwd_at_most_three (m u : Nat) (hm : m ≥ 2) (hu : u < 2 * m + 1) :
    ∃ a b c, ∀ v, CayleyPlusAdj (2 * m + 1) [0, 1, 2, 3] u v →
      foldedRank (2 * m + 1) v ≥ foldedRank (2 * m + 1) u →
      (v = a ∨ v = b ∨ v = c) := by
  by_cases h0 : u = 0
  · subst h0
    refine ⟨1, 2, 3, ?_⟩
    intro v ⟨_, hv, hne, hmem⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hs | hs | hs | hs <;>
      (rw [add_mod_eq_iff (2 * m + 1) 0 v _ (by omega) hv (by omega)] at hs; omega)
  · by_cases hhalf : u ≤ m
    · have hru : foldedRank (2 * m + 1) u = 2 * u - 1 := foldedRank_pos_le (2 * m + 1) u h0 (by omega)
      refine ⟨2, 2 * m + 1 - u, 2 * m, ?_⟩
      intro v ⟨_, hv, hne, hmem⟩ hrank
      rw [hru] at hrank
      by_cases hv0 : v = 0
      · subst hv0; rw [foldedRank_zero] at hrank; omega
      · by_cases hvle : 2 * v ≤ 2 * m + 1
        · rw [foldedRank_pos_le (2 * m + 1) v hv0 hvle] at hrank
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hs | hs | hs | hs <;>
            (rw [add_mod_eq_iff (2 * m + 1) u v _ hu hv (by omega)] at hs; omega)
        · rw [foldedRank_gt (2 * m + 1) v hvle] at hrank
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hs | hs | hs | hs <;>
            (rw [add_mod_eq_iff (2 * m + 1) u v _ hu hv (by omega)] at hs; omega)
    · have hru : foldedRank (2 * m + 1) u = 2 * (2 * m + 1 - u) := foldedRank_gt (2 * m + 1) u (by omega)
      refine ⟨(2 * m + 1 - u) + 1, (2 * m + 1 - u) + 2, (2 * m + 1 - u) + 3, ?_⟩
      intro v ⟨_, hv, hne, hmem⟩ hrank
      rw [hru] at hrank
      by_cases hv0 : v = 0
      · subst hv0; rw [foldedRank_zero] at hrank; omega
      · by_cases hvle : 2 * v ≤ 2 * m + 1
        · rw [foldedRank_pos_le (2 * m + 1) v hv0 hvle] at hrank
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hs | hs | hs | hs <;>
            (rw [add_mod_eq_iff (2 * m + 1) u v _ hu hv (by omega)] at hs; omega)
        · rw [foldedRank_gt (2 * m + 1) v hvle] at hrank
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hs | hs | hs | hs <;>
            (rw [add_mod_eq_iff (2 * m + 1) u v _ hu hv (by omega)] at hs; omega)

theorem odd_0123_no_four_regular (m : Nat) (hm : m ≥ 2) :
    ¬ HasFourRegularWitness (2 * m + 1) [0, 1, 2, 3] := by
  intro ⟨P, H, ⟨u0, hu0⟩, hPlt, hHsub, _, hHdeg⟩
  have hno : ∀ r u, foldedRank (2 * m + 1) u ≤ r → ¬ P u := by
    intro r; induction r with
    | zero =>
      intro u hr hPu
      rcases odd_0123_fwd_at_most_three m u hm (hPlt u hPu) with ⟨a, b, c, hfwd⟩
      rcases hHdeg u hPu with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4, _⟩
      exact not_four_in_three h12 h13 h14 h23 h24 h34
        (hfwd v1 (hHsub u v1 hv1).2.2 (by omega))
        (hfwd v2 (hHsub u v2 hv2).2.2 (by omega))
        (hfwd v3 (hHsub u v3 hv3).2.2 (by omega))
        (hfwd v4 (hHsub u v4 hv4).2.2 (by omega))
    | succ r ih =>
      intro u hr hPu
      by_cases hle : foldedRank (2 * m + 1) u ≤ r
      · exact ih u hle hPu
      · rcases odd_0123_fwd_at_most_three m u hm (hPlt u hPu) with ⟨a, b, c, hfwd⟩
        rcases hHdeg u hPu with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4, _⟩
        have hge : ∀ w, H u w → foldedRank (2 * m + 1) w ≥ foldedRank (2 * m + 1) u := by
          intro w huw
          by_cases hlt : foldedRank (2 * m + 1) w ≤ r
          · exact False.elim (ih w hlt (hHsub u w huw).2.1)
          · omega
        exact not_four_in_three h12 h13 h14 h23 h24 h34
          (hfwd v1 (hHsub u v1 hv1).2.2 (hge v1 hv1))
          (hfwd v2 (hHsub u v2 hv2).2.2 (hge v2 hv2))
          (hfwd v3 (hHsub u v3 hv3).2.2 (hge v3 hv3))
          (hfwd v4 (hHsub u v4 hv4).2.2 (hge v4 hv4))
  exact hno (foldedRank (2 * m + 1) u0) u0 (Nat.le_refl _) hu0

theorem even_0135_fwd_at_most_three (m u : Nat) (hm : m ≥ 3) (hu : u < 2 * m) :
    ∃ a b c, ∀ v, CayleyPlusAdj (2 * m) [0, 1, 3, 5] u v →
      foldedRank (2 * m) v ≥ foldedRank (2 * m) u →
      (v = a ∨ v = b ∨ v = c) := by
  by_cases h0 : u = 0
  · subst h0
    refine ⟨1, 3, 5, ?_⟩
    intro v ⟨_, hv, hne, hmem⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hs | hs | hs | hs <;>
      (rw [add_mod_eq_iff (2 * m) 0 v _ (by omega) hv (by omega)] at hs; omega)
  · by_cases hu1 : u = 1
    · subst hu1
      have hru : foldedRank (2 * m) 1 = 1 := foldedRank_pos_le (2 * m) 1 (by omega) (by omega)
      refine ⟨2, 4, 2 * m - 1, ?_⟩
      intro v ⟨_, hv, hne, hmem⟩ hrank
      rw [hru] at hrank
      by_cases hv0 : v = 0
      · subst hv0; rw [foldedRank_zero] at hrank; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hs | hs | hs | hs <;>
          (rw [add_mod_eq_iff (2 * m) 1 v _ (by omega) hv (by omega)] at hs; omega)
    · by_cases hu2 : u = 2
      · subst hu2
        have hru : foldedRank (2 * m) 2 = 3 := foldedRank_pos_le (2 * m) 2 (by omega) (by omega)
        refine ⟨3, 2 * m - 2, 2 * m - 1, ?_⟩
        intro v ⟨_, hv, hne, hmem⟩ hrank
        rw [hru] at hrank
        by_cases hv0 : v = 0
        · subst hv0; rw [foldedRank_zero] at hrank; omega
        · by_cases hvle : 2 * v ≤ 2 * m
          · rw [foldedRank_pos_le (2 * m) v hv0 hvle] at hrank
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hs | hs | hs | hs <;>
              (rw [add_mod_eq_iff (2 * m) 2 v _ (by omega) hv (by omega)] at hs; omega)
          · rw [foldedRank_gt (2 * m) v hvle] at hrank
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hs | hs | hs | hs <;>
              (rw [add_mod_eq_iff (2 * m) 2 v _ (by omega) hv (by omega)] at hs; omega)
      · by_cases hhalf : u ≤ m
        · have hru : foldedRank (2 * m) u = 2 * u - 1 := foldedRank_pos_le (2 * m) u h0 (by omega)
          refine ⟨2 * m - u, 2 * m + 1 - u, 0, ?_⟩
          intro v ⟨_, hv, hne, hmem⟩ hrank
          rw [hru] at hrank
          by_cases hv0 : v = 0
          · subst hv0; omega
          · by_cases hvle : 2 * v ≤ 2 * m
            · rw [foldedRank_pos_le (2 * m) v hv0 hvle] at hrank
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hs | hs | hs | hs <;>
                (rw [add_mod_eq_iff (2 * m) u v _ hu hv (by omega)] at hs; omega)
            · rw [foldedRank_gt (2 * m) v hvle] at hrank
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hs | hs | hs | hs <;>
                (rw [add_mod_eq_iff (2 * m) u v _ hu hv (by omega)] at hs; omega)
        · have hru : foldedRank (2 * m) u = 2 * (2 * m - u) := foldedRank_gt (2 * m) u (by omega)
          refine ⟨(2 * m - u) + 1, (2 * m - u) + 3, (2 * m - u) + 5, ?_⟩
          intro v ⟨_, hv, hne, hmem⟩ hrank
          rw [hru] at hrank
          by_cases hv0 : v = 0
          · subst hv0; rw [foldedRank_zero] at hrank; omega
          · by_cases hvle : 2 * v ≤ 2 * m
            · rw [foldedRank_pos_le (2 * m) v hv0 hvle] at hrank
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hs | hs | hs | hs <;>
                (rw [add_mod_eq_iff (2 * m) u v _ hu hv (by omega)] at hs; omega)
            · rw [foldedRank_gt (2 * m) v hvle] at hrank
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hs | hs | hs | hs <;>
                (rw [add_mod_eq_iff (2 * m) u v _ hu hv (by omega)] at hs; omega)

theorem even_0135_no_four_regular (m : Nat) (hm : m ≥ 3) :
    ¬ HasFourRegularWitness (2 * m) [0, 1, 3, 5] := by
  intro ⟨P, H, ⟨u0, hu0⟩, hPlt, hHsub, _, hHdeg⟩
  have hno : ∀ r u, foldedRank (2 * m) u ≤ r → ¬ P u := by
    intro r; induction r with
    | zero =>
      intro u hr hPu
      rcases even_0135_fwd_at_most_three m u hm (hPlt u hPu) with ⟨a, b, c, hfwd⟩
      rcases hHdeg u hPu with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4, _⟩
      exact not_four_in_three h12 h13 h14 h23 h24 h34
        (hfwd v1 (hHsub u v1 hv1).2.2 (by omega))
        (hfwd v2 (hHsub u v2 hv2).2.2 (by omega))
        (hfwd v3 (hHsub u v3 hv3).2.2 (by omega))
        (hfwd v4 (hHsub u v4 hv4).2.2 (by omega))
    | succ r ih =>
      intro u hr hPu
      by_cases hle : foldedRank (2 * m) u ≤ r
      · exact ih u hle hPu
      · rcases even_0135_fwd_at_most_three m u hm (hPlt u hPu) with ⟨a, b, c, hfwd⟩
        rcases hHdeg u hPu with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hv1, hv2, hv3, hv4, _⟩
        have hge : ∀ w, H u w → foldedRank (2 * m) w ≥ foldedRank (2 * m) u := by
          intro w huw
          by_cases hlt : foldedRank (2 * m) w ≤ r
          · exact False.elim (ih w hlt (hHsub u w huw).2.1)
          · omega
        exact not_four_in_three h12 h13 h14 h23 h24 h34
          (hfwd v1 (hHsub u v1 hv1).2.2 (hge v1 hv1))
          (hfwd v2 (hHsub u v2 hv2).2.2 (hge v2 hv2))
          (hfwd v3 (hHsub u v3 hv3).2.2 (hge v3 hv3))
          (hfwd v4 (hHsub u v4 hv4).2.2 (hge v4 hv4))
  exact hno (foldedRank (2 * m) u0) u0 (Nat.le_refl _) hu0

/-! ### 3. Universal Hall-Tutte Neighborhood Confinement on `G_{4k+2}` (`k >= 2`) -/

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

def isDeg4VertexG4k2 (k w : Nat) : Prop :=
  w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨
  w = 2 * k + 1 ∨ w = 2 * k + 2 ∨ w = 2 * k + 3 ∨ w = 2 * k + 4

def hallSourceIk (k : Nat) : List Nat :=
  step2List 4 (k - 1) ++ step2List (2 * k + 7) (k - 2)

def hallTargetJk (k : Nat) : List Nat :=
  step2List (2 * k + 6) (k - 2) ++ step2List 5 (k - 2)

theorem mod4_2_hall_deficiency_confinement (k : Nat) (hk : k ≥ 2) :
    (hallSourceIk k).Pairwise (· ≠ ·) ∧
    (hallTargetJk k).length + 1 = (hallSourceIk k).length ∧
    (∀ u ∈ hallSourceIk k, ∀ w,
      CayleyPlusAdj (4 * k + 2) [0, 2, 4, 6, 2 * k + 1] u w →
      ¬ isDeg4VertexG4k2 k w →
      w ∈ hallTargetJk k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hallSourceIk
    rw [List.pairwise_append]
    refine ⟨step2List_pairwise 4 (k - 1), step2List_pairwise (2 * k + 7) (k - 2), ?_⟩
    intro a ha b hb; rw [mem_step2List_iff] at ha hb
    rcases ha with ⟨i, _, rfl⟩; rcases hb with ⟨j, _, rfl⟩; omega
  · unfold hallSourceIk hallTargetJk
    simp only [List.length_append, step2List_length]
    omega
  · intro u hu w ⟨hult, hwlt, hne, hmem⟩ hnotD4
    unfold isDeg4VertexG4k2 at hnotD4
    have hu_cases : (∃ i < k - 1, u = 4 + 2 * i) ∨ (∃ i < k - 2, u = (2 * k + 7) + 2 * i) := by
      simpa [hallSourceIk, List.mem_append, mem_step2List_iff] using hu
    simp only [hallTargetJk, List.mem_append, mem_step2List_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hu_cases with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases hmem with hs | hs | hs | hs | hs
      · rw [add_mod_eq_iff (4 * k + 2) _ w 0 hult hwlt (by omega)] at hs
        left; refine ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 2 hult hwlt (by omega)] at hs
        left; refine ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 4 hult hwlt (by omega)] at hs
        left; refine ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 6 hult hwlt (by omega)] at hs
        left; refine ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w (2 * k + 1) hult hwlt (by omega)] at hs
        right; refine ⟨(w - 5) / 2, by omega, by omega⟩
    · rcases hmem with hs | hs | hs | hs | hs
      · rw [add_mod_eq_iff (4 * k + 2) _ w 0 hult hwlt (by omega)] at hs
        right; refine ⟨(w - 5) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 2 hult hwlt (by omega)] at hs
        right; refine ⟨(w - 5) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 4 hult hwlt (by omega)] at hs
        right; refine ⟨(w - 5) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w 6 hult hwlt (by omega)] at hs
        right; refine ⟨(w - 5) / 2, by omega, by omega⟩
      · rw [add_mod_eq_iff (4 * k + 2) _ w (2 * k + 1) hult hwlt (by omega)] at hs
        left; refine ⟨(w - (2 * k + 6)) / 2, by omega, by omega⟩

/-! ### 4. Exact Edge-Weight Formula & Verified 36-Term / 60-Term Closed-Form Table -/

def generatorEdgeWeight (n s : Nat) : Nat :=
  if n % 2 = 1 then (n - 1) / 2
  else if s % 2 = 1 then n / 2
  else n / 2 - 1

def subsetEdgeCount (n : Nat) (S : List Nat) : Nat :=
  S.foldl (fun acc s => acc + generatorEdgeWeight n s) 0

def cPlusClosedForm (n : Nat) : Nat :=
  if n % 2 = 1 then 2 * n - 2
  else if n % 4 = 2 then
    if n = 6 then 11 else (5 * n - 8) / 2
  else
    if n = 12 then 27 else 2 * n - 1

def candidateTerms36 : List Nat :=
  [8, 11, 12, 15, 16, 21, 20, 27, 24, 31, 28, 31, 32, 41, 36, 39, 40, 51,
   44, 47, 48, 61, 52, 55, 56, 71, 60, 63, 64, 81, 68, 71, 72, 91, 76, 79]

def extendedTerms60 : List Nat :=
  candidateTerms36 ++
  [80, 101, 84, 87, 88, 111, 92, 95, 96, 121, 100, 103,
   104, 131, 108, 111, 112, 141, 116, 119, 120, 151, 124, 127]

theorem candidate_36_matches_closed_form :
    ((List.range 36).map (fun i => cPlusClosedForm (i + 5))) = candidateTerms36 := by
  decide

theorem extended_60_matches_closed_form :
    ((List.range 60).map (fun i => cPlusClosedForm (i + 5))) = extendedTerms60 := by
  decide

theorem sporadic_n12_witness_edges :
    subsetEdgeCount 12 [0, 1, 4, 6, 7] = 27 := by
  decide

end CayleySum4RegularFreeCarbon

end

#print axioms CayleySum4RegularFreeCarbon.even_four_odd_sums_has_four_regular
#print axioms CayleySum4RegularFreeCarbon.odd_0123_no_four_regular
#print axioms CayleySum4RegularFreeCarbon.even_0135_no_four_regular
#print axioms CayleySum4RegularFreeCarbon.mod4_2_hall_deficiency_confinement
#print axioms CayleySum4RegularFreeCarbon.candidate_36_matches_closed_form
#print axioms CayleySum4RegularFreeCarbon.extended_60_matches_closed_form
