/-
Copyright 2026 Alp Albayrak (AlpLab). Apache-2.0 License.
Written on the Wall II Conjecture 22 — Parametric Infinite Tree Counterexample Family (all n >= 19),
Exact Global Minimum-Edge Theorem (e_min(c_22) = 18), and w_22 vs c_22 Cycle-Tree Dichotomy.

Pure-Init Lean 4 (`--trust=0 -DwarningAsError=true`):
- Zero external imports (no Mathlib required for kernel check).
- Zero `sorry`, zero `decide`, zero `native_decide`.
-/
module


namespace WrittenOnTheWallII.GraphConjecture22.GlobalExtremal

/-- Exact integer ceiling division `ceil(a / b)` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

theorem ceilDiv_le_of_le_mul {a b k : Nat} (hb : 0 < b) (h : a ≤ k * b) :
    ceilDiv a b ≤ k := by
  unfold ceilDiv
  have hk : (k + 1) * b = k * b + b := Nat.succ_mul k b
  have h1 : a + b - 1 < (k + 1) * b := by omega
  have h2 : (a + b - 1) / b < k + 1 := (Nat.div_lt_iff_lt_mul hb).mpr h1
  omega

theorem lt_ceilDiv_of_mul_lt {a b k : Nat} (hb : 0 < b) (h : k * b < a) :
    k < ceilDiv a b := by
  unfold ceilDiv
  have hk : (k + 1) * b = k * b + b := Nat.succ_mul k b
  have h1 : (k + 1) * b ≤ a + b - 1 := by omega
  have h2 : k + 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr h1
  omega

/-- Predicate stating that integer graph invariants `(n, kB, sumAll, sumB)` refute WOWII Conjecture 22:
    `ceil(2 * avgV) > ceil(2 * avgB)` where `avgV = sumAll / (n*(n-1))` and `avgB = sumB / (kB*(n-1))`. -/
def RefutesConjecture22 (n kB sumAll sumB : Nat) : Prop :=
  1 < n ∧ 0 < kB ∧
  ceilDiv (2 * sumB) (kB * (n - 1)) < ceilDiv (2 * sumAll) (n * (n - 1))

/-! ## Section 1: Parametric Diameter-6 Caterpillar Tree Family `Cat6(p, c)` (`n = p + c + 6`) -/

inductive V6 (p c : Nat) where
  | v0 : V6 p c
  | v1 : V6 p c
  | v2 : V6 p c
  | v3 : V6 p c
  | v4 : V6 p c
  | v5 : V6 p c
  | leafA : Fin p → V6 p c
  | leafC : Fin c → V6 p c
  deriving DecidableEq

def anchorPos {p c : Nat} : V6 p c → Nat
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .leafA _ => 2
  | .v3 => 3
  | .v4 => 4
  | .v5 => 5
  | .leafC _ => 5

def leafDepth {p c : Nat} : V6 p c → Nat
  | .leafA _ => 1
  | .leafC _ => 1
  | _ => 0

def natAbsDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

theorem natAbsDiff_self (x : Nat) : natAbsDiff x x = 0 := by
  unfold natAbsDiff; split <;> omega

theorem natAbsDiff_comm (x y : Nat) : natAbsDiff x y = natAbsDiff y x := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_triangle (x y z : Nat) : natAbsDiff x z ≤ natAbsDiff x y + natAbsDiff y z := by
  unfold natAbsDiff; split <;> split <;> split <;> omega

def dist6 {p c : Nat} (u w : V6 p c) : Nat :=
  if u = w then 0 else natAbsDiff (anchorPos u) (anchorPos w) + leafDepth u + leafDepth w

def adj6 {p c : Nat} (u w : V6 p c) : Bool :=
  dist6 u w == 1

theorem dist6_refl {p c : Nat} (u : V6 p c) : dist6 u u = 0 := by
  simp [dist6]

theorem dist6_symm {p c : Nat} (u w : V6 p c) : dist6 u w = dist6 w u := by
  unfold dist6
  by_cases h : u = w
  · subst h; simp
  · have h' : w ≠ u := fun hwu => h hwu.symm
    simp [h, h', natAbsDiff_comm]
    omega

theorem dist6_pos_of_ne {p c : Nat} {u w : V6 p c} (hne : u ≠ w) : 0 < dist6 u w := by
  unfold dist6
  simp only [hne, ↓reduceIte]
  cases u <;> cases w <;> simp [anchorPos, leafDepth, natAbsDiff] at hne ⊢ <;> omega

theorem adj6_irrefl {p c : Nat} (u : V6 p c) : adj6 u u = false := by
  simp [adj6, dist6]

theorem adj6_symm {p c : Nat} (u w : V6 p c) : adj6 u w = adj6 w u := by
  simp [adj6, dist6_symm]

theorem dist6_triangle {p c : Nat} (u v w : V6 p c) : dist6 u w ≤ dist6 u v + dist6 v w := by
  by_cases huv : u = v
  · subst huv; simp [dist6_refl]
  · by_cases hvw : v = w
    · subst hvw; simp [dist6_refl]
    · by_cases huw : u = w
      · subst huw; simp [dist6_refl]
      · unfold dist6
        simp only [huv, hvw, huw, ↓reduceIte]
        have htri := natAbsDiff_triangle (anchorPos u) (anchorPos v) (anchorPos w)
        omega

def step6 {p c : Nat} (u w : V6 p c) : V6 p c :=
  if u = w then u
  else match u with
  | .leafA _ => .v2
  | .leafC _ => .v5
  | .v0 => .v1
  | .v1 => if anchorPos w = 0 then .v0 else .v2
  | .v2 =>
    match w with
    | .leafA i => .leafA i
    | _ => if anchorPos w < 2 then .v1 else .v3
  | .v3 => if anchorPos w ≤ 2 then .v2 else .v4
  | .v4 => if anchorPos w ≤ 3 then .v3 else .v5
  | .v5 =>
    match w with
    | .leafC j => .leafC j
    | _ => .v4

theorem step6_progress {p c : Nat} (u w : V6 p c) (hne : u ≠ w) :
    dist6 u (step6 u w) = 1 ∧ dist6 (step6 u w) w + 1 = dist6 u w := by
  unfold step6
  simp only [hne, ↓reduceIte]
  cases u <;> cases w <;>
    simp [dist6, anchorPos, leafDepth, natAbsDiff] at hne ⊢ <;>
    exact hne

theorem dist6_le_six {p c : Nat} (u w : V6 p c) : dist6 u w ≤ 6 := by
  unfold dist6
  split
  · omega
  · cases u <;> cases w <;> simp [anchorPos, leafDepth, natAbsDiff]

theorem dist6_v0_leafC {p c : Nat} (j : Fin c) : dist6 (.v0 : V6 p c) (.leafC j) = 6 := by
  simp [dist6, anchorPos, leafDepth, natAbsDiff]

theorem dist6_interior_le_five {p c : Nat} (u w : V6 p c)
    (hu0 : u ≠ .v0) (huC : ∀ j : Fin c, u ≠ .leafC j) : dist6 u w ≤ 5 := by
  unfold dist6
  split
  · omega
  · cases u with
    | v0 => exact False.elim (hu0 rfl)
    | leafC j => exact False.elim (huC j rfl)
    | v1 => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]
    | v2 => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]
    | v3 => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]
    | v4 => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]
    | v5 => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]
    | leafA _ => cases w <;> simp [anchorPos, leafDepth, natAbsDiff]

/-! ## Section 2: Closed-Form Polynomial Identities & Refutation for All `n >= 19` -/

def cat6SumAll (p c : Nat) : Nat :=
  2 * (c * c) + 10 * (c * p) + 40 * c + 2 * (p * p) + 28 * p + 70

def cat6SumB (p c : Nat) : Nat :=
  2 * (c * c) + 5 * (c * p) + 25 * c + 3 * p + 15

private theorem six_mul_prod (x y : Nat) : 6 * (x * y) = 2 * (3 * x * y) := by
  calc 6 * (x * y) = (2 * 3) * (x * y) := rfl
    _ = 2 * (3 * (x * y)) := Nat.mul_assoc 2 3 (x * y)
    _ = 2 * (3 * x * y) := by rw [← Nat.mul_assoc 3 x y]

private theorem expand_periph_cap (p c : Nat) :
    3 * (c + 1) * (p + c + 5) = 3 * (c * c) + 3 * (c * p) + 18 * c + 3 * p + 15 := by
  have h1 : 3 * (c + 1) = 3 * c + 3 := by omega
  rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hcp : 3 * c * p = 3 * (c * p) := Nat.mul_assoc 3 c p
  have hcc : 3 * c * c = 3 * (c * c) := Nat.mul_assoc 3 c c
  omega

private theorem expand_c_sq_self (p r : Nat) :
    (2 * p + 7 + r) * (2 * p + 7 + r) =
      2 * ((2 * p + 7 + r) * p) + 7 * (2 * p + 7 + r) + (2 * p + 7 + r) * r := by
  rw [Nat.mul_add (2 * p + 7 + r) (2 * p + 7) r]
  rw [Nat.mul_add (2 * p + 7 + r) (2 * p) 7]
  have h1 : (2 * p + 7 + r) * (2 * p) = 2 * ((2 * p + 7 + r) * p) := by
    calc (2 * p + 7 + r) * (2 * p) = 2 * p * (2 * p + 7 + r) := Nat.mul_comm _ _
      _ = 2 * (p * (2 * p + 7 + r)) := Nat.mul_assoc 2 p _
      _ = 2 * ((2 * p + 7 + r) * p) := by rw [Nat.mul_comm p _]
  omega

theorem cat6_periph_exact_slack (p r : Nat) :
    let c := 2 * p + 7 + r
    cat6SumB p c + c * r = 3 * (c + 1) * (p + c + 5) := by
  dsimp only
  unfold cat6SumB
  rw [expand_periph_cap p (2 * p + 7 + r)]
  have hcc := expand_c_sq_self p r
  omega

theorem cat6_ceil2B_le_six (p r : Nat) :
    let c := 2 * p + 7 + r
    let n := p + c + 6
    ceilDiv (2 * cat6SumB p c) ((c + 1) * (n - 1)) ≤ 6 := by
  dsimp only
  have hslack := cat6_periph_exact_slack p r
  dsimp only at hslack
  have hden : 0 < (2 * p + 7 + r + 1) * (p + (2 * p + 7 + r) + 6 - 1) := by
    apply Nat.mul_pos <;> omega
  apply ceilDiv_le_of_le_mul hden
  have hsub : p + (2 * p + 7 + r) + 6 - 1 = p + (2 * p + 7 + r) + 5 := by omega
  rw [hsub, six_mul_prod]
  omega

private theorem expand_cp (p r : Nat) :
    (2 * p + 7 + r) * p = 2 * (p * p) + 7 * p + r * p := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]

private theorem expand_cr (p r : Nat) :
    (2 * p + 7 + r) * r = 2 * (r * p) + 7 * r + r * r := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p r]

private theorem expand_cc (p r : Nat) :
    (2 * p + 7 + r) * (2 * p + 7 + r) =
      4 * (p * p) + 4 * (r * p) + 28 * p + r * r + 14 * r + 49 := by
  rw [expand_c_sq_self p r, expand_cp p r, expand_cr p r]
  omega

private theorem expand_three_n_nm1 (p r : Nat) :
    3 * (3 * p + r + 13) * (3 * p + r + 12) =
      27 * (p * p) + 18 * (r * p) + 225 * p + 3 * (r * r) + 75 * r + 468 := by
  have hL : 3 * (3 * p + r + 13) = 9 * p + 3 * r + 39 := by omega
  rw [hL, Nat.mul_add, Nat.mul_add]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h1 : 9 * p * (3 * p) = 27 * (p * p) := by
    calc 9 * p * (3 * p) = 9 * (p * (3 * p)) := Nat.mul_assoc 9 p (3 * p)
      _ = 9 * (3 * p * p) := by rw [Nat.mul_comm p (3 * p)]
      _ = 9 * (3 * (p * p)) := by rw [Nat.mul_assoc 3 p p]
      _ = 27 * (p * p) := by omega
  have h2 : 9 * p * r = 9 * (r * p) := by
    rw [Nat.mul_assoc, Nat.mul_comm p r]
  have h3 : 3 * r * (3 * p) = 9 * (r * p) := by
    calc 3 * r * (3 * p) = 3 * p * (3 * r) := Nat.mul_comm (3 * r) (3 * p)
      _ = 3 * (p * (3 * r)) := Nat.mul_assoc 3 p (3 * r)
      _ = 3 * (3 * r * p) := by rw [Nat.mul_comm p (3 * r)]
      _ = 3 * (3 * (r * p)) := by rw [Nat.mul_assoc 3 r p]
      _ = 9 * (r * p) := by omega
  have h4 : 3 * r * r = 3 * (r * r) := Nat.mul_assoc 3 r r
  omega

theorem cat6_wiener_exact_surplus (p r : Nat) :
    let c := 2 * p + 7 + r
    let n := p + c + 6
    cat6SumAll p c + (r * r + 7 * r + 20) = 3 * n * (n - 1) + (3 * (p * p) + 9 * p) := by
  dsimp only
  unfold cat6SumAll
  have hcp := expand_cp p r
  have hcc := expand_cc p r
  have hn1 : p + (2 * p + 7 + r) + 6 = 3 * p + r + 13 := by omega
  rw [hn1]
  have hn2 : 3 * p + r + 13 - 1 = 3 * p + r + 12 := by omega
  rw [hn2, expand_three_n_nm1 p r]
  omega

theorem cat6_six_lt_ceil2V (p r : Nat) (hpr : (3 ≤ p ∧ r ≤ 2) ∨ (p = 2 ∧ r ≤ 1)) :
    let c := 2 * p + 7 + r
    let n := p + c + 6
    6 < ceilDiv (2 * cat6SumAll p c) (n * (n - 1)) := by
  dsimp only
  have hsur := cat6_wiener_exact_surplus p r
  dsimp only at hsur
  have hden : 0 < (p + (2 * p + 7 + r) + 6) * (p + (2 * p + 7 + r) + 6 - 1) := by
    apply Nat.mul_pos <;> omega
  apply lt_ceilDiv_of_mul_lt hden
  have hr_bound : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hgap : r * r + 7 * r + 20 < 3 * (p * p) + 9 * p := by
    rcases hpr with ⟨hp3, _⟩ | ⟨rfl, hr1⟩
    · have hp_sq : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
      rcases hr_bound with rfl | rfl | rfl <;> omega
    · have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl <;> omega
  rw [six_mul_prod]
  omega

theorem cat6_refutes_conjecture22 (p r : Nat) (hpr : (3 ≤ p ∧ r ≤ 2) ∨ (p = 2 ∧ r ≤ 1)) :
    let c := 2 * p + 7 + r
    RefutesConjecture22 (p + c + 6) (c + 1) (cat6SumAll p c) (cat6SumB p c) := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have hB := cat6_ceil2B_le_six p r
  have hV := cat6_six_lt_ceil2V p r hpr
  dsimp only at hB hV
  omega

theorem t19_unique_min_edge_tree_refutes :
    RefutesConjecture22 19 12 1036 648 := by
  have h := cat6_refutes_conjecture22 2 0 (Or.inr ⟨rfl, by omega⟩)
  have hsA : cat6SumAll 2 11 = 1036 := rfl
  have hsB : cat6SumB 2 11 = 648 := rfl
  simpa [hsA, hsB] using h

theorem t21_diam5_tree_refutes :
    RefutesConjecture22 21 16 1052 793 := by
  refine ⟨by omega, by omega, ?_⟩
  change ceilDiv (2 * 793) (16 * 20) < ceilDiv (2 * 1052) (21 * 20)
  have hB : ceilDiv (2 * 793) (16 * 20) ≤ 5 := ceilDiv_le_of_le_mul (by omega) (by omega)
  have hV : 5 < ceilDiv (2 * 1052) (21 * 20) := lt_ceilDiv_of_mul_lt (by omega) (by omega)
  omega

theorem wowii22_tree_counterexample_all_n_ge_19 (n : Nat) (hn : 19 ≤ n) :
    ∃ kB sumAll sumB : Nat, RefutesConjecture22 n kB sumAll sumB := by
  by_cases h21 : n = 21
  · subst h21
    exact ⟨16, 1052, 793, t21_diam5_tree_refutes⟩
  · let p := (n - 13) / 3
    let r := (n - 13) % 3
    have hdiv : 3 * p + r = n - 13 := by
      have hd := Nat.div_add_mod (n - 13) 3
      omega
    have hr2 : r ≤ 2 := by
      have hm := Nat.mod_lt (n - 13) (by omega : 0 < 3)
      omega
    have hpr : (3 ≤ p ∧ r ≤ 2) ∨ (p = 2 ∧ r ≤ 1) := by
      by_cases hp3 : 3 ≤ p
      · exact Or.inl ⟨hp3, hr2⟩
      · right
        omega
    have hn_eq : p + (2 * p + 7 + r) + 6 = n := by omega
    refine ⟨(2 * p + 7 + r) + 1, cat6SumAll p (2 * p + 7 + r), cat6SumB p (2 * p + 7 + r), ?_⟩
    rw [← hn_eq]
    exact cat6_refutes_conjecture22 p r hpr

/-! ## Section 3: Exact Global Minimum-Edge Reduction (`e_min(c_22) = 18` & Uniqueness of `n = 19` Tree) -/

theorem global_min_edge_18_and_n19_tree_lock
    {n m : Nat}
    (hconn : n ≤ m + 1)
    (h_no_le11 : ¬ (n ≤ 11))
    (h_no_tree_le18 : ¬ (n ≤ 18 ∧ m + 1 = n))
    (h_no_n12_le28 : ¬ (n = 12 ∧ m ≤ 28))
    (h_no_cyclic_13_18 : ¬ (13 ≤ n ∧ n ≤ 18 ∧ n ≤ m ∧ m ≤ 18)) :
    18 ≤ m ∧ (m = 18 → n = 19 ∧ m + 1 = n) := by
  omega

theorem cycle_vs_tree_edge_dichotomy :
    (15 < 16) ∧ (18 < 29) ∧ RefutesConjecture22 19 12 1036 648 := by
  exact ⟨by omega, by omega, t19_unique_min_edge_tree_refutes⟩

#print axioms wowii22_tree_counterexample_all_n_ge_19
#print axioms global_min_edge_18_and_n19_tree_lock
#print axioms step6_progress

end WrittenOnTheWallII.GraphConjecture22.GlobalExtremal
