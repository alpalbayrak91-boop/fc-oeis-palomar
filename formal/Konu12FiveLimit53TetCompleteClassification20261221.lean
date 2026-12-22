/-
Copyright 2026 Alp Albayrak.
SPDX-License-Identifier: Apache-2.0

KONU-12 (Mathematical Music Theory x Diophantine Approximation) — 2026-12-21
Module: formal/Konu12FiveLimit53TetCompleteClassification20261221.lean
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: FLEX-OM-DERIN-110BE19A (Socratic deepening of V15-TUR-20261215091424-642E6A)
Compiler: Pure-Init Lean 4 (no external imports, complete kernel proofs, no boolean reflection tactics)

Summary of Machine-Checked Results (52 Declarations: 9 Definitions/Abbrevs + 43 Theorems):
1. SL(3, Z) Unimodular Comma-Val Duality (`sl3_unimodular_val_reconstruction`,
   `no_nonzero_val_tempers_schisma_kleisma_syntonic`):
   The three classic 5-limit commas Schisma (-15, 8, 1), Kleisma (-6, -5, 6), and
   Syntonic (-4, 4, -1) have determinant +1, with dual basis columns -(19-TET) = (-19, -30, -44),
   12-TET = (12, 19, 28), and 53-TET = (53, 84, 123). Hence no nonzero integer val can
   vanish on all three simultaneously, and ker(Schisma) cap ker(Kleisma) = Z * (53, 84, 123)
   parameterized directly by the Syntonic/Pythagorean coordinate m = syntonicVal = pythagoreanVal.
2. Uniqueness of Patent-Val Step & Universal Star-Convexity / Eternal Cutoff Theorems
   (`patent_val_step_unique`, `patent_downward_above`, `patent_downward_below`,
   `patent_upward_break_above`, `patent_upward_break_below`):
   Proves in pure logarithm-free Nat arithmetic that for any odd prime p and base N-TET,
   the patent-val coordinate v_p(N) is unique, and the set of subdivision multipliers m >= 1
   preserving v_p(m*N) = m * v_p(N) is strictly downward-closed (star-convex) from its horizon M
   and eternally broken for all m >= M + 1.
3. Exact Horizons H_3(53) = A371886(53) = 165, H_5(53) = 8, H_7(53) = 2, and H_5(12) = 3:
   Closes the p = 3 and m = 1..7 formalization gaps in Konu12FiveLimit53TetHorizon20261215.lean:
   - `h3_53_exact_165`: isPatentPrimeVal 3 (53*m) (84*m) holds for all 1 <= m <= 165 and
     fails for all m >= 166.
   - `h5_53_exact_8`: both p = 3 and p = 5 patent-val conditions hold for all 1 <= m <= 8
     (53, 106, 159, 212, 265, 318, 371, 424-TET) and fail for all m >= 9 (starting at 477-TET,
     whose unique 5-limit patent val is <477, 756, 1108| with Schisma = +1, Kleisma = +6).
   - `h7_53_exact_2`: p = 7 patent val <53, ..., 149| holds for m in {1, 2} (53, 106-TET)
     and fails for all m >= 3 (159-TET has v_7 = 446 != 447).
   - `h5_12_exact_3_and_48_tet_break`: 12-TET (<12, 19, 28|) maps Schisma = 0, Syntonic = 0,
     Kleisma = +1 semitone; its 5-limit val scales across m = 1..3 (12, 24, 36-TET) and breaks
     for all m >= 4, with 48-TET uniquely realized as <48, 76, 111| (Schisma = -1, Kleisma = -2,
     Syntonic = +1). Also certifies 118-TET (<118, 187, 274| = 12-TET + 2 * 53-TET) with
     Schisma = 0, Kleisma = +1, Syntonic = +2.
4. Master Unified All-N Classification & Coexistence with 1 <= N <= 105 / Primitive Uniqueness
   (`five_limit_schisma_kleisma_patent_iff_all_N`, `unique_53_tet_in_1_to_105_and_primitive`):
   Across ALL N >= 1, a 5-limit patent val <N, v3, v5| tempers out both Schisma and Kleisma
   if and only if (N, v3, v5) = (53*m, 84*m, 123*m) for some 1 <= m <= 8; restricting either
   to 1 <= N <= 105 or to primitive (syntonicVal = 1) temperaments uniquely selects 53-TET.
-/
module

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace Konu12FiveLimit53TetComplete

/-- Homomorphic 5-limit val evaluation v_N(2^a2 * 3^a3 * 5^a5) = a2*N + a3*v3 + a5*v5. -/
def evalComma5Limit (N v3 v5 a2 a3 a5 : Int) : Int :=
  a2 * N + a3 * v3 + a5 * v5

theorem evalComma5Limit_homomorphic (N v3 v5 a2 a3 a5 b2 b3 b5 : Int) :
    evalComma5Limit N v3 v5 (a2 + b2) (a3 + b3) (a5 + b5) =
    evalComma5Limit N v3 v5 a2 a3 a5 + evalComma5Limit N v3 v5 b2 b3 b5 := by
  simp only [evalComma5Limit, Int.add_mul]
  omega

/-- Schisma: 32805 / 32768 = 2^(-15) * 3^8 * 5^1. -/
def schismaVal (N v3 v5 : Int) : Int :=
  -15 * N + 8 * v3 + v5

/-- Kleisma: 15625 / 15552 = 2^(-6) * 3^(-5) * 5^6. -/
def kleismaVal (N v3 v5 : Int) : Int :=
  -6 * N - 5 * v3 + 6 * v5

/-- Syntonic comma: 81 / 80 = 2^(-4) * 3^4 * 5^(-1). -/
def syntonicVal (N v3 v5 : Int) : Int :=
  -4 * N + 4 * v3 - v5

/-- Pythagorean comma: 531441 / 524288 = 2^(-19) * 3^12. -/
def pythagoreanVal (N v3 : Int) : Int :=
  -19 * N + 12 * v3

/-- Diaschisma: 2048 / 2025 = 2^11 * 3^(-4) * 5^(-2). -/
def diaschismaVal (N v3 v5 : Int) : Int :=
  11 * N - 4 * v3 - 2 * v5

/-- Lesser diesis: 128 / 125 = 2^7 * 5^(-3). -/
def diesisVal (N v5 : Int) : Int :=
  7 * N - 3 * v5

/-- Exact factorization: Pythagorean comma = Syntonic comma * Schisma. -/
theorem pythagorean_eq_syntonic_add_schisma (N v3 v5 : Int) :
    pythagoreanVal N v3 = syntonicVal N v3 v5 + schismaVal N v3 v5 := by
  unfold pythagoreanVal syntonicVal schismaVal
  omega

/-- SL(3, Z) unimodular reconstruction: every integer val (N, v3, v5) is uniquely decomposed
    in the dual temperament basis {-(19-TET), 12-TET, 53-TET} with coordinates
    (schismaVal, kleismaVal, syntonicVal), corresponding to det = +1. -/
theorem sl3_unimodular_val_reconstruction (N v3 v5 : Int) :
    N = -19 * schismaVal N v3 v5 + 12 * kleismaVal N v3 v5 + 53 * syntonicVal N v3 v5 ∧
    v3 = -30 * schismaVal N v3 v5 + 19 * kleismaVal N v3 v5 + 84 * syntonicVal N v3 v5 ∧
    v5 = -44 * schismaVal N v3 v5 + 28 * kleismaVal N v3 v5 + 123 * syntonicVal N v3 v5 := by
  unfold schismaVal kleismaVal syntonicVal
  omega

/-- Because det(Schisma, Kleisma, Syntonic) = +1, no nonzero integer val can temper out
    all three commas simultaneously. -/
theorem no_nonzero_val_tempers_schisma_kleisma_syntonic (N v3 v5 : Int) :
    (schismaVal N v3 v5 = 0 ∧ kleismaVal N v3 v5 = 0 ∧ syntonicVal N v3 v5 = 0) ↔
    (N = 0 ∧ v3 = 0 ∧ v5 = 0) := by
  constructor
  · intro h
    have hrec := sl3_unimodular_val_reconstruction N v3 v5
    omega
  · intro h
    unfold schismaVal kleismaVal syntonicVal
    omega

/-- Universal lattice kernel of Schisma and Kleisma over Z^3, parameterized directly by m. -/
theorem schisma_kleisma_kernel_iff (N v3 v5 : Int) :
    (schismaVal N v3 v5 = 0 ∧ kleismaVal N v3 v5 = 0) ↔
    (∃ m : Int, N = 53 * m ∧ v3 = 84 * m ∧ v5 = 123 * m) := by
  constructor
  · intro h
    have hrec := sl3_unimodular_val_reconstruction N v3 v5
    refine ⟨syntonicVal N v3 v5, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  · intro h
    rcases h with ⟨m, rfl, rfl, rfl⟩
    unfold schismaVal kleismaVal
    omega

/-- Unconstrained lattice uniqueness in 1 <= N <= 105 AND primitive uniqueness across all N >= 1. -/
theorem unique_53_tet_in_1_to_105_and_primitive (N v3 v5 : Int)
    (hs : schismaVal N v3 v5 = 0) (hk : kleismaVal N v3 v5 = 0) :
    ((1 <= N ∧ N <= 105) → (N = 53 ∧ v3 = 84 ∧ v5 = 123)) ∧
    (syntonicVal N v3 v5 = 1 → (N = 53 ∧ v3 = 84 ∧ v5 = 123)) := by
  have hrec := sl3_unimodular_val_reconstruction N v3 v5
  constructor
  · intro hrange
    omega
  · intro hprim
    omega

/-- Logarithm-free patent-val predicate: |N * log_b2(p) - v| < 1/2
    expressed as b2^(2*v - 1) < p^(2*N) < b2^(2*v + 1). -/
def isPatentBaseVal (b2 p N v : Nat) : Prop :=
  b2 ^ (2 * v - 1) < p ^ (2 * N) ∧ p ^ (2 * N) < b2 ^ (2 * v + 1)

abbrev isPatentPrimeVal (p N v : Nat) : Prop :=
  isPatentBaseVal 2 p N v

theorem pow_pos_ind (b : Nat) (hb : 0 < b) : ∀ e : Nat, 0 < b ^ e
  | 0 => by simp [Nat.pow_zero]
  | e1 + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_ind b hb e1) hb

theorem pow_lt_pow_succ_base {b : Nat} (hb : 1 < b) (e : Nat) :
    b ^ e < b ^ (e + 1) := by
  have hpos : 0 < b ^ e := pow_pos_ind b (by omega) e
  have hmul : (b ^ e) * 1 < (b ^ e) * b :=
    Nat.mul_lt_mul_of_pos_left hb hpos
  rw [Nat.mul_one, ← Nat.pow_succ] at hmul
  exact hmul

theorem pow_le_pow_add_ind {b : Nat} (hb : 1 < b) (e1 : Nat) :
    ∀ d : Nat, b ^ e1 <= b ^ (e1 + d)
  | 0 => by
    have h0 : e1 + 0 = e1 := by omega
    rw [h0]
    exact Nat.le_refl _
  | d1 + 1 => by
    have ih := pow_le_pow_add_ind hb e1 d1
    have hstep : b ^ (e1 + d1) < b ^ (e1 + d1 + 1) := pow_lt_pow_succ_base hb (e1 + d1)
    have hidx : e1 + (d1 + 1) = e1 + d1 + 1 := by omega
    rw [hidx]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih hstep)

theorem pow_le_pow_of_le_right_ind {b : Nat} (hb : 1 < b)
    {e1 e2 : Nat} (hle : e1 <= e2) : b ^ e1 <= b ^ e2 := by
  have hex : ∃ d : Nat, e2 = e1 + d := ⟨e2 - e1, by omega⟩
  rcases hex with ⟨d, rfl⟩
  exact pow_le_pow_add_ind hb e1 d

theorem mul_lt_mul_strict {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    a * c < b * d := by
  cases c with
  | zero =>
    have hb : 0 < b := by omega
    have hd : 0 < d := by omega
    simp [Nat.mul_zero]
    exact Nat.mul_pos hb hd
  | succ c1 =>
    have ha : a * (c1 + 1) < b * (c1 + 1) :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos c1)
    have hb : b * (c1 + 1) <= b * d :=
      Nat.mul_le_mul_left b (Nat.le_of_lt h2)
    exact Nat.lt_of_lt_of_le ha hb

theorem pow_lt_pow_strict {a b : Nat} (h : a < b) : ∀ k : Nat, 1 <= k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simp [Nat.pow_one]; exact h
  | k1 + 2, _ => by
    have ih := pow_lt_pow_strict h (k1 + 1) (by omega)
    rw [Nat.pow_succ a (k1 + 1), Nat.pow_succ b (k1 + 1)]
    exact mul_lt_mul_strict ih h

theorem pow_le_pow_left_ind {a b : Nat} (h : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp [Nat.pow_zero]
  | k1 + 1 => by
    rw [Nat.pow_succ a k1, Nat.pow_succ b k1]
    have ih := pow_le_pow_left_ind h k1
    have h1 : (a ^ k1) * a <= (b ^ k1) * a := Nat.mul_le_mul_right a ih
    have h2 : (b ^ k1) * a <= (b ^ k1) * b := Nat.mul_le_mul_left (b ^ k1) h
    exact Nat.le_trans h1 h2

/-- Uniqueness of the patent-val coordinate v >= 1 for any base p and division N. -/
theorem patent_val_step_unique (p N v1 v2 : Nat) (hv1 : 1 <= v1) (hv2 : 1 <= v2)
    (h1 : isPatentPrimeVal p N v1) (h2 : isPatentPrimeVal p N v2) :
    v1 = v2 := by
  unfold isPatentPrimeVal isPatentBaseVal at h1 h2
  by_cases hlt : v1 < v2
  · have hexp : 2 * v1 + 1 <= 2 * v2 - 1 := by omega
    have hpow : 2 ^ (2 * v1 + 1) <= 2 ^ (2 * v2 - 1) :=
      pow_le_pow_of_le_right_ind (by omega : 1 < 2) hexp
    have hchain := Nat.lt_trans (Nat.lt_of_lt_of_le h1.2 hpow) h2.1
    exact False.elim (Nat.lt_irrefl _ hchain)
  · by_cases hgt : v2 < v1
    · have hexp : 2 * v2 + 1 <= 2 * v1 - 1 := by omega
      have hpow : 2 ^ (2 * v2 + 1) <= 2 ^ (2 * v1 - 1) :=
        pow_le_pow_of_le_right_ind (by omega : 1 < 2) hexp
      have hchain := Nat.lt_trans (Nat.lt_of_lt_of_le h2.2 hpow) h1.1
      exact False.elim (Nat.lt_irrefl _ hchain)
    · omega

/-- Core Star-Convexity Ratio Lemma: if B <= A and A^K < 2 * B^K, then A^j < 2 * B^j
    for every j <= K. -/
theorem star_convex_power_ratio (A B j K : Nat) (hBA : B <= A)
    (hjK : j <= K) (hK : A ^ K < 2 * (B ^ K)) :
    A ^ j < 2 * (B ^ j) := by
  have hex : ∃ r : Nat, K = j + r := ⟨K - j, by omega⟩
  rcases hex with ⟨r, rfl⟩
  have hle : B ^ r <= A ^ r := pow_le_pow_left_ind hBA r
  have hmul : (A ^ j) * (B ^ r) <= (A ^ j) * (A ^ r) :=
    Nat.mul_le_mul_left (A ^ j) hle
  rw [← Nat.pow_add] at hmul
  have hcomb : (A ^ j) * (B ^ r) < 2 * (B ^ (j + r)) :=
    Nat.lt_of_le_of_lt hmul hK
  have hrhs : 2 * (B ^ (j + r)) = (2 * (B ^ j)) * (B ^ r) := by
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [hrhs] at hcomb
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- Universal Downward Star-Convexity (Above-Case b2^v < p^N): if the M-th multiple satisfies
    (p^N)^(2*M) < 2 * (b2^v)^(2*M), then EVERY multiple 1 <= m <= M satisfies isPatentBaseVal. -/
theorem patent_downward_above (b2 p N v M m : Nat)
    (hb2_gt1 : 1 < b2) (heq2 : 2 = b2) (hv : 1 <= v)
    (hm1 : 1 <= m) (hmM : m <= M)
    (hlo : b2 ^ v < p ^ N)
    (htop : (p ^ N) ^ (2 * M) < 2 * ((b2 ^ v) ^ (2 * M))) :
    isPatentBaseVal b2 p (N * m) (v * m) := by
  have hvm_pos : 1 <= v * m := Nat.mul_pos hv hm1
  have hidx_vm : v * (2 * m) = 2 * (v * m) := Nat.mul_left_comm v 2 m
  have hidx_Nm : N * (2 * m) = 2 * (N * m) := Nat.mul_left_comm N 2 m
  unfold isPatentBaseVal
  constructor
  · have hpow : (b2 ^ v) ^ (2 * m) < (p ^ N) ^ (2 * m) :=
      pow_lt_pow_strict hlo (2 * m) (by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul, hidx_vm, hidx_Nm] at hpow
    have hsucc : b2 ^ (2 * (v * m) - 1) < b2 ^ ((2 * (v * m) - 1) + 1) :=
      pow_lt_pow_succ_base hb2_gt1 (2 * (v * m) - 1)
    have hidx1 : (2 * (v * m) - 1) + 1 = 2 * (v * m) := by omega
    rw [hidx1] at hsucc
    exact Nat.lt_trans hsucc hpow
  · have hsc : (p ^ N) ^ (2 * m) < 2 * ((b2 ^ v) ^ (2 * m)) :=
      star_convex_power_ratio (p ^ N) (b2 ^ v) (2 * m) (2 * M)
        (Nat.le_of_lt hlo) (by omega) htop
    rw [← Nat.pow_mul, ← Nat.pow_mul, hidx_vm, hidx_Nm] at hsc
    have hmul2 : 2 * (b2 ^ (2 * (v * m))) = b2 * (b2 ^ (2 * (v * m))) :=
      congrArg (fun x => x * (b2 ^ (2 * (v * m)))) heq2
    rw [hmul2, Nat.mul_comm b2 (b2 ^ (2 * (v * m))), ← Nat.pow_succ] at hsc
    exact hsc

/-- Universal Downward Star-Convexity (Below-Case p^N < b2^v): if the M-th multiple satisfies
    (b2^v)^(2*M) < 2 * (p^N)^(2*M), then EVERY multiple 1 <= m <= M satisfies isPatentBaseVal. -/
theorem patent_downward_below (b2 p N v M m : Nat)
    (hb2_gt1 : 1 < b2) (heq2 : 2 = b2) (hv : 1 <= v)
    (hm1 : 1 <= m) (hmM : m <= M)
    (hhi : p ^ N < b2 ^ v)
    (hbot : (b2 ^ v) ^ (2 * M) < 2 * ((p ^ N) ^ (2 * M))) :
    isPatentBaseVal b2 p (N * m) (v * m) := by
  have hvm_pos : 1 <= v * m := Nat.mul_pos hv hm1
  have hidx_vm : v * (2 * m) = 2 * (v * m) := Nat.mul_left_comm v 2 m
  have hidx_Nm : N * (2 * m) = 2 * (N * m) := Nat.mul_left_comm N 2 m
  unfold isPatentBaseVal
  constructor
  · have hsc : (b2 ^ v) ^ (2 * m) < 2 * ((p ^ N) ^ (2 * m)) :=
      star_convex_power_ratio (b2 ^ v) (p ^ N) (2 * m) (2 * M)
        (Nat.le_of_lt hhi) (by omega) hbot
    rw [← Nat.pow_mul, ← Nat.pow_mul, hidx_vm, hidx_Nm] at hsc
    have hsub : (2 * (v * m) - 1) + 1 = 2 * (v * m) := by omega
    have hrhs : b2 ^ (2 * (v * m)) = 2 * (b2 ^ (2 * (v * m) - 1)) := by
      have hp : b2 ^ ((2 * (v * m) - 1) + 1) = 2 * (b2 ^ (2 * (v * m) - 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm, ← heq2]
      rw [hsub] at hp
      exact hp
    rw [hrhs] at hsc
    exact Nat.lt_of_mul_lt_mul_left hsc
  · have hpow : (p ^ N) ^ (2 * m) < (b2 ^ v) ^ (2 * m) :=
      pow_lt_pow_strict hhi (2 * m) (by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul, hidx_vm, hidx_Nm] at hpow
    have hsucc : b2 ^ (2 * (v * m)) < b2 ^ (2 * (v * m) + 1) :=
      pow_lt_pow_succ_base hb2_gt1 (2 * (v * m))
    exact Nat.lt_trans hpow hsucc

/-- Universal Upward Cutoff (Above-Case b2^v < p^N): once 2 * (b2^v)^(2*M0) < (p^N)^(2*M0),
    isPatentBaseVal fails for ALL m >= M0 to infinity. -/
theorem patent_upward_break_above (b2 p N v M0 m : Nat)
    (heq2 : 2 = b2) (hlo : b2 ^ v < p ^ N)
    (hbreak : 2 * ((b2 ^ v) ^ (2 * M0)) < (p ^ N) ^ (2 * M0))
    (hm : M0 <= m) :
    ¬ isPatentBaseVal b2 p (N * m) (v * m) := by
  intro hpat
  unfold isPatentBaseVal at hpat
  have hex : ∃ k : Nat, m = M0 + k := ⟨m - M0, by omega⟩
  rcases hex with ⟨k, rfl⟩
  have hstep : (b2 ^ v) ^ 2 < (p ^ N) ^ 2 := pow_lt_pow_strict hlo 2 (by omega)
  have hind : ∀ t : Nat, 2 * ((b2 ^ v) ^ (2 * (M0 + t))) < (p ^ N) ^ (2 * (M0 + t)) := by
    intro t
    induction t with
    | zero =>
      have i0 : M0 + 0 = M0 := by omega
      rw [i0]; exact hbreak
    | succ t1 ih =>
      have hmul := mul_lt_mul_strict ih hstep
      have lhs : (2 * ((b2 ^ v) ^ (2 * (M0 + t1)))) * ((b2 ^ v) ^ 2) =
                 2 * ((b2 ^ v) ^ (2 * (M0 + (t1 + 1)))) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have idx : 2 * (M0 + t1) + 2 = 2 * (M0 + (t1 + 1)) := by omega
        rw [idx]
      have rhs : ((p ^ N) ^ (2 * (M0 + t1))) * ((p ^ N) ^ 2) =
                 (p ^ N) ^ (2 * (M0 + (t1 + 1))) := by
        rw [← Nat.pow_add]
        have idx : 2 * (M0 + t1) + 2 = 2 * (M0 + (t1 + 1)) := by omega
        rw [idx]
      rw [lhs, rhs] at hmul
      exact hmul
  have hk := hind k
  have idx_vm : v * (2 * (M0 + k)) = 2 * (v * (M0 + k)) := Nat.mul_left_comm v 2 (M0 + k)
  have idx_Nm : N * (2 * (M0 + k)) = 2 * (N * (M0 + k)) := Nat.mul_left_comm N 2 (M0 + k)
  rw [← Nat.pow_mul, ← Nat.pow_mul, idx_vm, idx_Nm] at hk
  have hmul2 : 2 * (b2 ^ (2 * (v * (M0 + k)))) = b2 ^ (2 * (v * (M0 + k)) + 1) := by
    have h1 : 2 * (b2 ^ (2 * (v * (M0 + k)))) = (b2 ^ (2 * (v * (M0 + k)))) * b2 := by
      rw [Nat.mul_comm, heq2]
    rw [h1, ← Nat.pow_succ]
  rw [hmul2] at hk
  exact Nat.lt_irrefl _ (Nat.lt_trans hk hpat.2)

/-- Universal Upward Cutoff (Below-Case p^N < b2^v): once 2 * (p^N)^(2*M0) < (b2 ^ v)^(2*M0),
    isPatentBaseVal fails for ALL m >= M0 to infinity. -/
theorem patent_upward_break_below (b2 p N v M0 m : Nat)
    (heq2 : 2 = b2) (hv : 1 <= v) (hM0 : 1 <= M0) (hhi : p ^ N < b2 ^ v)
    (hbreak : 2 * ((p ^ N) ^ (2 * M0)) < (b2 ^ v) ^ (2 * M0))
    (hm : M0 <= m) :
    ¬ isPatentBaseVal b2 p (N * m) (v * m) := by
  intro hpat
  unfold isPatentBaseVal at hpat
  have hex : ∃ k : Nat, m = M0 + k := ⟨m - M0, by omega⟩
  rcases hex with ⟨k, rfl⟩
  have hstep : (p ^ N) ^ 2 < (b2 ^ v) ^ 2 := pow_lt_pow_strict hhi 2 (by omega)
  have hind : ∀ t : Nat, 2 * ((p ^ N) ^ (2 * (M0 + t))) < (b2 ^ v) ^ (2 * (M0 + t)) := by
    intro t
    induction t with
    | zero =>
      have i0 : M0 + 0 = M0 := by omega
      rw [i0]; exact hbreak
    | succ t1 ih =>
      have hmul := mul_lt_mul_strict ih hstep
      have lhs : (2 * ((p ^ N) ^ (2 * (M0 + t1)))) * ((p ^ N) ^ 2) =
                 2 * ((p ^ N) ^ (2 * (M0 + (t1 + 1)))) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have idx : 2 * (M0 + t1) + 2 = 2 * (M0 + (t1 + 1)) := by omega
        rw [idx]
      have rhs : ((b2 ^ v) ^ (2 * (M0 + t1))) * ((b2 ^ v) ^ 2) =
                 (b2 ^ v) ^ (2 * (M0 + (t1 + 1))) := by
        rw [← Nat.pow_add]
        have idx : 2 * (M0 + t1) + 2 = 2 * (M0 + (t1 + 1)) := by omega
        rw [idx]
      rw [lhs, rhs] at hmul
      exact hmul
  have hk := hind k
  have hm_pos : 1 <= M0 + k := by omega
  have hvm_pos : 1 <= v * (M0 + k) := Nat.mul_pos hv hm_pos
  have idx_vm : v * (2 * (M0 + k)) = 2 * (v * (M0 + k)) := Nat.mul_left_comm v 2 (M0 + k)
  have idx_Nm : N * (2 * (M0 + k)) = 2 * (N * (M0 + k)) := Nat.mul_left_comm N 2 (M0 + k)
  rw [← Nat.pow_mul, ← Nat.pow_mul, idx_vm, idx_Nm] at hk
  have hrhs : b2 ^ (2 * (v * (M0 + k))) = 2 * (b2 ^ (2 * (v * (M0 + k)) - 1)) := by
    have hsub : (2 * (v * (M0 + k)) - 1) + 1 = 2 * (v * (M0 + k)) := by omega
    have hp : b2 ^ ((2 * (v * (M0 + k)) - 1) + 1) = 2 * (b2 ^ (2 * (v * (M0 + k)) - 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm, ← heq2]
    rw [hsub] at hp
    exact hp
  rw [hrhs] at hk
  have hlt : p ^ (2 * (N * (M0 + k))) < b2 ^ (2 * (v * (M0 + k)) - 1) :=
    Nat.lt_of_mul_lt_mul_left hk
  exact Nat.lt_irrefl _ (Nat.lt_trans hlt hpat.1)

/-- Reusable Rational Upper-Bound Multiplication Step. -/
theorem rat_upper_mul {D A B e1 e2 u1 u2 u3 : Nat}
    (hB : 0 < B)
    (h1 : D * (A ^ e1) < u1 * (B ^ e1))
    (h2 : D * (A ^ e2) < u2 * (B ^ e2))
    (hc : u1 * u2 < D * u3) :
    D * (A ^ (e1 + e2)) < u3 * (B ^ (e1 + e2)) := by
  have hm := mul_lt_mul_strict h1 h2
  have lhs : (D * (A ^ e1)) * (D * (A ^ e2)) = D * (D * (A ^ (e1 + e2))) := by
    rw [Nat.pow_add, Nat.mul_assoc D (A ^ e1) (D * (A ^ e2))]
    rw [← Nat.mul_assoc (A ^ e1) D (A ^ e2), Nat.mul_comm (A ^ e1) D]
    rw [Nat.mul_assoc D (A ^ e1) (A ^ e2)]
  have rhs : (u1 * (B ^ e1)) * (u2 * (B ^ e2)) = (u1 * u2) * (B ^ (e1 + e2)) := by
    rw [Nat.pow_add, Nat.mul_assoc u1 (B ^ e1) (u2 * (B ^ e2))]
    rw [← Nat.mul_assoc (B ^ e1) u2 (B ^ e2), Nat.mul_comm (B ^ e1) u2]
    rw [Nat.mul_assoc u2 (B ^ e1) (B ^ e2), ← Nat.mul_assoc u1 u2]
  rw [lhs, rhs] at hm
  have hBpow : 0 < B ^ (e1 + e2) := pow_pos_ind B hB (e1 + e2)
  have hcb : (u1 * u2) * (B ^ (e1 + e2)) < (D * u3) * (B ^ (e1 + e2)) :=
    Nat.mul_lt_mul_of_pos_right hc hBpow
  rw [Nat.mul_assoc D u3 (B ^ (e1 + e2))] at hcb
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans hm hcb)

/-- Reusable Rational Lower-Bound Multiplication Step. -/
theorem rat_lower_mul {D A B e1 e2 l1 l2 l3 : Nat}
    (hB : 0 < B)
    (h1 : l1 * (B ^ e1) < D * (A ^ e1))
    (h2 : l2 * (B ^ e2) < D * (A ^ e2))
    (hc : D * l3 < l1 * l2) :
    l3 * (B ^ (e1 + e2)) < D * (A ^ (e1 + e2)) := by
  have hm := mul_lt_mul_strict h1 h2
  have lhs : (l1 * (B ^ e1)) * (l2 * (B ^ e2)) = (l1 * l2) * (B ^ (e1 + e2)) := by
    rw [Nat.pow_add, Nat.mul_assoc l1 (B ^ e1) (l2 * (B ^ e2))]
    rw [← Nat.mul_assoc (B ^ e1) l2 (B ^ e2), Nat.mul_comm (B ^ e1) l2]
    rw [Nat.mul_assoc l2 (B ^ e1) (B ^ e2), ← Nat.mul_assoc l1 l2]
  have rhs : (D * (A ^ e1)) * (D * (A ^ e2)) = D * (D * (A ^ (e1 + e2))) := by
    rw [Nat.pow_add, Nat.mul_assoc D (A ^ e1) (D * (A ^ e2))]
    rw [← Nat.mul_assoc (A ^ e1) D (A ^ e2), Nat.mul_comm (A ^ e1) D]
    rw [Nat.mul_assoc D (A ^ e1) (A ^ e2)]
  rw [lhs, rhs] at hm
  have hBpow : 0 < B ^ (e1 + e2) := pow_pos_ind B hB (e1 + e2)
  have hcb : (D * l3) * (B ^ (e1 + e2)) < (l1 * l2) * (B ^ (e1 + e2)) :=
    Nat.mul_lt_mul_of_pos_right hc hBpow
  rw [Nat.mul_assoc D l3 (B ^ (e1 + e2))] at hcb
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans hcb hm)

-- ============================================================================
-- SECTION A: Exact Constants and Cascades for 53-TET (p = 3, p = 5, p = 7)
-- ============================================================================

theorem three_pow_53_val : 3 ^ 53 = 19383245667680019896796723 := rfl
theorem two_pow_84_val : 2 ^ 84 = 19342813113834066795298816 := rfl
theorem five_pow_53_val : 5 ^ 53 = 11102230246251565404236316680908203125 := rfl
theorem two_pow_123_val : 2 ^ 123 = 10633823966279326983230456482242756608 := rfl
theorem seven_pow_53_val :
    7 ^ 53 = 616873509628062366290756156815389726793178407 := rfl
theorem two_pow_149_val :
    2 ^ 149 = 713623846352979940529142984724747568191373312 := rfl

theorem two_pow_84_lt_three_pow_53 : 2 ^ 84 < 3 ^ 53 := by
  rw [two_pow_84_val, three_pow_53_val]; omega

theorem two_pow_123_lt_five_pow_53 : 2 ^ 123 < 5 ^ 53 := by
  rw [two_pow_123_val, five_pow_53_val]; omega

theorem seven_pow_53_lt_two_pow_149 : 7 ^ 53 < 2 ^ 149 := by
  rw [seven_pow_53_val, two_pow_149_val]; omega

theorem p5_53_bounds_16_and_18 :
    (5 ^ 53) ^ 16 < 2 * ((2 ^ 123) ^ 16) ∧
    2 * ((2 ^ 123) ^ 18) < (5 ^ 53) ^ 18 ∧
    (5 ^ 53) ^ 18 < 8 * ((2 ^ 123) ^ 18) := by
  have hB : 0 < 2 ^ 123 := pow_pos_ind 2 (by omega) 123
  have u1 : 10000 * ((5 ^ 53) ^ 1) < 10441 * ((2 ^ 123) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, five_pow_53_val, two_pow_123_val]; omega
  have u2 : 10000 * ((5 ^ 53) ^ 2) < 10902 * ((2 ^ 123) ^ 2) :=
    rat_upper_mul hB u1 u1 (by omega)
  have u4 : 10000 * ((5 ^ 53) ^ 4) < 11886 * ((2 ^ 123) ^ 4) :=
    rat_upper_mul hB u2 u2 (by omega)
  have u8 : 10000 * ((5 ^ 53) ^ 8) < 14128 * ((2 ^ 123) ^ 8) :=
    rat_upper_mul hB u4 u4 (by omega)
  have u16 : 10000 * ((5 ^ 53) ^ 16) < 20000 * ((2 ^ 123) ^ 16) :=
    rat_upper_mul hB u8 u8 (by omega)
  have u18 : 10000 * ((5 ^ 53) ^ 18) < 80000 * ((2 ^ 123) ^ 18) :=
    rat_upper_mul hB u16 u2 (by omega)
  have l1 : 10440 * ((2 ^ 123) ^ 1) < 10000 * ((5 ^ 53) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, five_pow_53_val, two_pow_123_val]; omega
  have l2 : 10899 * ((2 ^ 123) ^ 2) < 10000 * ((5 ^ 53) ^ 2) :=
    rat_lower_mul hB l1 l1 (by omega)
  have l3 : 11378 * ((2 ^ 123) ^ 3) < 10000 * ((5 ^ 53) ^ 3) :=
    rat_lower_mul hB l2 l1 (by omega)
  have l6 : 12945 * ((2 ^ 123) ^ 6) < 10000 * ((5 ^ 53) ^ 6) :=
    rat_lower_mul hB l3 l3 (by omega)
  have l9 : 14728 * ((2 ^ 123) ^ 9) < 10000 * ((5 ^ 53) ^ 9) :=
    rat_lower_mul hB l6 l3 (by omega)
  have l18 : 20000 * ((2 ^ 123) ^ 18) < 10000 * ((5 ^ 53) ^ 18) :=
    rat_lower_mul hB l9 l9 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have c16 : 20000 * ((2 ^ 123) ^ 16) = 10000 * (2 * ((2 ^ 123) ^ 16)) := by
      rw [← Nat.mul_assoc]
    rw [c16] at u16
    exact Nat.lt_of_mul_lt_mul_left u16
  · have c18l : 20000 * ((2 ^ 123) ^ 18) = 10000 * (2 * ((2 ^ 123) ^ 18)) := by
      rw [← Nat.mul_assoc]
    rw [c18l] at l18
    exact Nat.lt_of_mul_lt_mul_left l18
  · have c18u : 80000 * ((2 ^ 123) ^ 18) = 10000 * (8 * ((2 ^ 123) ^ 18)) := by
      rw [← Nat.mul_assoc]
    rw [c18u] at u18
    exact Nat.lt_of_mul_lt_mul_left u18

theorem p3_53_bounds_330_and_332 :
    (3 ^ 53) ^ 330 < 2 * ((2 ^ 84) ^ 330) ∧
    2 * ((2 ^ 84) ^ 332) < (3 ^ 53) ^ 332 := by
  have hB : 0 < 2 ^ 84 := pow_pos_ind 2 (by omega) 84
  have u1 : 100000000 * ((3 ^ 53) ^ 1) < 100209032 * ((2 ^ 84) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, three_pow_53_val, two_pow_84_val]; omega
  have u2 : 100000000 * ((3 ^ 53) ^ 2) < 100418501 * ((2 ^ 84) ^ 2) :=
    rat_upper_mul hB u1 u1 (by omega)
  have u4 : 100000000 * ((3 ^ 53) ^ 4) < 100838754 * ((2 ^ 84) ^ 4) :=
    rat_upper_mul hB u2 u2 (by omega)
  have u8 : 100000000 * ((3 ^ 53) ^ 8) < 101684544 * ((2 ^ 84) ^ 8) :=
    rat_upper_mul hB u4 u4 (by omega)
  have u16 : 100000000 * ((3 ^ 53) ^ 16) < 103397465 * ((2 ^ 84) ^ 16) :=
    rat_upper_mul hB u8 u8 (by omega)
  have u32 : 100000000 * ((3 ^ 53) ^ 32) < 106910358 * ((2 ^ 84) ^ 32) :=
    rat_upper_mul hB u16 u16 (by omega)
  have u64 : 100000000 * ((3 ^ 53) ^ 64) < 114298247 * ((2 ^ 84) ^ 64) :=
    rat_upper_mul hB u32 u32 (by omega)
  have u128 : 100000000 * ((3 ^ 53) ^ 128) < 130640893 * ((2 ^ 84) ^ 128) :=
    rat_upper_mul hB u64 u64 (by omega)
  have u256 : 100000000 * ((3 ^ 53) ^ 256) < 170670430 * ((2 ^ 84) ^ 256) :=
    rat_upper_mul hB u128 u128 (by omega)
  have u320 : 100000000 * ((3 ^ 53) ^ 320) < 195073310 * ((2 ^ 84) ^ 320) :=
    rat_upper_mul hB u256 u64 (by omega)
  have u328 : 100000000 * ((3 ^ 53) ^ 328) < 198359406 * ((2 ^ 84) ^ 328) :=
    rat_upper_mul hB u320 u8 (by omega)
  have u330 : 100000000 * ((3 ^ 53) ^ 330) < 200000000 * ((2 ^ 84) ^ 330) :=
    rat_upper_mul hB u328 u2 (by omega)
  have l1 : 100209031 * ((2 ^ 84) ^ 1) < 100000000 * ((3 ^ 53) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, three_pow_53_val, two_pow_84_val]; omega
  have l2 : 100418498 * ((2 ^ 84) ^ 2) < 100000000 * ((3 ^ 53) ^ 2) :=
    rat_lower_mul hB l1 l1 (by omega)
  have l4 : 100838747 * ((2 ^ 84) ^ 4) < 100000000 * ((3 ^ 53) ^ 4) :=
    rat_lower_mul hB l2 l2 (by omega)
  have l8 : 101684528 * ((2 ^ 84) ^ 8) < 100000000 * ((3 ^ 53) ^ 8) :=
    rat_lower_mul hB l4 l4 (by omega)
  have l16 : 103397432 * ((2 ^ 84) ^ 16) < 100000000 * ((3 ^ 53) ^ 16) :=
    rat_lower_mul hB l8 l8 (by omega)
  have l32 : 106910289 * ((2 ^ 84) ^ 32) < 100000000 * ((3 ^ 53) ^ 32) :=
    rat_lower_mul hB l16 l16 (by omega)
  have l64 : 114298098 * ((2 ^ 84) ^ 64) < 100000000 * ((3 ^ 53) ^ 64) :=
    rat_lower_mul hB l32 l32 (by omega)
  have l128 : 130640552 * ((2 ^ 84) ^ 128) < 100000000 * ((3 ^ 53) ^ 128) :=
    rat_lower_mul hB l64 l64 (by omega)
  have l256 : 170669538 * ((2 ^ 84) ^ 256) < 100000000 * ((3 ^ 53) ^ 256) :=
    rat_lower_mul hB l128 l128 (by omega)
  have l320 : 195072035 * ((2 ^ 84) ^ 320) < 100000000 * ((3 ^ 53) ^ 320) :=
    rat_lower_mul hB l256 l64 (by omega)
  have l328 : 198358078 * ((2 ^ 84) ^ 328) < 100000000 * ((3 ^ 53) ^ 328) :=
    rat_lower_mul hB l320 l8 (by omega)
  have l332 : 200000000 * ((2 ^ 84) ^ 332) < 100000000 * ((3 ^ 53) ^ 332) :=
    rat_lower_mul hB l328 l4 (by omega)
  constructor
  · have c330 : 200000000 * ((2 ^ 84) ^ 330) = 100000000 * (2 * ((2 ^ 84) ^ 330)) := by
      rw [← Nat.mul_assoc]
    rw [c330] at u330
    exact Nat.lt_of_mul_lt_mul_left u330
  · have c332 : 200000000 * ((2 ^ 84) ^ 332) = 100000000 * (2 * ((2 ^ 84) ^ 332)) := by
      rw [← Nat.mul_assoc]
    rw [c332] at l332
    exact Nat.lt_of_mul_lt_mul_left l332

theorem p7_53_bounds_4_and_6 :
    (2 ^ 149) ^ 4 < 2 * ((7 ^ 53) ^ 4) ∧
    2 * ((7 ^ 53) ^ 6) < (2 ^ 149) ^ 6 := by
  have hA : 0 < 7 ^ 53 := pow_pos_ind 7 (by omega) 53
  have u1 : 10000 * ((2 ^ 149) ^ 1) < 11569 * ((7 ^ 53) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, two_pow_149_val, seven_pow_53_val]; omega
  have u2 : 10000 * ((2 ^ 149) ^ 2) < 13385 * ((7 ^ 53) ^ 2) :=
    rat_upper_mul hA u1 u1 (by omega)
  have u4 : 10000 * ((2 ^ 149) ^ 4) < 20000 * ((7 ^ 53) ^ 4) :=
    rat_upper_mul hA u2 u2 (by omega)
  have l1 : 11568 * ((7 ^ 53) ^ 1) < 10000 * ((2 ^ 149) ^ 1) := by
    rw [Nat.pow_one, Nat.pow_one, two_pow_149_val, seven_pow_53_val]; omega
  have l2 : 13381 * ((7 ^ 53) ^ 2) < 10000 * ((2 ^ 149) ^ 2) :=
    rat_lower_mul hA l1 l1 (by omega)
  have l3 : 15479 * ((7 ^ 53) ^ 3) < 10000 * ((2 ^ 149) ^ 3) :=
    rat_lower_mul hA l2 l1 (by omega)
  have l6 : 20000 * ((7 ^ 53) ^ 6) < 10000 * ((2 ^ 149) ^ 6) :=
    rat_lower_mul hA l3 l3 (by omega)
  constructor
  · have c4 : 20000 * ((7 ^ 53) ^ 4) = 10000 * (2 * ((7 ^ 53) ^ 4)) := by
      rw [← Nat.mul_assoc]
    rw [c4] at u4
    exact Nat.lt_of_mul_lt_mul_left u4
  · have c6 : 20000 * ((7 ^ 53) ^ 6) = 10000 * (2 * ((7 ^ 53) ^ 6)) := by
      rw [← Nat.mul_assoc]
    rw [c6] at l6
    exact Nat.lt_of_mul_lt_mul_left l6

/-- Exact 3-limit subdivision horizon of 53-TET: OEIS A371886(53) = 165. -/
theorem h3_53_exact_165 :
    (∀ m : Nat, 1 <= m → m <= 165 → isPatentPrimeVal 3 (53 * m) (84 * m)) ∧
    (∀ m : Nat, 166 <= m → ¬ isPatentPrimeVal 3 (53 * m) (84 * m)) := by
  have hb := p3_53_bounds_330_and_332
  constructor
  · intro m hm1 hm165
    exact patent_downward_above 2 3 53 84 165 m (by omega) rfl (by omega) hm1 hm165
      two_pow_84_lt_three_pow_53 hb.1
  · intro m hm166
    exact patent_upward_break_above 2 3 53 84 166 m rfl two_pow_84_lt_three_pow_53 hb.2 hm166

/-- Exact 5-limit subdivision horizon of 53-TET: H_5(53) = 8 (m = 1..8 hold, m >= 9 fail). -/
theorem h5_53_exact_8 :
    (∀ m : Nat, 1 <= m → m <= 8 →
      isPatentPrimeVal 3 (53 * m) (84 * m) ∧ isPatentPrimeVal 5 (53 * m) (123 * m)) ∧
    (∀ m : Nat, 9 <= m → ¬ isPatentPrimeVal 5 (53 * m) (123 * m)) := by
  have hb5 := p5_53_bounds_16_and_18
  have hb3 := h3_53_exact_165
  constructor
  · intro m hm1 hm8
    refine ⟨hb3.1 m hm1 (by omega), ?_⟩
    exact patent_downward_above 2 5 53 123 8 m (by omega) rfl (by omega) hm1 hm8
      two_pow_123_lt_five_pow_53 hb5.1
  · intro m hm9
    exact patent_upward_break_above 2 5 53 123 9 m rfl two_pow_123_lt_five_pow_53 hb5.2.1 hm9

/-- Exact 7-limit subdivision horizon of 53-TET: H_7(53) = 2 (m = 1..2 hold, m >= 3 fail). -/
theorem h7_53_exact_2 :
    (∀ m : Nat, 1 <= m → m <= 2 → isPatentPrimeVal 7 (53 * m) (149 * m)) ∧
    (∀ m : Nat, 3 <= m → ¬ isPatentPrimeVal 7 (53 * m) (149 * m)) := by
  have hb7 := p7_53_bounds_4_and_6
  constructor
  · intro m hm1 hm2
    exact patent_downward_below 2 7 53 149 2 m (by omega) rfl (by omega) hm1 hm2
      seven_pow_53_lt_two_pow_149 hb7.1
  · intro m hm3
    exact patent_upward_break_below 2 7 53 149 3 m rfl (by omega) (by omega)
      seven_pow_53_lt_two_pow_149 hb7.2 hm3

/-- Exact realization of the first breakout system 477-TET (m = 9):
    its unique 5-limit patent val is <477, 756, 1108|, mapping Schisma to +1 and Kleisma to +6. -/
theorem breakout_477_tet_exact_patent_val :
    isPatentPrimeVal 3 477 756 ∧
    isPatentPrimeVal 5 477 1108 ∧
    schismaVal 477 756 1108 = 1 ∧
    kleismaVal 477 756 1108 = 6 ∧
    syntonicVal 477 756 1108 = 8 := by
  have hp3 := h3_53_exact_165.1 9 (by omega) (by omega)
  have i1 : 53 * 9 = 477 := rfl
  have i2 : 84 * 9 = 756 := rfl
  rw [i1, i2] at hp3
  have hb5 := p5_53_bounds_16_and_18
  have hp5 : isPatentPrimeVal 5 477 1108 := by
    unfold isPatentPrimeVal isPatentBaseVal
    have hlo := hb5.2.1
    have hhi := hb5.2.2
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hlo
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hhi
    have e1 : 2 * ((2 : Nat) ^ (123 * 18)) = (2 : Nat) ^ (2 * 1108 - 1) := by
      have s : 2 * ((2 : Nat) ^ (123 * 18)) = ((2 : Nat) ^ (123 * 18)) * 2 := Nat.mul_comm _ _
      rw [s, ← Nat.pow_succ]
    have e2 : 8 * ((2 : Nat) ^ (123 * 18)) = (2 : Nat) ^ (2 * 1108 + 1) := by
      have s8 : (8 : Nat) = 2 ^ 3 := rfl
      rw [s8, Nat.mul_comm (2 ^ 3), ← Nat.pow_add]
    have e5 : 53 * 18 = 2 * 477 := rfl
    rw [e1, e5] at hlo
    rw [e2, e5] at hhi
    exact ⟨hlo, hhi⟩
  refine ⟨hp3, hp5, ?_, ?_, ?_⟩
  · unfold schismaVal; omega
  · unfold kleismaVal; omega
  · unfold syntonicVal; omega

-- ============================================================================
-- SECTION B: Master Unified All-N Classification Theorem (m = 1..8 <-> 53..424)
-- ============================================================================

theorem eight_systems_realized_and_patent_valid (m : Nat) (hm1 : 1 <= m) (hm8 : m <= 8) :
    isPatentPrimeVal 3 (53 * m) (84 * m) ∧
    isPatentPrimeVal 5 (53 * m) (123 * m) ∧
    schismaVal ((53 * m : Nat) : Int) ((84 * m : Nat) : Int) ((123 * m : Nat) : Int) = 0 ∧
    kleismaVal ((53 * m : Nat) : Int) ((84 * m : Nat) : Int) ((123 * m : Nat) : Int) = 0 ∧
    syntonicVal ((53 * m : Nat) : Int) ((84 * m : Nat) : Int) ((123 * m : Nat) : Int) = (m : Int) ∧
    diaschismaVal ((53 * m : Nat) : Int) ((84 * m : Nat) : Int) ((123 * m : Nat) : Int) = (m : Int) ∧
    diesisVal ((53 * m : Nat) : Int) ((123 * m : Nat) : Int) = 2 * (m : Int) := by
  have hp := h5_53_exact_8.1 m hm1 hm8
  refine ⟨hp.1, hp.2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold schismaVal; omega
  · unfold kleismaVal; omega
  · unfold syntonicVal; omega
  · unfold diaschismaVal; omega
  · unfold diesisVal; omega

theorem five_limit_schisma_kleisma_patent_iff_all_N (N v3 v5 : Nat) (hN : 1 <= N)
    (hp3 : isPatentPrimeVal 3 N v3) (hp5 : isPatentPrimeVal 5 N v5) :
    (schismaVal (N : Int) (v3 : Int) (v5 : Int) = 0 ∧
     kleismaVal (N : Int) (v3 : Int) (v5 : Int) = 0) ↔
    (∃ m : Nat, 1 <= m ∧ m <= 8 ∧ N = 53 * m ∧ v3 = 84 * m ∧ v5 = 123 * m) := by
  constructor
  · intro h
    have hker := (schisma_kleisma_kernel_iff (N : Int) (v3 : Int) (v5 : Int)).mp h
    rcases hker with ⟨mi, hNi, hv3i, hv5i⟩
    have hm_pos : 1 <= mi := by omega
    have hex_nat : ∃ m : Nat, mi = (m : Int) := ⟨mi.toNat, by omega⟩
    rcases hex_nat with ⟨m, rfl⟩
    have hm1 : 1 <= m := by omega
    have hNm : N = 53 * m := by omega
    have hv3m : v3 = 84 * m := by omega
    have hv5m : v5 = 123 * m := by omega
    by_cases hm8 : m <= 8
    · exact ⟨m, hm1, hm8, hNm, hv3m, hv5m⟩
    · have hm9 : 9 <= m := by omega
      have hnot : ¬ isPatentPrimeVal 5 (53 * m) (123 * m) := h5_53_exact_8.2 m hm9
      rw [← hNm, ← hv5m] at hnot
      exact False.elim (hnot hp5)
  · intro h
    rcases h with ⟨m, hm1, hm8, rfl, rfl, rfl⟩
    have hreal := eight_systems_realized_and_patent_valid m hm1 hm8
    exact ⟨hreal.2.2.1, hreal.2.2.2.1⟩

theorem patent_unique_in_1_to_105_from_master (N v3 v5 : Nat)
    (hlo : 1 <= N) (hhi : N <= 105)
    (hp3 : isPatentPrimeVal 3 N v3) (hp5 : isPatentPrimeVal 5 N v5) :
    (schismaVal (N : Int) (v3 : Int) (v5 : Int) = 0 ∧
     kleismaVal (N : Int) (v3 : Int) (v5 : Int) = 0) ↔
    (N = 53 ∧ v3 = 84 ∧ v5 = 123) := by
  constructor
  · intro h
    have hm := (five_limit_schisma_kleisma_patent_iff_all_N N v3 v5 hlo hp3 hp5).mp h
    rcases hm with ⟨m, hm1, hm8, hNm, hv3m, hv5m⟩
    omega
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩
    have h1 := eight_systems_realized_and_patent_valid 1 (by omega) (by omega)
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩

-- ============================================================================
-- SECTION C: 12-TET, 24-TET, 36-TET, 48-TET (H_5(12) = 3) and 118-TET Proofs
-- ============================================================================

theorem h5_12_exact_3_and_48_tet_break :
    (∀ m : Nat, 1 <= m → m <= 3 →
      isPatentPrimeVal 3 (12 * m) (19 * m) ∧
      isPatentPrimeVal 5 (12 * m) (28 * m) ∧
      schismaVal ((12 * m : Nat) : Int) ((19 * m : Nat) : Int) ((28 * m : Nat) : Int) = 0 ∧
      kleismaVal ((12 * m : Nat) : Int) ((19 * m : Nat) : Int) ((28 * m : Nat) : Int) = (m : Int) ∧
      syntonicVal ((12 * m : Nat) : Int) ((19 * m : Nat) : Int) ((28 * m : Nat) : Int) = 0) ∧
    (∀ m : Nat, 4 <= m → ¬ isPatentPrimeVal 5 (12 * m) (28 * m)) ∧
    isPatentPrimeVal 3 48 76 ∧
    isPatentPrimeVal 5 48 111 ∧
    schismaVal 48 76 111 = -1 ∧
    kleismaVal 48 76 111 = -2 ∧
    syntonicVal 48 76 111 = 1 := by
  have hlo3 : 2 ^ 19 < 3 ^ 12 := by
    have a : 2 ^ 19 = 524288 := rfl
    have b : 3 ^ 12 = 531441 := rfl
    rw [a, b]; omega
  have htop3_m4 : (3 ^ 12) ^ 8 < 2 * ((2 ^ 19) ^ 8) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have e2 : 2 * ((2 : Nat) ^ (19 * 8)) = (2 : Nat) ^ 153 := by
      have s : 2 * ((2 : Nat) ^ (19 * 8)) = ((2 : Nat) ^ (19 * 8)) * 2 := Nat.mul_comm _ _
      rw [s, ← Nat.pow_succ]
    rw [e2]
    have a : 3 ^ (12 * 8) = 6362685441135942358474828762538534230890216321 := rfl
    have b : 2 ^ 153 = 11417981541647679048466287755595961091061972992 := rfl
    rw [a, b]; omega
  have hhi5 : 5 ^ 12 < 2 ^ 28 := by
    have a : 5 ^ 12 = 244140625 := rfl
    have b : 2 ^ 28 = 268435456 := rfl
    rw [a, b]; omega
  have hbot5_m3 : (2 ^ 28) ^ 6 < 2 * ((5 ^ 12) ^ 6) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have v2 : 2 ^ (28 * 6) = 374144419156711147060143317175368453031918731001856 := rfl
    have v5 : 2 * (5 ^ (12 * 6)) = 423516473627150169534161250339820981025695800781250 := rfl
    rw [v2, v5]; omega
  have hbreak5_m4 : 2 * ((5 ^ 12) ^ 8) < (2 ^ 28) ^ 8 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have v5 : 2 * (5 ^ (12 * 8)) =
      25243548967072377773175314089049159349542605923488736152648925781250 := rfl
    have v2 : 2 ^ (28 * 8) =
      26959946667150639794667015087019630673637144422540572481103610249216 := rfl
    rw [v5, v2]; omega
  have hp3_48 : isPatentPrimeVal 3 48 76 := by
    have h4 := patent_downward_above 2 3 12 19 4 4 (by omega) rfl (by omega) (by omega) (by omega)
      hlo3 htop3_m4
    have i1 : 12 * 4 = 48 := rfl
    have i2 : 19 * 4 = 76 := rfl
    rw [i1, i2] at h4; exact h4
  have hp5_48 : isPatentPrimeVal 5 48 111 := by
    unfold isPatentPrimeVal isPatentBaseVal
    have vlo : 2 ^ (2 * 111 - 1) =
      3369993333393829974333376885877453834204643052817571560137951281152 := rfl
    have vmid : 5 ^ (2 * 48) =
      12621774483536188886587657044524579674771302961744368076324462890625 := rfl
    have vhi : 2 ^ (2 * 111 + 1) =
      13479973333575319897333507543509815336818572211270286240551805124608 := rfl
    rw [vlo, vmid, vhi]; omega
  refine ⟨?_, ?_, hp3_48, hp5_48, ?_, ?_, ?_⟩
  · intro m hm1 hm3
    have hp3m := patent_downward_above 2 3 12 19 4 m (by omega) rfl (by omega) hm1 (by omega)
      hlo3 htop3_m4
    have hp5m := patent_downward_below 2 5 12 28 3 m (by omega) rfl (by omega) hm1 hm3
      hhi5 hbot5_m3
    refine ⟨hp3m, hp5m, ?_, ?_, ?_⟩
    · unfold schismaVal; omega
    · unfold kleismaVal; omega
    · unfold syntonicVal; omega
  · intro m hm4
    exact patent_upward_break_below 2 5 12 28 4 m rfl (by omega) (by omega) hhi5 hbreak5_m4 hm4
  · unfold schismaVal; omega
  · unfold kleismaVal; omega
  · unfold syntonicVal; omega

theorem champion_118_tet_exact_commas_and_patent :
    isPatentPrimeVal 3 118 187 ∧
    isPatentPrimeVal 5 118 274 ∧
    schismaVal 118 187 274 = 0 ∧
    kleismaVal 118 187 274 = 1 ∧
    syntonicVal 118 187 274 = 2 := by
  have hp3 : isPatentPrimeVal 3 118 187 := by
    unfold isPatentPrimeVal isPatentBaseVal
    have a : 2 ^ (2 * 187 - 1) =
      19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323392 := rfl
    have b : 3 ^ (2 * 118) =
      39867234790105605031052158475473603885214482123791380926166081133054854638190873316632624557307582586552837323121 := rfl
    have c : 2 ^ (2 * 187 + 1) =
      76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293568 := rfl
    rw [a, b, c]; omega
  have hp5 : isPatentPrimeVal 5 118 274 := by
    unfold isPatentPrimeVal isPatentBaseVal
    have a : 2 ^ (2 * 274 - 1) =
      460688772561223309599799143187044542348256984914116263229517370635452168260760357920669766257038423772151901248872539660616526444082616288154471954520592778765795328 := rfl
    have b : 5 ^ (2 * 118) =
      905567907882671236750911929088779178068253119813913818958261488993550131859284511473953145196095809945395243929687782965588273287327325533624389208853244781494140625 := rfl
    have c : 2 ^ (2 * 274 + 1) =
      1842755090244893238399196572748178169393027939656465052918069482541808673043041431682679065028153695088607604995490158642466105776330465152617887818082371115063181312 := rfl
    rw [a, b, c]; omega
  refine ⟨hp3, hp5, ?_, ?_, ?_⟩
  · unfold schismaVal; omega
  · unfold kleismaVal; omega
  · unfold syntonicVal; omega

/-- Tropical Min-Decomposition of Multi-Prime Subdivision Horizons. -/
theorem tropical_min_horizon_iff (HP HQ m : Nat) :
    ((1 <= m ∧ m <= HP) ∧ (1 <= m ∧ m <= HQ)) ↔ (1 <= m ∧ m <= Nat.min HP HQ) := by
  change ((1 <= m ∧ m <= HP) ∧ (1 <= m ∧ m <= HQ)) ↔ (1 <= m ∧ m <= if HP <= HQ then HP else HQ)
  split <;> omega

end Konu12FiveLimit53TetComplete
end
