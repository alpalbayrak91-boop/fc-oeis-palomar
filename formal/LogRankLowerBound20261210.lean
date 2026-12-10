/-
Target: google-deepmind/formal-conjectures
File:   FormalConjectures/Wikipedia/LogRankConjecture.lean
Commit: 17acd0f (blob SHA e83deb1dc2f7319eb3fd5f8332c8b9a463742aef)
Theorem: LogRankConjecture.log_lower_bound

What this file proves:
  Proves verbatim `LogRankConjecture.log_lower_bound`: for any finite two-party
  Boolean function `f : X -> Y -> Bool` taking the value `true` at least once,
  `Real.logb 2 (commMatrix f).rank <= (detCommComplexity f : Real)`.
  Uses exact monochromatic-rectangle induction on `Protocol X Y` (showing
  `(commMatrix P.eval).rank <= 2 ^ P.depth`) and finite-domain protocol existence.

What this file does NOT prove:
  Does NOT prove `lovett_root_rank_bound`, `sudakov_tomon_root_rank_bound`, or
  the open `log_rank_conjecture`.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace LogRankConjecture

/-- A deterministic two-party communication protocol tree on domains `X` and `Y` with Boolean
output. At each internal step, either the first party sends one bit (`sendLeft`) or the second
party sends one bit (`sendRight`). -/
inductive Protocol (X Y : Type*) : Type _
  | leaf (b : Bool) : Protocol X Y
  | sendLeft (f : X → Bool) (next : Bool → Protocol X Y) : Protocol X Y
  | sendRight (g : Y → Bool) (next : Bool → Protocol X Y) : Protocol X Y

/-- Evaluates a deterministic communication protocol `P` on input `(x, y)`. -/
def Protocol.eval {X Y : Type*} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

/-- Worst-case number of bits exchanged (tree depth) in a deterministic protocol `P`. -/
def Protocol.depth {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic communication complexity $D(f)$ of $f : X \to Y \to \mathrm{Bool}$, defined as
the least depth of a protocol tree computing $f$. -/
noncomputable def detCommComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}

/-- Real $\{0, 1\}$-matrix $M_f$ associated with $f : X \to Y \to \mathrm{Bool}$. -/
def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

private lemma rank_add_le_add_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (A B : Matrix X Y ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  have hle : Submodule.span ℝ (Set.range (A + B).row) ≤
      Submodule.span ℝ (Set.range A.row) ⊔ Submodule.span ℝ (Set.range B.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  have hmono := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range A.row)) (Submodule.span ℝ (Set.range B.row))
  omega

private lemma rank_const_one_le_one {X Y : Type*} [Fintype X] [Fintype Y] :
    (commMatrix (fun (_ : X) (_ : Y) => true)).rank ≤ 1 := by
  have h : commMatrix (fun (_ : X) (_ : Y) => true) =
      Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) := by
    ext x y
    simp [commMatrix, Matrix.vecMulVec]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

private lemma rank_commMatrix_eval_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Protocol X Y) : (commMatrix P.eval).rank ≤ 2 ^ P.depth := by
  classical
  induction P with
  | leaf b =>
    cases b with
    | false =>
      have h0 : commMatrix (Protocol.leaf false : Protocol X Y).eval = 0 := by
        ext x y
        simp [commMatrix, Protocol.eval]
      rw [h0, Matrix.rank_zero]
      exact Nat.zero_le _
    | true =>
      simpa [Protocol.depth, Protocol.eval] using (rank_const_one_le_one (X := X) (Y := Y))
  | sendLeft g next ih =>
    let D0 : Matrix X X ℝ := Matrix.diagonal (fun x => if g x = false then (1 : ℝ) else 0)
    let D1 : Matrix X X ℝ := Matrix.diagonal (fun x => if g x = true then (1 : ℝ) else 0)
    have hdecomp : commMatrix (Protocol.sendLeft g next).eval =
        D0 * commMatrix (next false).eval + D1 * commMatrix (next true).eval := by
      ext x y
      cases hgx : g x <;>
        simp [D0, D1, Matrix.diagonal_mul, commMatrix, Protocol.eval, hgx]
    rw [hdecomp]
    have hadd := rank_add_le_add_rank (D0 * commMatrix (next false).eval) (D1 * commMatrix (next true).eval)
    have h0 := Matrix.rank_mul_le_right D0 (commMatrix (next false).eval)
    have h1 := Matrix.rank_mul_le_right D1 (commMatrix (next true).eval)
    have hpow0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hpow1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    calc
      (D0 * commMatrix (next false).eval + D1 * commMatrix (next true).eval).rank
        ≤ (D0 * commMatrix (next false).eval).rank + (D1 * commMatrix (next true).eval).rank := hadd
      _ ≤ (commMatrix (next false).eval).rank + (commMatrix (next true).eval).rank := Nat.add_le_add h0 h1
      _ ≤ 2 ^ (next false).depth + 2 ^ (next true).depth := Nat.add_le_add (ih false) (ih true)
      _ ≤ 2 ^ max (next false).depth (next true).depth + 2 ^ max (next false).depth (next true).depth :=
          Nat.add_le_add hpow0 hpow1
      _ = 2 ^ (Protocol.sendLeft g next).depth := by
          simp only [Protocol.depth]; ring
  | sendRight g next ih =>
    let D0 : Matrix Y Y ℝ := Matrix.diagonal (fun y => if g y = false then (1 : ℝ) else 0)
    let D1 : Matrix Y Y ℝ := Matrix.diagonal (fun y => if g y = true then (1 : ℝ) else 0)
    have hdecomp : commMatrix (Protocol.sendRight g next).eval =
        commMatrix (next false).eval * D0 + commMatrix (next true).eval * D1 := by
      ext x y
      cases hgy : g y <;>
        simp [D0, D1, Matrix.mul_diagonal, commMatrix, Protocol.eval, hgy]
    rw [hdecomp]
    have hadd := rank_add_le_add_rank (commMatrix (next false).eval * D0) (commMatrix (next true).eval * D1)
    have h0 := Matrix.rank_mul_le_left (commMatrix (next false).eval) D0
    have h1 := Matrix.rank_mul_le_left (commMatrix (next true).eval) D1
    have hpow0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hpow1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    calc
      (commMatrix (next false).eval * D0 + commMatrix (next true).eval * D1).rank
        ≤ (commMatrix (next false).eval * D0).rank + (commMatrix (next true).eval * D1).rank := hadd
      _ ≤ (commMatrix (next false).eval).rank + (commMatrix (next true).eval).rank := Nat.add_le_add h0 h1
      _ ≤ 2 ^ (next false).depth + 2 ^ (next true).depth := Nat.add_le_add (ih false) (ih true)
      _ ≤ 2 ^ max (next false).depth (next true).depth + 2 ^ max (next false).depth (next true).depth :=
          Nat.add_le_add hpow0 hpow1
      _ = 2 ^ (Protocol.sendRight g next).depth := by
          simp only [Protocol.depth]; ring

private lemma exists_protocol_on_finset {X Y : Type*} [DecidableEq X]
    (f : X → Y → Bool) (s : Finset X) :
    ∃ P : Protocol X Y, ∀ x ∈ s, ∀ y : Y, P.eval x y = f x y := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨.leaf false, by intro x hx; simp at hx⟩
  | @insert a s ha ih =>
    rcases ih with ⟨Ps, hPs⟩
    refine ⟨.sendLeft (fun x => decide (x = a))
      (fun b => if b then .sendRight (fun y => f a y) (fun c => .leaf c) else Ps), ?_⟩
    intro x hx y
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · simp [Protocol.eval]
    · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
      simp [Protocol.eval, hxa, hPs x hxs y]

private lemma exists_protocol {X Y : Type*} [Fintype X] (f : X → Y → Bool) :
    ∃ P : Protocol X Y, P.eval = f := by
  classical
  rcases exists_protocol_on_finset f Finset.univ with ⟨P, hP⟩
  refine ⟨P, ?_⟩
  ext x y
  exact hP x (Finset.mem_univ x) y

private lemma rank_commMatrix_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hf : ∃ x y, f x y = true) : 0 < (commMatrix f).rank := by
  classical
  rcases hf with ⟨x, y, hxy⟩
  by_contra h
  have h0 : (commMatrix f).rank = 0 := Nat.eq_zero_of_not_pos h
  rw [← Matrix.finrank_span_range_row, Submodule.finrank_eq_zero] at h0
  have hmem : (commMatrix f).row x ∈ Submodule.span ℝ (Set.range (commMatrix f).row) :=
    Submodule.subset_span ⟨x, rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  have hy := congr_fun hmem y
  simp [commMatrix, hxy] at hy

/--
**Log-rank lower bound**: for every finite two-party Boolean function $f$ that takes the value
`true` at least once, $\log_2 \operatorname{rank}_{\mathbb{R}}(M_f) \le D(f)$.
-/
theorem log_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hf : ∃ x y, f x y = true) :
    Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ) := by
  have hne : {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}.Nonempty := by
    rcases exists_protocol f with ⟨P, hP⟩
    exact ⟨P.depth, P, hP, le_rfl⟩
  rcases Nat.sInf_mem hne with ⟨P, hP, hdepth⟩
  have hrk_le : (commMatrix f).rank ≤ 2 ^ detCommComplexity f := by
    calc
      (commMatrix f).rank = (commMatrix P.eval).rank := by rw [hP]
      _ ≤ 2 ^ P.depth := rank_commMatrix_eval_le P
      _ ≤ 2 ^ detCommComplexity f := Nat.pow_le_pow_right (by norm_num) hdepth
  have hrk_pos : (0 : ℝ) < ((commMatrix f).rank : ℝ) := by
    exact_mod_cast rank_commMatrix_pos f hf
  have hrk_le_real : ((commMatrix f).rank : ℝ) ≤ (2 : ℝ) ^ detCommComplexity f := by
    exact_mod_cast hrk_le
  calc
    Real.logb 2 ((commMatrix f).rank : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ detCommComplexity f) :=
        Real.logb_le_logb_of_le (by norm_num) hrk_pos hrk_le_real
    _ = (detCommComplexity f : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end LogRankConjecture

#print axioms LogRankConjecture.log_lower_bound
