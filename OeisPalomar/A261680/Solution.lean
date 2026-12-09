/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Alp Albayrak.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Solution: OEIS A261680 (`conjecture`, sum of four binary palindromes)

What this file proves:
- `OeisA261680.conjecture`: for every `n : Nat`, `0 < a n`, i.e., every natural number is the
  sum of four binary palindromes (Rajasekaran, Shallit, and Smith 2017, arXiv:1706.10206).
- Universal two-step dyadic interval-covering induction (`R_cover` and `S_cover`) with
  0 `sorry`, 0 `native_decide`, and standard Lean axioms `[propext, Classical.choice, Quot.sound]`
  (plus 7 finite `decide` checks on small base-case constants).

What this file does NOT prove:
- Asymptotic growth bounds or minimal-summand counts (`<= 3` vs `4`) for individual `n`.
-/

@[expose] public section

namespace OeisA261680

/-- Whether k is a binary palindrome (A006995). -/
def isBinaryPalindrome (k : ℕ) : Bool :=
  (Nat.digits 2 k).reverse == Nat.digits 2 k

/--
The number of ordered quadruples (u, v, w, x) of binary palindromes with u + v + w + x = n.
-/
def a (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n + 1),
    ∑ v ∈ Finset.range (n - u + 1),
      ∑ w ∈ Finset.range (n - (u + v) + 1),
        let x := n - (u + v + w)
        if isBinaryPalindrome u &&
           isBinaryPalindrome v &&
           isBinaryPalindrome w &&
           isBinaryPalindrome x
        then 1 else 0

private lemma a_pos_of_four {n u v w x : ℕ}
    (hsum : u + v + w + x = n)
    (hu : isBinaryPalindrome u = true)
    (hv : isBinaryPalindrome v = true)
    (hw : isBinaryPalindrome w = true)
    (hx : isBinaryPalindrome x = true) : 0 < a n := by
  have hu_mem : u ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hv_mem : v ∈ Finset.range (n - u + 1) := Finset.mem_range.mpr (by omega)
  have hw_mem : w ∈ Finset.range (n - (u + v) + 1) := Finset.mem_range.mpr (by omega)
  have hx_eq : n - (u + v + w) = x := by omega
  have h1 : 1 ≤ ∑ w' ∈ Finset.range (n - (u + v) + 1),
      (if isBinaryPalindrome u && isBinaryPalindrome v &&
          isBinaryPalindrome w' && isBinaryPalindrome (n - (u + v + w'))
       then 1 else 0) := by
    have hle := Finset.single_le_sum
      (f := fun w' => if isBinaryPalindrome u && isBinaryPalindrome v &&
          isBinaryPalindrome w' && isBinaryPalindrome (n - (u + v + w'))
       then 1 else 0)
      (fun _ _ => Nat.zero_le _) hw_mem
    simpa [hx_eq, hu, hv, hw, hx] using hle
  have h2 : 1 ≤ ∑ v' ∈ Finset.range (n - u + 1),
      ∑ w' ∈ Finset.range (n - (u + v') + 1),
        (if isBinaryPalindrome u && isBinaryPalindrome v' &&
            isBinaryPalindrome w' && isBinaryPalindrome (n - (u + v' + w'))
         then 1 else 0) :=
    le_trans h1 (Finset.single_le_sum
      (f := fun v' => ∑ w' ∈ Finset.range (n - (u + v') + 1),
        if isBinaryPalindrome u && isBinaryPalindrome v' &&
            isBinaryPalindrome w' && isBinaryPalindrome (n - (u + v' + w'))
        then 1 else 0)
      (fun _ _ => Nat.zero_le _) hv_mem)
  have h3 : 1 ≤ a n :=
    le_trans h2 (Finset.single_le_sum
      (f := fun u' => ∑ v' ∈ Finset.range (n - u' + 1),
        ∑ w' ∈ Finset.range (n - (u' + v') + 1),
          if isBinaryPalindrome u' && isBinaryPalindrome v' &&
              isBinaryPalindrome w' && isBinaryPalindrome (n - (u' + v' + w'))
          then 1 else 0)
      (fun _ _ => Nat.zero_le _) hu_mem)
  omega

private lemma ofDigits_append_singleton (l : List ℕ) (d : ℕ) :
    Nat.ofDigits 2 (l ++ [d]) = Nat.ofDigits 2 l + 2 ^ l.length * d := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_right_comm]
    omega

private lemma isBinaryPalindrome_zero : isBinaryPalindrome 0 = true := by
  simp [isBinaryPalindrome]

private lemma isBinaryPalindrome_one : isBinaryPalindrome 1 = true := by
  simp [isBinaryPalindrome]

private def IsPaddedPal (m q : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = m ∧ (∀ b ∈ l, b < 2) ∧ l.reverse = l ∧ Nat.ofDigits 2 l = q

private lemma isPaddedPal_zero : IsPaddedPal 0 0 :=
  ⟨[], rfl, by simp, rfl, by simp [Nat.ofDigits]⟩

private lemma isPaddedPal_one_zero : IsPaddedPal 1 0 :=
  ⟨[0], rfl, by simp, rfl, by simp [Nat.ofDigits]⟩

private lemma isPaddedPal_one_one : IsPaddedPal 1 1 :=
  ⟨[1], rfl, by simp, rfl, by simp [Nat.ofDigits]⟩

private lemma isPaddedPal_step {m q d : ℕ} (hd : d < 2) (hq : IsPaddedPal m q) :
    IsPaddedPal (m + 2) (d * (2 ^ (m + 1) + 1) + 2 * q) := by
  obtain ⟨l, hlen, hlt, hrev, hval⟩ := hq
  refine ⟨d :: (l ++ [d]), ?_, ?_, ?_, ?_⟩
  · simp [hlen]
  · intro b hb
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb | rfl
    · exact hd
    · exact hlt b hb
    · exact hd
  · simp [hrev]
  · simp only [Nat.ofDigits, ofDigits_append_singleton, hlen, hval, Nat.pow_succ]
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl <;> omega

private lemma isBinaryPalindrome_wrap {m q : ℕ} (hq : IsPaddedPal m q) :
    isBinaryPalindrome ((2 ^ (m + 1) + 1) + 2 * q) = true := by
  obtain ⟨l, hlen, hlt, hrev, hval⟩ := hq
  let L : List ℕ := 1 :: (l ++ [1])
  have hL_lt : ∀ b ∈ L, b < 2 := by
    intro b hb
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb | rfl
    · omega
    · exact hlt b hb
    · omega
  have hL_last : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
    intro h
    have hEq : L = (1 :: l) ++ [1] := rfl
    rw [List.getLast_congr h (by simp) hEq, List.getLast_append_singleton]
    omega
  have hL_val : Nat.ofDigits 2 L = (2 ^ (m + 1) + 1) + 2 * q := by
    simp only [L, Nat.ofDigits, ofDigits_append_singleton, hlen, hval, Nat.pow_succ]
    omega
  have hdig : Nat.digits 2 ((2 ^ (m + 1) + 1) + 2 * q) = L := by
    rw [← hL_val]
    exact Nat.digits_ofDigits 2 (by omega) L hL_lt hL_last
  have hL_rev : L.reverse = L := by simp [L, hrev]
  unfold isBinaryPalindrome; rw [hdig, hL_rev]; simp

private def paddedPals : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | m + 2 => (paddedPals m).flatMap (fun q => [2 * q, (2 ^ (m + 1) + 1) + 2 * q])

private lemma isPaddedPal_of_mem_paddedPals :
    ∀ m q, q ∈ paddedPals m → IsPaddedPal m q
  | 0, q, hq => by
    simp only [paddedPals, List.mem_singleton] at hq
    subst hq; exact isPaddedPal_zero
  | 1, q, hq => by
    simp only [paddedPals, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact isPaddedPal_one_zero
    · exact isPaddedPal_one_one
  | m + 2, q, hq => by
    simp only [paddedPals, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    obtain ⟨q0, hq0, rfl | rfl⟩ := hq
    · have h0 := isPaddedPal_step (d := 0) (by omega) (isPaddedPal_of_mem_paddedPals m q0 hq0)
      simpa using h0
    · have h1 := isPaddedPal_step (d := 1) (by omega) (isPaddedPal_of_mem_paddedPals m q0 hq0)
      simpa using h1

private def smallPals : List ℕ :=
  0 :: 1 :: (List.range 7).flatMap (fun m =>
    (paddedPals m).map (fun q => (2 ^ (m + 1) + 1) + 2 * q))

private lemma isBinaryPalindrome_of_mem_smallPals {p : ℕ} (hp : p ∈ smallPals) :
    isBinaryPalindrome p = true := by
  simp only [smallPals, List.mem_cons, List.mem_flatMap, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨m, _, q, hq, rfl⟩
  · exact isBinaryPalindrome_zero
  · exact isBinaryPalindrome_one
  · exact isBinaryPalindrome_wrap (isPaddedPal_of_mem_paddedPals m q hq)

private def checkRange (l1 l2 l3 : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | lo, (a, b, c) :: rest =>
    l1.elem a && l2.elem b && l3.elem c && (a + b + c == lo) && checkRange l1 l2 l3 (lo + 1) rest

private lemma exists_of_checkRange {l1 l2 l3 : List ℕ} :
    ∀ (lo : ℕ) (ws : List (ℕ × ℕ × ℕ)),
      checkRange l1 l2 l3 lo ws = true →
      ∀ target, lo ≤ target → target < lo + ws.length →
        ∃ a b c, a ∈ l1 ∧ b ∈ l2 ∧ c ∈ l3 ∧ a + b + c = target
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | lo, (a, b, c) :: rest, hcheck, target, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
      beq_iff_eq] at hcheck
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hsum⟩, hrest⟩ := hcheck
    by_cases h : target = lo
    · subst h; exact ⟨a, b, c, ha, hb, hc, hsum⟩
    · exact exists_of_checkRange (lo + 1) rest hrest target (by omega) (by simp at hhi; omega)

private def checkOddRange : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (a, b, c) :: rest =>
    smallPals.elem a && smallPals.elem b && smallPals.elem c &&
      (a + b + c == 2 * k + 1) && checkOddRange (k + 1) rest

private lemma exists_of_checkOddRange :
    ∀ (k0 : ℕ) (ws : List (ℕ × ℕ × ℕ)),
      checkOddRange k0 ws = true →
      ∀ k, k0 ≤ k → k < k0 + ws.length →
        ∃ u v w, isBinaryPalindrome u = true ∧ isBinaryPalindrome v = true ∧
          isBinaryPalindrome w = true ∧ u + v + w = 2 * k + 1
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | k0, (a, b, c) :: rest, hcheck, k, hlo, hhi => by
    simp only [checkOddRange, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
      beq_iff_eq] at hcheck
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hsum⟩, hrest⟩ := hcheck
    by_cases h : k = k0
    · subst h
      exact ⟨a, b, c, isBinaryPalindrome_of_mem_smallPals ha,
        isBinaryPalindrome_of_mem_smallPals hb, isBinaryPalindrome_of_mem_smallPals hc, hsum⟩
    · exact exists_of_checkOddRange (k0 + 1) rest hrest k (by omega) (by simp at hhi; omega)

private def wS6 : List (ℕ × ℕ × ℕ) := [
  (0,10,6), (0,17,0), (18,0,0), (0,10,9), (0,14,6), (0,21,0), (18,4,0), (0,17,6),
  (18,0,6), (0,10,15), (0,17,9), (0,27,0), (18,10,0), (0,14,15), (0,21,9), (0,31,0),
  (0,17,15), (0,27,6), (18,10,6), (18,17,0), (0,27,9), (0,31,6), (18,14,6), (33,0,6),
  (0,31,9), (18,17,6), (0,27,15), (33,10,0), (18,17,9), (18,27,0), (0,31,15), (33,14,0),
  (33,0,15), (33,10,6), (33,17,0), (18,27,6), (33,10,9), (33,14,6), (33,21,0), (18,31,6),
  (33,17,6), (51,0,6), (33,10,15), (33,17,9), (33,27,0), (51,10,0), (33,14,15), (33,21,9),
  (33,31,0), (33,17,15), (33,27,6), (51,10,6), (51,17,0), (33,27,9), (33,31,6), (51,14,6),
  (51,21,0), (33,31,9), (51,17,6), (33,27,15), (51,10,15), (51,17,9), (51,27,0), (33,31,15),
  (51,14,15), (51,21,9), (51,31,0), (51,17,15), (51,27,6), (45,31,9), (63,17,6), (51,27,9),
  (51,31,6), (63,17,9), (63,27,0), (51,31,9), (63,14,15), (51,27,15), (63,31,0), (63,17,15),
  (63,27,6)
]

private def wS7 : List (ℕ × ℕ × ℕ) := [
  (0,18,14), (0,33,0), (0,30,4), (0,18,17), (20,12,4), (0,33,4), (34,0,4), (0,18,21),
  (0,30,10), (20,0,21), (20,18,4), (0,33,10), (0,30,14), (0,18,27), (34,12,0), (0,33,14),
  (34,0,14), (0,18,31), (0,33,17), (0,51,0), (34,18,0), (20,33,0), (0,33,21), (0,51,4),
  (34,18,4), (0,30,27), (54,0,4), (0,45,14), (0,33,27), (0,51,10), (0,45,17), (0,63,0),
  (0,33,31), (0,51,14), (0,45,21), (0,63,4), (0,51,17), (65,0,4), (20,33,17), (34,33,4),
  (0,51,21), (0,63,10), (34,30,10), (65,0,10), (0,45,31), (0,63,14), (0,51,27), (65,0,14),
  (0,63,17), (65,12,4), (0,51,31), (65,18,0), (0,63,21), (34,51,0), (65,0,21), (65,18,4),
  (34,33,21), (34,51,4), (0,63,27), (65,12,14), (65,0,27), (65,18,10), (0,63,31), (65,30,0),
  (65,0,31), (65,18,14), (65,33,0), (65,30,4), (65,18,17), (34,63,4), (65,33,4), (99,0,4),
  (65,18,21), (65,30,10), (34,51,21), (34,63,10), (65,33,10), (65,30,14), (65,18,27), (34,63,14),
  (65,33,14), (99,0,14), (65,18,31), (65,33,17), (65,51,0), (99,18,0), (34,63,21), (65,33,21),
  (65,51,4), (99,18,4), (65,30,27), (119,0,4), (65,45,14), (65,33,27), (65,51,10), (65,45,17),
  (65,63,0), (65,33,31), (65,51,14), (65,45,21), (65,63,4), (65,51,17), (99,18,17), (85,33,17),
  (99,33,4), (65,51,21), (65,63,10), (99,30,10), (85,51,4), (65,45,31), (65,63,14), (65,51,27),
  (99,18,27), (65,63,17), (99,33,14), (65,51,31), (99,18,31), (65,63,21), (99,51,0), (85,45,21),
  (85,63,4), (99,33,21), (99,51,4), (65,63,27), (99,30,27), (85,51,21), (99,45,14), (65,63,31),
  (99,51,10), (99,45,17), (99,63,0), (99,33,31), (99,51,14), (99,45,21), (99,63,4), (99,51,17),
  (119,18,31), (85,63,21), (119,51,0), (99,51,21), (99,63,10), (119,33,21), (119,51,4), (99,45,31),
  (99,63,14), (99,51,27), (119,45,14), (99,63,17), (119,51,10), (99,51,31), (119,63,0), (99,63,21),
  (119,51,14), (119,45,21), (119,63,4), (119,51,17), (127,51,10), (99,63,27), (127,63,0), (119,51,21),
  (119,63,10)
]

private def wR6 : List (ℕ × ℕ × ℕ) := [
  (0,18,14), (0,33,0), (0,30,4), (0,18,17), (18,18,0), (0,33,4), (12,12,14), (0,18,21),
  (0,30,10), (12,12,17), (12,30,0), (0,33,10), (0,30,14), (0,18,27), (18,18,10), (0,33,14),
  (18,30,0), (0,18,31), (0,33,17), (0,51,0), (18,30,4), (18,18,17), (0,33,21), (0,51,4),
  (12,30,14), (0,30,27), (18,30,10), (0,45,14), (0,33,27), (0,51,10), (0,45,17), (0,63,0),
  (0,33,31), (0,51,14), (0,45,21), (0,63,4), (0,51,17), (18,51,0), (33,33,4), (12,45,14),
  (0,51,21), (0,63,10), (12,45,17), (18,30,27), (0,45,31), (0,63,14), (0,51,27), (18,51,10),
  (0,63,17), (18,63,0), (0,51,31), (33,33,17), (0,63,21), (18,63,4), (18,51,17), (33,33,21),
  (33,51,4), (12,63,14), (0,63,27), (18,63,10), (33,45,14), (33,33,27), (0,63,31), (33,45,17),
  (33,63,0), (33,33,31), (33,51,14), (33,45,21), (33,63,4), (33,51,17), (18,63,21), (30,63,10),
  (45,45,14), (33,51,21), (33,63,10), (45,45,17), (18,63,27), (33,45,31), (33,63,14), (33,51,27),
  (18,63,31), (33,63,17), (51,63,0), (33,51,31), (51,51,14), (33,63,21), (51,63,4), (51,51,17),
  (30,63,27), (45,45,31), (45,63,14), (33,63,27), (51,63,10), (45,63,17), (63,63,0), (33,63,31),
  (51,63,14)
]

private def wR7 : List (ℕ × ℕ × ℕ) := [
  (0,34,30), (0,65,0), (0,54,12), (0,34,33), (34,34,0), (8,28,33), (20,20,30), (0,20,51),
  (0,54,18), (0,73,0), (0,62,12), (0,42,33), (34,42,0), (0,65,12), (20,28,30), (0,34,45),
  (0,62,18), (20,28,33), (20,62,0), (0,65,18), (0,54,30), (0,34,51), (34,34,18), (0,54,33),
  (34,54,0), (28,28,33), (28,62,0), (0,73,18), (0,62,30), (0,42,51), (34,42,18), (0,65,30),
  (34,62,0), (0,34,63), (0,65,33), (0,99,0), (34,54,12), (34,34,33), (42,42,18), (0,85,18),
  (20,54,30), (0,54,51), (0,73,33), (0,107,0), (34,62,12), (34,42,33), (0,65,45), (0,99,12),
  (20,62,30), (0,62,51), (34,62,18), (0,85,30), (0,65,51), (0,99,18), (0,85,33), (0,119,0),
  (54,54,12), (34,54,33), (42,62,18), (0,93,30), (0,73,51), (0,107,18), (0,93,33), (0,127,0),
  (0,65,63), (0,99,30), (0,85,45), (0,119,12), (0,99,33), (34,99,0), (54,62,18), (20,85,30),
  (0,85,51), (0,119,18), (0,93,45), (0,127,12), (0,107,33), (34,107,0), (65,65,12), (20,93,30),
  (0,99,45), (0,127,18), (20,93,33), (34,62,51), (0,85,63), (0,119,30), (0,99,51), (34,99,18),
  (0,119,33), (34,119,0), (28,93,33), (42,62,51), (0,93,63), (0,127,30), (0,107,51), (34,107,18),
  (0,127,33), (34,127,0), (0,99,63), (65,65,33), (0,119,45), (34,119,12), (34,99,33), (54,62,51),
  (65,85,18), (20,119,30), (0,119,51), (65,73,33), (0,127,45), (34,127,12), (34,107,33), (65,65,45),
  (65,99,12), (20,127,30), (0,127,51), (34,127,18), (65,85,30), (65,65,51), (0,119,63), (65,85,33),
  (65,119,0), (54,119,12), (34,119,33), (42,127,18), (65,93,30), (65,73,51), (0,127,63), (65,93,33),
  (65,127,0), (65,65,63), (65,99,30), (65,85,45), (65,119,12), (65,99,33), (34,119,45), (54,127,18),
  (85,85,30), (65,85,51), (65,119,18), (65,93,45), (65,127,12), (65,107,33), (34,127,45), (62,127,18),
  (85,93,30), (65,99,45), (65,127,18), (85,93,33), (34,127,51), (65,85,63), (65,119,30), (65,99,51),
  (34,119,63), (65,119,33), (99,119,0), (93,93,33), (42,127,51), (65,93,63), (65,127,30), (65,107,51),
  (34,127,63), (65,127,33), (99,127,0), (65,99,63), (99,99,30), (65,119,45), (99,119,12), (99,99,33),
  (54,127,51), (85,85,63), (85,119,30), (65,119,51), (99,119,18), (65,127,45), (99,127,12), (99,107,33),
  (62,127,51), (85,93,63), (85,127,30), (65,127,51), (99,127,18), (85,127,33), (119,127,0), (65,119,63),
  (99,119,30), (99,99,51), (119,119,12), (99,119,33), (107,127,18), (93,127,33), (127,127,0), (65,127,63),
  (99,127,30)
]

private def wOdd : List (ℕ × ℕ × ℕ) := [
  (0,0,1), (0,0,3), (0,0,5), (0,0,7), (0,0,9), (1,1,9), (1,3,9), (0,0,15),
  (0,0,17), (1,1,17), (0,0,21), (1,1,21), (1,3,21), (0,0,27), (1,1,27), (0,0,31),
  (0,0,33), (1,1,33), (1,3,33), (1,5,33), (1,7,33), (1,9,33), (0,0,45), (1,1,45),
  (1,3,45), (0,0,51), (1,1,51), (1,3,51), (1,5,51), (1,7,51), (1,9,51), (0,0,63),
  (0,0,65), (1,1,65), (1,3,65), (1,5,65), (0,0,73), (1,1,73), (1,3,73), (1,5,73),
  (1,7,73), (1,9,73), (0,0,85), (1,1,85), (1,3,85), (1,5,85), (0,0,93), (1,1,93),
  (1,3,93), (0,0,99), (1,1,99), (1,3,99), (1,5,99), (0,0,107), (1,1,107), (1,3,107),
  (1,5,107), (1,7,107), (1,9,107), (0,0,119), (1,1,119), (1,3,119), (1,5,119), (0,0,127),
  (0,0,129), (1,1,129), (1,3,129), (1,5,129), (1,7,129), (1,9,129), (1,21,119), (1,15,127),
  (1,15,129), (1,17,129), (1,21,127), (1,21,129), (0,0,153), (1,1,153), (1,3,153), (1,5,153),
  (1,7,153), (1,9,153), (0,0,165), (1,1,165), (1,3,165), (1,5,165), (1,7,165), (1,9,165),
  (3,9,165), (1,51,127), (1,15,165), (1,17,165), (1,31,153), (1,21,165), (0,0,189), (1,1,189),
  (1,3,189), (0,0,195), (1,1,195), (1,3,195), (1,5,195), (1,7,195), (1,9,195), (1,17,189),
  (3,17,189), (1,15,195), (1,17,195), (1,85,129), (1,27,189), (0,0,219), (1,1,219), (1,3,219),
  (1,5,219), (1,7,219), (1,9,219), (0,0,231), (1,1,231), (1,3,231), (1,5,231), (1,7,231),
  (1,9,231), (3,9,231), (5,9,231), (1,15,231), (1,17,231), (1,31,219), (1,21,231), (0,0,255),
  (1,1,255), (1,3,255)
]

private lemma check_wS6 : checkRange (paddedPals 6) (paddedPals 5) (paddedPals 4) 16 wS6 = true := by
  decide

private lemma check_wS7 : checkRange (paddedPals 7) (paddedPals 6) (paddedPals 5) 32 wS7 = true := by
  decide

private lemma check_wR6 : checkRange (paddedPals 6) (paddedPals 6) (paddedPals 5) 32 wR6 = true := by
  decide

private lemma check_wR7 : checkRange (paddedPals 7) (paddedPals 7) (paddedPals 6) 64 wR7 = true := by
  decide

private lemma check_wOdd : checkOddRange 0 wOdd = true := by
  decide

private lemma S_step_lift {m M d1 d2 d3 q1 q2 q3 : ℕ}
    (hm : 8 ≤ m)
    (hd1 : d1 < 2) (hd2 : d2 < 2) (hd3 : d3 < 2)
    (h1 : IsPaddedPal (m - 2) q1)
    (h2 : IsPaddedPal (m - 3) q2)
    (h3 : IsPaddedPal (m - 4) q3)
    (hsum : d1 * (4 * 2 ^ (m - 3) + 1) + d2 * (2 * 2 ^ (m - 3) + 1) +
            d3 * (2 ^ (m - 3) + 1) + 2 * (q1 + q2 + q3) = M) :
    ∃ r1 r2 r3, IsPaddedPal m r1 ∧ IsPaddedPal (m - 1) r2 ∧ IsPaddedPal (m - 2) r3 ∧
      r1 + r2 + r3 = M := by
  have hp1 : 2 ^ (m - 2 + 1) = 4 * 2 ^ (m - 3) := by
    have : m - 2 + 1 = (m - 3) + 2 := by omega
    rw [this, Nat.pow_add]; omega
  have hp2 : 2 ^ (m - 3 + 1) = 2 * 2 ^ (m - 3) := by
    have : m - 3 + 1 = (m - 3) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hp3 : 2 ^ (m - 4 + 1) = 2 ^ (m - 3) := by
    congr 1; omega
  have hr1 : IsPaddedPal m (d1 * (4 * 2 ^ (m - 3) + 1) + 2 * q1) := by
    have := isPaddedPal_step hd1 h1
    rw [hp1] at this
    have heq : m - 2 + 2 = m := by omega
    rwa [heq] at this
  have hr2 : IsPaddedPal (m - 1) (d2 * (2 * 2 ^ (m - 3) + 1) + 2 * q2) := by
    have := isPaddedPal_step hd2 h2
    rw [hp2] at this
    have heq : m - 3 + 2 = m - 1 := by omega
    rwa [heq] at this
  have hr3 : IsPaddedPal (m - 2) (d3 * (2 ^ (m - 3) + 1) + 2 * q3) := by
    have := isPaddedPal_step hd3 h3
    rw [hp3] at this
    have heq : m - 4 + 2 = m - 2 := by omega
    rwa [heq] at this
  exact ⟨_, _, _, hr1, hr2, hr3, by omega⟩

private lemma S_cover : ∀ m, 6 ≤ m →
    ∀ M, 2 * 2 ^ (m - 3) ≤ M → M ≤ 12 * 2 ^ (m - 3) →
      ∃ q1 q2 q3, IsPaddedPal m q1 ∧ IsPaddedPal (m - 1) q2 ∧ IsPaddedPal (m - 2) q3 ∧
        q1 + q2 + q3 = M := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm M hlo hhi
    by_cases h6 : m = 6
    · subst h6
      obtain ⟨a, b, c, ha, hb, hc, hsum⟩ :=
        exists_of_checkRange 16 wS6 check_wS6 M (by change 16 ≤ M at hlo; omega)
          (by change M ≤ 96 at hhi; have : wS6.length = 81 := rfl; omega)
      exact ⟨a, b, c, isPaddedPal_of_mem_paddedPals 6 a ha,
        isPaddedPal_of_mem_paddedPals 5 b hb, isPaddedPal_of_mem_paddedPals 4 c hc, hsum⟩
    by_cases h7 : m = 7
    · subst h7
      obtain ⟨a, b, c, ha, hb, hc, hsum⟩ :=
        exists_of_checkRange 32 wS7 check_wS7 M (by change 32 ≤ M at hlo; omega)
          (by change M ≤ 192 at hhi; have : wS7.length = 161 := rfl; omega)
      exact ⟨a, b, c, isPaddedPal_of_mem_paddedPals 7 a ha,
        isPaddedPal_of_mem_paddedPals 6 b hb, isPaddedPal_of_mem_paddedPals 5 c hc, hsum⟩
    have hm8 : 8 ≤ m := by omega
    set K := 2 ^ (m - 3) with hK_def
    have hK_eq : K = 4 * 2 ^ (m - 2 - 3) := by
      have : m - 3 = (m - 2 - 3) + 2 := by omega
      rw [hK_def, this, Nat.pow_add]; omega
    have hK_ge : 32 ≤ K := by
      rw [hK_def]
      have : 5 ≤ m - 3 := by omega
      exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) this)
    have call_ih : ∀ M', K ≤ 2 * M' → 2 * M' ≤ 6 * K →
        ∃ q1 q2 q3, IsPaddedPal (m - 2) q1 ∧ IsPaddedPal (m - 3) q2 ∧ IsPaddedPal (m - 4) q3 ∧
          q1 + q2 + q3 = M' := by
      intro M' h1 h2
      have := ih (m - 2) (by omega) (by omega) M' (by omega) (by omega)
      have e1 : m - 2 - 1 = m - 3 := by omega
      have e2 : m - 2 - 2 = m - 4 := by omega
      rwa [e1, e2] at this
    by_cases hpar : M % 2 = 0
    · by_cases c1 : M ≤ 6 * K
      · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih (M / 2) (by omega) (by omega)
        exact S_step_lift hm8 (d1 := 0) (d2 := 0) (d3 := 0) (by omega) (by omega) (by omega)
          h1 h2 h3 (by rw [← hK_def]; omega)
      · by_cases c2 : M ≤ 9 * K + 2
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (3 * K + 2)) / 2) (by omega) (by omega)
          exact S_step_lift hm8 (d1 := 0) (d2 := 1) (d3 := 1) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (6 * K + 2)) / 2) (by omega) (by omega)
          exact S_step_lift hm8 (d1 := 1) (d2 := 1) (d3 := 0) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
    · by_cases c1 : M ≤ 7 * K + 1
      · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (K + 1)) / 2) (by omega) (by omega)
        exact S_step_lift hm8 (d1 := 0) (d2 := 0) (d3 := 1) (by omega) (by omega) (by omega)
          h1 h2 h3 (by rw [← hK_def]; omega)
      · by_cases c2 : M ≤ 10 * K + 1
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (4 * K + 1)) / 2) (by omega) (by omega)
          exact S_step_lift hm8 (d1 := 1) (d2 := 0) (d3 := 0) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (7 * K + 3)) / 2) (by omega) (by omega)
          exact S_step_lift hm8 (d1 := 1) (d2 := 1) (d3 := 1) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)

private lemma R_step_lift {m M d1 d2 d3 q1 q2 q3 : ℕ}
    (hm : 8 ≤ m)
    (hd1 : d1 < 2) (hd2 : d2 < 2) (hd3 : d3 < 2)
    (h1 : IsPaddedPal (m - 2) q1)
    (h2 : IsPaddedPal (m - 2) q2)
    (h3 : IsPaddedPal (m - 3) q3)
    (hsum : d1 * (4 * 2 ^ (m - 3) + 1) + d2 * (4 * 2 ^ (m - 3) + 1) +
            d3 * (2 * 2 ^ (m - 3) + 1) + 2 * (q1 + q2 + q3) = M) :
    ∃ r1 r2 r3, IsPaddedPal m r1 ∧ IsPaddedPal m r2 ∧ IsPaddedPal (m - 1) r3 ∧
      r1 + r2 + r3 = M := by
  have hp1 : 2 ^ (m - 2 + 1) = 4 * 2 ^ (m - 3) := by
    have : m - 2 + 1 = (m - 3) + 2 := by omega
    rw [this, Nat.pow_add]; omega
  have hp2 : 2 ^ (m - 3 + 1) = 2 * 2 ^ (m - 3) := by
    have : m - 3 + 1 = (m - 3) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hr1 : IsPaddedPal m (d1 * (4 * 2 ^ (m - 3) + 1) + 2 * q1) := by
    have := isPaddedPal_step hd1 h1
    rw [hp1] at this
    have heq : m - 2 + 2 = m := by omega
    rwa [heq] at this
  have hr2 : IsPaddedPal m (d2 * (4 * 2 ^ (m - 3) + 1) + 2 * q2) := by
    have := isPaddedPal_step hd2 h2
    rw [hp1] at this
    have heq : m - 2 + 2 = m := by omega
    rwa [heq] at this
  have hr3 : IsPaddedPal (m - 1) (d3 * (2 * 2 ^ (m - 3) + 1) + 2 * q3) := by
    have := isPaddedPal_step hd3 h3
    rw [hp2] at this
    have heq : m - 3 + 2 = m - 1 := by omega
    rwa [heq] at this
  exact ⟨_, _, _, hr1, hr2, hr3, by omega⟩

private lemma R_cover : ∀ m, 6 ≤ m →
    ∀ M, 4 * 2 ^ (m - 3) ≤ M → M ≤ 16 * 2 ^ (m - 3) →
      ∃ q1 q2 q3, IsPaddedPal m q1 ∧ IsPaddedPal m q2 ∧ IsPaddedPal (m - 1) q3 ∧
        q1 + q2 + q3 = M := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm M hlo hhi
    by_cases h6 : m = 6
    · subst h6
      obtain ⟨a, b, c, ha, hb, hc, hsum⟩ :=
        exists_of_checkRange 32 wR6 check_wR6 M (by change 32 ≤ M at hlo; omega)
          (by change M ≤ 128 at hhi; have : wR6.length = 97 := rfl; omega)
      exact ⟨a, b, c, isPaddedPal_of_mem_paddedPals 6 a ha,
        isPaddedPal_of_mem_paddedPals 6 b hb, isPaddedPal_of_mem_paddedPals 5 c hc, hsum⟩
    by_cases h7 : m = 7
    · subst h7
      obtain ⟨a, b, c, ha, hb, hc, hsum⟩ :=
        exists_of_checkRange 64 wR7 check_wR7 M (by change 64 ≤ M at hlo; omega)
          (by change M ≤ 256 at hhi; have : wR7.length = 193 := rfl; omega)
      exact ⟨a, b, c, isPaddedPal_of_mem_paddedPals 7 a ha,
        isPaddedPal_of_mem_paddedPals 7 b hb, isPaddedPal_of_mem_paddedPals 6 c hc, hsum⟩
    have hm8 : 8 ≤ m := by omega
    set K := 2 ^ (m - 3) with hK_def
    have hK_eq : K = 4 * 2 ^ (m - 2 - 3) := by
      have : m - 3 = (m - 2 - 3) + 2 := by omega
      rw [hK_def, this, Nat.pow_add]; omega
    have hK_ge : 32 ≤ K := by
      rw [hK_def]
      have : 5 ≤ m - 3 := by omega
      exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) this)
    have call_ih : ∀ M', 2 * K ≤ 2 * M' → 2 * M' ≤ 8 * K →
        ∃ q1 q2 q3, IsPaddedPal (m - 2) q1 ∧ IsPaddedPal (m - 2) q2 ∧ IsPaddedPal (m - 3) q3 ∧
          q1 + q2 + q3 = M' := by
      intro M' h1 h2
      have := ih (m - 2) (by omega) (by omega) M' (by omega) (by omega)
      have e1 : m - 2 - 1 = m - 3 := by omega
      rwa [e1] at this
    by_cases hpar : M % 2 = 0
    · by_cases c1 : M ≤ 8 * K
      · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih (M / 2) (by omega) (by omega)
        exact R_step_lift hm8 (d1 := 0) (d2 := 0) (d3 := 0) (by omega) (by omega) (by omega)
          h1 h2 h3 (by rw [← hK_def]; omega)
      · by_cases c2 : M ≤ 14 * K + 2
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (6 * K + 2)) / 2) (by omega) (by omega)
          exact R_step_lift hm8 (d1 := 1) (d2 := 0) (d3 := 1) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (8 * K + 2)) / 2) (by omega) (by omega)
          exact R_step_lift hm8 (d1 := 1) (d2 := 1) (d3 := 0) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
    · by_cases c1 : M ≤ 10 * K + 1
      · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (2 * K + 1)) / 2) (by omega) (by omega)
        exact R_step_lift hm8 (d1 := 0) (d2 := 0) (d3 := 1) (by omega) (by omega) (by omega)
          h1 h2 h3 (by rw [← hK_def]; omega)
      · by_cases c2 : M ≤ 12 * K + 1
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (4 * K + 1)) / 2) (by omega) (by omega)
          exact R_step_lift hm8 (d1 := 1) (d2 := 0) (d3 := 0) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)
        · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ := call_ih ((M - (10 * K + 3)) / 2) (by omega) (by omega)
          exact R_step_lift hm8 (d1 := 1) (d2 := 1) (d3 := 1) (by omega) (by omega) (by omega)
            h1 h2 h3 (by rw [← hK_def]; omega)

private lemma exists_scale_aux (n : ℕ) (hn : 259 ≤ n) :
    ∀ k, n ≤ 72 * 2 ^ (k + 3) + 3 →
      ∃ m, 6 ≤ m ∧ 32 * 2 ^ (m - 3) + 3 ≤ n ∧ n ≤ 72 * 2 ^ (m - 3) + 3
  | 0, hle => ⟨6, le_rfl, by change 259 ≤ n; omega, by simpa using hle⟩
  | k + 1, hle => by
    by_cases h : n ≤ 72 * 2 ^ (k + 3) + 3
    · exact exists_scale_aux n hn k h
    · refine ⟨k + 7, by omega, ?_, ?_⟩
      · have e1 : k + 7 - 3 = (k + 3) + 1 := by omega
        rw [e1, Nat.pow_succ]; omega
      · have e1 : k + 7 - 3 = k + 1 + 3 := by omega
        rwa [e1]

private lemma exists_scale (n : ℕ) (hn : 259 ≤ n) :
    ∃ m, 6 ≤ m ∧ 32 * 2 ^ (m - 3) + 3 ≤ n ∧ n ≤ 72 * 2 ^ (m - 3) + 3 := by
  have hle : n ≤ 72 * 2 ^ (n + 3) + 3 := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact exists_scale_aux n hn n hle

private lemma odd_sum_three_palindromes (n : ℕ) (hodd : n % 2 = 1) :
    ∃ u v w, isBinaryPalindrome u = true ∧ isBinaryPalindrome v = true ∧
      isBinaryPalindrome w = true ∧ u + v + w = n := by
  by_cases hsmall : n < 259
  · obtain ⟨u, v, w, hu, hv, hw, hsum⟩ :=
      exists_of_checkOddRange 0 wOdd check_wOdd (n / 2) (by omega)
        (by have : wOdd.length = 130 := rfl; omega)
    exact ⟨u, v, w, hu, hv, hw, by omega⟩
  · obtain ⟨m, hm, hlo, hhi⟩ := exists_scale n (by omega)
    set K := 2 ^ (m - 3) with hK_def
    have hp1 : 2 ^ (m + 1) = 16 * K := by
      have : m + 1 = (m - 3) + 4 := by omega
      rw [this, Nat.pow_add, ← hK_def]; omega
    have hp2 : 2 ^ (m - 1 + 1) = 8 * K := by
      have : m - 1 + 1 = (m - 3) + 3 := by omega
      rw [this, Nat.pow_add, ← hK_def]; omega
    have hp3 : 2 ^ (m - 2 + 1) = 4 * K := by
      have : m - 2 + 1 = (m - 3) + 2 := by omega
      rw [this, Nat.pow_add, ← hK_def]; omega
    by_cases hmid : n ≤ 52 * K + 3
    · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ :=
        S_cover m hm ((n - (28 * K + 3)) / 2) (by rw [← hK_def]; omega) (by rw [← hK_def]; omega)
      refine ⟨(2 ^ (m + 1) + 1) + 2 * q1,
              (2 ^ (m - 1 + 1) + 1) + 2 * q2,
              (2 ^ (m - 2 + 1) + 1) + 2 * q3,
              isBinaryPalindrome_wrap h1, isBinaryPalindrome_wrap h2,
              isBinaryPalindrome_wrap h3, ?_⟩
      rw [hp1, hp2, hp3]; omega
    · obtain ⟨q1, q2, q3, h1, h2, h3, hs⟩ :=
        R_cover m hm ((n - (40 * K + 3)) / 2) (by rw [← hK_def]; omega) (by rw [← hK_def]; omega)
      refine ⟨(2 ^ (m + 1) + 1) + 2 * q1,
              (2 ^ (m + 1) + 1) + 2 * q2,
              (2 ^ (m - 1 + 1) + 1) + 2 * q3,
              isBinaryPalindrome_wrap h1, isBinaryPalindrome_wrap h2,
              isBinaryPalindrome_wrap h3, ?_⟩
      rw [hp1, hp2]; omega

/--
Every natural number is the sum of 4 binary palindromes.
-/
theorem conjecture (n : ℕ) : 0 < a n := by
  by_cases h0 : n = 0
  · subst h0
    exact a_pos_of_four (u := 0) (v := 0) (w := 0) (x := 0) rfl
      isBinaryPalindrome_zero isBinaryPalindrome_zero
      isBinaryPalindrome_zero isBinaryPalindrome_zero
  · by_cases hodd : n % 2 = 1
    · obtain ⟨u, v, w, hu, hv, hw, hsum⟩ := odd_sum_three_palindromes n hodd
      exact a_pos_of_four (x := 0) (by omega) hu hv hw isBinaryPalindrome_zero
    · obtain ⟨u, v, w, hu, hv, hw, hsum⟩ := odd_sum_three_palindromes (n - 1) (by omega)
      exact a_pos_of_four (x := 1) (by omega) hu hv hw isBinaryPalindrome_one

end OeisA261680
