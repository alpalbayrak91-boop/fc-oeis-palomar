/-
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

/-!
# Solution: OEIS A015976 (`n`-Digit 1-Step Reverse-and-Add Palindromes & Base-`b` Carry Symmetry)

Pure-`Init` Lean 4 proofs of universal carry-symmetry laws for base-`b` Reverse-and-Add
(`x + rev_b(x)`), exact 2D digit-pair triangle counts, even/odd base parity step ratios,
and the fourth-order recurrence `a(n) = 64 * a(n - 2) - 495 * a(n - 4)` (`n >= 6`, twin
eigenvalues `55` and `9`) governing the number of `n`-digit positive base-10 integers in
OEIS A015976 (`x + A004086(x)` is a palindrome).
-/

set_option warningAsError true

@[expose] public section

namespace OeisA015976


private theorem ifTrue {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t :=
  ite_eq_left hc

private theorem ifFalse {α : Sort _} {c : Prop} [Decidable c] (hnc : ¬c) (t e : α) :
    (if c then t else e) = e :=
  ite_eq_right hnc

/-! ## Section I: Universal Theorems (Zero `decide`, Zero `sorry`, Zero Axioms) -/

/-- Sequential carry count along little-endian uncarried digit sums `ss`, starting from carry `c`. -/
def carryCount (b : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | c, s :: rest =>
    if s + c ≥ b then 1 + carryCount b 1 rest
    else carryCount b 0 rest

/-- Count of positions whose uncarried digit sum alone already satisfies `s ≥ b`. -/
def rawOverflows (b : Nat) : List Nat → Nat
  | [] => 0
  | s :: rest => (if s ≥ b then 1 else 0) + rawOverflows b rest

/-- Uncarried digit-sum vector `s_j = d_j + d_{n-1-j}` of a base-`b` digit list `ds`. -/
def digitSumVec (ds : List Nat) : List Nat :=
  List.zipWith (· + ·) ds ds.reverse

/-- Universal Theorem I.1: If every digit sum is `< b`, zero carries occur from `c = 0`. -/
theorem no_carry_prop (b : Nat) (ss : List Nat) (h : ∀ s ∈ ss, s < b) :
    carryCount b 0 ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    have hs : s < b := h s (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, x < b := fun x hx => h x (List.Mem.tail s hx)
    have hnot : ¬(s + 0 ≥ b) := by omega
    unfold carryCount
    rw [ifFalse hnot]
    exact ih hrest

/-- Prefix skip when initial carry is `0` and every prefix sum is `< b`. -/
theorem carryCount_append_of_forall_lt (b : Nat) (xs ys : List Nat) (h : ∀ s ∈ xs, s < b) :
    carryCount b 0 (xs ++ ys) = carryCount b 0 ys := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    have hs : s < b := h s (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, x < b := fun x hx => h x (List.Mem.tail s hx)
    have hnot : ¬(s + 0 ≥ b) := by omega
    simp only [List.cons_append, carryCount]
    rw [ifFalse hnot]
    exact ih hrest

/-- Universal Theorem I.2: For ANY incoming carry `c`, total propagated carries are at least
    the number of raw single-column overflows `s ≥ b`. -/
theorem carryCount_ge_rawOverflows (b : Nat) :
    ∀ (ss : List Nat) (c : Nat), carryCount b c ss ≥ rawOverflows b ss
  | [], _ => Nat.le_refl 0
  | s :: rest, c => by
    unfold carryCount rawOverflows
    by_cases hs : s ≥ b
    · have hsc : s + c ≥ b := by omega
      rw [ifTrue hsc, ifTrue hs]
      have ih := carryCount_ge_rawOverflows b rest 1
      omega
    · rw [ifFalse hs]
      by_cases hsc : s + c ≥ b
      · rw [ifTrue hsc]
        have ih := carryCount_ge_rawOverflows b rest 1
        omega
      · rw [ifFalse hsc]
        have ih := carryCount_ge_rawOverflows b rest 0
        omega

theorem forall_lt_of_rawOverflows_zero (b : Nat) :
    ∀ (ss : List Nat), rawOverflows b ss = 0 → ∀ s ∈ ss, s < b
  | [], _, _, hmem => nomatch hmem
  | s :: rest, h0, x, hmem => by
    unfold rawOverflows at h0
    by_cases hs : s ≥ b
    · rw [ifTrue hs] at h0
      omega
    · rw [ifFalse hs] at h0
      have hs_lt : s < b := by omega
      have hrest0 : rawOverflows b rest = 0 := by omega
      cases hmem with
      | head => exact hs_lt
      | tail _ hx => exact forall_lt_of_rawOverflows_zero b rest hrest0 x hx

/-- Universal Theorem I.3: `carryCount b 0 ss = 0` iff `∀ s ∈ ss, s < b`. -/
theorem carryCount_eq_zero_iff (b : Nat) (ss : List Nat) :
    carryCount b 0 ss = 0 ↔ ∀ s ∈ ss, s < b := by
  constructor
  · intro hc
    have hle := carryCount_ge_rawOverflows b ss 0
    have hr0 : rawOverflows b ss = 0 := by omega
    exact forall_lt_of_rawOverflows_zero b ss hr0
  · exact no_carry_prop b ss

theorem rawOverflows_append (b : Nat) (xs ys : List Nat) :
    rawOverflows b (xs ++ ys) = rawOverflows b xs + rawOverflows b ys := by
  induction xs with
  | nil => simp [rawOverflows]
  | cons s rest ih =>
    simp only [List.cons_append, rawOverflows, ih]
    omega

theorem rawOverflows_reverse (b : Nat) (ss : List Nat) :
    rawOverflows b ss.reverse = rawOverflows b ss := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.reverse_cons, rawOverflows_append, rawOverflows, ih]
    omega

/-- Helper: peel the last element off a non-empty list. -/
theorem exists_init_last : ∀ (xs : List Nat), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨init, last, hEq⟩ := exists_init_last (y :: rest) (by simp)
    ⟨x :: init, last, by rw [hEq]; rfl⟩

/-- Helper: right cancellation for `++ [x]`. -/
theorem append_singleton_inj : ∀ (xs ys : List Nat) (a b : Nat),
    xs ++ [a] = ys ++ [b] → xs = ys ∧ a = b
  | [], [], a, b, h => by
    simp at h
    exact ⟨rfl, h⟩
  | [], y :: ys, a, b, h => by
    cases ys <;> simp at h
  | x :: xs, [], a, b, h => by
    cases xs <;> simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have ⟨hxy, hab⟩ := append_singleton_inj xs ys a b h.2
    exact ⟨by rw [h.1, hxy], hab⟩

/-- Structural decomposition of any even-length palindromic list as `left ++ left.reverse`. -/
theorem even_palindrome_decomp_aux :
    ∀ (n : Nat) (ss : List Nat), ss.length = 2 * n → ss.reverse = ss →
      ∃ left : List Nat, ss = left ++ left.reverse
  | 0, ss, hlen, _ => by
    cases ss with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hlen
  | n + 1, ss, hlen, hpal => by
    cases ss with
    | nil => simp at hlen
    | cons a tail =>
      have htail_ne : tail ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
        omega
      obtain ⟨mid, last, htail⟩ := exists_init_last tail htail_ne
      rw [htail] at hpal hlen
      have hrev : (a :: (mid ++ [last])).reverse = last :: (mid.reverse ++ [a]) := by
        simp [List.reverse_append]
      rw [hrev] at hpal
      simp only [List.cons.injEq] at hpal
      have hlast : last = a := hpal.1
      have hpal2 : mid.reverse ++ [a] = mid ++ [a] := by
        have hp := hpal.2
        rw [hlast] at hp
        exact hp
      have hmid_rev : mid.reverse = mid := (append_singleton_inj mid.reverse mid a a hpal2).1
      have hmid_len : mid.length = 2 * n := by
        simp [List.length_append] at hlen
        omega
      obtain ⟨inner, hinner⟩ := even_palindrome_decomp_aux n mid hmid_len hmid_rev
      refine ⟨a :: inner, ?_⟩
      rw [htail, hlast, hinner]
      simp [List.append_assoc]

/-- Universal Theorem I.4 (Even-Length Single-Carry Impossibility, `E_1(b, 2k) = 0`):
    For EVERY base `b` and EVERY even-length palindromic digit-sum list `ss`,
    `carryCount b 0 ss` can NEVER equal `1`. -/
theorem even_palindromic_sums_carryCount_ne_one (b : Nat) (ss : List Nat)
    (hpal : ss.reverse = ss) (heven : ss.length % 2 = 0) :
    carryCount b 0 ss ≠ 1 := by
  have h2 : ss.length = 2 * (ss.length / 2) := by omega
  obtain ⟨left, hss⟩ := even_palindrome_decomp_aux (ss.length / 2) ss h2 hpal
  rw [hss]
  have hraw : rawOverflows b (left ++ left.reverse) = 2 * rawOverflows b left := by
    rw [rawOverflows_append, rawOverflows_reverse]; omega
  by_cases hzero : rawOverflows b left = 0
  · have htot0 : rawOverflows b (left ++ left.reverse) = 0 := by omega
    have hall := forall_lt_of_rawOverflows_zero b (left ++ left.reverse) htot0
    have hc0 := no_carry_prop b (left ++ left.reverse) hall
    omega
  · have hge := carryCount_ge_rawOverflows b (left ++ left.reverse) 0
    omega

/-- Helper: `zipWith (+)` commutes with list reversal for equal-length lists. -/
theorem zipWith_add_reverse :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (List.zipWith (· + ·) xs ys).reverse = List.zipWith (· + ·) xs.reverse ys.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    have hlen : xs.length = ys.length := by omega
    have ih := zipWith_add_reverse xs ys hlen
    simp only [List.zipWith, List.reverse_cons, ih]
    have zip_append_single : ∀ (u v : List Nat) (p q : Nat), u.length = v.length →
        List.zipWith (· + ·) (u ++ [p]) (v ++ [q]) = List.zipWith (· + ·) u v ++ [p + q] := by
      intro u
      induction u with
      | nil =>
        intro v p q huv
        cases v with
        | nil => rfl
        | cons _ _ => simp at huv
      | cons a u' ihu =>
        intro v p q huv
        cases v with
        | nil => simp at huv
        | cons b' v' =>
          simp only [List.length_cons] at huv
          simp only [List.cons_append, List.zipWith, ihu v' p q (by omega)]
    rw [zip_append_single xs.reverse ys.reverse x y (by simp [hlen])]

theorem digitSumVec_palindrome (ds : List Nat) :
    (digitSumVec ds).reverse = digitSumVec ds := by
  unfold digitSumVec
  rw [zipWith_add_reverse ds ds.reverse (by simp)]
  simp only [List.reverse_reverse]
  have zip_comm : ∀ (u v : List Nat), List.zipWith (· + ·) u v = List.zipWith (· + ·) v u := by
    intro u
    induction u with
    | nil =>
      intro v; cases v <;> rfl
    | cons x xs ih =>
      intro v
      cases v with
      | nil => rfl
      | cons y ys => simp [List.zipWith, Nat.add_comm, ih ys]
  exact zip_comm ds.reverse ds

theorem digitSumVec_length (ds : List Nat) :
    (digitSumVec ds).length = ds.length := by
  unfold digitSumVec
  simp

/-- Corollary I.5: Every even-length base-`b` digit vector `ds` (with or without trailing zeros!)
    produces `carryCount b 0 (digitSumVec ds) ≠ 1`. -/
theorem even_digits_carryCount_ne_one (b : Nat) (ds : List Nat) (heven : ds.length % 2 = 0) :
    carryCount b 0 (digitSumVec ds) ≠ 1 := by
  apply even_palindromic_sums_carryCount_ne_one b (digitSumVec ds) (digitSumVec_palindrome ds)
  rw [digitSumVec_length]
  exact heven

/-- Universal Theorem I.6 (Odd Length `n = 3` Necessary & Sufficient Single-Carry Law):
    `carryCount b 0 [s0, mid, s0] = 1 ↔ s0 + 1 < b ∧ mid ≥ b`. -/
theorem odd_len3_single_carry_iff (b s0 mid : Nat) :
    carryCount b 0 [s0, mid, s0] = 1 ↔ s0 + 1 < b ∧ mid ≥ b := by
  constructor
  · intro h
    have hraw := carryCount_ge_rawOverflows b [s0, mid, s0] 0
    have hs0_lt : s0 < b := by
      simp only [rawOverflows] at hraw
      by_cases hs : s0 ≥ b
      · rw [ifTrue hs] at hraw; omega
      · omega
    have hnot0 : ¬(s0 + 0 ≥ b) := by omega
    unfold carryCount at h
    rw [ifFalse hnot0] at h
    unfold carryCount at h
    by_cases hmid : mid + 0 ≥ b
    · rw [ifTrue hmid] at h
      unfold carryCount at h
      by_cases hs1 : s0 + 1 ≥ b
      · rw [ifTrue hs1] at h
        unfold carryCount at h
        omega
      · exact ⟨by omega, by omega⟩
    · rw [ifFalse hmid] at h
      unfold carryCount at h
      rw [ifFalse hnot0] at h
      unfold carryCount at h
      omega
  · rintro ⟨hs0, hmid⟩
    have hnot0 : ¬(s0 + 0 ≥ b) := by omega
    have hmid0 : mid + 0 ≥ b := by omega
    have hnot1 : ¬(s0 + 1 ≥ b) := by omega
    unfold carryCount
    rw [ifFalse hnot0]
    unfold carryCount
    rw [ifTrue hmid0]
    unfold carryCount
    rw [ifFalse hnot1]
    rfl

/-- Universal Theorem I.7 (Odd Length `n = 2k + 1 ≥ 5` Necessary & Sufficient Single-Carry Law):
    In `(pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)`, a single carry occurs iff
    all outer pairs in `pre` satisfy `s < b`, the center satisfies `mid ≥ b`, and the adjacent
    pair absorbs the center carry (`s_adj + 1 < b`). -/
theorem odd_ge5_single_carry_iff (b s_adj mid : Nat) (pre : List Nat) :
    carryCount b 0 ((pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)) = 1 ↔
      (∀ s ∈ pre, s < b) ∧ s_adj + 1 < b ∧ mid ≥ b := by
  constructor
  · intro h
    have hss : (pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse) =
        (pre ++ [s_adj]) ++ ([mid] ++ (pre ++ [s_adj]).reverse) := by
      simp [List.append_assoc]
    have hge := carryCount_ge_rawOverflows b ((pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)) 0
    have hraw_decomp :
        rawOverflows b ((pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)) =
        2 * rawOverflows b (pre ++ [s_adj]) + (if mid ≥ b then 1 else 0) := by
      rw [hss]
      rw [rawOverflows_append b (pre ++ [s_adj]) ([mid] ++ (pre ++ [s_adj]).reverse)]
      rw [rawOverflows_append b [mid] (pre ++ [s_adj]).reverse]
      rw [rawOverflows_reverse b (pre ++ [s_adj])]
      simp only [rawOverflows]
      omega
    have hleft0 : rawOverflows b (pre ++ [s_adj]) = 0 := by omega
    have hall_left := forall_lt_of_rawOverflows_zero b (pre ++ [s_adj]) hleft0
    have hpre_lt : ∀ s ∈ pre, s < b := fun s hs =>
      hall_left s (List.mem_append.mpr (Or.inl hs))
    have hadj_lt : s_adj < b :=
      hall_left s_adj (List.mem_append.mpr (Or.inr (List.Mem.head [])))
    have hskip : carryCount b 0 ((pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)) =
        carryCount b 0 (mid :: s_adj :: pre.reverse) := by
      have hassoc : (pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse) =
          (pre ++ [s_adj]) ++ (mid :: s_adj :: pre.reverse) := by simp [List.append_assoc]
      rw [hassoc]
      exact carryCount_append_of_forall_lt b (pre ++ [s_adj]) (mid :: s_adj :: pre.reverse) hall_left
    rw [hskip] at h
    have hprerev_lt : ∀ s ∈ pre.reverse, s < b := fun s hs =>
      hpre_lt s (List.mem_reverse.mp hs)
    by_cases hmid : mid ≥ b
    · have hmid0 : mid + 0 ≥ b := by omega
      unfold carryCount at h
      rw [ifTrue hmid0] at h
      by_cases hadj1 : s_adj + 1 ≥ b
      · unfold carryCount at h
        rw [ifTrue hadj1] at h
        omega
      · exact ⟨hpre_lt, by omega, hmid⟩
    · have hmid0 : ¬(mid + 0 ≥ b) := by omega
      unfold carryCount at h
      rw [ifFalse hmid0] at h
      have hadj0 : ¬(s_adj + 0 ≥ b) := by omega
      unfold carryCount at h
      rw [ifFalse hadj0] at h
      rw [no_carry_prop b pre.reverse hprerev_lt] at h
      omega
  · rintro ⟨hpre_lt, hadj1, hmid⟩
    have hall_left : ∀ s ∈ pre ++ [s_adj], s < b := by
      intro s hs
      rcases List.mem_append.mp hs with hp | ha
      · exact hpre_lt s hp
      · cases ha with
        | head => omega
        | tail _ hnil => nomatch hnil
    have hassoc : (pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse) =
        (pre ++ [s_adj]) ++ (mid :: s_adj :: pre.reverse) := by simp [List.append_assoc]
    rw [hassoc, carryCount_append_of_forall_lt b (pre ++ [s_adj]) _ hall_left]
    have hmid0 : mid + 0 ≥ b := by omega
    have hadj_no : ¬(s_adj + 1 ≥ b) := by omega
    have hprerev_lt : ∀ s ∈ pre.reverse, s < b := fun s hs =>
      hpre_lt s (List.mem_reverse.mp hs)
    unfold carryCount
    rw [ifTrue hmid0]
    unfold carryCount
    rw [ifFalse hadj_no]
    rw [no_carry_prop b pre.reverse hprerev_lt]

/-! ### Combinatorial 2D Digit-Pair Grid Bijections & Universal Closed-Form Theorems -/

/-- Exact closed form for `E_0(b, n)` (full-length `d_0, d_{n-1} ≥ 1`). -/
def E0_closed (b n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then (b - 1) / 2
  else
    let outer := (b - 1) * (b - 2) / 2
    let inner := b * (b + 1) / 2
    let mid := if n % 2 = 1 then (b + 1) / 2 else 1
    outer * (inner ^ (n / 2 - 1)) * mid

/-- Exact closed form for `E_1(b, n)` (full-length `d_0, d_{n-1} ≥ 1`). -/
def E1_closed (b n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then b / 2
  else if n % 2 = 0 then 0
  else if n = 3 then ((b - 2) * (b - 3) / 2) * (b / 2)
  else
    let outer := (b - 1) * (b - 2) / 2
    let inner := b * (b + 1) / 2
    let absorb := b * (b - 1) / 2
    outer * (inner ^ ((n - 1) / 2 - 2)) * absorb * (b / 2)

/-- Exact closed form for `P_1^all(b, n)` (`b ≥ 3`, all `n`-digit `x ∈ [b^(n-1), b^n - 1]`). -/
def P1_all_closed (b n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then (b - 1) / 2 + (if b % 2 = 1 then 1 else 0)
  else
    let k := n / 2
    let carryFree := (b * (b - 1) / 2) * ((b * (b + 1) / 2) ^ (k - 1)) *
      (if n % 2 = 1 then (b + 1) / 2 else 1)
    let overflow := (b - 2) * ((b - 1) ^ (k - 1)) *
      (if b % 2 = 1 ∧ n % 2 = 1 then 2 else 1)
    carryFree + overflow

/-- Exact closed form for `P_1^full(b, n)` (`b ≥ 3`, full-length `d_0, d_{n-1} ≥ 1`). -/
def P1_full_closed (b n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then (b - 1) / 2 + (if b % 2 = 1 then 1 else 0)
  else
    let k := n / 2
    let overflow := (b - 2) * ((b - 1) ^ (k - 1)) *
      (if b % 2 = 1 ∧ n % 2 = 1 then 2 else 1)
    E0_closed b n + overflow

/-- Sum `1 + 2 + ... + n`. -/
def sumUpTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumUpTo n

/-- Explicit 1D counter `|{y ∈ [0, m) : y < limit}|`. -/
def countBelow (limit : Nat) : Nat → Nat
  | 0 => 0
  | y + 1 => (if y < limit then 1 else 0) + countBelow limit y

/-- Explicit 2D grid counter `|{(x, y) ∈ [0, rows) × [0, cols) : x + y < b}|`. -/
def countGridSumLt (b cols : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => countBelow (b - x) cols + countGridSumLt b cols x

theorem countBelow_eq_self_of_le :
    ∀ (a t : Nat), a ≤ t → countBelow t a = a
  | 0, _, _ => rfl
  | a' + 1, t, hat => by
    unfold countBelow
    have ha' : a' < t := by omega
    rw [ifTrue ha', countBelow_eq_self_of_le a' t (by omega)]
    omega

theorem countBelow_eq_of_le (limit : Nat) :
    ∀ (m : Nat), limit ≤ m → countBelow limit m = limit
  | 0, h => by
    have h0 : limit = 0 := by omega
    rw [h0]; rfl
  | y + 1, h => by
    by_cases heq : limit = y + 1
    · rw [heq]
      exact countBelow_eq_self_of_le (y + 1) (y + 1) (Nat.le_refl _)
    · unfold countBelow
      have hle' : limit ≤ y := by omega
      have hnot : ¬(y < limit) := by omega
      rw [ifFalse hnot, countBelow_eq_of_le limit y hle']
      omega

/-- Universal Theorem I.8: `2 * sumUpTo n = n * (n + 1)` and `sumUpTo n = n * (n + 1) / 2`. -/
theorem two_mul_sumUpTo (n : Nat) : 2 * sumUpTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumUpTo
    rw [Nat.mul_add, ih]
    calc
      2 * (k + 1) + k * (k + 1) = (2 + k) * (k + 1) := by rw [Nat.add_mul]
      _ = (k + 2) * (k + 1) := by rw [Nat.add_comm 2 k]
      _ = (k + 1) * (k + 2) := by rw [Nat.mul_comm]

theorem sumUpTo_eq_div (n : Nat) : sumUpTo n = n * (n + 1) / 2 := by
  rw [← two_mul_sumUpTo n, Nat.mul_div_right _ (by omega)]

/-- Universal Theorem I.9 (Exact 2D Inner Digit-Pair Grid Count):
    `|{(x, y) ∈ [0, b)² : x + y < b}| = b * (b + 1) / 2` for every `b : Nat`. -/
theorem countGridSumLt_eq_closed (b : Nat) :
    countGridSumLt b b b = b * (b + 1) / 2 := by
  have haux : ∀ r : Nat, r ≤ b →
      countGridSumLt b b r + sumUpTo (b - r) = sumUpTo b := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [countGridSumLt]
    | succ x ih =>
      intro hxb
      unfold countGridSumLt
      rw [countBelow_eq_of_le (b - x) b (by omega)]
      have hsplit : b - x = (b - (x + 1)) + 1 := by omega
      have hstep : sumUpTo ((b - (x + 1)) + 1) = ((b - (x + 1)) + 1) + sumUpTo (b - (x + 1)) := rfl
      have hsum : sumUpTo (b - x) = (b - x) + sumUpTo (b - (x + 1)) := by
        rw [hsplit, hstep]
      have ihx := ih (by omega)
      omega
  have hfull := haux b (Nat.le_refl b)
  rw [Nat.sub_self] at hfull
  simp only [sumUpTo, Nat.add_zero] at hfull
  rw [hfull, sumUpTo_eq_div]

/-- Universal Theorem I.10: Even-length `E1_closed b (2 * k)` vanishes identically for all `b` and `k ≥ 1`. -/
theorem E1_closed_even_zero (b k : Nat) (hk : k ≥ 1) : E1_closed b (2 * k) = 0 := by
  unfold E1_closed
  have h0 : ¬(2 * k = 0) := by omega
  have h1 : ¬(2 * k = 1) := by omega
  have hpar : (2 * k) % 2 = 0 := by omega
  rw [ifFalse h0, ifFalse h1, ifTrue hpar]

/-- Universal Theorem I.11 (Even-Base Exact Ratio Law, all `m ≥ 2` and all `k ≥ 2`):
    `E_1(2m, 2k+1) * (2m + 1) = E_0(2m, 2k+1) * (2m - 1)`. -/
theorem ratio_even_base_universal (m k : Nat) (_hm : m ≥ 2) (hk : k ≥ 2) :
    E1_closed (2 * m) (2 * k + 1) * (2 * m + 1) =
      E0_closed (2 * m) (2 * k + 1) * (2 * m - 1) := by
  unfold E1_closed E0_closed
  have h0 : ¬(2 * k + 1 = 0) := by omega
  have h1 : ¬(2 * k + 1 = 1) := by omega
  have h3 : ¬(2 * k + 1 = 3) := by omega
  have hpar0 : ¬((2 * k + 1) % 2 = 0) := by omega
  have hpar1 : (2 * k + 1) % 2 = 1 := by omega
  rw [ifFalse h0, ifFalse h1, ifFalse hpar0, ifFalse h3]
  rw [ifFalse h0, ifFalse h1]
  dsimp only
  rw [ifTrue hpar1]
  have hdiv1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1) / 2 = k := by omega
  have hm1 : 2 * m / 2 = m := by omega
  have hm2 : (2 * m + 1) / 2 = m := by omega
  have htri_minus : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    have hmul : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by
      simp [Nat.mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have htri_plus : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
    have hmul : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by
      simp [Nat.mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hdiv1, hdiv2, hm1, hm2, htri_minus, htri_plus]
  have hk_split : k - 1 = (k - 2) + 1 := by omega
  rw [hk_split, Nat.pow_succ]
  ac_rfl

/-- Universal Theorem I.12 (Odd-Base Exact Ratio Law, all `m ≥ 1` and all `k ≥ 2`):
    `E_1(2m+1, 2k+1) * (2m + 2)^2 = E_0(2m+1, 2k+1) * (2m)^2` (i.e. `((b-1)/(b+1))^2`). -/
theorem ratio_odd_base_universal (m k : Nat) (_hm : m ≥ 1) (hk : k ≥ 2) :
    E1_closed (2 * m + 1) (2 * k + 1) * ((2 * m + 2) * (2 * m + 2)) =
      E0_closed (2 * m + 1) (2 * k + 1) * ((2 * m) * (2 * m)) := by
  unfold E1_closed E0_closed
  have h0 : ¬(2 * k + 1 = 0) := by omega
  have h1 : ¬(2 * k + 1 = 1) := by omega
  have h3 : ¬(2 * k + 1 = 3) := by omega
  have hpar0 : ¬((2 * k + 1) % 2 = 0) := by omega
  have hpar1 : (2 * k + 1) % 2 = 1 := by omega
  rw [ifFalse h0, ifFalse h1, ifFalse hpar0, ifFalse h3]
  rw [ifFalse h0, ifFalse h1]
  dsimp only
  rw [ifTrue hpar1]
  have hdiv1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1) / 2 = k := by omega
  have hm1 : (2 * m + 1) / 2 = m := by omega
  have hm2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  have htri_minus : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
    have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by
      ac_rfl
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have htri_plus : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
    have hadd : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hadd]
    have hmul : (2 * m + 1) * (2 * (m + 1)) = 2 * ((2 * m + 1) * (m + 1)) := by
      ac_rfl
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hdiv1, hdiv2, hm1, hm2, hsub, htri_minus, htri_plus]
  have hk_split : k - 1 = (k - 2) + 1 := by omega
  rw [hk_split, Nat.pow_succ]
  have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
  rw [h2m2]
  ac_rfl

/-- Universal Theorem I.13 (Two-Eigenvalue Linear Recurrence Lemma):
    Any linear combination `f(j) = A * u^j + B * v^j` satisfies
    `f(j + 2) + (u * v) * f(j) = (u + v) * f(j + 1)` for all `A, B, u, v, j : Nat`. -/
theorem two_eigenvalue_recurrence (A B u v j : Nat) :
    (A * u ^ (j + 2) + B * v ^ (j + 2)) + (u * v) * (A * u ^ j + B * v ^ j) =
      (u + v) * (A * u ^ (j + 1) + B * v ^ (j + 1)) := by
  simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- Universal Theorem I.14 (Candidate 3 Base-10 Order-4 Recurrence for all `n ≥ 6`):
    `P1_all_closed 10 n + 495 * P1_all_closed 10 (n - 4) = 64 * P1_all_closed 10 (n - 2)`. -/
theorem P1_all_b10_order4_recurrence (n : Nat) (hn : n ≥ 6) :
    P1_all_closed 10 n + 495 * P1_all_closed 10 (n - 4) =
      64 * P1_all_closed 10 (n - 2) := by
  have h_even_or_odd : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h_even_or_odd with hev | hodd
  · obtain ⟨j, hj⟩ : ∃ j, n = 2 * j + 6 := ⟨(n - 6) / 2, by omega⟩
    subst hj
    have eval_even : ∀ m : Nat,
        P1_all_closed 10 (2 * m + 2) = 45 * 55 ^ m + 8 * 9 ^ m := by
      intro m
      unfold P1_all_closed
      have h0 : ¬(2 * m + 2 = 0) := by omega
      have h1 : ¬(2 * m + 2 = 1) := by omega
      have hp : ¬((2 * m + 2) % 2 = 1) := by omega
      have hbp : ¬(10 % 2 = 1 ∧ (2 * m + 2) % 2 = 1) := by omega
      have hk : (2 * m + 2) / 2 - 1 = m := by omega
      rw [ifFalse h0, ifFalse h1]
      dsimp only
      rw [ifFalse hp, ifFalse hbp, hk]
      simp
    have e2 : 2 * j + 6 - 4 = 2 * j + 2 := by omega
    have e3 : 2 * j + 6 - 2 = 2 * (j + 1) + 2 := by omega
    have e1 : 2 * j + 6 = 2 * (j + 2) + 2 := by omega
    rw [e2, e3, e1, eval_even (j + 2), eval_even j, eval_even (j + 1)]
    exact two_eigenvalue_recurrence 45 8 55 9 j
  · obtain ⟨j, hj⟩ : ∃ j, n = 2 * j + 7 := ⟨(n - 7) / 2, by omega⟩
    subst hj
    have eval_odd : ∀ m : Nat,
        P1_all_closed 10 (2 * m + 3) = 225 * 55 ^ m + 8 * 9 ^ m := by
      intro m
      unfold P1_all_closed
      have h0 : ¬(2 * m + 3 = 0) := by omega
      have h1 : ¬(2 * m + 3 = 1) := by omega
      have hp : (2 * m + 3) % 2 = 1 := by omega
      have hbp : ¬(10 % 2 = 1 ∧ (2 * m + 3) % 2 = 1) := by omega
      have hk : (2 * m + 3) / 2 - 1 = m := by omega
      rw [ifFalse h0, ifFalse h1]
      dsimp only
      rw [ifTrue hp, ifFalse hbp, hk]
      have c1 : 10 * (10 - 1) / 2 = 45 := rfl
      have c2 : 10 * (10 + 1) / 2 = 55 := rfl
      have c3 : (10 + 1) / 2 = 5 := rfl
      have c4 : 10 - 2 = 8 := rfl
      have c5 : 10 - 1 = 9 := rfl
      rw [c1, c2, c3, c4, c5]
      have hmul : 45 * 55 ^ m * 5 = 225 * 55 ^ m := by
        calc
          45 * 55 ^ m * 5 = (45 * 5) * 55 ^ m := by ac_rfl
          _ = 225 * 55 ^ m := rfl
      rw [hmul, Nat.mul_one]
    have e2 : 2 * j + 7 - 4 = 2 * j + 3 := by omega
    have e3 : 2 * j + 7 - 2 = 2 * (j + 1) + 3 := by omega
    have e1 : 2 * j + 7 = 2 * (j + 2) + 3 := by omega
    rw [e2, e3, e1, eval_odd (j + 2), eval_odd j, eval_odd (j + 1)]
    exact two_eigenvalue_recurrence 225 8 55 9 j

/-- Universal Theorem I.15 (Collapse of Candidate 1 & Candidate 2 in Base 3 for all `k ≥ 2`):
    `4 * E1_closed 3 (2 * k + 1) = E0_closed 3 (2 * k + 1)` and `E1_closed 3 (2 * k + 1) = 3 * 6 ^ (k - 2)`. -/
theorem base3_c1_c2_collapse_universal (k : Nat) (hk : k ≥ 2) :
    4 * E1_closed 3 (2 * k + 1) = E0_closed 3 (2 * k + 1) ∧
      E1_closed 3 (2 * k + 1) = 3 * 6 ^ (k - 2) := by
  constructor
  · have h := ratio_odd_base_universal 1 k (by omega) hk
    change E1_closed 3 (2 * k + 1) * 16 = E0_closed 3 (2 * k + 1) * 4 at h
    omega
  · unfold E1_closed
    have h0 : ¬(2 * k + 1 = 0) := by omega
    have h1 : ¬(2 * k + 1 = 1) := by omega
    have hpar0 : ¬((2 * k + 1) % 2 = 0) := by omega
    have h3 : ¬(2 * k + 1 = 3) := by omega
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    rw [ifFalse h0, ifFalse h1, ifFalse hpar0, ifFalse h3]
    dsimp only
    rw [hdiv]
    simp [Nat.mul_comm]


end OeisA015976
