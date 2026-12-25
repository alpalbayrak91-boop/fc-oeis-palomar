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
# Challenge: OEIS A015976 (`n`-Digit 1-Step Reverse-and-Add Palindromes & Base-`b` Carry Symmetry)

Target definitions and theorem statements for base-`b` Reverse-and-Add carry symmetry
and the exact `n`-digit term count of OEIS A015976 (`x + A004086(x)` is a base-10 palindrome).
Each `sorry` marks a target theorem verified by `lake comparator`.
-/

@[expose] public section

namespace OeisA015976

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

/-- Universal Theorem I.3: `carryCount b 0 ss = 0` iff `∀ s ∈ ss, s < b`. -/
theorem carryCount_eq_zero_iff (b : Nat) (ss : List Nat) :
    carryCount b 0 ss = 0 ↔ ∀ s ∈ ss, s < b := by
  sorry

/-- Universal Theorem I.4 (Even-Length Single-Carry Impossibility, `E_1(b, 2k) = 0`):
    For EVERY base `b` and EVERY even-length palindromic digit-sum list `ss`,
    `carryCount b 0 ss` can NEVER equal `1`. -/
theorem even_palindromic_sums_carryCount_ne_one (b : Nat) (ss : List Nat)
    (hpal : ss.reverse = ss) (heven : ss.length % 2 = 0) :
    carryCount b 0 ss ≠ 1 := by
  sorry

/-- Corollary I.5: Every even-length base-`b` digit vector `ds` (with or without trailing zeros!)
    produces `carryCount b 0 (digitSumVec ds) ≠ 1`. -/
theorem even_digits_carryCount_ne_one (b : Nat) (ds : List Nat) (heven : ds.length % 2 = 0) :
    carryCount b 0 (digitSumVec ds) ≠ 1 := by
  sorry

/-- Universal Theorem I.6 (Odd Length `n = 3` Necessary & Sufficient Single-Carry Law):
    `carryCount b 0 [s0, mid, s0] = 1 ↔ s0 + 1 < b ∧ mid ≥ b`. -/
theorem odd_len3_single_carry_iff (b s0 mid : Nat) :
    carryCount b 0 [s0, mid, s0] = 1 ↔ s0 + 1 < b ∧ mid ≥ b := by
  sorry

/-- Universal Theorem I.7 (Odd Length `n = 2k + 1 ≥ 5` Necessary & Sufficient Single-Carry Law):
    In `(pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)`, a single carry occurs iff
    all outer pairs in `pre` satisfy `s < b`, the center satisfies `mid ≥ b`, and the adjacent
    pair absorbs the center carry (`s_adj + 1 < b`). -/
theorem odd_ge5_single_carry_iff (b s_adj mid : Nat) (pre : List Nat) :
    carryCount b 0 ((pre ++ [s_adj]) ++ [mid] ++ (s_adj :: pre.reverse)) = 1 ↔
      (∀ s ∈ pre, s < b) ∧ s_adj + 1 < b ∧ mid ≥ b := by
  sorry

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

/-- Universal Theorem I.9 (Exact 2D Inner Digit-Pair Grid Count):
    `|{(x, y) ∈ [0, b)² : x + y < b}| = b * (b + 1) / 2` for every `b : Nat`. -/
theorem countGridSumLt_eq_closed (b : Nat) :
    countGridSumLt b b b = b * (b + 1) / 2 := by
  sorry

/-- Universal Theorem I.10: Even-length `E1_closed b (2 * k)` vanishes identically for all `b` and `k ≥ 1`. -/
theorem E1_closed_even_zero (b k : Nat) (hk : k ≥ 1) : E1_closed b (2 * k) = 0 := by
  sorry

/-- Universal Theorem I.11 (Even-Base Exact Ratio Law, all `m ≥ 2` and all `k ≥ 2`):
    `E_1(2m, 2k+1) * (2m + 1) = E_0(2m, 2k+1) * (2m - 1)`. -/
theorem ratio_even_base_universal (m k : Nat) (_hm : m ≥ 2) (hk : k ≥ 2) :
    E1_closed (2 * m) (2 * k + 1) * (2 * m + 1) =
      E0_closed (2 * m) (2 * k + 1) * (2 * m - 1) := by
  sorry

/-- Universal Theorem I.12 (Odd-Base Exact Ratio Law, all `m ≥ 1` and all `k ≥ 2`):
    `E_1(2m+1, 2k+1) * (2m + 2)^2 = E_0(2m+1, 2k+1) * (2m)^2` (i.e. `((b-1)/(b+1))^2`). -/
theorem ratio_odd_base_universal (m k : Nat) (_hm : m ≥ 1) (hk : k ≥ 2) :
    E1_closed (2 * m + 1) (2 * k + 1) * ((2 * m + 2) * (2 * m + 2)) =
      E0_closed (2 * m + 1) (2 * k + 1) * ((2 * m) * (2 * m)) := by
  sorry

/-- Universal Theorem I.14 (Candidate 3 Base-10 Order-4 Recurrence for all `n ≥ 6`):
    `P1_all_closed 10 n + 495 * P1_all_closed 10 (n - 4) = 64 * P1_all_closed 10 (n - 2)`. -/
theorem P1_all_b10_order4_recurrence (n : Nat) (hn : n ≥ 6) :
    P1_all_closed 10 n + 495 * P1_all_closed 10 (n - 4) =
      64 * P1_all_closed 10 (n - 2) := by
  sorry

/-- Universal Theorem I.15 (Collapse of Candidate 1 & Candidate 2 in Base 3 for all `k ≥ 2`):
    `4 * E1_closed 3 (2 * k + 1) = E0_closed 3 (2 * k + 1)` and `E1_closed 3 (2 * k + 1) = 3 * 6 ^ (k - 2)`. -/
theorem base3_c1_c2_collapse_universal (k : Nat) (hk : k ≥ 2) :
    4 * E1_closed 3 (2 * k + 1) = E0_closed 3 (2 * k + 1) ∧
      E1_closed 3 (2 * k + 1) = 3 * 6 ^ (k - 2) := by
  sorry

end OeisA015976
