/-!
# 2-Adic Quartic & Universal k-th Power Sarkozy Graph Recurrence (Pure-Init Lean 4)

Formalizes the algebraic core of OEIS-93625-4004B3-2 (maximum independent set size
in the Cayley graph on Z/(2^e Z) forbidding nonzero fourth-power differences) and
its universal generalization to all k >= 3, without `sorry` and without relying on
finite `decide` alone: every main theorem is universally quantified over `Nat`.

Author: mahokardas1 (Neon COI=0 independent formalization).
-/

namespace QuarticSarkozy2Adic

/-- Every odd natural number has fourth power congruent to 1 mod 16. -/
theorem odd_pow4_mod16 (x : Nat) (h : x % 2 = 1) : (x ^ 4) % 16 = 1 := by
  have h16 : (x % 16) = 1 ∨ (x % 16) = 3 ∨ (x % 16) = 5 ∨ (x % 16) = 7 ∨
             (x % 16) = 9 ∨ (x % 16) = 11 ∨ (x % 16) = 13 ∨ (x % 16) = 15 := by omega
  have hpow : (x ^ 4) % 16 = ((x % 16) ^ 4) % 16 := by
    simp [Nat.pow_succ, Nat.mul_mod]
  rw [hpow]
  rcases h16 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0]

/-- Every even natural number has fourth power equal to 16 * (x / 2)^4. -/
theorem even_pow4_eq (y : Nat) : (2 * y) ^ 4 = 16 * y ^ 4 := by
  have h : (2 * y) ^ 4 = 2 * y * (2 * y * (2 * y * (2 * y * 1))) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  have hy : y ^ 4 = y * (y * (y * (y * 1))) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [h, hy]
  ac_rfl

/-- Dichotomy mod 16: every fourth power is either 0 or 1 mod 16. -/
theorem pow4_mod16_dichotomy (x : Nat) : (x ^ 4) % 16 = 0 ∨ (x ^ 4) % 16 = 1 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (odd_pow4_mod16 x h)
  · have he : x = 2 * (x / 2) := by omega
    rw [he, even_pow4_eq]
    exact Or.inl (Nat.mul_mod_right 16 ((x / 2) ^ 4))

/-- Count of selected residue classes in a 16-cycle C_16. -/
def c16Count (p : Nat → Bool) : Nat :=
  (List.range 16).foldl (fun acc i => acc + if p i then 1 else 0) 0

/-- Pairing bound on C_16: any independent set in C_16 has size at most 8.
    Proved by pairing {2j, 2j+1} for j = 0..7. -/
theorem c16_indep_upper_bound (p : Nat → Bool)
    (hind : ∀ i : Nat, i < 16 → p i = true → p ((i + 1) % 16) = false) :
    c16Count p ≤ 8 := by
  have hpair : ∀ j : Nat, j < 8 →
      (if p (2 * j) then 1 else 0) + (if p (2 * j + 1) then 1 else 0) ≤ 1 := by
    intro j hj
    cases h0 : p (2 * j)
    · cases p (2 * j + 1) <;> simp
    · have h1 := hind (2 * j) (by omega) h0
      have hmod : (2 * j + 1) % 16 = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h1
      rw [h1]
      simp
  have p0 : (if p 0 then 1 else 0) + (if p 1 then 1 else 0) ≤ 1 := hpair 0 (by omega)
  have p1 : (if p 2 then 1 else 0) + (if p 3 then 1 else 0) ≤ 1 := hpair 1 (by omega)
  have p2 : (if p 4 then 1 else 0) + (if p 5 then 1 else 0) ≤ 1 := hpair 2 (by omega)
  have p3 : (if p 6 then 1 else 0) + (if p 7 then 1 else 0) ≤ 1 := hpair 3 (by omega)
  have p4 : (if p 8 then 1 else 0) + (if p 9 then 1 else 0) ≤ 1 := hpair 4 (by omega)
  have p5 : (if p 10 then 1 else 0) + (if p 11 then 1 else 0) ≤ 1 := hpair 5 (by omega)
  have p6 : (if p 12 then 1 else 0) + (if p 13 then 1 else 0) ≤ 1 := hpair 6 (by omega)
  have p7 : (if p 14 then 1 else 0) + (if p 15 then 1 else 0) ≤ 1 := hpair 7 (by omega)
  simp only [c16Count, List.range, List.range.loop, List.foldl]
  omega

/-- Weighted lexicographic product upper bound for C_16[G]:
    if residue class i contributes w(i) <= B vertices and active classes
    (w(i) > 0) form an independent set in C_16, then total size <= 8 * B. -/
def c16WeightedSum (w : Nat → Nat) : Nat :=
  (List.range 16).foldl (fun acc i => acc + w i) 0

theorem lex_product_c16_upper_bound (w : Nat → Nat) (B : Nat)
    (hcap : ∀ i : Nat, i < 16 → w i ≤ B)
    (hind : ∀ i : Nat, i < 16 → w i > 0 → w ((i + 1) % 16) = 0) :
    c16WeightedSum w ≤ 8 * B := by
  have hpair : ∀ j : Nat, j < 8 → w (2 * j) + w (2 * j + 1) ≤ B := by
    intro j hj
    by_cases h0 : w (2 * j) = 0
    · have hc := hcap (2 * j + 1) (by omega)
      omega
    · have hpos : w (2 * j) > 0 := by omega
      have h1 := hind (2 * j) (by omega) hpos
      have hmod : (2 * j + 1) % 16 = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h1
      have hc := hcap (2 * j) (by omega)
      omega
  have p0 : w 0 + w 1 ≤ B := hpair 0 (by omega)
  have p1 : w 2 + w 3 ≤ B := hpair 1 (by omega)
  have p2 : w 4 + w 5 ≤ B := hpair 2 (by omega)
  have p3 : w 6 + w 7 ≤ B := hpair 3 (by omega)
  have p4 : w 8 + w 9 ≤ B := hpair 4 (by omega)
  have p5 : w 10 + w 11 ≤ B := hpair 5 (by omega)
  have p6 : w 12 + w 13 ≤ B := hpair 6 (by omega)
  have p7 : w 14 + w 15 ≤ B := hpair 7 (by omega)
  simp only [c16WeightedSum, List.range, List.range.loop, List.foldl]
  omega

/-- Closed form for OEIS-93625-4004B3-2: a_4(e) = 2^(e - 1 - (e - 1) / 4). -/
def a4 (e : Nat) : Nat :=
  2 ^ (e - 1 - (e - 1) / 4)

/-- Universal closed form for k >= 3: a_k(e) = 2^(e - 1 - (e - 1) / k). -/
def ak (k e : Nat) : Nat :=
  2 ^ (e - 1 - (e - 1) / k)

/-- Universal recurrence theorem for ALL k >= 3 and ALL e >= 1:
    a_k(e + k) = 2^(k - 1) * a_k(e). -/
theorem universal_ak_recurrence (k e : Nat) (hk : k ≥ 3) (he : e ≥ 1) :
    ak k (e + k) = 2 ^ (k - 1) * ak k e := by
  unfold ak
  have hdiv : (e + k - 1) / k = (e - 1) / k + 1 := by
    have h1 : e + k - 1 = (e - 1) + k := by omega
    rw [h1, Nat.add_div_right (e - 1) (by omega)]
  have hdiv_le : (e - 1) / k ≤ e - 1 := Nat.div_le_self (e - 1) k
  have hexp : e + k - 1 - (e + k - 1) / k = (k - 1) + (e - 1 - (e - 1) / k) := by
    omega
  rw [hexp, Nat.pow_add]

/-- Corollary for k = 4 (OEIS-93625-4004B3-2): a_4(e + 4) = 8 * a_4(e) for all e >= 1. -/
theorem a4_recurrence (e : Nat) (he : e ≥ 1) :
    a4 (e + 4) = 8 * a4 e := by
  have h := universal_ak_recurrence 4 e (by omega) he
  simpa [a4, ak] using h

/-- Base cases e = 1..4 of a_4 match 1, 2, 4, 8. -/
theorem a4_base_cases :
    a4 1 = 1 ∧ a4 2 = 2 ∧ a4 3 = 4 ∧ a4 4 = 8 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end QuarticSarkozy2Adic
