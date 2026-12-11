import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

set_option warningAsError true

/-!
# Primorial squared plus one (OEIS A189409, Conjecture 1)

Formalization and decide-free proof of `OeisA189409.conjecture_1`:
not every term of `a(n) = (kthPrimorial n)^2 + 1` is squarefree, witnessed at `n = 9`
where `kthPrimorial 9 = 223092870` and `29^2` divides `a(9) = 49770428644836901`.

References:
- https://oeis.org/A189409
- https://arxiv.org/abs/2608.11941
-/

namespace Nat

/-- Product of the first `k` prime numbers (`FormalConjecturesForMathlib.Data.Nat.Prime.Nth`). -/
noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

end Nat

namespace OeisA189409

/-- The sequence `a(n) = (Nat.kthPrimorial n)^2 + 1` from OEIS A189409. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.kthPrimorial n) ^ 2 + 1

private lemma count_prime_eval :
    Nat.count Nat.Prime 2 = 0 ∧
    Nat.count Nat.Prime 3 = 1 ∧
    Nat.count Nat.Prime 5 = 2 ∧
    Nat.count Nat.Prime 7 = 3 ∧
    Nat.count Nat.Prime 11 = 4 ∧
    Nat.count Nat.Prime 13 = 5 ∧
    Nat.count Nat.Prime 17 = 6 ∧
    Nat.count Nat.Prime 19 = 7 ∧
    Nat.count Nat.Prime 23 = 8 := by
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have step_comp : ∀ m, ¬ Nat.Prime m → Nat.count Nat.Prime (m + 1) = Nat.count Nat.Prime m := by
    intro m hm
    simp [Nat.count_succ, hm]
  have step_prime : ∀ m, Nat.Prime m → Nat.count Nat.Prime (m + 1) = Nat.count Nat.Prime m + 1 := by
    intro m hm
    simp [Nat.count_succ, hm]
  have h1 : Nat.count Nat.Prime 1 = 0 := by rw [step_comp 0 (by norm_num), h0]
  have h2 : Nat.count Nat.Prime 2 = 0 := by rw [step_comp 1 (by norm_num), h1]
  have h3 : Nat.count Nat.Prime 3 = 1 := by rw [step_prime 2 (by norm_num), h2]
  have h4 : Nat.count Nat.Prime 4 = 2 := by rw [step_prime 3 (by norm_num), h3]
  have h5 : Nat.count Nat.Prime 5 = 2 := by rw [step_comp 4 (by norm_num), h4]
  have h6 : Nat.count Nat.Prime 6 = 3 := by rw [step_prime 5 (by norm_num), h5]
  have h7 : Nat.count Nat.Prime 7 = 3 := by rw [step_comp 6 (by norm_num), h6]
  have h8 : Nat.count Nat.Prime 8 = 4 := by rw [step_prime 7 (by norm_num), h7]
  have h9 : Nat.count Nat.Prime 9 = 4 := by rw [step_comp 8 (by norm_num), h8]
  have h10 : Nat.count Nat.Prime 10 = 4 := by rw [step_comp 9 (by norm_num), h9]
  have h11 : Nat.count Nat.Prime 11 = 4 := by rw [step_comp 10 (by norm_num), h10]
  have h12 : Nat.count Nat.Prime 12 = 5 := by rw [step_prime 11 (by norm_num), h11]
  have h13 : Nat.count Nat.Prime 13 = 5 := by rw [step_comp 12 (by norm_num), h12]
  have h14 : Nat.count Nat.Prime 14 = 6 := by rw [step_prime 13 (by norm_num), h13]
  have h15 : Nat.count Nat.Prime 15 = 6 := by rw [step_comp 14 (by norm_num), h14]
  have h16 : Nat.count Nat.Prime 16 = 6 := by rw [step_comp 15 (by norm_num), h15]
  have h17 : Nat.count Nat.Prime 17 = 6 := by rw [step_comp 16 (by norm_num), h16]
  have h18 : Nat.count Nat.Prime 18 = 7 := by rw [step_prime 17 (by norm_num), h17]
  have h19 : Nat.count Nat.Prime 19 = 7 := by rw [step_comp 18 (by norm_num), h18]
  have h20 : Nat.count Nat.Prime 20 = 8 := by rw [step_prime 19 (by norm_num), h19]
  have h21 : Nat.count Nat.Prime 21 = 8 := by rw [step_comp 20 (by norm_num), h20]
  have h22 : Nat.count Nat.Prime 22 = 8 := by rw [step_comp 21 (by norm_num), h21]
  have h23 : Nat.count Nat.Prime 23 = 8 := by rw [step_comp 22 (by norm_num), h22]
  exact ⟨h2, h3, h5, h7, h11, h13, h17, h19, h23⟩

private lemma nth_prime_of_count {p k : ℕ} (hp : Nat.Prime p) (hk : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hk]
  exact Nat.nth_count hp

lemma kthPrimorial_nine : Nat.kthPrimorial 9 = 223092870 := by
  rcases count_prime_eval with ⟨c2, c3, c5, c7, c11, c13, c17, c19, c23⟩
  have p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_of_count (by norm_num) c2
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_of_count (by norm_num) c3
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_of_count (by norm_num) c5
  have p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_of_count (by norm_num) c7
  have p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_of_count (by norm_num) c11
  have p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_of_count (by norm_num) c13
  have p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_of_count (by norm_num) c17
  have p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_of_count (by norm_num) c19
  have p8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_of_count (by norm_num) c23
  unfold Nat.kthPrimorial
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, p0, p1, p2, p3, p4, p5, p6, p7, p8]
  norm_num

/-- Disproof of the universal squarefreeness of `a(n) = (p_n#)^2 + 1` (OEIS A189409),
proved at `n = 9` (`29^2 ∣ a(9)`) without `decide`. -/
theorem conjecture_1 : ¬ ∀ n : ℕ, Squarefree (a n) := by
  intro hall
  have h9 : Squarefree (a 9) := hall 9
  have hdvd : 29 * 29 ∣ a 9 := by
    refine ⟨59180057841661, ?_⟩
    rw [a, kthPrimorial_nine]
    norm_num
  have hunit : IsUnit (29 : ℕ) := h9 29 hdvd
  rcases hunit with ⟨⟨u, v, huv, _⟩, hval⟩
  dsimp at hval
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · norm_num at huv
  · nlinarith

#print axioms conjecture_1

end OeisA189409
