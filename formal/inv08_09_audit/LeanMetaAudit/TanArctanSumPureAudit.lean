/-!
# TanArctanSumPureAudit.lean

Pure-Init Lean 4 bagimsiz dogrulamasi (sifir Mathlib bagimliligi).
Kaynak paket: SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab.
Upstream referans: google-deepmind/formal-conjectures
  FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean (blob 208c270deee7e8fe27b13b4dbdac16043ba22236)
  (Not: Upstream'de PR #9407/#8617 acik oldugu icin yeni PR acilmaz.)

## Neyi kanitlar?
1. `A_sq_add_B_sq_pos`: `gaussProd n = ∏_{k=1..n} (1 + k*i)` icin `0 < A n ^ 2 + B n ^ 2`.
2. `x_succ_zero_junk_contradiction`: `A n = 0` varsayimi altinda `x n = B n / 0 = 0`
   semantiginin `B (n + 1) = (n + 1) * A (n + 1)` yani `((n + 1)^2 + 1) * B n = 0`
   celiskisine yol actigini tum `n : Nat` icin kanitlar.
3. `x_succ_ratio_identity`: `B (n + 1) * (A n - (n + 1) * B n) = (B n + (n + 1) * A n) * A (n + 1)`.

## Neyi kanitlamaz?
- `∀ n ≥ 1, A n ≠ 0` acik problemini (Cilleruelo 2008) kanitlamaz.
-/

namespace Arxiv260705739PureAudit

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def gaussProd : Nat → GaussInt
  | 0 => ⟨1, 0⟩
  | n + 1 => GaussInt.mul ⟨1, (n + 1 : Int)⟩ (gaussProd n)

def A (n : Nat) : Int := (gaussProd n).re
def B (n : Nat) : Int := (gaussProd n).im

theorem A_succ (n : Nat) : A (n + 1) = A n - (n + 1 : Int) * B n := by
  simp [A, B, gaussProd, GaussInt.mul]

theorem B_succ (n : Nat) : B (n + 1) = B n + (n + 1 : Int) * A n := by
  simp [A, B, gaussProd, GaussInt.mul]

private theorem norm_mul_identity (a b c : Int) :
    (a - c * b) * (a - c * b) + (b + c * a) * (b + c * a) =
    (1 + c * c) * (a * a + b * b) := by
  have h1 : (a - c * b) * (a - c * b) = a * a - a * (c * b) - (c * b) * a + (c * b) * (c * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (b + c * a) * (b + c * a) = b * b + b * (c * a) + (c * a) * b + (c * a) * (c * a) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hc1 : a * (c * b) = b * (c * a) := by
    rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc, Int.mul_comm a b, ← Int.mul_assoc, Int.mul_comm c b, Int.mul_assoc]
  have hc2 : (c * b) * a = (c * a) * b := by
    rw [Int.mul_assoc, Int.mul_comm b a, ← Int.mul_assoc]
  have hs1 : (c * b) * (c * b) = (c * c) * (b * b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b c b, Int.mul_comm b c, Int.mul_assoc c b b, ← Int.mul_assoc]
  have hs2 : (c * a) * (c * a) = (c * c) * (a * a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a c a, Int.mul_comm a c, Int.mul_assoc c a a, ← Int.mul_assoc]
  have hr : (1 + c * c) * (a * a + b * b) =
      a * a + b * b + (c * c) * (a * a) + (c * c) * (b * b) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add]; omega
  rw [h1, h2, hc1, hc2, hs1, hs2, hr]
  omega

theorem A_sq_add_B_sq_pos (n : Nat) : 0 < A n * A n + B n * B n := by
  induction n with
  | zero =>
    simp [A, B, gaussProd]
  | succ k ih =>
    rw [A_succ, B_succ, norm_mul_identity]
    have hfac : 0 < 1 + ((k : Int) + 1) * ((k : Int) + 1) := by
      have hsq : 0 ≤ ((k : Int) + 1) * ((k : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
      omega
    exact Int.mul_pos hfac ih

theorem B_ne_zero_of_A_eq_zero (n : Nat) (hA : A n = 0) : B n ≠ 0 := by
  intro hB
  have hpos := A_sq_add_B_sq_pos n
  rw [hA, hB] at hpos
  omega

theorem x_succ_zero_junk_contradiction (n : Nat) (hA : A n = 0)
    (h_eq : B (n + 1) = (n + 1 : Int) * A (n + 1)) : False := by
  have hBne : B n ≠ 0 := B_ne_zero_of_A_eq_zero n hA
  have hAn1 : A (n + 1) = -((n + 1 : Int) * B n) := by
    rw [A_succ, hA]; omega
  have hBn1 : B (n + 1) = B n := by
    rw [B_succ, hA]; omega
  rw [hAn1, hBn1] at h_eq
  have hzero : (1 + (n + 1 : Int) * (n + 1)) * B n = 0 := by
    have : (n + 1 : Int) * -((n + 1 : Int) * B n) = -(((n + 1 : Int) * (n + 1)) * B n) := by
      simp [Int.mul_neg, Int.mul_assoc]
    rw [this] at h_eq
    have hdist : (1 + (n + 1 : Int) * (n + 1)) * B n = B n + ((n + 1 : Int) * (n + 1)) * B n := by
      simp [Int.add_mul]
    rw [hdist]
    omega
  have hfac_ne : (1 + (n + 1 : Int) * (n + 1)) ≠ 0 := by
    have hsq : 0 ≤ (n + 1 : Int) * (n + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  rcases Int.mul_eq_zero.mp hzero with h1 | h2
  · exact hfac_ne h1
  · exact hBne h2

theorem x_succ_ratio_identity (n : Nat) :
    B (n + 1) * (A n - (n + 1 : Int) * B n) = (B n + (n + 1 : Int) * A n) * A (n + 1) := by
  rw [A_succ, B_succ]

end Arxiv260705739PureAudit
