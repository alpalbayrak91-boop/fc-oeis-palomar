import Mathlib.Data.Set.Card

/-!
# LeanMetaAudit/VacuityWitnesses.lean

ProofGate INV-08A/INV-08B karsi-ornek taniklari ve korumali evrensel teoremler.
Kaynak paket: SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab.

## Neyi kanitlar?
1. `witness_nat_sub_truncation`: Tek nokta karsi-ornegi (`n = 0`, `by decide` ile
   sonlu sayi kontrolu) olarak `Nat` cikariminin korumasiz halde iptal yasasini bozdugunu gosterir.
2. `guarded_nat_sub_cancel`: `b ≤ a` korumasi eklendiginde `a - b + b = a`
   ozdesliginin tum dogal sayilar icin evrensel olarak gecerli oldugunu kanitlar.
3. `witness_ncard_infinite_zero`: Mathlib'de sonsuz kumenin (`Set.univ : Set Nat`)
   `Set.ncard` degerinin `0` dondugunu gosteren somut tanik.
4. `guarded_ncard_eq_zero_iff`: `s.Finite` korumasi eklendiginde `s.ncard = 0 ↔ s = ∅`
   denkliginin tum sonlu kumeler icin gecerli oldugunu kanitlar.

## Neyi kanitlamaz?
1. Upstream depodaki belirli bir acik conjecture dosyasinin hatali oldugunu tek basina kanitlamaz.
2. `witness_nat_sub_truncation` genel bir teorem degil, yalnizca `n = 0` icin tek nokta tanigidir.
-/

namespace LeanMetaAudit.Witnesses

/-- Sonlu nokta karsi-ornegi (`by decide`): korumasiz `n - 1 + 1 = n` iddiasi `n = 0` icin coker. -/
theorem witness_nat_sub_truncation : (0 : Nat) - 1 + 1 ≠ (0 : Nat) := by
  decide

/-- Evrensel teorem: `b ≤ a` korumasiyla dogal sayi cikarma iptali gecerlidir. -/
theorem guarded_nat_sub_cancel (a b : Nat) (h : b ≤ a) : a - b + b = a :=
  Nat.sub_add_cancel h

/-- Somut tanik: Sonsuz `Set.univ : Set Nat` kumesinin `ncard` degeri 0'dir. -/
theorem witness_ncard_infinite_zero : (Set.univ : Set Nat).ncard = 0 :=
  Set.Infinite.ncard Set.infinite_univ

/-- Evrensel teorem: `s.Finite` korumasi eklendiginde `ncard = 0` bos kumeye denktir. -/
theorem guarded_ncard_eq_zero_iff {α : Type*} {s : Set α} (hs : s.Finite) :
    s.ncard = 0 ↔ s = ∅ :=
  Set.ncard_eq_zero hs

end LeanMetaAudit.Witnesses
