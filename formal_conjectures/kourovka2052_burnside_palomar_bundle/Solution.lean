module

/- 
Formal proof of Burnside's theorem on the number of conjugacy classes of a finite group of odd order:
  Kourovka.«20.52».kourovka_20_52.variants.burnside
from google-deepmind/formal-conjectures:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean
  (blob SHA: 3b372d14798747d5b5d7b949149393f11923604d, 0 open upstream PRs on 2026-12-11)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Scope (what this file DOES and DOES NOT prove):
- DOES prove `Kourovka.«20.52».kourovka_20_52.variants.burnside` verbatim:
    for every finite group `G` of odd order, `(16 : ℤ) ∣ Nat.card G - Nat.card (ConjClasses G)`.
  The proof uses Maschke's theorem, the Wedderburn-Artin decomposition of `MonoidAlgebra ℂ G`,
  dimension counting on the group algebra and its center, integrality of central character values
  (giving `d_i ∣ Nat.card G`, hence `Odd (d_i)`), and trace comparison of the inversion involution
  `g ↦ g⁻¹` on `Subalgebra.center ℂ (MonoidAlgebra ℂ G)` in the conjugacy-class and primitive-idempotent bases.
- DOES NOT prove the open main conjecture `Kourovka.«20.52».kourovka_20_52` (whether every `16m`
  is realized as `|G| - k(G)` for a finite non-abelian odd-order group `G`), nor the already
  Palomar-linked variant `kourovka_20_52.variants.two_pow_three_pow`.
- Zero `sorry`, zero custom axioms, zero `native_decide`.
-/


public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


namespace Kourovka.«20.52»

section Helpers

open scoped BigOperators

/-- Every finite-dimensional division algebra over an algebraically closed field `k` is
isomorphic as a `k`-algebra to `k`. -/
private lemma algEquiv_self_of_isAlgClosed_divisionRing
    (k : Type*) [Field k] [IsAlgClosed k]
    (D : Type*) [DivisionRing D] [Algebra k D] [Module.Finite k D] :
    Nonempty (D ≃ₐ[k] k) := by
  have hsurj : Function.Surjective (algebraMap k D) := by
    intro x
    have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral (R := k) x
    obtain ⟨p, hp_monic, hp_eval⟩ := hint
    have hsplit : p.Splits := IsAlgClosed.splits p
    have hprod := hsplit.eq_prod_roots_of_monic hp_monic
    let f : Polynomial k →+* D :=
      Polynomial.eval₂RingHom' (algebraMap k D) x (fun a => Algebra.commutes a x)
    have hf_eval : f (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod = 0 := by
      rw [← hprod]
      exact hp_eval
    have hzero : ∀ s : Multiset k,
        f (s.map fun a => Polynomial.X - Polynomial.C a).prod = 0 →
        ∃ a ∈ s, x = algebraMap k D a := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · simp
      · intro a t ih h
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
        rcases mul_eq_zero.mp h with ha | ht
        · refine ⟨a, Multiset.mem_cons_self a t, ?_⟩
          have : x - algebraMap k D a = 0 := by
            simpa [f, Polynomial.eval₂RingHom', map_sub] using ha
          exact sub_eq_zero.mp this
        · rcases ih ht with ⟨b, hb, hbx⟩
          exact ⟨b, Multiset.mem_cons_of_mem hb, hbx⟩
    obtain ⟨a, _, ha⟩ := hzero p.roots hf_eval
    exact ⟨a, ha.symm⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k D) ⟨(algebraMap k D).injective, hsurj⟩).symm⟩

/-- Every matrix over a field commuting with all matrices is a scalar multiple of the identity. -/
private lemma matrix_eq_smul_one_of_mem_center {k : Type*} [Field k] {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) k} (hM : M ∈ Subalgebra.center k (Matrix (Fin d) (Fin d) k)) :
    ∃ c : k, M = c • (1 : Matrix (Fin d) (Fin d) k) := by
  rw [Subalgebra.mem_center_iff] at hM
  refine ⟨M 0 0, ?_⟩
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have hcomm := congr_fun (congr_fun (hM (Matrix.single 0 r (1 : k))) 0) r
    simp only [Matrix.mul_apply, Matrix.single, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_true, mul_one] at hcomm ⊢
    simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using hcomm
  · have hcomm := congr_fun (congr_fun (hM (Matrix.single r r (1 : k))) r) s
    simp only [Matrix.mul_apply, Matrix.single, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hrs, ite_false, mul_zero] at hcomm ⊢
    simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', hrs] using hcomm

/-- The center of `Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k` is `k`-algebra isomorphic to
`Fin n → k`. -/
private noncomputable def centerPiMatrixAlgEquiv {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ)
    [∀ i, NeZero (d i)] :
    (Fin n → k) ≃ₐ[k] Subalgebra.center k (Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) :=
  AlgEquiv.ofBijective
    { toFun := fun f =>
        ⟨fun i => f i • (1 : Matrix (Fin (d i)) (Fin (d i)) k), by
          rw [Subalgebra.mem_center_iff]
          intro x
          funext i
          simp⟩
      map_one' := by ext i r s; simp
      map_mul' := fun f g => by ext i r s; simp; ring
      map_zero' := by ext i r s; simp
      map_add' := fun f g => by ext i r s; simp; ring
      commutes' := fun c => by ext i r s; simp [Algebra.algebraMap_eq_smul_one] }
    ⟨by
      intro f g hfg
      funext i
      have h0 := congr_fun (congr_fun (congr_fun (congr_arg Subtype.val hfg) i) 0) 0
      simpa using h0,
     by
      rintro ⟨M, hM⟩
      have hMi : ∀ i, ∃ c : k, M i = c • (1 : Matrix (Fin (d i)) (Fin (d i)) k) := by
        intro i
        apply matrix_eq_smul_one_of_mem_center
        rw [Subalgebra.mem_center_iff]
        intro N
        rw [Subalgebra.mem_center_iff] at hM
        have h := congr_fun (hM (Function.update 0 i N)) i
        simpa using h
      choose f hf using hMi
      refine ⟨f, Subtype.ext ?_⟩
      funext i
      exact (hf i).symm⟩

/-- In a finite group of odd order, no non-identity element is conjugate to its inverse. -/
private lemma eq_one_of_isConj_inv {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {g : G} (h : IsConj g g⁻¹) : g = 1 := by
  rcases h with ⟨u, hu⟩
  let x : G := u
  have hx : x * g * x⁻¹ = g⁻¹ := by
    change (u : G) * g * (u : G)⁻¹ = g⁻¹
    rw [SemiconjBy] at hu
    rw [hu]
    simp
  have hx2 : x ^ 2 * g * (x ^ 2)⁻¹ = g := by
    calc x ^ 2 * g * (x ^ 2)⁻¹ = x * (x * g * x⁻¹) * x⁻¹ := by rw [sq, mul_inv_rev]; group
      _ = x * g⁻¹ * x⁻¹ := by rw [hx]
      _ = (x * g * x⁻¹)⁻¹ := by group
      _ = g := by rw [hx, inv_inv]
  have hord_odd : Odd (orderOf x) := hodd.of_dvd_nat (orderOf_dvd_natCard x)
  rcases hord_odd with ⟨m, hm⟩
  have hx_pow : (x ^ 2) ^ (m + 1) = x := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hcomm : x * g * x⁻¹ = g := by
    rw [← hx_pow]
    have hpow : ∀ k : ℕ, (x ^ 2) ^ k * g * ((x ^ 2) ^ k)⁻¹ = g := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (x ^ 2) ^ (k + 1) * g * ((x ^ 2) ^ (k + 1))⁻¹
            = (x ^ 2) * ((x ^ 2) ^ k * g * ((x ^ 2) ^ k)⁻¹) * (x ^ 2)⁻¹ := by
              simp [pow_succ', mul_assoc]
          _ = (x ^ 2) * g * (x ^ 2)⁻¹ := by rw [ih]
          _ = g := hx2
    exact hpow (m + 1)
  have hginv : g⁻¹ = g := hx.symm.trans hcomm
  have hg2 : g ^ 2 = 1 := by
    calc g ^ 2 = g * g := sq g
      _ = g * g⁻¹ := by rw [hginv]
      _ = 1 := mul_inv_cancel g
  have hg_dvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
  have hg_odd : Odd (orderOf g) := hodd.of_dvd_nat (orderOf_dvd_natCard g)
  have hg_one : orderOf g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hg_dvd with h1 | h2
    · exact h1
    · exfalso; rw [h2] at hg_odd; exact Nat.not_odd_iff_even.mpr even_two hg_odd
  exact orderOf_eq_one_iff.mp hg_one

/-- An algebra automorphism of `Fin n → k` permutes the primitive idempotents `Pi.single i 1`. -/
private lemma algEquiv_pi_field_perm {k : Type*} [Field k] {n : ℕ}
    (T : (Fin n → k) ≃ₐ[k] (Fin n → k)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, T (Pi.single i 1) = Pi.single (σ i) 1 := by
  have hidem : ∀ i j, T (Pi.single i 1) j = 0 ∨ T (Pi.single i 1) j = 1 := by
    intro i j
    have hsq : T (Pi.single i 1) * T (Pi.single i 1) = T (Pi.single i 1) := by
      rw [← map_mul]
      congr 1
      ext m
      by_cases hm : m = i <;> simp [hm]
    have hj := congr_fun hsq j
    simp only [Pi.mul_apply] at hj
    have hfac : T (Pi.single i 1) j * (T (Pi.single i 1) j - 1) = 0 := by
      linear_combination hj
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have horth : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j, T (Pi.single i₁ 1) j * T (Pi.single i₂ 1) j = 0 := by
    intro i₁ i₂ hne j
    have hmul : T (Pi.single i₁ 1) * T (Pi.single i₂ 1) = 0 := by
      rw [← map_mul]
      have : (Pi.single i₁ (1 : k) : Fin n → k) * Pi.single i₂ 1 = 0 := by
        ext m
        by_cases h1 : m = i₁ <;> by_cases h2 : m = i₂ <;> simp [h1, h2, hne.symm]
      rw [this, map_zero]
    exact congr_fun hmul j
  have hsum : ∀ j, ∑ i : Fin n, T (Pi.single i 1) j = 1 := by
    intro j
    have h1 : (∑ i : Fin n, T (Pi.single i 1)) = 1 := by
      rw [← map_sum]
      have hs : (∑ i : Fin n, (Pi.single i (1 : k) : Fin n → k)) = 1 := by
        ext m
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hs, map_one]
    simpa [Finset.sum_apply] using congr_fun h1 j
  have hne0 : ∀ i, ∃ j, T (Pi.single i 1) j = 1 := by
    intro i
    by_contra hall
    push Not at hall
    have hzero : T (Pi.single i 1) = 0 := by
      ext j
      rcases hidem i j with h0 | h1
      · exact h0
      · exact (hall j h1).elim
    have hpi : (Pi.single i (1 : k) : Fin n → k) = 0 := T.injective (hzero.trans (map_zero T).symm)
    have := congr_fun hpi i
    simp at this
  have huniq_i : ∀ j, ∃! i, T (Pi.single i 1) j = 1 := by
    intro j
    have hex : ∃ i, T (Pi.single i 1) j = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, T (Pi.single i 1) j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases hidem i j with hz | ho
        · exact hz
        · exact (hall i ho).elim
      rw [hsum j] at h0
      exact one_ne_zero h0
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun i' hi' => ?_⟩
    by_contra hne
    have h0 := horth i' i hne j
    rw [hi', hi, one_mul] at h0
    exact one_ne_zero h0
  choose τ hτ_one hτ_uniq using huniq_i
  have hτ_surj : Function.Surjective τ := by
    intro i
    rcases hne0 i with ⟨j, hj⟩
    exact ⟨j, (hτ_uniq j i hj).symm⟩
  have hτ_bij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.mpr hτ_surj, hτ_surj⟩
  let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective τ hτ_bij).symm
  refine ⟨σ, fun i => ?_⟩
  ext j
  by_cases hj : j = σ i
  · subst hj
    have hτσ : τ (σ i) = i := Equiv.apply_symm_apply (Equiv.ofBijective τ hτ_bij) i
    have h1 := hτ_one (σ i)
    rw [hτσ] at h1
    simpa [Pi.single_apply] using h1
  · simp only [Pi.single_apply, hj, ite_false]
    rcases hidem i j with h0 | h1
    · exact h0
    · exfalso
      have hτj : τ j = i := (hτ_uniq j i h1).symm
      have : j = σ i := by
        have := congr_arg σ hτj
        simpa [σ] using this
      exact hj this

/-- Evaluation of `∑ g, f (ConjClasses.mk g) • single g 1` at `t : G`. -/
private lemma sum_single_coeff {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (f : ConjClasses G → k) (t : G) :
    (∑ g : G, f (ConjClasses.mk g) • MonoidAlgebra.single g (1 : k)).coeff t =
      f (ConjClasses.mk t) := by
  simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- The center of `MonoidAlgebra k G` is `k`-linearly equivalent to class functions
`ConjClasses G → k`. -/
private noncomputable def centerMonoidAlgebraLinearEquiv (k G : Type*) [Field k] [Group G]
    [Fintype G] [DecidableEq G] :
    (ConjClasses G → k) ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G) :=
  let toLin : (ConjClasses G → k) →ₗ[k] Subalgebra.center k (MonoidAlgebra k G) :=
    { toFun := fun f =>
        ⟨∑ g : G, f (ConjClasses.mk g) • MonoidAlgebra.single g (1 : k), by
          rw [Subalgebra.mem_center_iff]
          intro y
          apply MonoidAlgebra.coeff_injective
          ext t
          simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, MonoidAlgebra.coeff_sum]
          simp [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
          let e_conj : G ≃ G := (Equiv.mulLeft t⁻¹).trans (Equiv.mulRight t)
          refine (Fintype.sum_equiv e_conj (fun g => f (ConjClasses.mk g) * y.coeff (g⁻¹ * t)) (fun g => f (ConjClasses.mk g) * y.coeff (t * g⁻¹)) fun g => ?_).symm
          have hmk : ConjClasses.mk (t⁻¹ * g * t) = ConjClasses.mk g := by
            rw [ConjClasses.mk_eq_mk_iff_isConj]
            exact ⟨Units.mkOfMulEqOne t t⁻¹ (mul_inv_cancel t), by
              change t * (t⁻¹ * g * t) = g * t; group⟩
          change f (ConjClasses.mk g) * y.coeff (g⁻¹ * t) = f (ConjClasses.mk (t⁻¹ * g * t)) * y.coeff (t * (t⁻¹ * g * t)⁻¹)
          rw [hmk]; congr 2; group⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        apply Subtype.ext
        simp [Finset.smul_sum] }
  LinearEquiv.ofBijective toLin
    ⟨by
      intro f₁ f₂ h
      funext C
      refine Quot.inductionOn C fun g => ?_
      change f₁ (ConjClasses.mk g) = f₂ (ConjClasses.mk g)
      have hg := congr_arg (fun z : Subalgebra.center k (MonoidAlgebra k G) => (z : MonoidAlgebra k G).coeff g) h
      simpa [toLin, sum_single_coeff, Finsupp.single_apply] using hg,
     by
      rintro ⟨x, hx⟩
      rw [Subalgebra.mem_center_iff] at hx
      have hconj : ∀ g₁ g₂ : G, IsConj g₁ g₂ → x.coeff g₁ = x.coeff g₂ := by
        rintro g₁ g₂ ⟨u, hu⟩
        have hu' : (u : G) * g₁ = g₂ * (u : G) := hu
        have hcomm := congr_arg (fun z => z.coeff (g₂ * (u : G)))
          (hx (MonoidAlgebra.single (u : G) (1 : k)))
        simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
          one_mul, mul_one] at hcomm
        have h1 : (u : G)⁻¹ * (g₂ * (u : G)) = g₁ := by
          rw [← hu']; group
        have h2 : g₂ * (u : G) * (u : G)⁻¹ = g₂ := by group
        rw [h1, h2] at hcomm
        exact hcomm
      let f : ConjClasses G → k := Quot.lift (fun g => x.coeff g) (fun g₁ g₂ h => hconj g₁ g₂ h)
      refine ⟨f, Subtype.ext ?_⟩
      apply MonoidAlgebra.coeff_injective
      ext g
      change (∑ g_1 : G, f (ConjClasses.mk g_1) • MonoidAlgebra.single g_1 (1 : k)).coeff g = x.coeff g
      rw [sum_single_coeff]
      rfl⟩

private lemma centerMonoidAlgebraLinearEquiv_coeff {k G : Type*} [Field k] [Group G]
    [Fintype G] [DecidableEq G] (f : ConjClasses G → k) (g : G) :
    ((centerMonoidAlgebraLinearEquiv k G f : Subalgebra.center k (MonoidAlgebra k G)) : MonoidAlgebra k G).coeff g =
      f (ConjClasses.mk g) :=
  sum_single_coeff f g

/-- The inversion map `g ↦ g⁻¹` on `ConjClasses G`. -/
private def invConj {G : Type*} [Group G] : ConjClasses G → ConjClasses G :=
  Quot.lift (fun g => ConjClasses.mk g⁻¹) (fun g₁ g₂ h => by
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    rcases h with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : G) * g₁⁻¹ = g₂⁻¹ * (u : G)
    have hu' : (u : G) * g₁ = g₂ * (u : G) := hu
    calc (u : G) * g₁⁻¹ = g₂⁻¹ * (g₂ * (u : G)) * g₁⁻¹ := by group
      _ = g₂⁻¹ * ((u : G) * g₁) * g₁⁻¹ := by rw [hu']
      _ = g₂⁻¹ * (u : G) := by group)

/-- The inversion anti-automorphism `single g 1 ↦ single g⁻¹ 1` on `MonoidAlgebra k G`. -/
private noncomputable def invLin {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G] :
    MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G where
  toFun x := ∑ g : G, x.coeff g • MonoidAlgebra.single g⁻¹ (1 : k)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

private lemma invLin_coeff {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra k G) (g : G) : (invLin x).coeff g = x.coeff g⁻¹ := by
  simp [invLin, MonoidAlgebra.coeff_sum, Finsupp.single_apply, inv_eq_iff_eq_inv]

private lemma invLin_single {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (g : G) (c : k) : invLin (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  apply MonoidAlgebra.coeff_injective
  ext h
  simp [invLin_coeff, Finsupp.single_apply, inv_eq_iff_eq_inv]

private lemma invLin_involutive {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra k G) : invLin (invLin x) = x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [invLin_coeff]

private lemma sum_coeff_single {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (x : MonoidAlgebra k G) : x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : k) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [MonoidAlgebra.coeff_sum]

private lemma invLin_mul {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]
    (x y : MonoidAlgebra k G) : invLin (x * y) = invLin y * invLin x := by
  conv_lhs => rw [sum_coeff_single x, sum_coeff_single y]
  conv_rhs => rw [sum_coeff_single x, sum_coeff_single y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, invLin_single, mul_inv_rev, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [smul_smul, mul_comm]

private lemma invLin_one {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G] :
    invLin (1 : MonoidAlgebra k G) = 1 := by
  change invLin (MonoidAlgebra.single (1 : G) (1 : k)) = MonoidAlgebra.single (1 : G) (1 : k)
  simp [invLin_single]

/-- Trace of a permutation linear map `f ↦ f ∘ σ` on `α → k` equals the number of fixed points. -/
private lemma trace_comp_perm {k α : Type*} [Field k] [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    LinearMap.trace k (α → k)
      { toFun := fun f => fun a => f (σ a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } =
      ∑ a : α, if σ a = a then (1 : k) else 0 := by
  let b := Pi.basisFun k α
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Matrix.diag_apply, b, Pi.single_apply]

/-- Each Wedderburn block dimension `d i` divides `Nat.card G`. -/
private lemma block_dim_dvd_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (i : Fin n) : d i ∣ Nat.card G := by
  classical
  let π : MonoidAlgebra ℂ G →ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    (Pi.evalAlgHom ℂ (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i).comp e.toAlgHom
  have hπ_surj : Function.Surjective π := by
    intro M
    refine ⟨e.symm (Function.update 0 i M), ?_⟩
    simp [π]
  let ρ : Representation ℂ G (Fin (d i) → ℂ) :=
    { toFun := fun g => Matrix.toLin' (π (MonoidAlgebra.single g 1))
      map_one' := by
        have h1 : MonoidAlgebra.single (1 : G) (1 : ℂ) = 1 := rfl
        rw [h1, map_one, Matrix.toLin'_one]; rfl
      map_mul' := fun g h => by
        have hm : MonoidAlgebra.single (g * h) (1 : ℂ) =
            MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hm, map_mul, Matrix.toLin'_mul]; rfl }
  have hchar : ∀ g : G, ρ.character g = Matrix.trace (π (MonoidAlgebra.single g 1)) := by
    intro g
    simp [Representation.character, ρ, Matrix.trace_toLin'_eq]
  -- Compute `finrank ℂ (IntertwiningMap ρ ρ) = 1`
  have hfinrank_end : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    let toLin : ℂ →ₗ[ℂ] Representation.IntertwiningMap ρ ρ :=
        { toFun := fun c =>
            { toLinearMap := c • LinearMap.id
              isIntertwining' := fun g => LinearMap.ext fun v => by
                simp [(ρ g).map_smul] }
          map_add' := fun c₁ c₂ => by
            apply Representation.IntertwiningMap.ext
            ext v
            simp [add_smul]
          map_smul' := fun c₁ c₂ => by
            apply Representation.IntertwiningMap.ext
            ext v
            simp [mul_smul] }
    let φ : ℂ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ :=
      LinearEquiv.ofBijective toLin
        ⟨by
          intro c₁ c₂ h
          have h0 := congr_arg (fun f : Representation.IntertwiningMap ρ ρ => f (Pi.single 0 (1 : ℂ)) 0) h
          simpa [toLin] using h0,
         by
          intro f
          let M := LinearMap.toMatrix' f.toLinearMap
          have hM_comm : M ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
            rw [Subalgebra.mem_center_iff]
            intro N
            obtain ⟨x, rfl⟩ := hπ_surj N
            -- Expand `x` as a finite sum of `single g (x g)`
            have hx_eq : x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : ℂ) :=
              sum_coeff_single x
            rw [hx_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [map_smul, Matrix.smul_mul, Matrix.mul_smul]
            congr 1
            have hint := f.isIntertwining' g
            have hmat := congr_arg LinearMap.toMatrix' hint
            simpa [M, ρ, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using hmat.symm
          obtain ⟨c, hc⟩ := matrix_eq_smul_one_of_mem_center hM_comm
          refine ⟨c, ?_⟩
          apply Representation.IntertwiningMap.ext
          apply LinearMap.ext
          intro v
          have hf_eq : f.toLinearMap = Matrix.toLin' M := (Matrix.toLin'_toMatrix' _).symm
          change (c • LinearMap.id) v = f.toLinearMap v
          rw [hf_eq, hc]
          simp⟩
    rw [← φ.finrank_eq, Module.finrank_self]
  -- Character orthogonality gives `∑ g, χ(g) * χ(g⁻¹) = Nat.card G`
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have horth := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [hfinrank_end, Nat.cast_one] at horth
  have hsum_char : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
    have hne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have := congr_arg (fun z => (Nat.card G : ℂ) * z) horth
    simpa [mul_assoc, mul_inv_cancel₀ hne] using this
  -- For each conjugacy class `C`, `z_C` acts as a scalar `ω C` which is integral over `ℤ`
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk (Quot.exists_rep)
  let : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let zC_int : ConjClasses G → MonoidAlgebra ℤ G := fun C =>
    ∑ g : G, if ConjClasses.mk g = C then MonoidAlgebra.single g (1 : ℤ) else 0
  let castAlg : MonoidAlgebra ℤ G →+* MonoidAlgebra ℂ G :=
    MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ)
  have hzC_center : ∀ C : ConjClasses G,
      castAlg (zC_int C) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
    intro C
    have heq : castAlg (zC_int C) =
        (centerMonoidAlgebraLinearEquiv ℂ G (Pi.single C (1 : ℂ)) : MonoidAlgebra ℂ G) := by
      apply MonoidAlgebra.coeff_injective
      ext g
      rw [centerMonoidAlgebraLinearEquiv_coeff]
      have hterm : ∀ x : G, (MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ)
          (if ConjClasses.mk x = C then MonoidAlgebra.single x (1 : ℤ) else 0)).coeff g =
          if ConjClasses.mk x = C ∧ x = g then (1 : ℂ) else 0 := by
        intro x
        by_cases hx : ConjClasses.mk x = C
        · simp only [hx, ite_true, true_and]
          rw [MonoidAlgebra.mapRingHom_single]
          simp [Finsupp.single_apply]
        · simp [hx]
      simp only [castAlg, zC_int, map_sum, MonoidAlgebra.coeff_sum, Pi.single_apply]
      have hsum : (∑ x : G, (MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ)
          (if ConjClasses.mk x = C then MonoidAlgebra.single x (1 : ℤ) else 0)).coeff) g =
          ∑ x : G, if ConjClasses.mk x = C ∧ x = g then (1 : ℂ) else 0 := by
        simp [hterm]
      rw [hsum]
      by_cases hC : ConjClasses.mk g = C
      · rw [Finset.sum_eq_single g]
        · simp [hC]
        · intro x _ hx; simp [hx]
        · simp
      · simp only [hC, ite_false]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = g
        · subst hx; simp [hC]
        · simp [hx]
    rw [heq]
    exact (centerMonoidAlgebraLinearEquiv ℂ G (Pi.single C (1 : ℂ))).2
  have hω_exists : ∀ C : ConjClasses G,
      ∃ ω : ℂ, π (castAlg (zC_int C)) = ω • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro C
    apply matrix_eq_smul_one_of_mem_center
    rw [Subalgebra.mem_center_iff]
    intro N
    obtain ⟨y, rfl⟩ := hπ_surj N
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subalgebra.mem_center_iff.mp (hzC_center C) y
  choose ω hω using hω_exists
  have hω_int : ∀ C : ConjClasses G, IsIntegral ℤ (ω C) := by
    intro C
    have hfin : Module.Finite ℤ (MonoidAlgebra ℤ G) := by
      exact Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
    have hint_z : IsIntegral ℤ (zC_int C) := Algebra.IsIntegral.isIntegral (R := ℤ) (zC_int C)
    have hint_mat : IsIntegral ℤ (π (castAlg (zC_int C))) :=
      hint_z.map (RingHom.toIntAlgHom (π.toRingHom.comp castAlg))
    rw [hω C] at hint_mat
    have heq_alg : ω C • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) (ω C) := by
      ext r s; simp [Algebra.algebraMap_eq_smul_one]
    rw [heq_alg] at hint_mat
    exact (isIntegral_algebraMap_iff (R := ℤ)).mp hint_mat
  have hω_trace : ∀ C : ConjClasses G,
      ω C * (d i : ℂ) = ∑ g : G, if ConjClasses.mk g = C then ρ.character g else 0 := by
    intro C
    have htr := congr_arg Matrix.trace (hω C)
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    rw [← htr]
    simp only [castAlg, zC_int, map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : ConjClasses.mk g = C
    · simp only [h, ite_true, hchar]
      congr 2
      rw [MonoidAlgebra.mapRingHom_single]
      simp
    · simp [h]
  -- Express `(Nat.card G : ℂ) = (d i : ℂ) * ∑ C, ω C * ρ.character (C.out)⁻¹`
  have hcard_eq : (Nat.card G : ℂ) =
      (d i : ℂ) * ∑ C : ConjClasses G, ω C * ρ.character (Quot.out C)⁻¹ := by
    rw [← hsum_char, Finset.mul_sum]
    have hpart : ∑ g : G, ρ.character g * ρ.character g⁻¹ =
        ∑ C : ConjClasses G, ∑ g : G,
          if ConjClasses.mk g = C then ρ.character g * ρ.character g⁻¹ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp
    rw [hpart]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hconst : ∀ g : G, ConjClasses.mk g = C → ρ.character g⁻¹ = ρ.character (Quot.out C)⁻¹ := by
      intro g hg
      have hcj : IsConj g (Quot.out C) := by
        rw [← ConjClasses.mk_eq_mk_iff_isConj, hg]
        exact (Quot.out_eq C).symm
      rcases hcj with ⟨u, hu⟩
      have hu' : (u : G) * g = Quot.out C * (u : G) := hu
      have hinv : (u : G) * g⁻¹ * (u : G)⁻¹ = (Quot.out C)⁻¹ := by
        calc (u : G) * g⁻¹ * (u : G)⁻¹ = (Quot.out C)⁻¹ * (Quot.out C * (u : G)) * g⁻¹ * (u : G)⁻¹ := by group
          _ = (Quot.out C)⁻¹ * ((u : G) * g) * g⁻¹ * (u : G)⁻¹ := by rw [hu']
          _ = (Quot.out C)⁻¹ := by group
      rw [← hinv, Representation.char_conj]
    calc ∑ g : G, (if ConjClasses.mk g = C then ρ.character g * ρ.character g⁻¹ else 0)
        = ∑ g : G, (if ConjClasses.mk g = C then ρ.character g else 0) * ρ.character (Quot.out C)⁻¹ := by
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases h : ConjClasses.mk g = C
          · simp [h, hconst g h]
          · simp [h]
      _ = (∑ g : G, if ConjClasses.mk g = C then ρ.character g else 0) * ρ.character (Quot.out C)⁻¹ := by
          rw [Finset.sum_mul]
      _ = (d i : ℂ) * (ω C * ρ.character (Quot.out C)⁻¹) := by
          rw [← hω_trace C]; ring
  have hdi_ne : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
  have hrat_eq : (((Nat.card G : ℚ) / (d i : ℚ) : ℚ) : ℂ) =
      ∑ C : ConjClasses G, ω C * ρ.character (Quot.out C)⁻¹ := by
    push_cast
    rw [div_eq_iff hdi_ne, mul_comm, hcard_eq]
  have hint_rat_C : IsIntegral ℤ (((Nat.card G : ℚ) / (d i : ℚ) : ℚ) : ℂ) := by
    rw [hrat_eq]
    exact IsIntegral.sum _ fun C _ => (hω_int C).mul (Representation.isIntegral_character ρ _)
  have hint_rat : IsIntegral ℤ ((Nat.card G : ℚ) / (d i : ℚ)) :=
    (isIntegral_algebraMap_iff (R := ℤ)).mp hint_rat_C
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  have hdi_nat_ne : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d i))
  have hmul_q : (k : ℚ) * (d i : ℚ) = (Nat.card G : ℚ) := by
    rw [show (k : ℚ) = algebraMap ℤ ℚ k from rfl, hk, div_mul_cancel₀ _ hdi_nat_ne]
  have hmul_z : k * (d i : ℤ) = (Nat.card G : ℤ) := by exact_mod_cast hmul_q
  have hk_nonneg : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    have hpos : (0 : ℤ) < (d i : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (d i)))
    have : k * (d i : ℤ) < 0 := mul_neg_of_neg_of_pos hneg hpos
    omega
  refine ⟨k.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hk_nonneg, mul_comm, hmul_z]

/-- An algebra equivalence induces an algebra equivalence between centers. -/
private def centerAlgEquiv {k A B : Type*} [CommSemiring k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Subalgebra.center k A ≃ₐ[k] Subalgebra.center k B where
  toFun a := ⟨e a.1, by
    rw [Subalgebra.mem_center_iff]
    intro b
    have := congr_arg e (Subalgebra.mem_center_iff.mp a.2 (e.symm b))
    simpa using this⟩
  invFun b := ⟨e.symm b.1, by
    rw [Subalgebra.mem_center_iff]
    intro a
    have := congr_arg e.symm (Subalgebra.mem_center_iff.mp b.2 (e a))
    simpa using this⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_mul' a₁ a₂ := Subtype.ext (map_mul e a₁.1 a₂.1)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.1 a₂.1)
  map_smul' c a := Subtype.ext (map_smul e c a.1)

end Helpers

/--
Burnside's theorem: if $G$ is a finite group of odd order with $k(G)$ conjugacy classes, then
$16$ divides $|G| - k(G)$. The notebook states this result in Problem 20.52.
-/
theorem kourovka_20_52.variants.burnside :
    ∀ (G : Type) (_ : Group G), Finite G → Odd (Nat.card G) →
      (16 : ℤ) ∣ Nat.card G - Nat.card (ConjClasses G) := by
  intro G _ hFin hOdd
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk Quot.exists_rep
  let : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : IsSemisimpleRing (MonoidAlgebra ℂ G) := inferInstance
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  -- Step 1: Wedderburn-Artin decomposition of `ℂ[G]` into `Π i : Fin n, M_{d_i}(ℂ)`
  obtain ⟨n, D, d, hDiv, hAlg, hFinD, hd_nz, ⟨eD⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℂ (MonoidAlgebra ℂ G)
  let : ∀ i, DivisionRing (D i) := hDiv
  let : ∀ i, Algebra ℂ (D i) := hAlg
  have : ∀ i, Module.Finite ℂ (D i) := hFinD
  have : ∀ i, NeZero (d i) := hd_nz
  have hD_equiv : ∀ i, Nonempty (D i ≃ₐ[ℂ] ℂ) := fun i =>
    algEquiv_self_of_isAlgClosed_divisionRing ℂ (D i)
  let eDi : ∀ i, D i ≃ₐ[ℂ] ℂ := fun i => Classical.choice (hD_equiv i)
  let e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    eD.trans (AlgEquiv.piCongrRight fun i => (eDi i).mapMatrix)
  -- Step 2: `Nat.card G = ∑ i : Fin n, (d i) ^ 2`
  have hcard_G : Nat.card G = ∑ i : Fin n, (d i) ^ 2 := by
    have h1 : Module.finrank ℂ (MonoidAlgebra ℂ G) = Nat.card G := by
      rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ),
        Nat.card_eq_fintype_card]
    have h2 : Module.finrank ℂ (Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        ∑ i : Fin n, (d i) ^ 2 := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    rw [← h1, e.toLinearEquiv.finrank_eq, h2]
  -- Step 3: `n = Nat.card (ConjClasses G)` via the center
  let eZ_mat : (Fin n → ℂ) ≃ₐ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    (centerPiMatrixAlgEquiv d).trans (centerAlgEquiv e.symm)
  let eZ_conj : (ConjClasses G → ℂ) ≃ₗ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    centerMonoidAlgebraLinearEquiv ℂ G
  have hcard_conj : Nat.card (ConjClasses G) = n := by
    have h1 : Module.finrank ℂ (ConjClasses G → ℂ) = Nat.card (ConjClasses G) := by
      rw [Module.finrank_pi, Nat.card_eq_fintype_card]
    have h2 : Module.finrank ℂ (Fin n → ℂ) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [← h1, eZ_conj.finrank_eq, ← eZ_mat.toLinearEquiv.finrank_eq, h2]
  -- Step 4: Every `d i` is odd (since `d i ∣ Nat.card G` and `Odd (Nat.card G)`)
  have hd_odd : ∀ i : Fin n, Odd (d i) := fun i => hOdd.of_dvd_nat (block_dim_dvd_card e i)
  -- Step 5: Restrict `invLin` to a `ℂ`-algebra automorphism of `center ℂ (ℂ[G])`
  have hinv_center : ∀ z : Subalgebra.center ℂ (MonoidAlgebra ℂ G),
      invLin (z : MonoidAlgebra ℂ G) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
    intro z
    rw [Subalgebra.mem_center_iff]
    intro y
    have hz := Subalgebra.mem_center_iff.mp z.2 (invLin y)
    have h := congr_arg invLin hz
    simpa [invLin_mul, invLin_involutive] using h.symm
  let τZ : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₐ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    { toFun := fun z => ⟨invLin z.1, hinv_center z⟩
      invFun := fun z => ⟨invLin z.1, hinv_center z⟩
      left_inv := fun z => Subtype.ext (invLin_involutive z.1)
      right_inv := fun z => Subtype.ext (invLin_involutive z.1)
      map_mul' := fun z₁ z₂ => Subtype.ext <| by
        have hmul : invLin (z₁.1 * z₂.1) = invLin z₂.1 * invLin z₁.1 := invLin_mul z₁.1 z₂.1
        have hcomm : invLin z₂.1 * invLin z₁.1 = invLin z₁.1 * invLin z₂.1 :=
          Subalgebra.mem_center_iff.mp (hinv_center z₁) (invLin z₂.1)
        exact hmul.trans hcomm
      map_add' := fun z₁ z₂ => Subtype.ext (map_add invLin z₁.1 z₂.1)
      map_smul' := fun c z => Subtype.ext (map_smul invLin c z.1) }
  -- Step 6: Induced permutation `σ : Equiv.Perm (Fin n)` of primitive central idempotents
  let T : (Fin n → ℂ) ≃ₐ[ℂ] (Fin n → ℂ) := (eZ_mat.trans τZ).trans eZ_mat.symm
  obtain ⟨σ, hσ⟩ := algEquiv_pi_field_perm T
  have hσ_invol : ∀ i : Fin n, σ (σ i) = i := by
    intro i
    have hTT : T (T (Pi.single i 1)) = Pi.single i 1 := by
      simp only [T, AlgEquiv.trans_apply]
      have hττ : ∀ z, τZ (τZ z) = z := fun z => Subtype.ext (invLin_involutive _)
      rw [AlgEquiv.apply_symm_apply, hττ, AlgEquiv.symm_apply_apply]
    rw [hσ, hσ] at hTT
    have h0 := congr_fun hTT (σ (σ i))
    by_contra hne
    simp [hne] at h0
  have he_ej : ∀ j : Fin n,
      e (eZ_mat (Pi.single j 1) : MonoidAlgebra ℂ G) =
      fun k => (Pi.single j (1 : ℂ) : Fin n → ℂ) k • (1 : Matrix (Fin (d k)) (Fin (d k)) ℂ) := by
    intro j
    change e (e.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  -- Step 7: `d (σ i) = d i` via dimension of `ℂ[G] * e_i`
  have hd_symm : ∀ i : Fin n, d (σ i) = d i := by
    intro i
    let ei : MonoidAlgebra ℂ G := (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G)
    let eσi : MonoidAlgebra ℂ G := (eZ_mat (Pi.single (σ i) 1) : MonoidAlgebra ℂ G)
    have hinv_ei : invLin ei = eσi := by
      have h1 := congr_arg (fun f => (eZ_mat f : MonoidAlgebra ℂ G)) (hσ i)
      simpa [T, ei, eσi, τZ] using h1
    let Ii : Submodule ℂ (MonoidAlgebra ℂ G) :=
      LinearMap.range (LinearMap.mulRight ℂ ei)
    let Iσi : Submodule ℂ (MonoidAlgebra ℂ G) :=
      LinearMap.range (LinearMap.mulRight ℂ eσi)
    have hdim_I : ∀ j : Fin n,
        Module.finrank ℂ (LinearMap.range (LinearMap.mulRight ℂ (eZ_mat (Pi.single j 1) : MonoidAlgebra ℂ G))) =
        (d j) ^ 2 := by
      intro j
      let ej : MonoidAlgebra ℂ G := (eZ_mat (Pi.single j 1) : MonoidAlgebra ℂ G)
      let φ : Matrix (Fin (d j)) (Fin (d j)) ℂ ≃ₗ[ℂ] LinearMap.range (LinearMap.mulRight ℂ ej) :=
        { toFun := fun M => ⟨e.symm (Function.update 0 j M), by
            refine ⟨e.symm (Function.update 0 j M), ?_⟩
            apply e.injective
            simp only [LinearMap.mulRight_apply, map_mul, AlgEquiv.apply_symm_apply, ej, he_ej]
            ext k r s
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk]⟩
          invFun := fun y => e y.1 j
          left_inv := fun M => by simp
          right_inv := fun y => Subtype.ext <| by
            rcases y.2 with ⟨x, hx⟩
            change e.symm (Function.update 0 j (e y.1 j)) = y.1
            rw [← hx]
            apply e.injective
            rw [AlgEquiv.apply_symm_apply, LinearMap.mulRight_apply, map_mul, he_ej]
            ext k r s
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk]
          map_add' := fun M₁ M₂ => Subtype.ext <| by
            apply e.injective
            ext k r s
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk]
          map_smul' := fun c M => Subtype.ext <| by
            apply e.injective
            ext k r s
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk] }
      rw [← φ.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    -- `invLin` maps `Ii` bijectively onto `Iσi`
    have hinv_eσi : invLin eσi = ei := by rw [← hinv_ei, invLin_involutive]
    let ψ : Ii ≃ₗ[ℂ] Iσi :=
      { toFun := fun y => ⟨invLin y.1, by
          rcases y.2 with ⟨x, hx⟩
          refine ⟨invLin x, ?_⟩
          change invLin x * eσi = invLin y.1
          rw [← hx, LinearMap.mulRight_apply, invLin_mul, hinv_ei]
          exact Subalgebra.mem_center_iff.mp (eZ_mat (Pi.single (σ i) 1)).2 (invLin x)⟩
        invFun := fun y => ⟨invLin y.1, by
          rcases y.2 with ⟨x, hx⟩
          refine ⟨invLin x, ?_⟩
          change invLin x * ei = invLin y.1
          rw [← hx, LinearMap.mulRight_apply, invLin_mul, hinv_eσi]
          exact Subalgebra.mem_center_iff.mp (eZ_mat (Pi.single i 1)).2 (invLin x)⟩
        left_inv := fun y => Subtype.ext (invLin_involutive y.1)
        right_inv := fun y => Subtype.ext (invLin_involutive y.1)
        map_add' := fun y₁ y₂ => Subtype.ext (map_add invLin y₁.1 y₂.1)
        map_smul' := fun c y => Subtype.ext (map_smul invLin c y.1) }
    have hsq : (d i) ^ 2 = (d (σ i)) ^ 2 := by
      rw [← hdim_I i, ψ.finrank_eq, hdim_I (σ i)]
    exact (Nat.pow_left_injective (show 2 ≠ 0 by decide) hsq).symm
  -- Step 8: Compute trace of `τZ` in both bases to show `σ` has a unique fixed point
  have htrace_mat : LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) τZ.toLinearMap =
      ∑ i : Fin n, if σ i = i then (1 : ℂ) else 0 := by
    have hconj_tr := LinearMap.trace_conj' τZ.toLinearMap eZ_mat.toLinearEquiv.symm
    have heq_T : eZ_mat.toLinearEquiv.symm.conj τZ.toLinearMap = T.toLinearMap := by
      ext f; rfl
    rw [← hconj_tr, heq_T]
    have hT_eq : T.toLinearMap =
        { toFun := fun f => fun j => f (σ j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } := by
      apply LinearMap.ext
      intro f
      ext j
      have hf : f = ∑ i : Fin n, f i • Pi.single i (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf]
      simp only [AlgEquiv.toLinearMap_apply, map_sum, map_smul, hσ, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hiff : ∀ i : Fin n, j = σ i ↔ i = σ j := fun i => by
        constructor <;> intro h
        · rw [h, hσ_invol]
        · rw [h, hσ_invol]
      simp [hiff]
    rw [hT_eq, trace_comp_perm σ]
  have htrace_conj : LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) τZ.toLinearMap = 1 := by
    have hconj_tr := LinearMap.trace_conj' τZ.toLinearMap eZ_conj.symm
    rw [← hconj_tr]
    let σC : Equiv.Perm (ConjClasses G) :=
      { toFun := invConj
        invFun := invConj
        left_inv := fun C => Quot.inductionOn C fun g => by
          change invConj (invConj (ConjClasses.mk g)) = ConjClasses.mk g
          change ConjClasses.mk (g⁻¹)⁻¹ = ConjClasses.mk g
          rw [inv_inv]
        right_inv := fun C => Quot.inductionOn C fun g => by
          change invConj (invConj (ConjClasses.mk g)) = ConjClasses.mk g
          change ConjClasses.mk (g⁻¹)⁻¹ = ConjClasses.mk g
          rw [inv_inv] }
    have heq_C : eZ_conj.symm.conj τZ.toLinearMap =
        { toFun := fun f => fun C => f (σC C)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } := by
      apply LinearMap.ext
      intro f
      ext C
      have h1 : ((eZ_conj (eZ_conj.symm.conj τZ.toLinearMap f) : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) : MonoidAlgebra ℂ G) =
          invLin ((eZ_conj f : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) : MonoidAlgebra ℂ G) := by
        simp [LinearEquiv.conj_apply, τZ]
      refine Quot.inductionOn C fun g => ?_
      change (eZ_conj.symm.conj τZ.toLinearMap f) (ConjClasses.mk g) = f (ConjClasses.mk g⁻¹)
      have hg := congr_arg (fun z : MonoidAlgebra ℂ G => z.coeff g) h1
      rw [centerMonoidAlgebraLinearEquiv_coeff, invLin_coeff, centerMonoidAlgebraLinearEquiv_coeff] at hg
      exact hg
    rw [heq_C, trace_comp_perm σC]
    have hfix_iff : ∀ C : ConjClasses G, σC C = C ↔ C = ConjClasses.mk (1 : G) := by
      intro C
      refine Quot.inductionOn C fun g => ?_
      change ConjClasses.mk g⁻¹ = ConjClasses.mk g ↔ ConjClasses.mk g = ConjClasses.mk (1 : G)
      simp only [ConjClasses.mk_eq_mk_iff_isConj]
      constructor
      · intro h
        have hg1 : g = 1 := eq_one_of_isConj_inv hOdd h.symm
        rw [hg1]
      · intro h
        have hg1 : g = 1 := isConj_one_right.mp h.symm
        rw [hg1, inv_one]
    simp_rw [hfix_iff]
    simp
  have hcard_fix : (Finset.univ.filter fun i : Fin n => σ i = i).card = 1 := by
    have htr : (∑ i : Fin n, if σ i = i then (1 : ℂ) else 0) = 1 := htrace_mat.symm.trans htrace_conj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at htr
    exact_mod_cast htr
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard_fix
  have hfix_unique : ∀ i : Fin n, σ i = i ↔ i = i₀ := by
    intro i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => σ j = j) ↔ i ∈ ({i₀} : Finset (Fin n)) := by
      rw [hi₀_eq]
    simpa using hmem
  -- Step 9: Show `d i₀ = 1` using the augmentation homomorphism `ε : ℂ[G] →ₐ[ℂ] ℂ`
  let ε : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ := MonoidAlgebra.liftNCAlgHom
    (Algebra.ofId ℂ ℂ) (1 : G →* ℂ) (fun _ _ => mul_comm _ _)
  have hε_inv : ∀ x : MonoidAlgebra ℂ G, ε (invLin x) = ε x := by
    intro x
    have hx : x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : ℂ) := sum_coeff_single x
    conv_lhs => rw [show invLin x = ∑ g : G, x.coeff g • MonoidAlgebra.single g⁻¹ (1 : ℂ) from rfl]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [ε, MonoidAlgebra.liftNCAlgHom]
  have hε_idem : ∀ i : Fin n, ε (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) = 0 ∨
      ε (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) = 1 := by
    intro i
    have hsq : (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) * (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) =
        (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) := by
      have hpi : (Pi.single i (1 : ℂ) : Fin n → ℂ) * Pi.single i 1 = Pi.single i 1 := by
        ext j; by_cases hj : j = i <;> simp [hj]
      exact congr_arg Subtype.val (show eZ_mat (Pi.single i 1) * eZ_mat (Pi.single i 1) = eZ_mat (Pi.single i 1) by rw [← map_mul, hpi])
    have h := congr_arg ε hsq
    rw [map_mul] at h
    have hfac : ε (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) *
        (ε (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G) - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hε_exists : ∃ i₁ : Fin n, ε (eZ_mat (Pi.single i₁ 1) : MonoidAlgebra ℂ G) = 1 := by
    by_contra hall
    push Not at hall
    have hsum1 : (∑ i : Fin n, (eZ_mat (Pi.single i 1) : MonoidAlgebra ℂ G)) = 1 := by
      have hs : (∑ i : Fin n, (Pi.single i (1 : ℂ) : Fin n → ℂ)) = 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have := congr_arg (fun f => (eZ_mat f : MonoidAlgebra ℂ G)) hs
      simpa [map_sum, map_one] using this
    have h0 : ε 1 = 0 := by
      rw [← hsum1, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases hε_idem i with hz | ho
      · exact hz
      · exact (hall i ho).elim
    rw [map_one] at h0
    exact one_ne_zero h0
  obtain ⟨i₁, hi₁⟩ := hε_exists
  have hi₁_fix : σ i₁ = i₁ := by
    by_contra hne
    have hprod : (eZ_mat (Pi.single i₁ 1) : MonoidAlgebra ℂ G) *
        (eZ_mat (Pi.single (σ i₁) 1) : MonoidAlgebra ℂ G) = 0 := by
      have hpi : (Pi.single i₁ (1 : ℂ) : Fin n → ℂ) * Pi.single (σ i₁) 1 = 0 := by
        ext j; by_cases h1 : j = i₁ <;> by_cases h2 : j = σ i₁ <;> simp [h1, h2, hne]
      exact congr_arg Subtype.val (show eZ_mat (Pi.single i₁ 1) * eZ_mat (Pi.single (σ i₁) 1) = 0 by rw [← map_mul, hpi, map_zero])
    have hε_σ : ε (eZ_mat (Pi.single (σ i₁) 1) : MonoidAlgebra ℂ G) = 1 := by
      have h1 := congr_arg (fun f => (eZ_mat f : MonoidAlgebra ℂ G)) (hσ i₁)
      have h2 : invLin (eZ_mat (Pi.single i₁ 1) : MonoidAlgebra ℂ G) =
          (eZ_mat (Pi.single (σ i₁) 1) : MonoidAlgebra ℂ G) := by
        simpa [T, τZ] using h1
      rw [← h2, hε_inv, hi₁]
    have h0 := congr_arg ε hprod
    rw [map_mul, map_zero, hi₁, hε_σ, mul_one] at h0
    exact one_ne_zero h0
  have hi₁_eq : i₁ = i₀ := (hfix_unique i₁).mp hi₁_fix
  rw [hi₁_eq] at hi₁
  have hdi₀ : d i₀ = 1 := by
    have hpos : 0 < d i₀ := Nat.pos_of_ne_zero (NeZero.ne (d i₀))
    by_contra hne1
    have hge2 : 2 ≤ d i₀ := by omega
    let a : Fin (d i₀) := ⟨0, by omega⟩
    let b : Fin (d i₀) := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let A : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ := Matrix.single a b 1
    let B : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ := Matrix.single b a 1
    let xA : MonoidAlgebra ℂ G := e.symm (Function.update 0 i₀ A)
    let xB : MonoidAlgebra ℂ G := e.symm (Function.update 0 i₀ B)
    -- `xA * xB - xB * xA` is nonzero in block `i₀`, and `ε(xA * xB) = ε(xB * xA)`
    -- Even simpler: `ε(e.symm (update 0 i₀ (single r r 1)))` is independent of `r` and sums to `1`
    have hcomm_ε : ∀ M N : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ,
        ε (e.symm (Function.update 0 i₀ (M * N))) = ε (e.symm (Function.update 0 i₀ (N * M))) := by
      intro M N
      have hMN : e.symm (Function.update 0 i₀ (M * N)) =
          e.symm (Function.update 0 i₀ M) * e.symm (Function.update 0 i₀ N) := by
        apply e.injective
        simp only [map_mul, AlgEquiv.apply_symm_apply]
        ext k r s
        by_cases hk : k = i₀
        · subst hk; simp
        · simp [hk]
      have hNM : e.symm (Function.update 0 i₀ (N * M)) =
          e.symm (Function.update 0 i₀ N) * e.symm (Function.update 0 i₀ M) := by
        apply e.injective
        simp only [map_mul, AlgEquiv.apply_symm_apply]
        ext k r s
        by_cases hk : k = i₀
        · subst hk; simp
        · simp [hk]
      rw [hMN, hNM, map_mul, map_mul, mul_comm]
    -- `A * B = single a a 1`, `B * A = single b b 1`, and for any `r`, `single r r 1 = single r a 1 * single a r 1`
    have hrr : ∀ r : Fin (d i₀),
        ε (e.symm (Function.update 0 i₀ (Matrix.single r r (1 : ℂ)))) =
        ε (e.symm (Function.update 0 i₀ (Matrix.single a a (1 : ℂ)))) := by
      intro r
      have h1 : Matrix.single r a (1 : ℂ) * Matrix.single a r (1 : ℂ) = Matrix.single r r 1 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.single]
        rw [Finset.sum_eq_single a]
        · by_cases hp : r = p <;> by_cases hq : r = q <;> simp [hp, hq]
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      have h2 : Matrix.single a r (1 : ℂ) * Matrix.single r a (1 : ℂ) = Matrix.single a a 1 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.single]
        rw [Finset.sum_eq_single r]
        · by_cases hp : a = p <;> by_cases hq : a = q <;> simp [hp, hq]
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      rw [← h1, ← h2, hcomm_ε]
    -- Also `ε(single a a 1) * ε(single b b 1) = ε(0) = 0`, so `ε(single a a 1) = 0`
    have haa_zero : ε (e.symm (Function.update 0 i₀ (Matrix.single a a (1 : ℂ)))) = 0 := by
      have hprod0 : Matrix.single a a (1 : ℂ) * Matrix.single b b (1 : ℂ) = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.single, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : a = j
        · subst hj; simp [hab.symm]
        · simp [hj]
      have hmul : e.symm (Function.update 0 i₀ (Matrix.single a a (1 : ℂ))) *
          e.symm (Function.update 0 i₀ (Matrix.single b b (1 : ℂ))) = 0 := by
        apply e.injective
        rw [map_mul, map_zero, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        ext k p q
        by_cases hk : k = i₀
        · subst hk; simp [hprod0]
        · simp [hk]
      have h0 := congr_arg ε hmul
      rw [map_mul, map_zero, hrr b] at h0
      exact mul_self_eq_zero.mp h0
    -- Summing `single r r 1` over `r` gives `1`, contradicting `hi₁`
    have hsum_id : (∑ r : Fin (d i₀), e.symm (Function.update 0 i₀ (Matrix.single r r (1 : ℂ)))) =
        (eZ_mat (Pi.single i₀ 1) : MonoidAlgebra ℂ G) := by
      apply e.injective
      rw [map_sum, he_ej]
      ext k p q
      simp only [Finset.sum_apply, AlgEquiv.apply_symm_apply, Matrix.sum_apply]
      by_cases hk : k = i₀
      · subst hk
        simp only [Function.update_self, Pi.single_eq_same, one_smul, Matrix.single, Matrix.one_apply]
        by_cases hpq : p = q <;> simp [hpq]
      · simp [hk]
    have hcontra := congr_arg ε hsum_id
    rw [map_sum, hi₁] at hcontra
    have hzero : ∑ r : Fin (d i₀), ε (e.symm (Function.update 0 i₀ (Matrix.single r r (1 : ℂ)))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hrr r, haa_zero]
    rw [hzero] at hcontra
    exact zero_ne_one hcontra
  -- Step 10: Final mod-16 arithmetic
  have hdiff : (Nat.card G : ℤ) - (Nat.card (ConjClasses G) : ℤ) =
      ∑ i : Fin n, ((d i : ℤ) ^ 2 - 1) := by
    rw [hcard_G, hcard_conj]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hdiff]
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hsplit : ∑ i : Fin n, ((d i : ℤ) ^ 2 - 1) = ∑ i ∈ S, ((d i : ℤ) ^ 2 - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp [S, hdi₀]
  rw [hsplit]
  let S_lt := S.filter fun i => i < σ i
  let S_gt := S.filter fun i => σ i < i
  have hS_disj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hS_union : S_lt ∪ S_gt = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      have hne : σ i ≠ i := fun h => hi ((hfix_unique i).mp h)
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · exact Or.inl ⟨hi, hlt⟩
      · exact Or.inr ⟨hi, hgt⟩
  have hsum_gt : ∑ i ∈ S_gt, ((d i : ℤ) ^ 2 - 1) = ∑ i ∈ S_lt, ((d i : ℤ) ^ 2 - 1) := by
    refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      refine ⟨?_, by rw [hσ_invol]; exact hi.2⟩
      intro h
      have : i = i₀ := by
        have := congr_arg σ h
        rw [hσ_invol, (hfix_unique i₀).mpr rfl] at this
        exact this
      exact hi.1 this
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      simp only [S_lt, S_gt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      refine ⟨σ j, ⟨?_, by rw [hσ_invol]; exact hj.2⟩, hσ_invol j⟩
      intro h
      have : j = i₀ := by
        have := congr_arg σ h
        rw [hσ_invol, (hfix_unique i₀).mpr rfl] at this
        exact this
      exact hj.1 this
    · intro i _
      rw [hd_symm i]
  rw [← hS_union, Finset.sum_union hS_disj, hsum_gt, ← two_mul]
  have h8 : ∀ i : Fin n, (8 : ℤ) ∣ (d i : ℤ) ^ 2 - 1 := by
    intro i
    rcases hd_odd i with ⟨m, hm⟩
    have hm' : (d i : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [hm']
    have hpar : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
      rcases Int.even_or_odd (m : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * ((m : ℤ) + 1), ?_⟩; rw [hk]; ring
      · refine ⟨(m : ℤ) * (k + 1), ?_⟩; rw [hk]; ring
    rcases hpar with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc (2 * (m : ℤ) + 1) ^ 2 - 1 = 4 * ((m : ℤ) * ((m : ℤ) + 1)) := by ring
      _ = 4 * (2 * q) := by rw [hq]
      _ = 8 * q := by ring
  have h8_sum : (8 : ℤ) ∣ ∑ i ∈ S_lt, ((d i : ℤ) ^ 2 - 1) := Finset.dvd_sum fun i _ => h8 i
  rcases h8_sum with ⟨q, hq⟩
  exact ⟨q, by rw [hq]; ring⟩

end Kourovka.«20.52»

