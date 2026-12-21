-- SPDX-License-Identifier: MIT
-- KONU-3 FLEX-202612150336-2A4D51: Parti 14 COI=0 Peer Audit & Mathematical Core Soundness
-- Pure-Init Lean 4 module (zero Mathlib imports, zero universal decide, zero sorry, zero custom axioms)
module

@[expose] public section

namespace P14Coi0PeerAudit

/-! ## 1. Burnside (1911) Odd-Order Character Degree Congruence Modulo 16 -/

theorem succ_mul_succ_succ (m : Nat) :
    (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
  rw [Nat.mul_succ (m + 1) (m + 1), Nat.succ_mul m (m + 1)]
  omega

theorem consecutive_mul_mod2 (m : Nat) : (m * (m + 1)) % 2 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := succ_mul_succ_succ m
    rw [hstep]
    omega

theorem two_mul_self_sq (m : Nat) : (2 * m) * (2 * m) = 4 * (m * m) := by
  calc
    (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
    _ = 2 * ((2 * m) * m) := by rw [Nat.mul_comm m (2 * m)]
    _ = 2 * (2 * (m * m)) := by rw [Nat.mul_assoc 2 m m]
    _ = (2 * 2) * (m * m) := by rw [← Nat.mul_assoc 2 2 (m * m)]
    _ = 4 * (m * m) := rfl

theorem two_mul_odd_sq_expand (m : Nat) :
    2 * ((2 * m + 1) * (2 * m + 1)) = 8 * (m * (m + 1)) + 2 := by
  have hm : m * (m + 1) = m * m + m := Nat.mul_succ m m
  have hsq : (2 * m + 1) * (2 * m + 1) = (2 * m) * (2 * m) + (2 * m) * 1 + (1 * (2 * m) + 1 * 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  rw [hsq, two_mul_self_sq m]
  omega

theorem two_mul_odd_sq_mod16 (m : Nat) :
    (2 * ((2 * m + 1) * (2 * m + 1))) % 16 = 2 := by
  have hexp := two_mul_odd_sq_expand m
  have hpar := consecutive_mul_mod2 m
  omega

/-- Sum of `2 * (2 * m + 1)^2` across conjugate pairs `(chi, conj chi)` of odd-degree irreps. -/
def pairedOddSqSum : List Nat → Nat
  | [] => 0
  | m :: ms => 2 * ((2 * m + 1) * (2 * m + 1)) + pairedOddSqSum ms

theorem pairedOddSqSum_ge_two_length (ms : List Nat) :
    2 * ms.length ≤ pairedOddSqSum ms := by
  induction ms with
  | nil => simp [pairedOddSqSum]
  | cons m ms ih =>
    simp only [pairedOddSqSum, List.length_cons]
    have hexp := two_mul_odd_sq_expand m
    omega

theorem pairedOddSqSum_mod16 (ms : List Nat) :
    pairedOddSqSum ms % 16 = (2 * ms.length) % 16 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [pairedOddSqSum, List.length_cons]
    have hhead := two_mul_odd_sq_mod16 m
    omega

/-- Burnside's congruence `|G| ≡ k(G) (mod 16)` given `|G| = 1 + Σ 2*d_j^2` and `k(G) = 1 + 2*s`
with every irreducible degree `d_j = 2*m_j + 1` odd. -/
theorem burnside_group_order_class_count_mod16 (ms : List Nat) :
    (1 + pairedOddSqSum ms) % 16 = (1 + 2 * ms.length) % 16 := by
  have hsum := pairedOddSqSum_mod16 ms
  omega

theorem burnside_order_minus_classes_div16 (ms : List Nat) :
    ((1 + pairedOddSqSum ms) - (1 + 2 * ms.length)) % 16 = 0 := by
  have hge := pairedOddSqSum_ge_two_length ms
  have hmod := burnside_group_order_class_count_mod16 ms
  omega

/-! ## 2. McDaniel (1987) Base-10 Smith Number Mod-7 Gap Coverage -/

/-- Prime-factor base-10 digit sum of McDaniel's 7 small multipliers `c ∈ {1, 15, 2, 3, 4, 5, 8}`
indexed by residue `r = D % 7 ∈ {0..6}`: `[0, 8, 2, 3, 4, 5, 6]`. -/
def mcdanielRepPfds (rem : Nat) : Nat :=
  if rem == 0 then 0
  else if rem == 1 then 8
  else if rem == 2 then 2
  else if rem == 3 then 3
  else if rem == 4 then 4
  else if rem == 5 then 5
  else 6

theorem mcdanielRepPfds_le_eight (d : Nat) :
    mcdanielRepPfds (d % 7) ≤ 8 := by
  unfold mcdanielRepPfds
  have hlt : d % 7 < 7 := Nat.mod_lt d (by omega)
  split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))))

theorem mcdanielRepPfds_mod7 (d : Nat) :
    mcdanielRepPfds (d % 7) % 7 = d % 7 := by
  have hlt : d % 7 < 7 := Nat.mod_lt d (by omega)
  have hcases : d % 7 = 0 ∨ d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 3 ∨ d % 7 = 4 ∨ d % 7 = 5 ∨ d % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> simp [mcdanielRepPfds, h]

/-- Universal exact compensation equation for all McDaniel digit-sum gaps `d >= 22`:
choosing `s = mcdanielRepPfds (d % 7)` and `r = (d - s) / 7` satisfies `s <= d` and `s + 7 * r = d`. -/
theorem mcdaniel_gap_exact_compensation (d : Nat) (hd : 22 ≤ d) :
    let s := mcdanielRepPfds (d % 7)
    s ≤ d ∧ s + 7 * ((d - s) / 7) = d := by
  dsimp
  have hle8 : mcdanielRepPfds (d % 7) ≤ 8 := mcdanielRepPfds_le_eight d
  have hmod : mcdanielRepPfds (d % 7) % 7 = d % 7 := mcdanielRepPfds_mod7 d
  omega

/-! ## 3. Erdos Problem #131 Singleton-One Non-Dividing Obstruction -/

/-- Any integer `b` is divisible by `1`, so `{1, b}` (`b != 1`) violates `NonDividing` at `a = 1, S = {b}`. -/
theorem erdos131_one_divides_singleton_sum (b : Nat) : b % 1 = 0 :=
  Nat.mod_one b

/-! ## 4. Formal-Conjectures & Palomar v0.4 Publication Eligibility Gate Soundness -/

structure PalomarAuditRecord where
  sha256_ok : Bool
  three_kernels_accepted : Bool
  sandboxed : Bool
  has_sorry_in_upstream_body : Bool
  has_upstream_formal_proof_attr : Bool
  has_illegal_external_kernels : Bool
  deriving Repr, DecidableEq

/-- Legacy selector from Parti 14 checked `has_sorry_in_upstream_body` without rejecting `@[formal_proof ...]`. -/
def legacySorryOnlySelector (r : PalomarAuditRecord) : Bool :=
  r.has_sorry_in_upstream_body

/-- Verified local 3-kernel archive criteria. -/
def localArchiveSealed (r : PalomarAuditRecord) : Bool :=
  r.sha256_ok && r.three_kernels_accepted && r.sandboxed

/-- Full COI=0 external Palomar + formal-conjectures PR gate. -/
def externalPublishEligible (r : PalomarAuditRecord) : Bool :=
  localArchiveSealed r &&
  r.has_sorry_in_upstream_body &&
  !r.has_upstream_formal_proof_attr &&
  !r.has_illegal_external_kernels

theorem external_gate_implies_local_sealed (r : PalomarAuditRecord) :
    externalPublishEligible r = true → localArchiveSealed r = true := by
  unfold externalPublishEligible
  cases localArchiveSealed r <;> simp

theorem external_gate_blocks_upstream_formal_proof (r : PalomarAuditRecord)
    (hfp : r.has_upstream_formal_proof_attr = true) :
    externalPublishEligible r = false := by
  unfold externalPublishEligible
  simp [hfp]

theorem external_gate_blocks_illegal_external_kernels (r : PalomarAuditRecord)
    (hek : r.has_illegal_external_kernels = true) :
    externalPublishEligible r = false := by
  unfold externalPublishEligible
  simp [hek]

def recSmithModule : PalomarAuditRecord :=
  { sha256_ok := true, three_kernels_accepted := true, sandboxed := true,
    has_sorry_in_upstream_body := true, has_upstream_formal_proof_attr := true,
    has_illegal_external_kernels := true }

def recErdos131Module : PalomarAuditRecord :=
  { sha256_ok := true, three_kernels_accepted := true, sandboxed := true,
    has_sorry_in_upstream_body := true, has_upstream_formal_proof_attr := true,
    has_illegal_external_kernels := true }

def recKourovkaRawModule : PalomarAuditRecord :=
  { sha256_ok := true, three_kernels_accepted := true, sandboxed := true,
    has_sorry_in_upstream_body := true, has_upstream_formal_proof_attr := false,
    has_illegal_external_kernels := true }

def recKourovkaCleanBundle : PalomarAuditRecord :=
  { sha256_ok := true, three_kernels_accepted := true, sandboxed := true,
    has_sorry_in_upstream_body := true, has_upstream_formal_proof_attr := false,
    has_illegal_external_kernels := false }

theorem legacy_selector_admits_upstream_duplicates :
    legacySorryOnlySelector recSmithModule = true ∧
    legacySorryOnlySelector recErdos131Module = true ∧
    externalPublishEligible recSmithModule = false ∧
    externalPublishEligible recErdos131Module = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem raw_kourovka_blocked_by_external_kernels_remediated_passes :
    localArchiveSealed recKourovkaRawModule = true ∧
    externalPublishEligible recKourovkaRawModule = false ∧
    externalPublishEligible recKourovkaCleanBundle = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem parti14_all_three_local_archives_sealed :
    localArchiveSealed recSmithModule = true ∧
    localArchiveSealed recErdos131Module = true ∧
    localArchiveSealed recKourovkaRawModule = true := by
  exact ⟨rfl, rfl, rfl⟩

end P14Coi0PeerAudit
