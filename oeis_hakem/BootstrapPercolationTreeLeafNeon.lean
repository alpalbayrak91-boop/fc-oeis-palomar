module

/-
  Formal Structural Verification of Leaf 2-Bootstrap Percolation on Trees
  and the Exact 3-State Otter Decomposition (UP / WAIT / DEAD)

  Candidate: OEIS-02122-A33D2E-1
  Referee: NEON (selmanbey72), COI=0
  Pure Lean 4 (no Mathlib, no sorry, no decide on universal theorems).
-/

namespace BootstrapTreeLeaf

/-! ### Part 1: Universal Graph-Theoretic Blocking-Subset & Forced-Leaf Theorems -/

theorem countP_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ (l : List α), l.countP p ≤ l.countP q
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_mono p q h xs
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases hqx : q x <;> simp <;> omega
    · have hqx : q x = true := h x hpx
      simp only [hqx, ↓reduceIte]
      omega

theorem countP_le_length {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.countP p ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.countP_cons, List.length_cons]
    have ih := countP_le_length p xs
    cases p x <;> simp <;> omega

/-- One round of 2-bootstrap percolation on a graph with adjacency lists `adj`. -/
def infStep {n : Nat} (adj : Fin n → List (Fin n)) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v || decide ((adj v).countP S ≥ 2)

/-- State after `t` rounds of 2-bootstrap percolation starting from `A0`. -/
def infAt {n : Nat} (adj : Fin n → List (Fin n)) (A0 : Fin n → Bool) : Nat → Fin n → Bool
  | 0 => A0
  | t + 1 => infStep adj (infAt adj A0 t)

/-- Monotonicity: once infected, a vertex remains infected forever. -/
theorem infAt_step_mono {n : Nat} (adj : Fin n → List (Fin n)) (A0 : Fin n → Bool)
    (t : Nat) (v : Fin n) (h : infAt adj A0 t v = true) :
    infAt adj A0 (t + 1) v = true := by
  simp [infAt, infStep, h]

/-- Universal Blocking-Subset Invariance Theorem:
    If `U` is disjoint from `A0` and every `u ∈ U` has at most 1 neighbor outside `U`,
    then NO vertex in `U` is ever infected at any step `t`. -/
theorem blocking_subset_never_infected {n : Nat}
    (adj : Fin n → List (Fin n)) (A0 U : Fin n → Bool)
    (h_disj : ∀ v, U v = true → A0 v = false)
    (h_block : ∀ v, U v = true → (adj v).countP (fun w => !U w) ≤ 1) :
    ∀ (t : Nat) (v : Fin n), U v = true → infAt adj A0 t v = false := by
  intro t
  induction t with
  | zero =>
    intro v hv
    exact h_disj v hv
  | succ t ih =>
    intro v hv
    simp only [infAt, infStep]
    have hv_prev : infAt adj A0 t v = false := ih v hv
    rw [hv_prev, Bool.false_or]
    have h_imp : ∀ w, infAt adj A0 t w = true → (!U w) = true := by
      intro w hw
      cases huw : U w
      · rfl
      · exfalso
        have hfalse := ih w huw
        rw [hw] at hfalse
        exact Bool.noConfusion hfalse
    have h_le : (adj v).countP (infAt adj A0 t) ≤ (adj v).countP (fun w => !U w) :=
      countP_mono _ _ h_imp (adj v)
    have h_le1 : (adj v).countP (infAt adj A0 t) ≤ 1 := Nat.le_trans h_le (h_block v hv)
    have h_not_ge2 : ¬ ((adj v).countP (infAt adj A0 t) ≥ 2) := by omega
    exact decide_eq_false h_not_ge2

/-- Universal Forced-Leaf Theorem:
    Any vertex `v` of degree ≤ 1 not in `A0` is NEVER infected at any step `t`.
    Hence every 2-bootstrap percolating set MUST contain all vertices of degree ≤ 1,
    implying `m_2(G) ≥ |{v : deg(v) ≤ 1}|`. -/
theorem deg_le_one_never_infected {n : Nat}
    (adj : Fin n → List (Fin n)) (A0 : Fin n → Bool) (v : Fin n)
    (hdeg : (adj v).length ≤ 1) (h0 : A0 v = false) :
    ∀ t, infAt adj A0 t v = false := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    simp only [infAt, infStep, ih, Bool.false_or]
    have hle : (adj v).countP (infAt adj A0 t) ≤ 1 :=
      Nat.le_trans (countP_le_length _ _) hdeg
    have hnot : ¬ ((adj v).countP (infAt adj A0 t) ≥ 2) := by omega
    exact decide_eq_false hnot

/-! ### Part 2: Exact 3-State Semantics of Rooted Trees (`UP`, `WAIT`, `DEAD`)
    and Otter Edge-Glue Characterization -/

inductive RTree : Type where
  | node : List RTree → RTree

inductive BState : Type where
  | UP | WAIT | DEAD
  deriving DecidableEq, Repr

mutual
  /-- Whether the root of a rooted subtree becomes infected bottom-up from leaves
      inside the subtree WITHOUT an infected parent. (A 1-vertex subtree is a leaf.) -/
  def rootInfNo : RTree → Bool
    | .node [] => true
    | .node (c :: cs) => decide (countRootInfNo (c :: cs) ≥ 2)

  def countRootInfNo : List RTree → Nat
    | [] => 0
    | c :: cs => (if rootInfNo c then 1 else 0) + countRootInfNo cs
end

mutual
  /-- Whether EVERY vertex of the rooted subtree becomes infected when its parent IS infected. -/
  def allInfYes : RTree → Bool
    | .node [] => true
    | .node (c :: cs) =>
      decide (countRootInfNo (c :: cs) ≥ 1) && allChildrenYes (c :: cs)

  def allChildrenYes : List RTree → Bool
    | [] => true
    | c :: cs => allInfYes c && allChildrenYes cs
end

/-- Whether EVERY vertex of the rooted subtree becomes infected WITHOUT an infected parent. -/
def allInfNo : RTree → Bool
  | .node [] => true
  | .node (c :: cs) =>
    decide (countRootInfNo (c :: cs) ≥ 2) && allChildrenYes (c :: cs)

mutual
  /-- The 3-state Otter classifier corresponding directly to generating functions A(x) and B(x). -/
  def classify : RTree → BState
    | .node [] => .UP
    | .node (c :: cs) =>
      if allChildrenAlive (c :: cs) then
        let k := countChildrenUP (c :: cs)
        if k ≥ 2 then .UP
        else if k == 1 then .WAIT
        else .DEAD
      else .DEAD

  def allChildrenAlive : List RTree → Bool
    | [] => true
    | c :: cs => (classify c != .DEAD) && allChildrenAlive cs

  def countChildrenUP : List RTree → Nat
    | [] => 0
    | c :: cs => (if classify c == .UP then 1 else 0) + countChildrenUP cs
end

/-- Helper: `allInfNo t = (rootInfNo t && allInfYes t)` for every rooted tree `t`. -/
theorem allInfNo_eq_rootInfNo_and_allInfYes :
    ∀ t : RTree, allInfNo t = (rootInfNo t && allInfYes t)
  | .node [] => rfl
  | .node (c :: cs) => by
    simp only [allInfNo, rootInfNo, allInfYes]
    by_cases h2 : countRootInfNo (c :: cs) ≥ 2
    · have h1 : countRootInfNo (c :: cs) ≥ 1 := by omega
      simp [h2, h1]
    · simp [h2]

mutual
  /-- Soundness & Completeness of the 3-State Classifier for ALL rooted trees (mutual structural induction):
      For every `t : RTree`:
        1. `(classify t == .UP)   = allInfNo t`  (exact domain of OGF `A(x)`)
        2. `(classify t == .WAIT) = (!rootInfNo t && allInfYes t)` (exact domain of OGF `B(x)`)
        3. `(classify t != .DEAD) = allInfYes t` (union `A(x) + B(x)`)
        4. `(classify t == .UP)   = (rootInfNo t && allInfYes t)` -/
  theorem classify_exact :
      ∀ t : RTree,
        ((classify t == .UP) = allInfNo t) ∧
        ((classify t == .WAIT) = (!rootInfNo t && allInfYes t)) ∧
        ((classify t != .DEAD) = allInfYes t) ∧
        ((classify t == .UP) = (rootInfNo t && allInfYes t))
    | .node [] => by
      simp [classify, allInfNo, rootInfNo, allInfYes]
    | .node (c :: cs) => by
      have ⟨halive, hcnt⟩ := classify_list_exact (c :: cs)
      simp only [classify, allInfNo, rootInfNo, allInfYes, halive]
      cases hA : allChildrenYes (c :: cs)
      · simp
      · have hk := hcnt hA
        simp only [↓reduceIte, Bool.and_true, hk]
        by_cases h2 : countRootInfNo (c :: cs) ≥ 2
        · have h1 : countRootInfNo (c :: cs) ≥ 1 := by omega
          simp [h2, h1]
        · by_cases h1 : countRootInfNo (c :: cs) = 1
          · simp [h1]
          · have h0 : ¬ (countRootInfNo (c :: cs) ≥ 1) := by omega
            have hneq1 : (countRootInfNo (c :: cs) == 1) = false := by
              cases hbeq : (countRootInfNo (c :: cs) == 1)
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hbeq) h1
            simp [h2, h0, hneq1]

  theorem classify_list_exact :
      ∀ l : List RTree,
        (allChildrenAlive l = allChildrenYes l) ∧
        (allChildrenYes l = true → countChildrenUP l = countRootInfNo l)
    | [] => ⟨rfl, fun _ => rfl⟩
    | c :: cs => by
      have hc := classify_exact c
      have ⟨halive_cs, hcnt_cs⟩ := classify_list_exact cs
      constructor
      · simp only [allChildrenAlive, allChildrenYes, hc.2.2.1, halive_cs]
      · intro hall
        simp only [allChildrenYes, Bool.and_eq_true] at hall
        have ⟨hc_yes, hcs_yes⟩ := hall
        have hc_up : (classify c == .UP) = rootInfNo c := by
          rw [hc.2.2.2, hc_yes, Bool.and_true]
        simp only [countChildrenUP, countRootInfNo, hc_up, hcnt_cs hcs_yes]
end

/-- Exact Edge-Join Percolation Criterion:
    When two rooted trees `t1`, `t2` are joined by an edge `{r1, r2}`, the resulting
    unrooted tree 2-bootstrap percolates from its leaves iff each side percolates
    given whether the opposite root becomes infected bottom-up. -/
def edgePercolates (t1 t2 : RTree) : Bool :=
  (if rootInfNo t2 then allInfYes t1 else allInfNo t1) &&
  (if rootInfNo t1 then allInfYes t2 else allInfNo t2)

theorem bool_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact Bool.noConfusion h

/-- Universal Otter Edge-Glue Theorem:
    `edgePercolates t1 t2 = true` iff `(classify t1, classify t2)` is
    `(UP, UP)`, `(UP, WAIT)`, or `(WAIT, UP)`.
    Certifies the exact edge subtraction `(A(x)^2 - A(x^2))/2 + A(x)*B(x)` in Otter's theorem. -/
theorem edgePercolates_iff_states (t1 t2 : RTree) :
    edgePercolates t1 t2 = true ↔
      (classify t1 = .UP ∧ classify t2 = .UP) ∨
      (classify t1 = .UP ∧ classify t2 = .WAIT) ∨
      (classify t1 = .WAIT ∧ classify t2 = .UP) := by
  have h1 := classify_exact t1
  have h2 := classify_exact t2
  unfold edgePercolates
  cases hc1 : classify t1 <;> cases hc2 : classify t2
  · -- UP, UP
    simp only [hc1, hc2, beq_self_eq_true] at h1 h2
    have hy1 : allInfYes t1 = true := h1.2.2.1.symm
    have hr1 : rootInfNo t1 = true := by
      have := h1.2.2.2; rw [hy1, Bool.and_true] at this; exact this.symm
    have hy2 : allInfYes t2 = true := h2.2.2.1.symm
    have hr2 : rootInfNo t2 = true := by
      have := h2.2.2.2; rw [hy2, Bool.and_true] at this; exact this.symm
    simp [hy1, hr1, hy2, hr2]
  · -- UP, WAIT
    simp only [hc1, hc2, beq_self_eq_true] at h1 h2
    have ha1 : allInfNo t1 = true := h1.1.symm
    have hy1 : allInfYes t1 = true := h1.2.2.1.symm
    have hr1 : rootInfNo t1 = true := by
      have := h1.2.2.2; rw [hy1, Bool.and_true] at this; exact this.symm
    have hy2 : allInfYes t2 = true := h2.2.2.1.symm
    have hr2 : rootInfNo t2 = false := by
      have := h2.2.1; rw [hy2, Bool.and_true] at this
      exact bool_not_eq_true this.symm
    simp [ha1, hr1, hy2, hr2]
  · -- UP, DEAD
    simp only [hc1, hc2, beq_self_eq_true, bne_self_eq_false] at h1 h2
    have hy2 : allInfYes t2 = false := h2.2.2.1.symm
    have ha2 : allInfNo t2 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hy2, Bool.and_false]
    simp [hy2, ha2]
  · -- WAIT, UP
    simp only [hc1, hc2, beq_self_eq_true] at h1 h2
    have hy1 : allInfYes t1 = true := h1.2.2.1.symm
    have hr1 : rootInfNo t1 = false := by
      have := h1.2.1; rw [hy1, Bool.and_true] at this
      exact bool_not_eq_true this.symm
    have ha2 : allInfNo t2 = true := h2.1.symm
    have hy2 : allInfYes t2 = true := h2.2.2.1.symm
    have hr2 : rootInfNo t2 = true := by
      have := h2.2.2.2; rw [hy2, Bool.and_true] at this; exact this.symm
    simp [hy1, hr1, ha2, hr2]
  · -- WAIT, WAIT
    simp only [hc1, hc2, beq_self_eq_true] at h1 h2
    have hy1 : allInfYes t1 = true := h1.2.2.1.symm
    have hr1 : rootInfNo t1 = false := by
      have := h1.2.1; rw [hy1, Bool.and_true] at this
      exact bool_not_eq_true this.symm
    have ha1 : allInfNo t1 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hr1, Bool.false_and]
    have hy2 : allInfYes t2 = true := h2.2.2.1.symm
    have hr2 : rootInfNo t2 = false := by
      have := h2.2.1; rw [hy2, Bool.and_true] at this
      exact bool_not_eq_true this.symm
    simp [ha1, hr1, hr2]
  · -- WAIT, DEAD
    simp only [hc1, hc2, beq_self_eq_true, bne_self_eq_false] at h1 h2
    have hy2 : allInfYes t2 = false := h2.2.2.1.symm
    have ha2 : allInfNo t2 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hy2, Bool.and_false]
    simp [hy2, ha2]
  · -- DEAD, UP
    simp only [hc1, hc2, beq_self_eq_true, bne_self_eq_false] at h1 h2
    have hy1 : allInfYes t1 = false := h1.2.2.1.symm
    have ha1 : allInfNo t1 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hy1, Bool.and_false]
    simp [hy1, ha1]
  · -- DEAD, WAIT
    simp only [hc1, hc2, beq_self_eq_true, bne_self_eq_false] at h1 h2
    have hy1 : allInfYes t1 = false := h1.2.2.1.symm
    have ha1 : allInfNo t1 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hy1, Bool.and_false]
    simp [hy1, ha1]
  · -- DEAD, DEAD
    simp only [hc1, hc2, bne_self_eq_false] at h1 h2
    have hy1 : allInfYes t1 = false := h1.2.2.1.symm
    have ha1 : allInfNo t1 = false := by
      rw [allInfNo_eq_rootInfNo_and_allInfYes, hy1, Bool.and_false]
    simp [hy1, ha1]

#print axioms blocking_subset_never_infected
#print axioms deg_le_one_never_infected
#print axioms classify_exact
#print axioms edgePercolates_iff_states

end BootstrapTreeLeaf
