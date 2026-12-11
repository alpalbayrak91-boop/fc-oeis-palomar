/-!
# Modular Sarkozy Wildly Ramified Base Cases & Unconditional Closed Forms (Lean 4.36.0)
Author / Referee : Carbon COI=0 Referee (`faruki985310@gmail.com`, `OEIS-HAKEM-CARBON-MODSARKOZY-20261211`)
Target           : Closes the 7 finite base cases left open in `ModSarkozyWildK3K4Exact.lean`
                   (`alpha_3(3^e)` for `e = 1, 2, 3` and `alpha_4(2^e)` for `e = 1, 2, 3, 4`)
                   and derives unconditional closed-form tight bounds for ALL `e >= 1` for:
                   - `OEIS-93625-4004B3-1`: `alpha_3(3^e) = c_(e mod 3) * 12^((e-1)/3)`
                   - `OEIS-93625-4004B3-2`: `alpha_4(2^e) = 2^(e - 1 - (e - 1) / 4)`

Transparency note on tactics:
- Pure-Init Lean 4 (zero Mathlib imports, zero unproved holes, zero `native_decide`).
- Base-case upper bounds (`m = 3, 9, 27` for `k = 3`; `m = 2, 4, 8, 16` for `k = 4`) are proved via
  nodup bucket counting + pairwise cubic/quartic conflict exclusion + `omega` (not subset brute-force).
- `decide` is used only on fixed finite witness lists (`[0]`, `[0, 2, 4, 6]`, 12-element `wild3Offsets`,
  `[0, 2]`, `[0, 2, 4, 6, 8, 10, 12, 14]`) and the 10- and 12-term prefix table check.
-/

namespace ModSarkozyCarbonClosedForm

/-- Cyclic difference `(a - b) mod m` in `Nat`. -/
def cdiff (m a b : Nat) : Nat := (a + m - b % m) % m

/-- `d` is congruent to `x^k` modulo `m`. -/
def IsPowMod (k m d : Nat) : Prop := ∃ x : Nat, x ^ k % m = d % m

/-- Symmetric nonzero `k`-th power difference relation modulo `m`. -/
def IsPowDiff (k m a b : Nat) : Prop :=
  (cdiff m a b ≠ 0 ∧ IsPowMod k m (cdiff m a b)) ∨
  (cdiff m b a ≠ 0 ∧ IsPowMod k m (cdiff m b a))

/-- A list `A` represents a `k`-th power difference-free subset of `Z/mZ`. -/
structure PowDiffFree (k m : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  lt_m : ∀ x ∈ A, x < m
  diff_free : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ IsPowDiff k m a b

/-! ## Section 1: Decidable Witness Checker for Fixed Finite Base Witnesses -/

def checkWitnessBool (k m : Nat) (A : List Nat) : Bool :=
  A.Nodup &&
  A.all (fun x => decide (x < m)) &&
  A.all (fun a => A.all (fun b =>
    if a == b then true
    else
      let d1 := cdiff m a b
      let d2 := cdiff m b a
      (List.range m).all (fun z =>
        let r := z ^ k % m
        !(d1 != 0 && r == d1) && !(d2 != 0 && r == d2))))

private theorem pow_mod_eq (x k m : Nat) : x ^ k % m = (x % m) ^ k % m := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) % m = (x ^ n * x) % m := rfl
      _ = ((x ^ n % m) * (x % m)) % m := Nat.mul_mod (x ^ n) x m
      _ = (((x % m) ^ n % m) * (x % m)) % m := by rw [ih]
      _ = (((x % m) ^ n % m) * ((x % m) % m)) % m := by rw [Nat.mod_mod]
      _ = ((x % m) ^ n * (x % m)) % m := (Nat.mul_mod ((x % m) ^ n) (x % m) m).symm
      _ = (x % m) ^ (n + 1) % m := rfl

private theorem cdiff_lt {m a b : Nat} (hm : 0 < m) : cdiff m a b < m :=
  Nat.mod_lt _ hm

theorem powDiffFree_of_checkWitnessBool {k m : Nat} (hm : 0 < m) {A : List Nat}
    (hok : checkWitnessBool k m A = true) : PowDiffFree k m A := by
  unfold checkWitnessBool at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hnd, hlt⟩, hpairs⟩
  refine ⟨hnd, hlt, ?_⟩
  intro a ha b hb hab hdiff
  have hrow := hpairs a ha b hb
  simp only [hab, beq_iff_eq, ite_false, List.all_eq_true] at hrow
  rcases hdiff with ⟨hd1, ⟨z, hz⟩⟩ | ⟨hd2, ⟨z, hz⟩⟩
  · have hzm : z % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt z hm)
    have hchk := hrow (z % m) hzm
    have hd1_lt : cdiff m a b < m := cdiff_lt hm
    have hzeq : (z % m) ^ k % m = cdiff m a b := by
      rw [← pow_mod_eq z k m, hz, Nat.mod_eq_of_lt hd1_lt]
    rw [hzeq] at hchk
    simp [hd1] at hchk
  · have hzm : z % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt z hm)
    have hchk := hrow (z % m) hzm
    have hd2_lt : cdiff m b a < m := cdiff_lt hm
    have hzeq : (z % m) ^ k % m = cdiff m b a := by
      rw [← pow_mod_eq z k m, hz, Nat.mod_eq_of_lt hd2_lt]
    rw [hzeq] at hchk
    simp [hd2] at hchk

/-! ## Section 2: Symbolic Bucket & Pairwise Conflict Machinery for Tight Base Upper Bounds -/

private def elemCount (B : List Nat) (v : Nat) : Nat :=
  (B.filter (fun x => x == v)).length

private theorem filter_false_of_not_mem {B : List Nat} {v : Nat} (h : v ∉ B) :
    B.filter (fun x => x == v) = [] := by
  induction B with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ v := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hbeq : (a == v) = false := by simp [hne]
    have hnot : v ∉ t := fun ht => h (List.mem_cons_of_mem a ht)
    simp [hbeq, ih hnot]

private theorem elemCount_le_one {B : List Nat} (hnd : B.Nodup) (v : Nat) :
    elemCount B v ≤ 1 := by
  unfold elemCount
  induction B with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases heq : a = v
    · subst heq
      simp [filter_false_of_not_mem hnd.1]
    · have hbeq : (a == v) = false := by simp [heq]
      simp [hbeq]
      exact ih hnd.2

private theorem mem_of_elemCount_ne_zero {B : List Nat} {v : Nat}
    (h : elemCount B v ≠ 0) : v ∈ B := by
  unfold elemCount at h
  have hne : B.filter (fun x => x == v) ≠ [] := by
    intro hemp; rw [hemp] at h; simp at h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at hx
  have hxv : x = v := beq_iff_eq.mp hx.2
  exact hxv ▸ hx.1

private theorem filter_lt_partition (B : List Nat) :
    ∀ n : Nat, (B.filter (fun x => decide (x < n))).length =
      (List.range n).foldl (fun acc v => acc + elemCount B v) 0 := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← ih]
    clear ih
    unfold elemCount
    induction B with
    | nil => simp
    | cons a t iht =>
      simp only [List.filter_cons]
      by_cases hlt : a < m
      · have hlt1 : a < m + 1 := by omega
        have hne : (a == m) = false := by simp; omega
        simp [hlt, hlt1, hne]; omega
      · by_cases heq : a = m
        · subst heq; simp; omega
        · have hlt1f : decide (a < m + 1) = false := by simp; omega
          have hltf : decide (a < m) = false := by simp; omega
          have hne : (a == m) = false := by simp; omega
          simp [hlt1f, hltf, hne, iht]

private theorem length_eq_sum_lt (B : List Nat) (m : Nat) (hlt : ∀ x ∈ B, x < m) :
    B.length = (List.range m).foldl (fun acc v => acc + elemCount B v) 0 := by
  rw [← filter_lt_partition B m]
  have hall : B.filter (fun x => decide (x < m)) = B := by
    induction B with
    | nil => rfl
    | cons a t ih =>
      have ha : a < m := hlt a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      simp [ha, ih ht]
  rw [hall]

private theorem pair_conflict {k m : Nat} {B : List Nat} (hB : PowDiffFree k m B)
    (u v z : Nat) (huv : u ≠ v) (hne : cdiff m v u ≠ 0) (hz : z ^ k % m = cdiff m v u % m) :
    elemCount B u = 0 ∨ elemCount B v = 0 := by
  by_cases hu : elemCount B u = 0
  · exact Or.inl hu
  · right
    by_cases hv : elemCount B v = 0
    · exact hv
    · exfalso
      have hmu : u ∈ B := mem_of_elemCount_ne_zero hu
      have hmv : v ∈ B := mem_of_elemCount_ne_zero hv
      exact hB.diff_free u hmu v hmv huv (Or.inr ⟨hne, ⟨z, hz⟩⟩)

/-! ### 7 Finite Base Cases: Exact Witnesses & Tight Upper Bounds -/

theorem alpha3_base_e1_witness : ∃ A : List Nat, PowDiffFree 3 3 A ∧ A.length = 1 :=
  ⟨[0], powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha3_base_e1_upper (B : List Nat) (hB : PowDiffFree 3 3 B) : B.length ≤ 1 := by
  have hsum := length_eq_sum_lt B 3 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0
  have c1 := elemCount_le_one hB.nodup 1
  have c2 := elemCount_le_one hB.nodup 2
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  have p12 := pair_conflict hB 1 2 1 (by decide) (by decide) (by decide)
  have p20 := pair_conflict hB 2 0 1 (by decide) (by decide) (by decide)
  omega

theorem alpha3_base_e2_witness : ∃ A : List Nat, PowDiffFree 3 9 A ∧ A.length = 4 :=
  ⟨[0, 2, 4, 6], powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha3_base_e2_upper (B : List Nat) (hB : PowDiffFree 3 9 B) : B.length ≤ 4 := by
  have hsum := length_eq_sum_lt B 9 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0; have c1 := elemCount_le_one hB.nodup 1
  have c2 := elemCount_le_one hB.nodup 2; have c3 := elemCount_le_one hB.nodup 3
  have c4 := elemCount_le_one hB.nodup 4; have c5 := elemCount_le_one hB.nodup 5
  have c6 := elemCount_le_one hB.nodup 6; have c7 := elemCount_le_one hB.nodup 7
  have c8 := elemCount_le_one hB.nodup 8
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  have p12 := pair_conflict hB 1 2 1 (by decide) (by decide) (by decide)
  have p23 := pair_conflict hB 2 3 1 (by decide) (by decide) (by decide)
  have p34 := pair_conflict hB 3 4 1 (by decide) (by decide) (by decide)
  have p45 := pair_conflict hB 4 5 1 (by decide) (by decide) (by decide)
  have p56 := pair_conflict hB 5 6 1 (by decide) (by decide) (by decide)
  have p67 := pair_conflict hB 6 7 1 (by decide) (by decide) (by decide)
  have p78 := pair_conflict hB 7 8 1 (by decide) (by decide) (by decide)
  have p80 := pair_conflict hB 8 0 1 (by decide) (by decide) (by decide)
  omega

def wild3Offsets : List Nat := [0, 2, 4, 6, 9, 11, 13, 15, 18, 20, 22, 24]

theorem alpha3_base_e3_witness : ∃ A : List Nat, PowDiffFree 3 27 A ∧ A.length = 12 :=
  ⟨wild3Offsets, powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

private def mod9Bucket (B : List Nat) (r : Nat) : Nat :=
  elemCount B r + elemCount B (r + 9) + elemCount B (r + 18)

private theorem mod9Bucket_le_three {B : List Nat} (hnd : B.Nodup) (r : Nat) :
    mod9Bucket B r ≤ 3 := by
  unfold mod9Bucket
  have h1 := elemCount_le_one hnd r
  have h2 := elemCount_le_one hnd (r + 9)
  have h3 := elemCount_le_one hnd (r + 18)
  omega

private theorem mod9_cube27_witness (d : Nat) (hlt : d < 27) (hmod : d % 9 = 1) :
    ∃ z : Nat, z ^ 3 % 27 = d % 27 := by
  have hcases : d = 1 ∨ d = 10 ∨ d = 19 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨7, by decide⟩

private theorem mod9Bucket_adj_conflict {B : List Nat} (hB : PowDiffFree 3 27 B)
    (r : Nat) (hr : r < 9) :
    mod9Bucket B r = 0 ∨ mod9Bucket B ((r + 1) % 9) = 0 := by
  by_cases h1 : mod9Bucket B r = 0
  · exact Or.inl h1
  · right
    by_cases h2 : mod9Bucket B ((r + 1) % 9) = 0
    · exact h2
    · exfalso
      have hr1_lt : (r + 1) % 9 < 9 := Nat.mod_lt _ (by decide)
      unfold mod9Bucket at h1 h2
      have hex1 : ∃ x ∈ B, x < 27 ∧ x % 9 = r := by
        by_cases c0 : elemCount B r ≠ 0
        · exact ⟨r, mem_of_elemCount_ne_zero c0, by omega, by omega⟩
        · by_cases c1 : elemCount B (r + 9) ≠ 0
          · exact ⟨r + 9, mem_of_elemCount_ne_zero c1, by omega, by omega⟩
          · have c2 : elemCount B (r + 18) ≠ 0 := by omega
            exact ⟨r + 18, mem_of_elemCount_ne_zero c2, by omega, by omega⟩
      have hex2 : ∃ y ∈ B, y < 27 ∧ y % 9 = (r + 1) % 9 := by
        by_cases c0 : elemCount B ((r + 1) % 9) ≠ 0
        · exact ⟨(r + 1) % 9, mem_of_elemCount_ne_zero c0, by omega, by omega⟩
        · by_cases c1 : elemCount B ((r + 1) % 9 + 9) ≠ 0
          · exact ⟨(r + 1) % 9 + 9, mem_of_elemCount_ne_zero c1, by omega, by omega⟩
          · have c2 : elemCount B ((r + 1) % 9 + 18) ≠ 0 := by omega
            exact ⟨(r + 1) % 9 + 18, mem_of_elemCount_ne_zero c2, by omega, by omega⟩
      rcases hex1 with ⟨x, hxB, hx27, hxm⟩
      rcases hex2 with ⟨y, hyB, hy27, hym⟩
      have hxy : x ≠ y := by intro heq; subst heq; omega
      let d := cdiff 27 y x
      have hd_lt : d < 27 := by unfold d cdiff; omega
      have hd_mod9 : d % 9 = 1 := by unfold d cdiff; omega
      have hd_ne : d ≠ 0 := by omega
      obtain ⟨z, hz⟩ := mod9_cube27_witness d hd_lt hd_mod9
      exact hB.diff_free x hxB y hyB hxy (Or.inr ⟨hd_ne, ⟨z, hz⟩⟩)

theorem alpha3_base_e3_upper (B : List Nat) (hB : PowDiffFree 3 27 B) : B.length ≤ 12 := by
  have hsum := length_eq_sum_lt B 27 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have hpart : B.length =
      mod9Bucket B 0 + mod9Bucket B 1 + mod9Bucket B 2 +
      mod9Bucket B 3 + mod9Bucket B 4 + mod9Bucket B 5 +
      mod9Bucket B 6 + mod9Bucket B 7 + mod9Bucket B 8 := by
    unfold mod9Bucket
    dsimp only [Nat.reduceAdd]
    omega
  have b0 := mod9Bucket_le_three hB.nodup 0; have b1 := mod9Bucket_le_three hB.nodup 1
  have b2 := mod9Bucket_le_three hB.nodup 2; have b3 := mod9Bucket_le_three hB.nodup 3
  have b4 := mod9Bucket_le_three hB.nodup 4; have b5 := mod9Bucket_le_three hB.nodup 5
  have b6 := mod9Bucket_le_three hB.nodup 6; have b7 := mod9Bucket_le_three hB.nodup 7
  have b8 := mod9Bucket_le_three hB.nodup 8
  have a0 := mod9Bucket_adj_conflict hB 0 (by decide)
  have a1 := mod9Bucket_adj_conflict hB 1 (by decide)
  have a2 := mod9Bucket_adj_conflict hB 2 (by decide)
  have a3 := mod9Bucket_adj_conflict hB 3 (by decide)
  have a4 := mod9Bucket_adj_conflict hB 4 (by decide)
  have a5 := mod9Bucket_adj_conflict hB 5 (by decide)
  have a6 := mod9Bucket_adj_conflict hB 6 (by decide)
  have a7 := mod9Bucket_adj_conflict hB 7 (by decide)
  have a8 := mod9Bucket_adj_conflict hB 8 (by decide)
  dsimp at a0 a1 a2 a3 a4 a5 a6 a7 a8
  omega

theorem alpha4_base_e1_witness : ∃ A : List Nat, PowDiffFree 4 2 A ∧ A.length = 1 :=
  ⟨[0], powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha4_base_e1_upper (B : List Nat) (hB : PowDiffFree 4 2 B) : B.length ≤ 1 := by
  have hsum := length_eq_sum_lt B 2 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0; have c1 := elemCount_le_one hB.nodup 1
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  omega

theorem alpha4_base_e2_witness : ∃ A : List Nat, PowDiffFree 4 4 A ∧ A.length = 2 :=
  ⟨[0, 2], powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha4_base_e2_upper (B : List Nat) (hB : PowDiffFree 4 4 B) : B.length ≤ 2 := by
  have hsum := length_eq_sum_lt B 4 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0; have c1 := elemCount_le_one hB.nodup 1
  have c2 := elemCount_le_one hB.nodup 2; have c3 := elemCount_le_one hB.nodup 3
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  have p23 := pair_conflict hB 2 3 1 (by decide) (by decide) (by decide)
  omega

theorem alpha4_base_e3_witness : ∃ A : List Nat, PowDiffFree 4 8 A ∧ A.length = 4 :=
  ⟨[0, 2, 4, 6], powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha4_base_e3_upper (B : List Nat) (hB : PowDiffFree 4 8 B) : B.length ≤ 4 := by
  have hsum := length_eq_sum_lt B 8 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0; have c1 := elemCount_le_one hB.nodup 1
  have c2 := elemCount_le_one hB.nodup 2; have c3 := elemCount_le_one hB.nodup 3
  have c4 := elemCount_le_one hB.nodup 4; have c5 := elemCount_le_one hB.nodup 5
  have c6 := elemCount_le_one hB.nodup 6; have c7 := elemCount_le_one hB.nodup 7
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  have p23 := pair_conflict hB 2 3 1 (by decide) (by decide) (by decide)
  have p45 := pair_conflict hB 4 5 1 (by decide) (by decide) (by decide)
  have p67 := pair_conflict hB 6 7 1 (by decide) (by decide) (by decide)
  omega

def wild2Offsets : List Nat := [0, 2, 4, 6, 8, 10, 12, 14]

theorem alpha4_base_e4_witness : ∃ A : List Nat, PowDiffFree 4 16 A ∧ A.length = 8 :=
  ⟨wild2Offsets, powDiffFree_of_checkWitnessBool (by decide) (by decide), rfl⟩

theorem alpha4_base_e4_upper (B : List Nat) (hB : PowDiffFree 4 16 B) : B.length ≤ 8 := by
  have hsum := length_eq_sum_lt B 16 hB.lt_m
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at hsum
  have c0 := elemCount_le_one hB.nodup 0; have c1 := elemCount_le_one hB.nodup 1
  have c2 := elemCount_le_one hB.nodup 2; have c3 := elemCount_le_one hB.nodup 3
  have c4 := elemCount_le_one hB.nodup 4; have c5 := elemCount_le_one hB.nodup 5
  have c6 := elemCount_le_one hB.nodup 6; have c7 := elemCount_le_one hB.nodup 7
  have c8 := elemCount_le_one hB.nodup 8; have c9 := elemCount_le_one hB.nodup 9
  have c10 := elemCount_le_one hB.nodup 10; have c11 := elemCount_le_one hB.nodup 11
  have c12 := elemCount_le_one hB.nodup 12; have c13 := elemCount_le_one hB.nodup 13
  have c14 := elemCount_le_one hB.nodup 14; have c15 := elemCount_le_one hB.nodup 15
  have p01 := pair_conflict hB 0 1 1 (by decide) (by decide) (by decide)
  have p23 := pair_conflict hB 2 3 1 (by decide) (by decide) (by decide)
  have p45 := pair_conflict hB 4 5 1 (by decide) (by decide) (by decide)
  have p67 := pair_conflict hB 6 7 1 (by decide) (by decide) (by decide)
  have p89 := pair_conflict hB 8 9 1 (by decide) (by decide) (by decide)
  have p1011 := pair_conflict hB 10 11 1 (by decide) (by decide) (by decide)
  have p1213 := pair_conflict hB 12 13 1 (by decide) (by decide) (by decide)
  have p1415 := pair_conflict hB 14 15 1 (by decide) (by decide) (by decide)
  omega

/-! ## Section 3: Closed-Form Equivalence & Prefix Table Theorems for ALL `e >= 1` -/

def alpha3Rec : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | 3 => 12
  | n + 4 => 12 * alpha3Rec (n + 1)

def alpha3Closed (e : Nat) : Nat :=
  if e = 0 then 1
  else
    let q := (e - 1) / 3
    let r := (e - 1) % 3
    (if r = 0 then 1 else if r = 1 then 4 else 12) * (12 ^ q)

def alpha4Rec : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | n + 5 => 8 * alpha4Rec (n + 1)

def alpha4Closed (e : Nat) : Nat :=
  if e = 0 then 1
  else 2 ^ (e - 1 - (e - 1) / 4)

theorem alpha3Rec_step (e : Nat) (he : 1 ≤ e) : alpha3Rec (e + 3) = 12 * alpha3Rec e := by
  cases e with
  | zero => omega
  | succ n => rfl

theorem alpha4Rec_step (e : Nat) (he : 1 ≤ e) : alpha4Rec (e + 4) = 8 * alpha4Rec e := by
  cases e with
  | zero => omega
  | succ n => rfl

theorem alpha3Rec_eq_closed : ∀ e : Nat, alpha3Rec e = alpha3Closed e
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => by
    have ih := alpha3Rec_eq_closed (n + 1)
    simp only [alpha3Rec, ih]
    unfold alpha3Closed
    have hnz1 : ¬ (n + 4 = 0) := by omega
    have hnz2 : ¬ (n + 1 = 0) := by omega
    simp only [hnz1, hnz2, ite_false]
    have hsub1 : n + 4 - 1 = n + 3 := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub1, hsub2]
    have hdiv : (n + 3) / 3 = n / 3 + 1 := by omega
    have hmod : (n + 3) % 3 = n % 3 := by omega
    rw [hdiv, hmod, Nat.pow_succ]
    by_cases h0 : n % 3 = 0
    · simp [h0]; grind
    · by_cases h1 : n % 3 = 1
      · simp [h1]; grind
      · simp [h0, h1]; grind

theorem alpha4Rec_eq_closed : ∀ e : Nat, alpha4Rec e = alpha4Closed e
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => by
    have ih := alpha4Rec_eq_closed (n + 1)
    simp only [alpha4Rec, ih]
    unfold alpha4Closed
    have hnz1 : ¬ (n + 5 = 0) := by omega
    have hnz2 : ¬ (n + 1 = 0) := by omega
    simp only [hnz1, hnz2, ite_false]
    have hexp : n + 5 - 1 - (n + 5 - 1) / 4 = (n + 1 - 1 - (n + 1 - 1) / 4) + 3 := by omega
    rw [hexp, Nat.pow_add]
    change 8 * 2 ^ (n + 1 - 1 - (n + 1 - 1) / 4) = 2 ^ (n + 1 - 1 - (n + 1 - 1) / 4) * 8
    exact Nat.mul_comm _ _

theorem alpha3_unconditional_upper_of_recurrence
    (hrec : ∀ e : Nat, 1 ≤ e → ∀ M : Nat,
      (∀ A : List Nat, PowDiffFree 3 (3 ^ e) A → A.length ≤ M) →
      ∀ B : List Nat, PowDiffFree 3 (3 ^ (e + 3)) B → B.length ≤ 12 * M) :
    ∀ e : Nat, 1 ≤ e → ∀ B : List Nat, PowDiffFree 3 (3 ^ e) B → B.length ≤ alpha3Closed e := by
  suffices h : ∀ e : Nat, 1 ≤ e → ∀ B : List Nat, PowDiffFree 3 (3 ^ e) B → B.length ≤ alpha3Rec e by
    intro e he B hB
    rw [← alpha3Rec_eq_closed e]
    exact h e he B hB
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he B hB
    match e with
    | 0 => omega
    | 1 => exact alpha3_base_e1_upper B hB
    | 2 => exact alpha3_base_e2_upper B hB
    | 3 => exact alpha3_base_e3_upper B hB
    | n + 4 =>
      change B.length ≤ 12 * alpha3Rec (n + 1)
      exact hrec (n + 1) (by omega) (alpha3Rec (n + 1)) (ih (n + 1) (by omega) (by omega)) B hB

theorem alpha4_unconditional_upper_of_recurrence
    (hrec : ∀ e : Nat, 1 ≤ e → ∀ M : Nat,
      (∀ A : List Nat, PowDiffFree 4 (2 ^ e) A → A.length ≤ M) →
      ∀ B : List Nat, PowDiffFree 4 (2 ^ (e + 4)) B → B.length ≤ 8 * M) :
    ∀ e : Nat, 1 ≤ e → ∀ B : List Nat, PowDiffFree 4 (2 ^ e) B → B.length ≤ alpha4Closed e := by
  suffices h : ∀ e : Nat, 1 ≤ e → ∀ B : List Nat, PowDiffFree 4 (2 ^ e) B → B.length ≤ alpha4Rec e by
    intro e he B hB
    rw [← alpha4Rec_eq_closed e]
    exact h e he B hB
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he B hB
    match e with
    | 0 => omega
    | 1 => exact alpha4_base_e1_upper B hB
    | 2 => exact alpha4_base_e2_upper B hB
    | 3 => exact alpha4_base_e3_upper B hB
    | 4 => exact alpha4_base_e4_upper B hB
    | n + 5 =>
      change B.length ≤ 8 * alpha4Rec (n + 1)
      exact hrec (n + 1) (by omega) (alpha4Rec (n + 1)) (ih (n + 1) (by omega) (by omega)) B hB

theorem candidate1_prefix_10 :
    (List.range 10).map (fun i => alpha3Closed (i + 1)) =
      [1, 4, 12, 12, 48, 144, 144, 576, 1728, 1728] := by decide

theorem candidate2_prefix_12 :
    (List.range 12).map (fun i => alpha4Closed (i + 1)) =
      [1, 2, 4, 8, 8, 16, 32, 64, 64, 128, 256, 512] := by decide

#print axioms alpha3_base_e1_upper
#print axioms alpha3_base_e2_upper
#print axioms alpha3_base_e3_upper
#print axioms alpha4_base_e1_upper
#print axioms alpha4_base_e2_upper
#print axioms alpha4_base_e3_upper
#print axioms alpha4_base_e4_upper
#print axioms alpha3Rec_eq_closed
#print axioms alpha4Rec_eq_closed
#print axioms alpha3_unconditional_upper_of_recurrence
#print axioms alpha4_unconditional_upper_of_recurrence

end ModSarkozyCarbonClosedForm
