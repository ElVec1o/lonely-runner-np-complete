import Mathlib.Tactic
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelySpec
import LRSpectrumFull.LonelyNPPin

/-!
# The anchor as a member of the ladder family, and integer matrices on a torus

Everything here is elementary; no subtorus or linear-programming machinery is used.

**Part 1 (the anchor).**  For `a ≥ 4` the multiset `anchorM a` consists of the speeds `1, …, a-1`
together with `2a`, that is, the speeds `1, …, n-1` together with `n·s` for `n = a`, `s = 2`.
`kravitz_value n s = s / (n s + 1)` is the value attached to this family.  We restate the exact
value of the anchor from `LonelyNPPin.isML_anchor` in the multiset language of `LonelySpec`
(`IsMLM`), and show that adding any further speeds of absolute value between `1` and `a-1`
leaves the maximal loneliness `2/(2a+1)` unchanged.

**Part 2 (integer matrices).**  For an integer matrix `A` with `n` rows and a finite column index
type, `Lonelyk A δ` says that some point `u` of the real torus (a real vector, taken modulo `ℤ`
implicitly through `dist1`) keeps every row sum `∑ A i j * u j` at distance `≥ δ` from `ℤ`.  We
prove, for every integer matrix `C`, that loneliness of `A * C` gives loneliness of `A`, hence
`ML(A * C) ≤ ML(A)`.  Special cases: a single direction `w` (`ML_1(A w) ≤ ML_k(A)`), deleting a
column, and equality for `C` with an integer inverse.  The converse inequality is not claimed.
-/

open Finset LonelyNP LonelyNPPin LonelySpec

namespace LonelySpec2

/-! ### Part 1: the anchor in the multiset language -/

/-- The multiset `{1, …, a-1} + {2a}`: the ladder with the extra speed `n·s` for `n = a`, `s = 2`. -/
noncomputable def anchorM (a : ℕ) : Multiset ℤ := (Finset.Icc (1 : ℤ) ((a : ℤ) - 1)).val + {2 * (a : ℤ)}

/-- The value `s / (n s + 1)` attached to the ladder `{1, …, n-1}` with extra speed `n s`. -/
noncomputable def kravitz_value (n s : ℕ) : ℝ := (s : ℝ) / ((n : ℝ) * s + 1)

lemma kravitz_value_two (a : ℕ) : kravitz_value a 2 = 2 / (2 * (a : ℝ) + 1) := by
  unfold kravitz_value; push_cast; congr 1; ring

lemma absSet_anchorM (a : ℕ) (ha : 1 ≤ a) : absSet (anchorM a) = anchor a := by
  ext v
  simp only [absSet, anchorM, Multiset.toFinset_add, Finset.mem_image, Finset.mem_union,
    Multiset.mem_toFinset, Finset.mem_val, Finset.mem_Icc, Multiset.mem_singleton, mem_anchor]
  constructor
  · rintro ⟨s, hs | hs, rfl⟩
    · right; omega
    · left; omega
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨2 * (a : ℤ), Or.inr rfl, by omega⟩
    · exact ⟨(v : ℤ), Or.inl ⟨by omega, by omega⟩, by simp⟩

/-- The exact value of the anchor, as the `s = 2` member of the family `s / (n s + 1)`, `n = a`. -/
theorem isMLM_anchorM (a : ℕ) (ha : 4 ≤ a) : IsMLM (anchorM a) (kravitz_value a 2) := by
  rw [kravitz_value_two, isMLM_iff_isML, absSet_anchorM a (by omega)]
  exact isML_anchor a ha

/-- Adding any speeds of absolute value in `[1, a-1]` to the anchor keeps its maximal loneliness. -/
theorem isMLM_anchorM_extra (a : ℕ) (ha : 4 ≤ a) (e : Multiset ℤ)
    (he : ∀ x ∈ e, 1 ≤ |x| ∧ |x| ≤ (a : ℤ) - 1) :
    IsMLM (anchorM a + e) (kravitz_value a 2) := by
  rw [isMLM_congr (m := anchorM a + e) (m' := anchorM a)
    (fun s hs => Or.inl (Multiset.mem_add.2 (Or.inl hs))) ?_ (kravitz_value a 2)]
  · exact isMLM_anchorM a ha
  · intro s hs
    rcases Multiset.mem_add.1 hs with h | h
    · exact Or.inl h
    · obtain ⟨h1, h2⟩ := he s h
      have hmem : ∀ x : ℤ, 1 ≤ x → x ≤ (a : ℤ) - 1 → x ∈ anchorM a := fun x hx1 hx2 =>
        Multiset.mem_add.2 (Or.inl (by simp only [Finset.mem_val, Finset.mem_Icc]; exact ⟨hx1, hx2⟩))
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0] at h1 h2
        exact Or.inl (hmem s h1 h2)
      · rw [abs_of_nonpos hs0] at h1 h2
        exact Or.inr (hmem (-s) h1 h2)

/-- The same statement for finsets of positive speeds. -/
theorem isML_anchor_extra (a : ℕ) (ha : 4 ≤ a) (E : Finset ℕ) (hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ a - 1) :
    IsML (anchor a ∪ E) (2 / (2 * (a : ℝ) + 1)) := by
  have : anchor a ∪ E = anchor a := by
    apply Finset.union_eq_left.2
    intro x hx; exact mem_anchor.2 (Or.inr (hE x hx))
  rw [this]; exact isML_anchor a ha

/-! ### Part 2: integer matrices on a torus -/

/-- The row sums `∑ j, A i j * u j` of the integer matrix `A` at the point `u`. -/
def dotk {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℤ) (u : κ → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (A i j : ℝ) * u j

/-- Some point keeps every row sum at distance `≥ δ` from the integers. -/
def Lonelyk {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℤ) (δ : ℝ) : Prop :=
  ∃ u : κ → ℝ, ∀ i, δ ≤ dist1 (dotk A u i)

/-- `M` is the largest `δ` for which `A` is `δ`-lonely. -/
def IsMLk {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℤ) (M : ℝ) : Prop :=
  Lonelyk A M ∧ ∀ δ : ℝ, M < δ → ¬ Lonelyk A δ

lemma dotk_mul {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] (A : Matrix (Fin n) κ ℤ)
    (C : Matrix κ κ' ℤ) (u' : κ' → ℝ) (i : Fin n) :
    dotk (A * C) u' i = dotk A (fun j => ∑ l, (C j l : ℝ) * u' l) i := by
  unfold dotk
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- Loneliness of `A * C` gives loneliness of `A`, for every integer matrix `C`. -/
theorem lonelyk_of_mul {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] (A : Matrix (Fin n) κ ℤ)
    (C : Matrix κ κ' ℤ) {δ : ℝ} (h : Lonelyk (A * C) δ) : Lonelyk A δ := by
  obtain ⟨u', hu⟩ := h
  exact ⟨fun j => ∑ l, (C j l : ℝ) * u' l, fun i => by rw [← dotk_mul]; exact hu i⟩

/-- `ML(A * C) ≤ ML(A)` for every integer matrix `C`. -/
theorem isMLk_mul_le {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] (A : Matrix (Fin n) κ ℤ)
    (C : Matrix κ κ' ℤ) {M' M : ℝ} (h' : IsMLk (A * C) M') (h : IsMLk A M) : M' ≤ M := by
  by_contra hlt
  push Not at hlt
  exact h.2 M' hlt (lonelyk_of_mul A C h'.1)

/-- The speeds of `A` along an integer direction `w`. -/
def lineSpd {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℤ) (w : κ → ℤ) (i : Fin n) : ℤ :=
  ∑ j, A i j * w j

/-- One direction: `ML_1(A w) ≤ ML_k(A)`, with no primitivity assumption on `w`. -/
theorem ml_line_le_k {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℤ) (w : κ → ℤ)
    {M1 M2 : ℝ} (h1 : IsMLM (Finset.univ.val.map (lineSpd A w)) M1) (h2 : IsMLk A M2) :
    M1 ≤ M2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := h1.1
  apply h2.2 M1 hlt
  refine ⟨fun j => t * w j, fun i => ?_⟩
  have := ht (lineSpd A w i) (Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
  have e : dotk A (fun j => t * w j) i = t * ((lineSpd A w i : ℤ) : ℝ) := by
    unfold dotk lineSpd; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]; exact this

/-- Restricting to the columns `f l` (for instance deleting a column): `A * C = A.submatrix id f`
for the 0/1 selection matrix `C`. -/
theorem lonelyk_of_submatrix {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (A : Matrix (Fin n) κ ℤ) (f : κ' → κ) {δ : ℝ} (h : Lonelyk (A.submatrix id f) δ) :
    Lonelyk A δ := by
  have e : A.submatrix id f = A * Matrix.of (fun j l => if j = f l then (1 : ℤ) else 0) := by
    ext i l
    simp [Matrix.mul_apply]
  rw [e] at h
  exact lonelyk_of_mul _ _ h

/-- Column deletion: `ML(A with column c removed) ≤ ML(A)`. -/
theorem isMLk_submatrix_le {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (A : Matrix (Fin n) κ ℤ) (f : κ' → κ) {M' M : ℝ} (h' : IsMLk (A.submatrix id f) M')
    (h : IsMLk A M) : M' ≤ M := by
  by_contra hlt
  push Not at hlt
  exact h.2 M' hlt (lonelyk_of_submatrix A f h'.1)

/-- `C` with an integer right inverse `D`: `A * C` and `A` are `δ`-lonely for the same `δ`. -/
theorem lonelyk_mul_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin n) κ ℤ) (C D : Matrix κ κ ℤ) (hCD : C * D = 1) (δ : ℝ) :
    Lonelyk (A * C) δ ↔ Lonelyk A δ := by
  refine ⟨lonelyk_of_mul A C, ?_⟩
  rintro ⟨u, hu⟩
  refine ⟨fun l => ∑ m, (D l m : ℝ) * u m, fun i => ?_⟩
  rw [dotk_mul]
  have key : ∀ j, ∑ l, (C j l : ℝ) * ∑ m, (D l m : ℝ) * u m = u j := by
    intro j
    have h1 : ∀ m, ∑ l, (C j l : ℝ) * (D l m : ℝ) = if j = m then 1 else 0 := by
      intro m
      have := congrArg (fun M : Matrix κ κ ℤ => (M j m : ℝ)) hCD
      simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at this
      rw [this]; split_ifs <;> simp
    calc ∑ l, (C j l : ℝ) * ∑ m, (D l m : ℝ) * u m
        = ∑ m, (∑ l, (C j l : ℝ) * (D l m : ℝ)) * u m := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      _ = u j := by simp [h1]
  have : (fun j => ∑ l, (C j l : ℝ) * ∑ m, (D l m : ℝ) * u m) = u := funext key
  rw [this]; exact hu i

/-- Equal maximal loneliness under an integer change of columns with integer inverse. -/
theorem isMLk_mul_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin n) κ ℤ) (C D : Matrix κ κ ℤ) (hCD : C * D = 1) (M : ℝ) :
    IsMLk (A * C) M ↔ IsMLk A M := by
  unfold IsMLk
  simp only [lonelyk_mul_iff A C D hCD]

/-- `Lonely2` of `LonelySpec` is `Lonelyk` for the two-column matrix. -/
theorem lonely2_iff_lonelyk {n : ℕ} (A : Fin n → ℤ × ℤ) (δ : ℝ) :
    Lonely2 A δ ↔
      Lonelyk (Matrix.of fun i (j : Fin 2) => if j = 0 then (A i).1 else (A i).2) δ := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨![x, y], fun i => ?_⟩
    have := h i
    simpa [dotk, Fin.sum_univ_two] using this
  · rintro ⟨u, h⟩
    refine ⟨u 0, u 1, fun i => ?_⟩
    have := h i
    simpa [dotk, Fin.sum_univ_two] using this

#print axioms isMLM_anchorM
#print axioms isMLM_anchorM_extra
#print axioms isML_anchor_extra
#print axioms lonelyk_of_mul
#print axioms isMLk_mul_le
#print axioms ml_line_le_k
#print axioms isMLk_submatrix_le
#print axioms isMLk_mul_iff
#print axioms lonely2_iff_lonelyk

end LonelySpec2
