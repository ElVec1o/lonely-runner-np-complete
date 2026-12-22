/-
# Library items for the PARTITION reduction (complexity layer, Stage 2 prerequisites)

Imports `CxCore` and `CxNP`.

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time*; the soundness statement
"every `PT` function is computable in polynomial time on a Turing machine" is NOT formalised (see
`CxCore.lean`).  Everything below is a statement about membership in `PT`.

Contents.
* `nlog`, `nclog`: counts over `powList`, equal to `Nat.log` and `Nat.clog` for bases `≥ 2`
  (`nlog_eq`, `nclog_eq`), with `PTime.nlog`, `PTime.nclog` and the bounds `nlog_le`, `nclog_le`.
* `zip_range_eq`: `(range n).zip l = (range n).map (fun j => (j, l.getD j 0))`.
* `dedupL`: keep-first deduplication as an index filter, with `dedupL_mem`, `dedupL_nodup`,
  `dedupL_toFinset` and `PTime.dedupL`.
-/
import LRSpectrumFull.CxCore
import LRSpectrumFull.CxNP

namespace LonelyCx

/-! ## 1. counting over `range` -/

theorem countP_range_of (Q : ℕ → Bool) (c : ℕ) :
    ∀ n : ℕ, c ≤ n → (∀ j, Q j = true ↔ j < c) → (List.range n).countP Q = c := by
  intro n
  induction n with
  | zero => intro h _; simp; omega
  | succ n ih =>
    intro hc hQ
    rw [List.range_succ, List.countP_append]
    by_cases hcn : c ≤ n
    · have h1 := ih hcn hQ
      have h2 : Q n = false := by
        by_contra h
        have := (hQ n).1 (by simpa using h)
        omega
      simp [h1, h2]
    · have hc' : c = n + 1 := by omega
      have h1 : (List.range n).countP Q = n := by
        rw [List.countP_eq_length.2]
        · simp
        · intro j hj
          have := List.mem_range.1 hj
          exact (hQ j).2 (by omega)
      have h2 : Q n = true := (hQ n).2 (by omega)
      simp [h1, h2, hc']

theorem len_filter_powList (g n : ℕ) (P : ℕ → Bool) :
    ((powList g n).filter P).length = (List.range (n + 1)).countP (fun j => P (g ^ j)) := by
  unfold powList
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
  rfl

/-! ## 2. `nlog`, `nclog` -/

/-- `⌊log_g Y⌋` as a count over the powers `g^0, …, g^(size Y)`. -/
def nlog (g Y : ℕ) : ℕ := ((powList g (Nat.size Y)).filter fun e => decide (e ≤ Y)).length - 1

/-- `⌈log_g Y⌉` as a count over the powers `g^0, …, g^(size Y)`. -/
def nclog (g Y : ℕ) : ℕ := ((powList g (Nat.size Y)).filter fun e => decide (e + 1 ≤ Y)).length

theorem pow_size_gt (g Y : ℕ) (hg : 2 ≤ g) : Y < g ^ Nat.size Y :=
  lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_left hg _)

theorem nlog_eq (g Y : ℕ) (hg : 2 ≤ g) : nlog g Y = Nat.log g Y := by
  unfold nlog
  rw [len_filter_powList]
  by_cases hY : Y = 0
  · subst hY
    have : (List.range (Nat.size 0 + 1)).countP (fun j => decide (g ^ j ≤ 0)) = 0 := by
      rw [List.countP_eq_zero]
      intro j _
      have : 0 < g ^ j := pow_pos (by omega) j
      simp; omega
    rw [this]; simp
  · have hlog : Nat.log g Y < Nat.size Y :=
      Nat.log_lt_of_lt_pow hY (pow_size_gt g Y hg)
    have := countP_range_of (fun j => decide (g ^ j ≤ Y)) (Nat.log g Y + 1) (Nat.size Y + 1)
      (by omega) (by
        intro j
        simp only [decide_eq_true_eq]
        rw [← Nat.le_log_iff_pow_le (by omega) hY]
        omega)
    rw [this]; simp

theorem nclog_eq (g Y : ℕ) (hg : 2 ≤ g) : nclog g Y = Nat.clog g Y := by
  unfold nclog
  rw [len_filter_powList]
  have hle : Nat.clog g Y ≤ Nat.size Y := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    exact (pow_size_gt g Y hg).le
  exact countP_range_of (fun j => decide (g ^ j + 1 ≤ Y)) (Nat.clog g Y) (Nat.size Y + 1)
    (by omega) (by
      intro j
      simp only [decide_eq_true_eq]
      rw [Nat.lt_clog_iff_pow_lt (by omega)]
      omega)

theorem nlog_le (g Y : ℕ) : nlog g Y ≤ Nat.size Y := by
  unfold nlog
  have := List.length_filter_le (fun e => decide (e ≤ Y)) (powList g (Nat.size Y))
  have h2 : (powList g (Nat.size Y)).length = Nat.size Y + 1 := by simp [powList]
  omega

theorem nclog_le (g Y : ℕ) : nclog g Y ≤ Nat.size Y + 1 := by
  unfold nclog
  have := List.length_filter_le (fun e => decide (e + 1 ≤ Y)) (powList g (Nat.size Y))
  have h2 : (powList g (Nat.size Y)).length = Nat.size Y + 1 := by simp [powList]
  omega

section PT
variable {α : Type} [Enc α]

theorem PTime.size_bdd {Y : α → ℕ} (hY : PTime Y) : PolyBdd psize fun a => Nat.size (Y a) :=
  PolyBdd.of_le_psize hY 0 (fun a => by show Nat.size (Y a) ≤ Nat.size (Y a) + 1 + 0; omega)

theorem PTime.nlog {g Y : α → ℕ} (hg : PTime g) (hY : PTime Y) :
    PTime fun a => nlog (g a) (Y a) := by
  have hp : PTime fun a => LonelyCx.powList (g a) (Nat.size (Y a)) :=
    PTime.powList hg (PTime.nat_size.comp' hY) (PTime.size_bdd hY)
  have hc : PTime fun z : α × ℕ => decide (z.2 ≤ Y z.1) :=
    PTime.snd'.ble' (hY.comp' PTime.fst')
  have h := (PTime.list_count hc).comp' (PTime.id'.pair' hp)
  exact (h.sub' (PTime.const' 1)).of_eq fun a => rfl

theorem PTime.nclog {g Y : α → ℕ} (hg : PTime g) (hY : PTime Y) :
    PTime fun a => nclog (g a) (Y a) := by
  have hp : PTime fun a => LonelyCx.powList (g a) (Nat.size (Y a)) :=
    PTime.powList hg (PTime.nat_size.comp' hY) (PTime.size_bdd hY)
  have hc : PTime fun z : α × ℕ => decide (z.2 + 1 ≤ Y z.1) :=
    (PTime.snd'.add' (PTime.const' 1)).ble' (hY.comp' PTime.fst')
  exact ((PTime.list_count hc).comp' (PTime.id'.pair' hp)).of_eq fun a => rfl

end PT

/-! ## 3. zip with `range` -/

theorem zip_range_eq (l : List ℕ) :
    (List.range l.length).zip l = (List.range l.length).map (fun j => (j, l.getD j 0)) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp at h1
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, h1]

theorem map_getD_range (l : List ℕ) :
    (List.range l.length).map (fun j => l.getD j 0) = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1]

/-! ## 4. `dedupL` -/

/-- Keep-first deduplication: keep the entry `(i, x)` of the enumeration when no earlier entry
`(j, y)`, `j < i`, has `y = x`. -/
def dedupL (l : List ℕ) : List ℕ :=
  (((List.range l.length).zip l).filter fun ix =>
    ((List.range l.length).zip l).all fun jy =>
      !(decide (jy.1 + 1 ≤ ix.1) && decide (jy.2 = ix.2))).map Prod.snd

theorem dedupL_eq (l : List ℕ) :
    dedupL l = ((List.range l.length).filter fun j =>
      decide (∀ i ∈ List.range l.length, ¬ (i < j ∧ l.getD i 0 = l.getD j 0))).map
        (fun j => l.getD j 0) := by
  unfold dedupL
  rw [zip_range_eq, List.filter_map, List.map_map]
  congr 2
  funext j
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq, Function.comp,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun i hi => ?_
  by_cases h : i < j <;> simp [h]

theorem dedupL_mem (l : List ℕ) (x : ℕ) : x ∈ dedupL l ↔ x ∈ l := by
  rw [dedupL_eq]
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 hj).1
    rw [List.mem_range] at this
    rw [List.getD_eq_getElem _ _ this]
    exact List.getElem_mem this
  · intro h
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.1 h
    have hex : ∃ j, ∃ h : j < l.length, l[j] = x := ⟨j, hj, hjx⟩
    classical
    let j0 := Nat.find (show ∃ j, j < l.length ∧ l.getD j 0 = x from
      ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjx]⟩)
    have hj0 : j0 < l.length ∧ l.getD j0 0 = x := Nat.find_spec
      (show ∃ j, j < l.length ∧ l.getD j 0 = x from
        ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjx]⟩)
    refine List.mem_map.2 ⟨j0, List.mem_filter.2 ⟨List.mem_range.2 hj0.1, ?_⟩, hj0.2⟩
    simp only [decide_eq_true_eq]
    rintro i hi ⟨hij, heq⟩
    have : i < l.length := by have := List.mem_range.1 hi; exact this
    exact Nat.find_min (show ∃ j, j < l.length ∧ l.getD j 0 = x from
        ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjx]⟩) hij ⟨this, by rw [heq]; exact hj0.2⟩

theorem dedupL_nodup (l : List ℕ) : (dedupL l).Nodup := by
  rw [dedupL_eq, List.Nodup, List.pairwise_map]
  have h1 : ((List.range l.length).filter fun j =>
      decide (∀ i ∈ List.range l.length, ¬ (i < j ∧ l.getD i 0 = l.getD j 0))).Pairwise (· < ·) :=
    List.Pairwise.sublist (List.filter_sublist) List.pairwise_lt_range
  refine List.Pairwise.imp_of_mem ?_ h1
  intro a b ha hb hab
  have := (List.mem_filter.1 hb).2
  simp only [decide_eq_true_eq] at this
  intro heq
  exact this a (List.mem_filter.1 ha).1 ⟨hab, heq⟩

theorem dedupL_toFinset (l : List ℕ) : (dedupL l).toFinset = l.toFinset := by
  ext x; simp [dedupL_mem]

section PT2
theorem PTime.dedupL : PTime dedupL := by
  have hE : PTime fun l : List ℕ => (List.range l.length).zip l := PTime.list_enum
  have hc0 : PTime fun z : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
      !(decide (z.2.1 + 1 ≤ z.1.2.1) && decide (z.2.2 = z.1.2.2)) :=
    ((((PTime.fst'.comp' PTime.snd').add' (PTime.const' 1)).ble'
      (PTime.fst'.comp' (PTime.snd'.comp' PTime.fst'))).and'
      ((PTime.snd'.comp' PTime.snd').beq' (PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')))).not'
  have hc : PTime fun y : List ℕ × (ℕ × ℕ) =>
      ((List.range y.1.length).zip y.1).all fun jy =>
        !(decide (jy.1 + 1 ≤ y.2.1) && decide (jy.2 = y.2.2)) :=
    PTime.all' hc0 (hE.comp' PTime.fst')
  have hf := PTime.list_filter hc
  exact ((PTime.list_map1 (PTime.snd' (α := ℕ) (β := ℕ))).comp' (hf.comp' (PTime.id'.pair' hE))).of_eq
    fun l => rfl

end PT2

/-! ## 5. checks -/
#eval (List.range 20).map (fun y => (nlog 3 y, Nat.log 3 y, nclog 3 y, Nat.clog 3 y))
#eval dedupL [3, 1, 3, 2, 1, 5, 2]
#print axioms nlog_eq
#print axioms nclog_eq
#print axioms dedupL_mem
#print axioms dedupL_nodup
#print axioms dedupL_toFinset
#print axioms PTime.nlog
#print axioms PTime.nclog
#print axioms PTime.dedupL

end LonelyCx
