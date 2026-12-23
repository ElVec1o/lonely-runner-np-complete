/-
# Karp track K1: TCSP to EXACT-ONE and 3-SAT to TCSP; part of the Lean-checked route to the NP-hardness of LONELY (NPtm-hardness is assembled in `NPComplete.lean`)

Imports `KarpX1` (EXACT-ONE and its reductions to SUBSET-SUM, PARTITION, LONELY).

STATUS NOTE.  `PTime` is the project's stand-in for polynomial time (see `CxCore.lean`).  The statements of this file say that 3-SAT reduces, in `PTime`, to TCSP, to EXACT-ONE, to SUBSET-SUM, to PARTITION and to LONELY, and that TCSP reduces to EXACT-ONE.  NPtm-hardness of TCSP is `npTm_le_tcsp` in `NPComplete.lean` (and of EXACT-ONE, SUBSET-SUM, PARTITION: `npTm_polyRed_*`; of LONELY: `lonely_np_complete`).  The NP-hardness of 3-SAT itself (a standalone Cook-Levin theorem to 3-SAT) is NOT formalised here: the tableau targets TCSP and TCSP to 3-SAT is not built, so `SAT3` appears only as a source (`sat3_polyRed_*`).

* `TInst`: a list of constraints (scope, allowed tuples); `TCSP`: some `f : ℕ → ℕ` maps every scope into its table.
* `tcspToExact`: drop tuples of the wrong length, then three row families over the 0-1 variables `p(j,t)` ("constraint `j` picks
  its `t`-th tuple"), `x(X,a)`, `xbar(X,a)` (numbered `3·pair + tag`):
  (A) `∑_t p(j,t) = 1`; (B) `x(X,a) + xbar(X,a) = 1`; (C) `∑_{t : t[i]=a} p(j,t) + xbar(X_i,a) = 1`, `a` over all table entries.
* `SAT3`: clauses of at most 3 literals (variable, polarity); `sat3ToTcsp` makes one constraint per clause, scope = the clause's variables
  (repetitions allowed: the TCSP semantics already forces equal entries), table = the 0/1 tuples satisfying the clause.  A clause longer than 3
  gives the unsatisfiable constraint `([], [])` (such an instance is a no instance of `SAT3` by definition).
-/
import LRSpectrumFull.KarpX1

namespace LonelyCx

open LonelyNP Finset

/-- Table-constraint instances: constraints (scope, allowed tuples). -/
abbrev TInst := List (List Nat × List (List Nat))

/-- Drop the tuples whose length is not the scope length (they can never match). -/
def normT (I : TInst) : TInst :=
  I.map fun c => (c.1, c.2.filter fun t => decide (t.length = c.1.length))

/-- Variable numbering: `p(j,t)`, `x(X,a)`, `xbar(X,a)`, tagged mod 3, paired by `Nat.pair`. -/
def pv (j t : Nat) : Nat := 3 * Nat.pair j t
def xv (X a : Nat) : Nat := 3 * Nat.pair X a + 1
def xb (X a : Nat) : Nat := 3 * Nat.pair X a + 2

/-- All table entries, with repetitions. -/
def valsT (J : TInst) : List Nat := J.flatMap fun c => c.2.flatten

/-- `t[i] = a`, as membership of `(i, a)` in the enumeration of `t`. -/
def hasAt (t : List Nat) (i a : Nat) : Bool :=
  ((List.range t.length).zip t).any fun q => decide (q.1 = i) && decide (q.2 = a)

def rowsA (J : TInst) : List (List Nat) :=
  ((List.range J.length).zip J).map fun jc => (List.range jc.2.2.length).map fun t => pv jc.1 t

def rowsB (J : TInst) : List (List Nat) :=
  (J.flatMap fun c => c.1).flatMap fun X => (valsT J).map fun a => [xv X a, xb X a]

def rowC (jc : Nat × (List Nat × List (List Nat))) (i X a : Nat) : List Nat :=
  (((List.range jc.2.2.length).zip jc.2.2).filter fun tt => hasAt tt.2 i a).map (fun tt => pv jc.1 tt.1) ++ [xb X a]

def rowsC (J : TInst) : List (List Nat) :=
  ((List.range J.length).zip J).flatMap fun jc =>
    ((List.range jc.2.1.length).zip jc.2.1).flatMap fun iX => (valsT J).map fun a => rowC jc iX.1 iX.2 a

def mainMap (J : TInst) : List (List Nat) := rowsA J ++ rowsB J ++ rowsC J

/-- The reduction TCSP to EXACT-ONE. -/
def tcspToExact (I : TInst) : List (List Nat) := mainMap (normT I)

/-! 3-SAT to TCSP -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- All 0/1 tuples of length at most 3. -/
def tupAll : List (List Nat) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
   [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The tuple `t` satisfies the clause: some position `i` has `t[i] = polarity`. -/
def satT (cl : List (Nat × Bool)) (t : List Nat) : Bool :=
  ((List.range cl.length).zip cl).any fun il => hasAt t il.1 (bit il.2.2)

def clauseC (cl : List (Nat × Bool)) : List Nat × List (List Nat) :=
  (cl.map Prod.fst, tupAll.filter (satT cl))

/-- Clauses longer than 3 give the unsatisfiable constraint `([], [])`. -/
def sat3ToTcsp (φ : List (List (Nat × Bool))) : TInst :=
  if φ.all (fun cl => decide (cl.length ≤ 3)) then φ.map clauseC else [([], [])]

/-- Table-constraint satisfaction. -/
def TCSP : Set TInst := {I | ∃ f : ℕ → ℕ, ∀ c ∈ I, c.1.map f ∈ c.2}

/-! ## helpers -/

theorem mem_enum {α : Type} (l : List α) (j : ℕ) (c : α) :
    (j, c) ∈ (List.range l.length).zip l ↔ ∃ h : j < l.length, l[j] = c := by
  constructor
  · intro h
    obtain ⟨k, hk, hk2⟩ := List.mem_iff_getElem.1 h
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hk2
    have hk' : k < l.length := by simpa using hk
    obtain ⟨rfl, rfl⟩ := hk2
    exact ⟨hk', rfl⟩
  · rintro ⟨h, rfl⟩
    exact List.mem_iff_getElem.2 ⟨j, by simp [h], by simp [List.getElem_zip]⟩

/-- Exactly one true entry. -/
def U (r : List ℕ) (y : ℕ → Bool) : Prop := (r.filter y).length = 1

theorem U.ex {r : List ℕ} {y : ℕ → Bool} (h : U r y) : ∃ x ∈ r, y x = true := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
  have : x ∈ r.filter y := by rw [hx]; simp
  exact ⟨x, (List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

theorem U.uniq {r : List ℕ} {y : ℕ → Bool} (h : U r y) {a b : ℕ} (ha : a ∈ r) (hb : b ∈ r)
    (hya : y a = true) (hyb : y b = true) : a = b := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
  have h1 : a ∈ r.filter y := List.mem_filter.2 ⟨ha, hya⟩
  have h2 : b ∈ r.filter y := List.mem_filter.2 ⟨hb, hyb⟩
  rw [hx] at h1 h2
  simp only [List.mem_singleton] at h1 h2
  rw [h1, h2]

theorem U.mk {r : List ℕ} {y : ℕ → Bool} {x : ℕ} (hnd : r.Nodup) (hx : x ∈ r) (hy : y x = true)
    (hu : ∀ z ∈ r, y z = true → z = x) : U r y := by
  unfold U
  have h1 : (r.filter y).Nodup := hnd.filter _
  have h2 : r.filter y = List.replicate (r.filter y).length x := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_filter.1 hb
    exact hu b this.1 this.2
  rw [h2] at h1
  have h3 := List.nodup_replicate.1 h1
  have h4 : 0 < (r.filter y).length := List.length_pos_of_mem (List.mem_filter.2 ⟨hx, hy⟩)
  omega

theorem pv_mod (j t : ℕ) : pv j t % 3 = 0 := by unfold pv; omega
theorem xv_mod (X a : ℕ) : xv X a % 3 = 1 := by unfold xv; omega
theorem xb_mod (X a : ℕ) : xb X a % 3 = 2 := by unfold xb; omega

theorem pv_inj {j t j' t' : ℕ} (h : pv j t = pv j' t') : j = j' ∧ t = t' := by
  unfold pv at h
  exact Nat.pair_eq_pair.1 (by omega)

theorem hasAt_iff (t : List ℕ) (i a : ℕ) : hasAt t i a = true ↔ ∃ h : i < t.length, t[i] = a := by
  unfold hasAt
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨k, b⟩, hk, hq⟩
    rw [mem_enum] at hk
    obtain ⟨hk1, rfl⟩ := hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨hk1, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(i, t[i]), (mem_enum t i _).2 ⟨h, rfl⟩, by simp⟩

theorem mem_valsT {J : TInst} {c : List ℕ × List (List ℕ)} (hc : c ∈ J) {tt : List ℕ} (htt : tt ∈ c.2)
    {e : ℕ} (he : e ∈ tt) : e ∈ valsT J :=
  List.mem_flatMap.2 ⟨c, hc, List.mem_flatten.2 ⟨tt, htt, he⟩⟩

/-! ## normalisation -/

theorem normT_len (I : TInst) : ∀ c ∈ normT I, ∀ t ∈ c.2, t.length = c.1.length := by
  intro c hc t ht
  obtain ⟨c0, _, rfl⟩ := List.mem_map.1 hc
  have := (List.mem_filter.1 ht).2
  simpa using this

theorem tcsp_iff_norm (I : TInst) : I ∈ TCSP ↔ normT I ∈ TCSP := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact List.mem_filter.2 ⟨hf c0 hc0, by simp⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun c hc => ?_⟩
    have := hf (c.1, c.2.filter fun t => decide (t.length = c.1.length)) (List.mem_map.2 ⟨c, hc, rfl⟩)
    exact (List.mem_filter.1 this).1

/-! ## soundness: EXACT1 of the image gives a TCSP solution -/

theorem sound (J : TInst) (hl : ∀ c ∈ J, ∀ t ∈ c.2, t.length = c.1.length) (y : ℕ → Bool)
    (hy : ∀ r ∈ mainMap J, U r y) : ∃ f : ℕ → ℕ, ∀ c ∈ J, c.1.map f ∈ c.2 := by
  have hA : ∀ (j : ℕ) (hj : j < J.length), U ((List.range J[j].2.length).map (pv j)) y := fun j hj =>
    hy _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨(j, J[j]), (mem_enum J j _).2 ⟨hj, rfl⟩, rfl⟩)))
  have hB : ∀ c ∈ J, ∀ X ∈ c.1, ∀ a ∈ valsT J, U [xv X a, xb X a] y := fun c hc X hX a ha =>
    hy _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨X, List.mem_flatMap.2 ⟨c, hc, hX⟩, List.mem_map.2 ⟨a, ha, rfl⟩⟩)))
  have hC : ∀ (j : ℕ) (hj : j < J.length) (i : ℕ) (hi : i < J[j].1.length) (a : ℕ), a ∈ valsT J →
      U (rowC (j, J[j]) i (J[j].1[i]) a) y := fun j hj i hi a ha =>
    hy _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨(j, J[j]), (mem_enum J j _).2 ⟨hj, rfl⟩,
        List.mem_flatMap.2 ⟨(i, J[j].1[i]), (mem_enum _ i _).2 ⟨hi, rfl⟩, List.mem_map.2 ⟨a, ha, rfl⟩⟩⟩))
  classical
  let f : ℕ → ℕ := fun X => if h : ∃ a ∈ valsT J, y (xv X a) = true then Classical.choose h else 0
  refine ⟨f, fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  set c := J[j] with hcdef
  have hcJ : c ∈ J := List.getElem_mem hj
  -- the chosen tuple
  obtain ⟨x, hxr, hyx⟩ := (hA j hj).ex
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hxr
  have ht' := List.mem_range.1 ht
  have htt : c.2[t] ∈ c.2 := List.getElem_mem ht'
  have hlen := hl c hcJ _ htt
  have key : ∀ (i : ℕ) (hi : i < c.1.length), f c.1[i] = c.2[t][i]'(by omega) := by
    intro i hi
    set X := c.1[i] with hX
    set a := c.2[t][i]'(by omega) with ha
    have haV : a ∈ valsT J := mem_valsT hcJ htt (List.getElem_mem _)
    have hXc : X ∈ c.1 := List.getElem_mem hi
    -- p(j,t) is a true member of row C(j,i,a)
    have hmemP : pv j t ∈ rowC (j, c) i X a := by
      refine List.mem_append_left _ (List.mem_map.2 ⟨(t, c.2[t]), ?_, rfl⟩)
      refine List.mem_filter.2 ⟨(mem_enum _ t _).2 ⟨ht', rfl⟩, ?_⟩
      exact (hasAt_iff _ _ _).2 ⟨by show i < c.2[t].length; omega, rfl⟩
    have hCa := hC j hj i hi a haV
    have hxb : y (xb X a) = false := by
      by_contra hne
      have := hCa.uniq hmemP (List.mem_append_right _ (List.mem_singleton_self (xb X a))) hyx (by simpa using hne)
      have h2 := pv_mod j t
      rw [this, xb_mod] at h2
      omega
    have hxa : y (xv X a) = true := by
      obtain ⟨z, hz, hyz⟩ := (hB c hcJ X hXc a haV).ex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hyz
      · rw [hxb] at hyz; exact absurd hyz (by simp)
    have hex : ∃ a ∈ valsT J, y (xv X a) = true := ⟨a, haV, hxa⟩
    have hfX : f X = Classical.choose hex := by simp only [f]; rw [dif_pos hex]
    obtain ⟨ha'V, ha'y⟩ := Classical.choose_spec hex
    set a' := Classical.choose hex
    rw [hfX]
    by_contra hne
    -- a' ≠ a: row B kills xbar(X,a'), row C then forces a tuple with value a'
    have hxb' : y (xb X a') = false := by
      by_contra hne'
      have := (hB c hcJ X hXc a' ha'V).uniq (a := xv X a') (b := xb X a') (by simp) (by simp) ha'y (by simpa using hne')
      have h2 := xv_mod X a'
      rw [this] at h2
      have := xb_mod X a'
      omega
    obtain ⟨z, hz, hyz⟩ := (hC j hj i hi a' ha'V).ex
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨⟨t', tt'⟩, hq, rfl⟩ := List.mem_map.1 hz
      obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
      obtain ⟨ht'1, hq3⟩ := (mem_enum _ _ _).1 hq1
      have := pv_inj ((hA j hj).uniq (List.mem_map.2 ⟨t', List.mem_range.2 ht'1, rfl⟩) hxr hyz hyx)
      obtain ⟨hh, hv⟩ := (hasAt_iff _ _ _).1 hq2
      subst hq3
      obtain ⟨-, ht'eq⟩ := this
      subst ht'eq
      exact hne hv.symm
    · simp only [List.mem_singleton] at hz
      rw [hz] at hyz
      rw [hxb'] at hyz
      exact absurd hyz (by simp)
  refine ?_
  have : c.1.map f = c.2[t] := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map]
      exact key i (by simpa using h1)
  rw [this]; exact htt

/-! ## completeness: a TCSP solution gives EXACT1 of the image -/

theorem nodup_enum {α : Type} (l : List α) : ((List.range l.length).zip l).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [List.map_fst_zip (by simp)]
  exact List.nodup_range

theorem nodup_rowC (jc : ℕ × (List ℕ × List (List ℕ))) (i X a : ℕ) : (rowC jc i X a).Nodup := by
  unfold rowC
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · apply List.Nodup.map_on _ ((nodup_enum _).filter _)
    rintro ⟨t, tt⟩ h1 ⟨t', tt'⟩ h2 h
    have h' := (pv_inj h).2
    simp only at h'
    subst h'
    have e1 := ((mem_enum _ _ _).1 (List.mem_filter.1 h1).1).2
    have e2 := ((mem_enum _ _ _).1 (List.mem_filter.1 h2).1).2
    rw [← e1, ← e2]
  · intro z hz z' hz' hzz
    obtain ⟨tt, _, rfl⟩ := List.mem_map.1 hz
    simp only [List.mem_singleton] at hz'
    subst hz'
    have h1 := pv_mod jc.1 tt.1
    rw [hzz, xb_mod] at h1
    omega

theorem complete (J : TInst) (f : ℕ → ℕ) (hf : ∀ c ∈ J, c.1.map f ∈ c.2) :
    ∃ y : ℕ → Bool, ∀ r ∈ mainMap J, U r y := by
  classical
  let dflt : List ℕ × List (List ℕ) := ([], [])
  let tst : ℕ → ℕ := fun u =>
    (J.getD u dflt).2.findIdx fun t => decide (t = (J.getD u dflt).1.map f)
  let y : ℕ → Bool := fun n =>
    if n % 3 = 0 then decide ((Nat.unpair (n / 3)).2 = tst (Nat.unpair (n / 3)).1)
    else if n % 3 = 1 then decide (f (Nat.unpair (n / 3)).1 = (Nat.unpair (n / 3)).2)
    else decide (f (Nat.unpair (n / 3)).1 ≠ (Nat.unpair (n / 3)).2)
  have yp : ∀ j t, y (pv j t) = decide (t = tst j) := by
    intro j t
    have h1 := pv_mod j t
    have h2 : pv j t / 3 = Nat.pair j t := by unfold pv; omega
    simp only [y, h1, h2, Nat.unpair_pair]
    simp
  have yx : ∀ X a, y (xv X a) = decide (f X = a) := by
    intro X a
    have h1 := xv_mod X a
    have h2 : xv X a / 3 = Nat.pair X a := by unfold xv; omega
    simp only [y, h1, h2, Nat.unpair_pair]
    simp
  have yb : ∀ X a, y (xb X a) = decide (f X ≠ a) := by
    intro X a
    have h1 := xb_mod X a
    have h2 : xb X a / 3 = Nat.pair X a := by unfold xb; omega
    simp only [y, h1, h2, Nat.unpair_pair]
    simp
  -- the chosen tuple of constraint `j`
  have htst : ∀ (j : ℕ) (hj : j < J.length),
      ∃ h : tst j < J[j].2.length, J[j].2[tst j] = J[j].1.map f := by
    intro j hj
    have hg : J.getD j dflt = J[j] := List.getD_eq_getElem _ _ hj
    have hex : ∃ x ∈ (J.getD j dflt).2, decide (x = (J.getD j dflt).1.map f) = true := by
      rw [hg]; exact ⟨_, hf _ (List.getElem_mem hj), by simp⟩
    have hlt := List.findIdx_lt_length_of_exists hex
    have hlt' : tst j < J[j].2.length := by simp only [tst, hg] at hlt ⊢; exact hlt
    refine ⟨hlt', ?_⟩
    have := List.findIdx_getElem (xs := (J.getD j dflt).2)
      (p := fun t => decide (t = (J.getD j dflt).1.map f)) (w := hlt)
    simp only [decide_eq_true_eq] at this
    simp only [tst, hg] at this ⊢
    exact this
  refine ⟨y, fun r hr => ?_⟩
  simp only [mainMap, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · -- row A
    obtain ⟨⟨j, c⟩, hjc, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hj, hc⟩ := (mem_enum _ _ _).1 hjc
    subst hc
    obtain ⟨hlt, -⟩ := htst j hj
    refine U.mk ((List.nodup_range).map fun a b h => (pv_inj h).2) ?_ ?_ ?_ (x := pv j (tst j))
    · exact List.mem_map.2 ⟨tst j, List.mem_range.2 hlt, rfl⟩
    · rw [yp]; simp
    · intro z hz hyz
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
      rw [yp] at hyz
      simp only [decide_eq_true_eq] at hyz
      rw [hyz]
  · -- row B
    obtain ⟨X, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    have hne : xv X a ≠ xb X a := by
      intro h; have h1 := xv_mod X a; rw [h, xb_mod] at h1; omega
    have hnd : [xv X a, xb X a].Nodup := by simp [hne]
    by_cases h : f X = a
    · refine U.mk hnd (x := xv X a) (by simp) (by rw [yx]; simp [h]) ?_
      intro z hz hyz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · rw [yb] at hyz; simp [h] at hyz
    · refine U.mk hnd (x := xb X a) (by simp) (by rw [yb]; simp [h]) ?_
      intro z hz hyz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [yx] at hyz; simp [h] at hyz
      · rfl
  · -- row C
    obtain ⟨⟨j, c⟩, hjc, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨⟨i, X⟩, hiX, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hj, hc⟩ := (mem_enum _ _ _).1 hjc
    subst hc
    obtain ⟨hi, hX⟩ := (mem_enum _ _ _).1 hiX
    simp only at hX hi
    subst hX
    obtain ⟨hlt, hcc⟩ := htst j hj
    have hrow : ∀ t' tt', (t', tt') ∈ (List.range J[j].2.length).zip J[j].2 → hasAt tt' i a = true →
        y (pv j t') = true → t' = tst j ∧ tt' = J[j].1.map f := by
      intro t' tt' hq hh hyz
      rw [yp] at hyz
      simp only [decide_eq_true_eq] at hyz
      subst hyz
      obtain ⟨_, e⟩ := (mem_enum _ _ _).1 hq
      exact ⟨rfl, by rw [← e, hcc]⟩
    by_cases h : f J[j].1[i] = a
    · refine U.mk (nodup_rowC _ _ _ _) (x := pv j (tst j)) ?_ ?_ ?_
      · refine List.mem_append_left _ (List.mem_map.2 ⟨(tst j, J[j].2[tst j]), ?_, rfl⟩)
        refine List.mem_filter.2 ⟨(mem_enum _ _ _).2 ⟨hlt, rfl⟩, (hasAt_iff _ _ _).2 ?_⟩
        rw [hcc]
        exact ⟨by simpa using hi, by simp [h]⟩
      · rw [yp]; simp
      · intro z hz hyz
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨⟨t', tt'⟩, hq, rfl⟩ := List.mem_map.1 hz
          have := (hrow t' tt' (List.mem_filter.1 hq).1 (List.mem_filter.1 hq).2 hyz).1
          simp only at this ⊢
          rw [this]
        · simp only [List.mem_singleton] at hz
          subst hz
          rw [yb] at hyz; simp [h] at hyz
    · refine U.mk (nodup_rowC _ _ _ _) (x := xb J[j].1[i] a) (List.mem_append_right _ (by simp)) (by rw [yb]; simp [h]) ?_
      intro z hz hyz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨⟨t', tt'⟩, hq, rfl⟩ := List.mem_map.1 hz
        obtain ⟨-, e⟩ := hrow t' tt' (List.mem_filter.1 hq).1 (List.mem_filter.1 hq).2 hyz
        obtain ⟨hh, hv⟩ := (hasAt_iff _ _ _).1 (List.mem_filter.1 hq).2
        subst e
        exfalso; apply h
        simpa using hv
      · simpa using hz

theorem tcsp_iff_exact1 (I : TInst) : I ∈ TCSP ↔ tcspToExact I ∈ EXACT1 := by
  rw [tcsp_iff_norm]
  unfold tcspToExact
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨y, hy⟩ := complete _ f hf
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact sound _ (normT_len I) y hy

/-! ## PTime of the map -/

theorem ptime_pair : PTime fun p : ℕ × ℕ => Nat.pair p.1 p.2 := by
  have h := PTime.ite' (c := fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2))
    (f := fun p : ℕ × ℕ => p.2 * p.2 + p.1) (g := fun p : ℕ × ℕ => p.1 * p.1 + p.1 + p.2)
    (PTime.ble' (PTime.fst'.add' (PTime.const' 1)) PTime.snd')
    ((PTime.snd'.mul' PTime.snd').add' PTime.fst')
    (((PTime.fst'.mul' PTime.fst').add' PTime.fst').add' PTime.snd')
  refine h.of_eq fun p => ?_
  unfold Nat.pair
  by_cases hp : p.1 < p.2 <;> simp [hp]

theorem ptime_pv : PTime fun p : ℕ × ℕ => pv p.1 p.2 := ((PTime.const' 3).mul' ptime_pair).of_eq fun _ => rfl
theorem ptime_xv : PTime fun p : ℕ × ℕ => xv p.1 p.2 :=
  (((PTime.const' 3).mul' ptime_pair).add' (PTime.const' 1)).of_eq fun _ => rfl
theorem ptime_xb : PTime fun p : ℕ × ℕ => xb p.1 p.2 :=
  (((PTime.const' 3).mul' ptime_pair).add' (PTime.const' 2)).of_eq fun _ => rfl

theorem ptime_normT : PTime normT := by
  have hc : PTime fun z : (List ℕ × List (List ℕ)) × List ℕ => decide (z.2.length = z.1.1.length) :=
    PTime.beq' (PTime.list_length.comp' PTime.snd') (PTime.list_length.comp' (PTime.fst'.comp' PTime.fst'))
  have hf := PTime.list_filter hc
  have h2 : PTime fun c : List ℕ × List (List ℕ) => (c.1, c.2.filter fun t => decide (t.length = c.1.length)) :=
    PTime.fst'.pair' (hf.comp' (PTime.id'.pair' PTime.snd'))
  exact (PTime.list_map1 h2).of_eq fun I => rfl

theorem ptime_valsT : PTime valsT := by
  have hf : PTime fun z : TInst × (List ℕ × List (List ℕ)) => z.2.2.flatten :=
    PTime.list_flatten.comp' (PTime.snd'.comp' PTime.snd')
  exact (PTime.flatMap' hf PTime.id').of_eq fun J => rfl

theorem ptime_hasAt : PTime fun z : List ℕ × ℕ × ℕ => hasAt z.1 z.2.1 z.2.2 := by
  have hc : PTime fun w : (ℕ × ℕ) × (ℕ × ℕ) => decide (w.2.1 = w.1.1) && decide (w.2.2 = w.1.2) :=
    PTime.and' (PTime.beq' (PTime.fst'.comp' PTime.snd') (PTime.fst'.comp' PTime.fst'))
      (PTime.beq' (PTime.snd'.comp' PTime.snd') (PTime.snd'.comp' PTime.fst'))
  have h1 : PTime fun z : List ℕ × ℕ × ℕ => (z.2, (List.range z.1.length).zip z.1) :=
    PTime.snd'.pair' (PTime.list_enum.comp' PTime.fst')
  exact ((PTime.list_any hc).comp' h1).of_eq fun z => rfl

theorem ptime_rowsA : PTime rowsA := by
  have hinner : PTime fun w : (TInst × (ℕ × (List ℕ × List (List ℕ)))) × ℕ => pv w.1.2.1 w.2 :=
    ptime_pv.comp' ((PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')).pair' PTime.snd')
  have hl : PTime fun z : TInst × (ℕ × (List ℕ × List (List ℕ))) => List.range z.2.2.2.length :=
    PTime.list_range_length.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd'))
  have hf := PTime.map' hinner hl
  have hl2 : PTime fun J : TInst => (List.range J.length).zip J := PTime.list_enum
  exact (PTime.map' hf hl2).of_eq fun J => rfl

theorem ptime_rowsB : PTime rowsB := by
  have hrow : PTime fun w : (TInst × ℕ) × ℕ => [xv w.1.2 w.2, xb w.1.2 w.2] :=
    PTime.cons'.comp' ((ptime_xv.comp' ((PTime.snd'.comp' PTime.fst').pair' PTime.snd')).pair'
      (PTime.cons'.comp' ((ptime_xb.comp' ((PTime.snd'.comp' PTime.fst').pair' PTime.snd')).pair'
        (PTime.const' ([] : List ℕ)))))
  have hl : PTime fun z : TInst × ℕ => valsT z.1 := ptime_valsT.comp' PTime.fst'
  have hf := PTime.map' hrow hl
  have hX : PTime fun J : TInst => J.flatMap fun c => c.1 :=
    (PTime.flatMap' (f := fun z : TInst × (List ℕ × List (List ℕ)) => z.2.1)
      (PTime.fst'.comp' PTime.snd') PTime.id').of_eq fun J => rfl
  exact (PTime.flatMap' hf hX).of_eq fun J => rfl

theorem ptime_rowC : PTime fun z : (ℕ × (List ℕ × List (List ℕ))) × (ℕ × ℕ × ℕ) =>
    rowC z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let Z := (ℕ × (List ℕ × List (List ℕ))) × (ℕ × ℕ × ℕ)
  have hc : PTime fun w : Z × (ℕ × List ℕ) => hasAt w.2.2 w.1.2.1 w.1.2.2.2 :=
    ptime_hasAt.comp' ((PTime.snd'.comp' PTime.snd').pair' ((PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')).pair'
      (PTime.snd'.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')))))
  have hen : PTime fun z : Z => (List.range z.1.2.2.length).zip z.1.2.2 :=
    PTime.list_enum.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.fst'))
  have hfil : PTime fun z : Z => ((List.range z.1.2.2.length).zip z.1.2.2).filter
      fun tt => hasAt tt.2 z.2.1 z.2.2.2 :=
    (PTime.list_filter hc).comp' (PTime.id'.pair' hen)
  have hp : PTime fun w : Z × (ℕ × List ℕ) => pv w.1.1.1 w.2.1 :=
    ptime_pv.comp' ((PTime.fst'.comp' (PTime.fst'.comp' PTime.fst')).pair' (PTime.fst'.comp' PTime.snd'))
  have hm := PTime.map' hp hfil
  have hx : PTime fun z : Z => [xb z.2.2.1 z.2.2.2] :=
    PTime.singleton.comp' (ptime_xb.comp' ((PTime.fst'.comp' (PTime.snd'.comp' PTime.snd')).pair'
      (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd'))))
  exact (PTime.list_append.comp' (hm.pair' hx)).of_eq fun z => rfl

theorem ptime_rowsC : PTime rowsC := by
  let C := List ℕ × List (List ℕ)
  have hrc : PTime fun u : ((TInst × (ℕ × C)) × (ℕ × ℕ)) × ℕ => rowC u.1.1.2 u.1.2.1 u.1.2.2 u.2 :=
    ptime_rowC.comp' (((PTime.snd'.comp' (PTime.fst'.comp' PTime.fst')).pair'
      ((PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')).pair'
        ((PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')).pair' PTime.snd'))))
  have hvals : PTime fun w : (TInst × (ℕ × C)) × (ℕ × ℕ) => valsT w.1.1 :=
    ptime_valsT.comp' (PTime.fst'.comp' PTime.fst')
  have h1 := PTime.map' hrc hvals
  have hen : PTime fun z : TInst × (ℕ × C) => (List.range z.2.2.1.length).zip z.2.2.1 :=
    PTime.list_enum.comp' (PTime.fst'.comp' (PTime.snd'.comp' PTime.snd'))
  have h2 := PTime.flatMap' h1 hen
  have hl2 : PTime fun J : TInst => (List.range J.length).zip J := PTime.list_enum
  exact (PTime.flatMap' h2 hl2).of_eq fun J => rfl

theorem ptime_mainMap : PTime mainMap :=
  ((PTime.list_append.comp' ((PTime.list_append.comp' (ptime_rowsA.pair' ptime_rowsB)).pair' ptime_rowsC))).of_eq
    fun _ => rfl

theorem ptime_tcspToExact : PTime tcspToExact := ptime_mainMap.comp' ptime_normT

theorem tcsp_polyRed_exact1 : PolyRed TCSP EXACT1 := ⟨tcspToExact, ptime_tcspToExact, tcsp_iff_exact1⟩

theorem tcsp_polyRed_subsetSum : PolyRed TCSP SUBSETSUM := tcsp_polyRed_exact1.trans exact1_polyRed_subsetSum

theorem tcsp_polyRed_partition : PolyRed TCSP PARTITION := tcsp_polyRed_exact1.trans exact1_polyRed_partition

theorem tcsp_polyRed_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) : PolyRed TCSP LONELY :=
  tcsp_polyRed_exact1.trans (exact1_polyRed_LONELY δ h0 h1)


/-! ## 3-SAT to TCSP -/

/-- Literals: (variable, polarity). -/
abbrev Lit := ℕ × Bool

/-- 3-SAT: all clauses have at most 3 literals and some assignment satisfies every clause. -/
def SAT3 : Set (List (List Lit)) :=
  {φ | (∀ cl ∈ φ, cl.length ≤ 3) ∧ ∃ ν : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, ν l.1 = l.2}

theorem mem_tupAll (t : List ℕ) : t ∈ tupAll ↔ t.length ≤ 3 ∧ ∀ e ∈ t, e ≤ 1 := by
  constructor
  · intro h
    simp only [tupAll, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨hl, he⟩
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp [tupAll]
    · have ha := he a (by simp)
      interval_cases a <;> simp [tupAll]
    · have ha := he a (by simp); have hb := he b (by simp)
      interval_cases a <;> interval_cases b <;> simp [tupAll]
    · have ha := he a (by simp); have hb := he b (by simp); have hc := he c (by simp)
      interval_cases a <;> interval_cases b <;> interval_cases c <;> simp [tupAll]
    · exfalso; simp only [List.length_cons] at hl; omega

theorem satT_iff (cl : List Lit) (t : List ℕ) :
    satT cl t = true ↔ ∃ (i : ℕ) (h : i < cl.length), hasAt t i (bit cl[i].2) = true := by
  unfold satT
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨i, l⟩, hil, h⟩
    obtain ⟨hi, rfl⟩ := (mem_enum _ _ _).1 hil
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(i, cl[i]), (mem_enum _ _ _).2 ⟨hi, rfl⟩, h⟩

theorem sat3_iff_tcsp (φ : List (List Lit)) : φ ∈ SAT3 ↔ sat3ToTcsp φ ∈ TCSP := by
  by_cases hall : ∀ cl ∈ φ, cl.length ≤ 3
  · have hif : sat3ToTcsp φ = φ.map clauseC := by
      unfold sat3ToTcsp
      rw [if_pos]
      simpa using hall
    rw [hif]
    constructor
    · rintro ⟨-, ν, hν⟩
      refine ⟨fun X => bit (ν X), fun c hc => ?_⟩
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hc
      show (cl.map Prod.fst).map (fun X => bit (ν X)) ∈ tupAll.filter (satT cl)
      refine List.mem_filter.2 ⟨(mem_tupAll _).2 ⟨by simpa using hall cl hcl, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨X, -, rfl⟩ := List.mem_map.1 he
        unfold bit; split <;> simp
      · obtain ⟨l, hl, hνl⟩ := hν cl hcl
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        refine (satT_iff _ _).2 ⟨i, hi, (hasAt_iff _ _ _).2 ⟨by simpa using hi, ?_⟩⟩
        simp [hνl]
    · rintro ⟨f, hf⟩
      refine ⟨hall, fun X => decide (f X = 1), fun cl hcl => ?_⟩
      have h : (cl.map Prod.fst).map f ∈ tupAll ∧ satT cl ((cl.map Prod.fst).map f) = true :=
        List.mem_filter.1 (hf (clauseC cl) (List.mem_map.2 ⟨cl, hcl, rfl⟩))
      obtain ⟨hl3, he⟩ := (mem_tupAll _).1 h.1
      obtain ⟨i, hi, hh⟩ := (satT_iff _ _).1 h.2
      obtain ⟨hi2, hv⟩ := (hasAt_iff _ _ _).1 hh
      refine ⟨cl[i], List.getElem_mem hi, ?_⟩
      have hfv : f cl[i].1 = bit cl[i].2 := by simpa using hv
      have hle : f cl[i].1 ≤ 1 :=
        he _ (List.mem_map.2 ⟨cl[i].1, List.mem_map.2 ⟨cl[i], List.getElem_mem hi, rfl⟩, rfl⟩)
      show decide (f cl[i].1 = 1) = cl[i].2
      rw [hfv]
      generalize cl[i].2 = b
      cases b <;> simp [bit]
  · have hif : sat3ToTcsp φ = [([], [])] := by
      unfold sat3ToTcsp
      rw [if_neg]
      simpa using hall
    rw [hif]
    constructor
    · rintro ⟨h, -⟩; exact absurd h hall
    · rintro ⟨f, hf⟩
      have := hf ([], []) (by simp)
      simp at this

theorem ptime_satT : PTime fun z : List Lit × List ℕ => satT z.1 z.2 := by
  have hc : PTime fun w : (List Lit × List ℕ) × (ℕ × Lit) => hasAt w.1.2 w.2.1 (bit w.2.2.2) :=
    ptime_hasAt.comp' ((PTime.snd'.comp' PTime.fst').pair' ((PTime.fst'.comp' PTime.snd').pair'
      (PTime.b2n.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd')))))
  have h1 : PTime fun z : List Lit × List ℕ => (z, (List.range z.1.length).zip z.1) :=
    PTime.id'.pair' (PTime.list_enum.comp' PTime.fst')
  exact ((PTime.list_any hc).comp' h1).of_eq fun z => rfl

theorem ptime_clauseC : PTime clauseC := by
  have h1 : PTime fun cl : List Lit => cl.map Prod.fst := PTime.list_map1 PTime.fst'
  have hc : PTime fun w : List Lit × List ℕ => satT w.1 w.2 := ptime_satT
  have h2 : PTime fun cl : List Lit => tupAll.filter (satT cl) :=
    ((PTime.list_filter hc).comp' (PTime.id'.pair' (PTime.const' tupAll))).of_eq fun cl => rfl
  exact (h1.pair' h2).of_eq fun cl => rfl

theorem ptime_sat3ToTcsp : PTime sat3ToTcsp := by
  have hc : PTime fun w : Unit × List Lit => decide (w.2.length ≤ 3) :=
    PTime.ble' (PTime.list_length.comp' PTime.snd') (PTime.const' 3)
  have hall : PTime fun φ : List (List Lit) => φ.all fun cl => decide (cl.length ≤ 3) :=
    ((PTime.list_all hc).comp' ((PTime.const' ()).pair' PTime.id')).of_eq fun φ => rfl
  exact (PTime.ite' hall (PTime.list_map1 ptime_clauseC) (PTime.const' [([], [])])).of_eq fun φ => rfl

theorem sat3_polyRed_tcsp : PolyRed SAT3 TCSP := ⟨sat3ToTcsp, ptime_sat3ToTcsp, sat3_iff_tcsp⟩

theorem sat3_polyRed_exact1 : PolyRed SAT3 EXACT1 := sat3_polyRed_tcsp.trans tcsp_polyRed_exact1

theorem sat3_polyRed_subsetSum : PolyRed SAT3 SUBSETSUM := sat3_polyRed_tcsp.trans tcsp_polyRed_subsetSum

theorem sat3_polyRed_partition : PolyRed SAT3 PARTITION := sat3_polyRed_tcsp.trans tcsp_polyRed_partition

theorem sat3_polyRed_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) : PolyRed SAT3 LONELY :=
  sat3_polyRed_tcsp.trans (tcsp_polyRed_LONELY δ h0 h1)

#print axioms tcsp_iff_exact1
#print axioms ptime_tcspToExact
#print axioms tcsp_polyRed_exact1
#print axioms tcsp_polyRed_LONELY
#print axioms sat3_iff_tcsp
#print axioms ptime_sat3ToTcsp
#print axioms sat3_polyRed_tcsp
#print axioms sat3_polyRed_LONELY

end LonelyCx
