/-
# Karp track K1: EXACT-ONE to SUBSET-SUM; part of the Lean-checked route to the NP-hardness of LONELY (NPtm-hardness is assembled in `NPComplete.lean`)

Imports `KarpSS` (which provides `SUBSETSUM` and its reductions to `PARTITION` and `LONELY`).

STATUS NOTE.  `PTime` is the project's stand-in for polynomial time (see `CxCore.lean`).  The statements of this file say that EXACT-ONE reduces, in `PTime`, to SUBSET-SUM, PARTITION and LONELY.  NPtm-hardness of EXACT-ONE (exactly one entry true per row, counted with multiplicity) is proved in `NPComplete.lean` (`npTm_polyRed_exact1`), together with `npTm_le_tcsp` (every `NPtm` language reduces to TCSP) and `lonely_np_complete`.  The NP-hardness of 3-SAT itself (a standalone Cook-Levin theorem to 3-SAT) is NOT formalised here: the Cook-Levin-style tableau targets TCSP, and TCSP to 3-SAT is not built.

* `XInst = List (List ℕ)`: rows of variable indices.  `EXACT1`: some `y : ℕ → Bool` makes exactly one entry of every row
  true, entries counted with multiplicity (an empty row is a no instance).
* `exactToSS I = (weights, target)`: variables = `dedupL I.flatten` (distinct variables, so the output length is at most the
  number of entries, polynomial in the binary size), base `B = (number of entries) + 2`, weight of `v` is
  `∑_r count v row_r * B^r`, target `∑_r B^r`.  No carries: every digit is at most the row length, below `B`.
* `digit_unique`: base-`B` digits below `B` are determined by the sum.
-/
import LRSpectrumFull.KarpSS

namespace LonelyCx

open LonelyNP Finset

/-- Exact-one instances: a list of rows of variable indices. -/
abbrev XInst := List (List ℕ)

/-- EXACT-ONE: some assignment makes exactly one entry of every row true (multiplicity counted). -/
def EXACT1 : Set XInst := {I | ∃ y : ℕ → Bool, ∀ r ∈ I, (r.filter y).length = 1}

/-- The digit base: strictly above every row length. -/
def Bs (I : XInst) : ℕ := I.flatten.length + 2

/-- Weight of variable `v`: `∑_r count v row_r * B^r` (the exponent is clipped at the number of rows, which changes
nothing on `(range n).zip I`; the clip makes the exponent polynomially bounded for every input). -/
def wtZ (I : XInst) (v : ℕ) : ℕ :=
  (((List.range I.length).zip I).map fun p => p.2.count v * Bs I ^ (I.length - (I.length - p.1))).sum

/-- Target: `∑_r B^r`. -/
def tgtZ (I : XInst) : ℕ :=
  (((List.range I.length).zip I).map fun p => Bs I ^ (I.length - (I.length - p.1))).sum

/-- The reduction map. -/
def exactToSS (I : XInst) : List ℕ × ℕ := ((dedupL I.flatten).map (wtZ I), tgtZ I)

/-! ## the digit lemma -/

theorem digit_unique (B n : ℕ) (hB : 2 ≤ B) (d e : ℕ → ℕ) (hd : ∀ r < n, d r < B) (he : ∀ r < n, e r < B)
    (h : ∑ r ∈ range n, d r * B ^ r = ∑ r ∈ range n, e r * B ^ r) : ∀ r < n, d r = e r := by
  induction n generalizing d e with
  | zero => intro r hr; omega
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have hf : ∀ f : ℕ → ℕ, ∑ r ∈ range n, f (r + 1) * B ^ (r + 1) = B * ∑ r ∈ range n, f (r + 1) * B ^ r := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hf d, hf e] at h
    simp only [pow_zero, mul_one] at h
    have hB0 : 0 < B := by omega
    have h0 : d 0 = e 0 := by
      have h1 := congrArg (· % B) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hd 0 (by omega)), Nat.mod_eq_of_lt (he 0 (by omega))] at h1
      exact h1
    rw [h0] at h
    have h2 : ∑ r ∈ range n, d (r + 1) * B ^ r = ∑ r ∈ range n, e (r + 1) * B ^ r :=
      Nat.eq_of_mul_eq_mul_left hB0 (by omega)
    intro r hr
    cases r with
    | zero => exact h0
    | succ r =>
      exact ih (fun r => d (r + 1)) (fun r => e (r + 1)) (fun r hr => hd _ (by omega))
        (fun r hr => he _ (by omega)) h2 r (by omega)

/-! ## list-sum helpers -/

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ r ∈ range n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem zip_range_eq' (l : List (List ℕ)) :
    (List.range l.length).zip l = (List.range l.length).map (fun j => (j, l.getD j [])) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp at h1
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, h1]

/-- Weight in Finset form. -/
def wt (I : XInst) (v : ℕ) : ℕ := ∑ r ∈ range I.length, (I.getD r []).count v * Bs I ^ r

theorem wtZ_eq (I : XInst) (v : ℕ) : wtZ I v = wt I v := by
  unfold wtZ wt
  rw [zip_range_eq', List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun r hr => ?_
  have : I.length - (I.length - r) = r := by have := Finset.mem_range.1 hr; omega
  simp [Function.comp, this]

theorem tgtZ_eq (I : XInst) : tgtZ I = ∑ r ∈ range I.length, 1 * Bs I ^ r := by
  unfold tgtZ
  rw [zip_range_eq', List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun r hr => ?_
  have : I.length - (I.length - r) = r := by have := Finset.mem_range.1 hr; omega
  simp [Function.comp, this]

theorem count_sum (S : Finset ℕ) (row : List ℕ) :
    ∑ v ∈ S, row.count v = (row.filter fun x => decide (x ∈ S)).length := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.filter_cons]
    by_cases ha : a ∈ S
    · simp [ha, Finset.sum_ite_eq, beq_iff_eq]
    · simp [ha, beq_iff_eq]

theorem getD_map_lt (vs : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < vs.length) :
    (vs.map f).getD i 0 = f (vs.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

/-- The key identity: a set `s` of variable positions has total weight the digit sum of the row counts of its
variable set. -/
theorem sum_wt (I : XInst) (vs : List ℕ) (hnd : vs.Nodup) (s : Finset ℕ) (hs : s ⊆ range vs.length) :
    ∑ i ∈ s, wt I (vs.getD i 0) =
      ∑ r ∈ range I.length,
        ((I.getD r []).filter fun x => decide (x ∈ s.image fun i => vs.getD i 0)).length * Bs I ^ r := by
  have hinj : Set.InjOn (fun i => vs.getD i 0) (s : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (hs hi)
    have hj' := Finset.mem_range.1 (hs hj)
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact (List.Nodup.getElem_inj_iff hnd).1 hij
  unfold wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← count_sum, Finset.sum_image hinj]

/-! ## the equivalence -/

theorem len_le_flatten (I : XInst) (row : List ℕ) (h : row ∈ I) : row.length ≤ I.flatten.length :=
  (List.sublist_flatten_of_mem h).length_le

theorem exact1_iff_subsetsum (I : XInst) : I ∈ EXACT1 ↔ exactToSS I ∈ SUBSETSUM := by
  set vs := dedupL I.flatten with hvs
  have hnd : vs.Nodup := dedupL_nodup _
  have hmem : ∀ x, x ∈ vs ↔ x ∈ I.flatten := dedupL_mem _
  have hlen : (exactToSS I).1.length = vs.length := by simp [exactToSS, hvs]
  have hget : ∀ i < vs.length, (exactToSS I).1.getD i 0 = wt I (vs.getD i 0) := by
    intro i hi
    rw [show (exactToSS I).1 = vs.map (wtZ I) from rfl, getD_map_lt _ _ _ hi, wtZ_eq]
  have hrow : ∀ r < I.length, I.getD r [] ∈ I := by
    intro r hr; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
  have hrowx : ∀ r < I.length, ∀ x ∈ I.getD r [], x ∈ vs := fun r hr x hx =>
    (hmem x).2 (List.mem_flatten.2 ⟨_, hrow r hr, hx⟩)
  show (∃ y : ℕ → Bool, ∀ r ∈ I, (r.filter y).length = 1) ↔
    ∃ s : Finset ℕ, s ⊆ Finset.range (exactToSS I).1.length ∧ ∑ i ∈ s, (exactToSS I).1.getD i 0 = (exactToSS I).2
  rw [hlen]
  have hsum : ∀ s : Finset ℕ, s ⊆ range vs.length →
      ∑ i ∈ s, (exactToSS I).1.getD i 0 = ∑ i ∈ s, wt I (vs.getD i 0) := fun s hs =>
    Finset.sum_congr rfl fun i hi => hget i (Finset.mem_range.1 (hs hi))
  have htg : (exactToSS I).2 = ∑ r ∈ range I.length, 1 * Bs I ^ r := tgtZ_eq I
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(range vs.length).filter fun i => y (vs.getD i 0) = true, Finset.filter_subset _ _, ?_⟩
    rw [hsum _ (Finset.filter_subset _ _), sum_wt I vs hnd _ (Finset.filter_subset _ _), htg]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    congr 1
    rw [← hy _ (hrow r hr')]
    congr 1
    apply List.filter_congr
    intro x hx
    have hxv := hrowx r hr' x hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.1 hxv
    have hjg : vs.getD j 0 = x := by rw [List.getD_eq_getElem _ _ hj, hjx]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hyi⟩, hix⟩
      rw [← hix]; exact hyi
    · intro hx'
      refine ⟨j, ⟨hj, by rw [hjg]; exact hx'⟩, hjg⟩
  · rintro ⟨s, hs, hsm⟩
    rw [hsum s hs, sum_wt I vs hnd s hs, htg] at hsm
    have hB : 2 ≤ Bs I := by unfold Bs; omega
    have hd := digit_unique (Bs I) I.length hB
      (fun r => ((I.getD r []).filter fun x => decide (x ∈ s.image fun i => vs.getD i 0)).length)
      (fun _ => 1)
      (fun r hr => by
        show (List.filter _ _).length < _
        have h1 := (List.length_filter_le (fun x => decide (x ∈ s.image fun i => vs.getD i 0)) (I.getD r []))
        have h2 := len_le_flatten I _ (hrow r hr)
        unfold Bs; omega)
      (fun r _ => by show 1 < Bs I; omega) hsm
    refine ⟨fun x => decide (x ∈ s.image fun i => vs.getD i 0), ?_⟩
    intro row hrowI
    obtain ⟨r, hr, hrr⟩ := List.mem_iff_getElem.1 hrowI
    have := hd r hr
    simp only at this
    rw [List.getD_eq_getElem _ _ hr, hrr] at this
    exact this

/-! ## PTime of the map -/

theorem length_le_psize {α : Type} [Enc α] (l : List α) : l.length ≤ psize l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [psize, enc, encList, D.size, List.length_cons] at ih ⊢
    omega

theorem ptime_Bs : PTime Bs :=
  ((PTime.list_length.comp' PTime.list_flatten).add' (PTime.const' 2))

theorem ptime_count : PTime fun x : ℕ × List ℕ => x.2.count x.1 := by
  have := PTime.list_count (α := ℕ) (β := ℕ) (c := fun y : ℕ × ℕ => decide (y.2 = y.1))
    (PTime.beq' PTime.snd' PTime.fst')
  refine this.of_eq fun x => ?_
  obtain ⟨v, row⟩ := x
  simp only [List.count_eq_length_filter]
  congr 1

/-- Clipped exponent `Bs I ^ (min r n)` on `((I, v), (r, row))`. -/
theorem ptime_powTerm : PTime fun z : (XInst × ℕ) × (ℕ × List ℕ) =>
    Bs z.1.1 ^ (z.1.1.length - (z.1.1.length - z.2.1)) := by
  have hI : PTime fun z : (XInst × ℕ) × (ℕ × List ℕ) => z.1.1 := PTime.fst'.comp' PTime.fst'
  have hk : PTime fun z : (XInst × ℕ) × (ℕ × List ℕ) => z.1.1.length - (z.1.1.length - z.2.1) :=
    (PTime.list_length.comp' hI).sub' ((PTime.list_length.comp' hI).sub' (PTime.fst'.comp' PTime.snd'))
  have hkb : PolyBdd psize fun z : (XInst × ℕ) × (ℕ × List ℕ) => z.1.1.length - (z.1.1.length - z.2.1) := by
    refine PolyBdd.of_le_psize hI 0 fun z => ?_
    have := length_le_psize z.1.1
    omega
  exact PTime.nat_pow_bdd (ptime_Bs.comp' hI) hk hkb

theorem ptime_wtZ : PTime fun a : XInst × ℕ => wtZ a.1 a.2 := by
  have hI : PTime fun z : (XInst × ℕ) × (ℕ × List ℕ) => z.1.1 := PTime.fst'.comp' PTime.fst'
  have hc : PTime fun z : (XInst × ℕ) × (ℕ × List ℕ) => z.2.2.count z.1.2 :=
    ptime_count.comp' ((PTime.snd'.comp' PTime.fst').pair' (PTime.snd'.comp' PTime.snd'))
  have hterm := hc.mul' ptime_powTerm
  have hl : PTime fun a : XInst × ℕ => (List.range a.1.length).zip a.1 := PTime.list_enum.comp' PTime.fst'
  exact (PTime.list_sum.comp' (PTime.map' hterm hl))

theorem ptime_tgtZ : PTime tgtZ := by
  have hl : PTime fun I : XInst => (List.range I.length).zip I := PTime.list_enum
  have hterm : PTime fun z : XInst × (ℕ × List ℕ) => Bs z.1 ^ (z.1.length - (z.1.length - z.2.1)) := by
    have hI : PTime fun z : XInst × (ℕ × List ℕ) => z.1 := PTime.fst'
    have hk : PTime fun z : XInst × (ℕ × List ℕ) => z.1.length - (z.1.length - z.2.1) :=
      (PTime.list_length.comp' hI).sub' ((PTime.list_length.comp' hI).sub' (PTime.fst'.comp' PTime.snd'))
    have hkb : PolyBdd psize fun z : XInst × (ℕ × List ℕ) => z.1.length - (z.1.length - z.2.1) := by
      refine PolyBdd.of_le_psize hI 0 fun z => ?_
      have := length_le_psize z.1
      omega
    exact PTime.nat_pow_bdd (ptime_Bs.comp' hI) hk hkb
  exact PTime.list_sum.comp' (PTime.map' hterm hl)

theorem ptime_exactToSS : PTime exactToSS := by
  have hv : PTime fun I : XInst => dedupL I.flatten := PTime.dedupL.comp' PTime.list_flatten
  have h1 : PTime fun I : XInst => (dedupL I.flatten).map fun v => wtZ I v :=
    PTime.map' (f := fun p : XInst × ℕ => wtZ p.1 p.2) ptime_wtZ hv
  exact h1.pair' ptime_tgtZ

theorem exact1_polyRed_subsetSum : PolyRed EXACT1 SUBSETSUM :=
  ⟨exactToSS, ptime_exactToSS, exact1_iff_subsetsum⟩

theorem exact1_polyRed_partition : PolyRed EXACT1 PARTITION :=
  exact1_polyRed_subsetSum.trans subsetSum_polyRed_partition

theorem exact1_polyRed_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) : PolyRed EXACT1 LONELY :=
  exact1_polyRed_subsetSum.trans (subsetSum_polyRed_LONELY δ h0 h1)

#print axioms digit_unique
#print axioms ptime_exactToSS
#print axioms exact1_iff_subsetsum
#print axioms exact1_polyRed_subsetSum
#print axioms exact1_polyRed_partition
#print axioms exact1_polyRed_LONELY

end LonelyCx
