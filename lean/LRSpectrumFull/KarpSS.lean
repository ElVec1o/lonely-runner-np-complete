/-
# Karp track K1: SUBSET-SUM to PARTITION; part of the Lean-checked route to the NP-hardness of LONELY (NPtm-hardness is assembled in `NPComplete.lean`)

Imports `CxRed` (which provides `PARTITION`, `partition_polyRed_LONELY`, and the `PTime` tools).

STATUS NOTE.  `PTime` is the project's stand-in for polynomial time (see `CxCore.lean`).  The statements of this file say that SUBSET-SUM reduces, in `PTime`, to PARTITION and to `LONELY`.  NPtm-hardness of SUBSET-SUM is proved in `NPComplete.lean` (`npTm_polyRed_subsetSum`), together with `npTm_le_tcsp` (every `NPtm` language reduces to TCSP) and `lonely_np_complete`.  The NP-hardness of 3-SAT itself (a standalone Cook-Levin theorem to 3-SAT) is NOT formalised here: the Cook-Levin-style tableau targets TCSP, and TCSP to 3-SAT is not built.

* `SUBSETSUM`: instances `(a, t)`, yes iff some set of indices has `a`-sum `t`.
* `ssMap (a, t) = a ++ [|S - 2t|]` with `S = a.sum` (Nat truncated subtraction twice).
* `subsetSum_iff_partition`, `subsetSum_polyRed_partition`, `subsetSum_polyRed_LONELY`.
-/
import LRSpectrumFull.CxRed

namespace LonelyCx

open LonelyNP Finset

/-- SUBSET-SUM: a list of naturals and a target; yes iff some set of indices (inside the list) sums to the target. -/
def SUBSETSUM : Set (List ℕ × ℕ) :=
  {x | ∃ s : Finset ℕ, s ⊆ Finset.range x.1.length ∧ ∑ i ∈ s, x.1.getD i 0 = x.2}

/-- The padding map: append `|S - 2t|`. -/
def ssMap (x : List ℕ × ℕ) : List ℕ :=
  x.1 ++ [(2 * x.2 - x.1.sum) + (x.1.sum - 2 * x.2)]

theorem ptime_ssMap : PTime ssMap := by
  have hS : PTime fun x : List ℕ × ℕ => x.1.sum := PTime.list_sum.comp' PTime.fst'
  have h2t : PTime fun x : List ℕ × ℕ => 2 * x.2 := (PTime.const' 2).mul' PTime.snd'
  have hd : PTime fun x : List ℕ × ℕ => (2 * x.2 - x.1.sum) + (x.1.sum - 2 * x.2) :=
    (h2t.sub' hS).add' (hS.sub' h2t)
  exact PTime.list_append.comp' (PTime.fst'.pair' (PTime.singleton.comp' hd))

/-! ## index shift -/

theorem sum_Icc_shift (g : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Icc 1 n, g i = ∑ i ∈ range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem part_iff (l : List ℕ) : l ∈ PARTITION ↔
    ∃ τ : ℕ → ℤ, (∀ i < l.length, τ i = 1 ∨ τ i = -1) ∧
      ∑ i ∈ range l.length, τ i * (l.getD i 0 : ℤ) = 0 := by
  show PartitionYes _ _ ↔ _
  unfold PartitionYes
  constructor
  · rintro ⟨σ, h1, h2⟩
    refine ⟨fun i => σ (i + 1), fun i hi => h1 (i + 1) (by simp [Finset.mem_Icc]; omega), ?_⟩
    rw [sum_Icc_shift (fun i => σ i * ((l.getD (i - 1) 0 : ℕ) : ℤ))] at h2
    simpa using h2
  · rintro ⟨τ, h1, h2⟩
    refine ⟨fun i => τ (i - 1), fun i hi => h1 (i - 1) (by simp [Finset.mem_Icc] at hi; omega), ?_⟩
    rw [sum_Icc_shift (fun i => τ (i - 1) * ((l.getD (i - 1) 0 : ℕ) : ℤ))]
    simpa using h2

theorem sum_getD (l : List ℕ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih]; omega

/-- Signed sums by the plus-set. -/
theorem signed_sum (a : List ℕ) (τ : ℕ → ℤ) (h : ∀ i < a.length, τ i = 1 ∨ τ i = -1) :
    ∑ i ∈ range a.length, τ i * (a.getD i 0 : ℤ) =
      2 * ((∑ i ∈ (range a.length).filter (fun i => τ i = 1), a.getD i 0 : ℕ) : ℤ) - (a.sum : ℤ) := by
  have e : ∀ i ∈ range a.length, τ i * (a.getD i 0 : ℤ) =
      2 * (if τ i = 1 then (a.getD i 0 : ℤ) else 0) - (a.getD i 0 : ℤ) := by
    intro i hi
    rcases h i (Finset.mem_range.1 hi) with h1 | h1 <;> simp [h1] <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [← sum_getD a]
  push_cast; rfl

theorem dcast (S t : ℕ) :
    (((2 * t - S) + (S - 2 * t) : ℕ) : ℤ) = |(S : ℤ) - 2 * t| := by
  rcases abs_cases ((S : ℤ) - 2 * t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

theorem subsetSum_iff_partition (x : List ℕ × ℕ) : x ∈ SUBSETSUM ↔ ssMap x ∈ PARTITION := by
  obtain ⟨a, t⟩ := x
  change (∃ s : Finset ℕ, s ⊆ Finset.range a.length ∧ ∑ i ∈ s, a.getD i 0 = t) ↔ _
  rw [part_iff]
  have hlen : (ssMap (a, t)).length = a.length + 1 := by simp [ssMap]
  set d : ℕ := (2 * t - a.sum) + (a.sum - 2 * t) with hd
  have hd' : (d : ℤ) = |(a.sum : ℤ) - 2 * t| := dcast _ _
  have hget : ∀ i < a.length, (ssMap (a, t)).getD i 0 = a.getD i 0 := by
    intro i hi
    show (a ++ [d]).getD i 0 = a.getD i 0
    exact List.getD_append _ _ _ _ hi
  have hgetn : (ssMap (a, t)).getD a.length 0 = d := by
    show (a ++ [d]).getD a.length 0 = d
    rw [List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  have hsplit : ∀ τ : ℕ → ℤ, ∑ i ∈ range (ssMap (a, t)).length, τ i * ((ssMap (a, t)).getD i 0 : ℤ)
      = ∑ i ∈ range a.length, τ i * (a.getD i 0 : ℤ) + τ a.length * (d : ℤ) := by
    intro τ
    rw [hlen, Finset.sum_range_succ, hgetn]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hget i (Finset.mem_range.1 hi)]
  simp only [hsplit]
  simp only [hlen]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε * (d : ℤ) = (a.sum : ℤ) - 2 * t := by
      rw [hd']
      rcases abs_cases ((a.sum : ℤ) - 2 * t) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    refine ⟨fun i => if i = a.length then ε else if i ∈ s then 1 else -1, ?_, ?_⟩
    · intro i hi
      by_cases h1 : i = a.length
      · simp [h1, hε]
      · by_cases h2 : i ∈ s <;> simp [h1, h2]
    · have hpm : ∀ i < a.length, (fun i => if i = a.length then ε else if i ∈ s then (1 : ℤ) else -1) i = 1 ∨
          (fun i => if i = a.length then ε else if i ∈ s then (1 : ℤ) else -1) i = -1 := by
        intro i hi
        have : i ≠ a.length := by omega
        by_cases h2 : i ∈ s <;> simp [this, h2]
      rw [signed_sum a _ hpm]
      have hf : (range a.length).filter (fun i => (fun i => if i = a.length then ε else if i ∈ s then (1 : ℤ) else -1) i = 1) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, h⟩
          have : i ≠ a.length := by omega
          by_contra hn
          simp [this, hn] at h
        · intro hi
          have hi' := Finset.mem_range.1 (hs hi)
          have : i ≠ a.length := by omega
          exact ⟨hi', by simp [this, hi]⟩
      rw [hf, hsum]
      simp only [eq_self_iff_true, if_true, ite_true]
      rw [hεd]; ring
  · rintro ⟨τ, hτ, hz⟩
    have hpm : ∀ i < a.length, τ i = 1 ∨ τ i = -1 := fun i hi => hτ i (by omega)
    rw [signed_sum a τ hpm] at hz
    set s := (range a.length).filter (fun i => τ i = 1) with hsdef
    have hns := Finset.sum_filter_add_sum_filter_not (range a.length) (fun i => τ i = 1) (fun i => a.getD i 0)
    rw [sum_getD, ← hsdef] at hns
    have hτn := hτ a.length (by omega)
    rcases abs_cases ((a.sum : ℤ) - 2 * t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hd', h] at hz <;>
      rcases hτn with h3 | h3 <;> rw [h3] at hz
    · exact ⟨s, Finset.filter_subset _ _, by omega⟩
    · exact ⟨(range a.length).filter (fun i => ¬ τ i = 1), Finset.filter_subset _ _, by omega⟩
    · exact ⟨(range a.length).filter (fun i => ¬ τ i = 1), Finset.filter_subset _ _, by omega⟩
    · exact ⟨s, Finset.filter_subset _ _, by omega⟩

theorem subsetSum_polyRed_partition : PolyRed SUBSETSUM PARTITION :=
  ⟨ssMap, ptime_ssMap, subsetSum_iff_partition⟩

/-- Composition with the existing reduction `PARTITION → LONELY` (at any rational `0 < δ < 1/2`; the
target set `LONELY` is the language of `LInst` of `CxNP`). -/
theorem subsetSum_polyRed_LONELY (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    PolyRed SUBSETSUM LONELY :=
  subsetSum_polyRed_partition.trans (partition_polyRed_LONELY δ h0 h1)

#print axioms ptime_ssMap
#print axioms subsetSum_iff_partition
#print axioms subsetSum_polyRed_partition
#print axioms subsetSum_polyRed_LONELY

end LonelyCx
