import LRSpectrumFull.LonelyNPWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counting core of the deterministic search below `1/(2n)`

Conventions as in `LonelyNP`.  For a speed `v` and `δ > 0` let `B v δ = {t | dist1 (t v) < δ}`, the
set of times at which runner `v` is closer than `δ` to the origin; it is open.

* `vol_arcs_le`: for `0 < δ ≤ 1/2` and `v ≥ 1`, the Lebesgue measure of `B v δ ∩ [0,1)` is at most
  `2δ` (the arcs about `s/v`, the two arcs at the ends of `[0,1)` being halves).
* `exists_dyadic_good_of_cover`: the method of conditional expectations on dyadic intervals.
  If measurable sets `C v` (`v ∈ V`) cover every bad time of `[0,1)` and have total measure
  `< 1` in `[0,1)`, then for every depth `J` some dyadic interval `[a/2^J, (a+1)/2^J)` contains a
  good time.  (The halving choice is by comparing the two half measures.)
* `exists_dyadic_good`: the instance `C v = B v δ` when `2 |V| δ < 1`; `lonely_of_union_bound`
  is the resulting plain existence statement `Lonely V δ`.
* `good_candidate`: if `[x0, x1)` contains a good time, then one of `x0` and the right ends
  `(s + δ)/v` of arcs lying in `[x0, x1)` is itself good; `cand_unique`: for `v (x1 - x0) ≤ 1`
  there is at most one such arc end per speed `v`, so at most `|V| + 1` candidates are tested.
Running times are not formalised.
-/

open Finset MeasureTheory Set

namespace LonelyNP

/-- Times at which speed `v` is within `δ` of the origin. -/
def B (v : ℕ) (δ : ℝ) : Set ℝ := {t | dist1 (t * v) < δ}

lemma B_open (v : ℕ) (δ : ℝ) : IsOpen (B v δ) :=
  isOpen_lt (dist1_continuous.comp (continuous_id.mul continuous_const)) continuous_const

lemma B_meas (v : ℕ) (δ : ℝ) : MeasurableSet (B v δ) := (B_open v δ).measurableSet

lemma dist1_le_abs_sub (y : ℝ) (n : ℤ) : dist1 y ≤ |y - n| := round_le y n

/-! ### Measure of the arcs -/

/-- The part of `B v δ` in `[0,1)` is covered by the two end pieces and the interior arcs. -/
lemma B_subset (v : ℕ) (hv : 0 < v) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    B v δ ∩ Ico 0 1 ⊆ Ico 0 (δ / v) ∪ (⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v))
      ∪ Ioo (1 - δ / v) 1 := by
  rintro t ⟨htB, ht0, ht1⟩
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hB : |t * v - round (t * v)| < δ := htB
  rw [abs_lt] at hB
  have htv0 : 0 ≤ t * v := mul_nonneg ht0 hvr.le
  have htv1 : t * v < v := by nlinarith
  set s := round (t * v) with hs
  have hs0 : (0 : ℤ) ≤ s := by
    have : (-1 : ℝ) < s := by linarith [hB.2]
    have : (-1 : ℤ) < s := by exact_mod_cast this
    omega
  have hsv : s ≤ (v : ℤ) := by
    have : (s : ℝ) < v + 1 := by linarith [hB.1]
    have : s < (v : ℤ) + 1 := by exact_mod_cast this
    omega
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · left; left
    rw [← h0] at hB
    simp only [Int.cast_zero, sub_zero] at hB
    refine ⟨ht0, ?_⟩
    rw [lt_div_iff₀ hvr]; linarith [hB.2]
  · rcases eq_or_lt_of_le hsv with h1 | h1
    · right
      rw [h1] at hB
      simp only [Int.cast_natCast] at hB
      rw [Set.mem_Ioo]; refine ⟨?_, ht1⟩
      have h4 : 1 - t < δ / v := by rw [lt_div_iff₀ hvr]; nlinarith [hB.1]
      linarith
    · left; right
      simp only [mem_iUnion]
      refine ⟨s, by rw [Finset.mem_Ico]; exact ⟨h0, h1⟩, ?_⟩
      rw [Set.mem_Ioo, div_lt_iff₀ hvr, lt_div_iff₀ hvr]
      constructor <;> linarith [hB.1, hB.2]

lemma vol_inner_le (v : ℕ) (hv : 0 < v) (δ : ℝ) :
    volume (⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v))
      ≤ ENNReal.ofReal (((v : ℝ) - 1) * (2 * δ / v)) := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hc : (((v : ℤ) - 1).toNat : ℝ) = (v : ℝ) - 1 := by
    have : (((v : ℤ) - 1).toNat : ℤ) = (v : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((((v : ℤ) - 1).toNat : ℤ) : ℝ) = (((v : ℤ) - 1 : ℤ) : ℝ) := by rw [this]
    simpa using h2
  have h3 : ((((v : ℤ) - 1).toNat : ℕ) : ENNReal) = ENNReal.ofReal ((v : ℝ) - 1) := by
    rw [← hc, ENNReal.ofReal_natCast]
  have h0 : (0 : ℝ) ≤ (v : ℝ) - 1 := by linarith
  calc _ ≤ ∑ s ∈ Finset.Ico (1 : ℤ) v, ENNReal.ofReal (2 * δ / v) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro s _
        rw [Real.volume_Ioo]
        apply le_of_eq; congr 1; ring
    _ = ENNReal.ofReal (((v : ℝ) - 1) * (2 * δ / v)) := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, h3, ← ENNReal.ofReal_mul h0]

lemma vol_arcs_le (v : ℕ) (hv : 0 < v) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    volume (B v δ ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * δ) := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hd : 0 ≤ δ / v := by positivity
  have h0 : (0 : ℝ) ≤ ((v : ℝ) - 1) * (2 * δ / v) := mul_nonneg (by linarith) (by positivity)
  calc volume (B v δ ∩ Ico 0 1)
      ≤ volume (Ico 0 (δ / v) ∪ (⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v))
          ∪ Ioo (1 - δ / v) 1) := measure_mono (B_subset v hv δ hδ hδ2)
    _ ≤ volume (Ico (0:ℝ) (δ / v)) + volume (⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v))
          + volume (Ioo (1 - δ / v) (1:ℝ)) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (δ / v) + ENNReal.ofReal (((v : ℝ) - 1) * (2 * δ / v))
          + ENNReal.ofReal (δ / v) := by
        refine add_le_add (add_le_add ?_ (vol_inner_le v hv δ)) ?_
        · rw [Real.volume_Ico]; simp
        · rw [Real.volume_Ioo]; apply le_of_eq; congr 1; ring
    _ = ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_add hd h0, ← ENNReal.ofReal_add (add_nonneg hd h0) hd]
        congr 1
        field_simp
        ring

/-! ### Halving (method of conditional expectations on dyadic intervals) -/

/-- The dyadic interval `[a/2^J, (a+1)/2^J)`. -/
def dyad (J a : ℕ) : Set ℝ := Ico ((a : ℝ) / 2 ^ J) (((a : ℝ) + 1) / 2 ^ J)

theorem halving (μ : Set ℝ → ℝ)
    (hadd : ∀ a b c : ℝ, a ≤ b → b ≤ c → μ (Ico a c) = μ (Ico a b) + μ (Ico b c))
    (h0 : μ (Ico 0 1) < 1) :
    ∀ J : ℕ, ∃ a : ℕ, a < 2 ^ J ∧ μ (dyad J a) < 1 / 2 ^ J := by
  intro J
  induction J with
  | zero => exact ⟨0, by norm_num, by simpa [dyad] using h0⟩
  | succ J ih =>
    obtain ⟨a, ha, hμ⟩ := ih
    have hp : (0 : ℝ) < 2 ^ J := by positivity
    have e1 : dyad (J + 1) (2 * a) = Ico ((a : ℝ) / 2 ^ J) ((2 * (a : ℝ) + 1) / 2 ^ (J + 1)) := by
      unfold dyad; push_cast
      rw [show (2 * (a : ℝ)) / 2 ^ (J + 1) = (a : ℝ) / 2 ^ J by rw [pow_succ]; field_simp]
    have e2 : dyad (J + 1) (2 * a + 1) = Ico ((2 * (a : ℝ) + 1) / 2 ^ (J + 1)) (((a : ℝ) + 1) / 2 ^ J) := by
      unfold dyad; push_cast
      rw [show (2 * (a : ℝ) + 1 + 1) / 2 ^ (J + 1) = ((a : ℝ) + 1) / 2 ^ J by rw [pow_succ]; field_simp; ring]
    have hsplit : μ (dyad J a) = μ (dyad (J + 1) (2 * a)) + μ (dyad (J + 1) (2 * a + 1)) := by
      rw [e1, e2]
      unfold dyad
      apply hadd
      · rw [div_le_div_iff₀ hp (by positivity), pow_succ]
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) J, (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
      · rw [div_le_div_iff₀ (by positivity) hp, pow_succ]
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) J, (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    have hq : 1 / (2 : ℝ) ^ (J + 1) = (1 / 2 ^ J) / 2 := by rw [pow_succ]; field_simp
    by_cases hc : μ (dyad (J + 1) (2 * a)) ≤ μ (dyad (J + 1) (2 * a + 1))
    · refine ⟨2 * a, by rw [pow_succ]; omega, ?_⟩
      rw [hq]; linarith
    · push_neg at hc
      refine ⟨2 * a + 1, by rw [pow_succ]; omega, ?_⟩
      rw [hq]; linarith

/-- The total measure of the sets `C v` inside the interval `I`. -/
noncomputable def muC (V : Finset ℕ) (C : ℕ → Set ℝ) (I : Set ℝ) : ℝ :=
  ∑ v ∈ V, (volume (C v ∩ I)).toReal

lemma muC_add (V : Finset ℕ) (C : ℕ → Set ℝ) (hC : ∀ v, MeasurableSet (C v)) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) : muC V C (Ico a c) = muC V C (Ico a b) + muC V C (Ico b c) := by
  unfold muC
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hU : C v ∩ Ico a c = (C v ∩ Ico a b) ∪ (C v ∩ Ico b c) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico hab hbc]
  have hD : Disjoint (C v ∩ Ico a b) (C v ∩ Ico b c) :=
    (Ico_disjoint_Ico_same (a := a) (b := b) (c := c)).mono inter_subset_right inter_subset_right
  rw [hU, measure_union hD ((hC v).inter measurableSet_Ico)]
  apply ENNReal.toReal_add
  · exact ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  · exact ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)

theorem exists_dyadic_good_of_cover (V : Finset ℕ) (C : ℕ → Set ℝ) (hC : ∀ v, MeasurableSet (C v))
    {δ : ℝ}
    (hcover : ∀ t ∈ Ico (0 : ℝ) 1, (∃ v ∈ V, dist1 (t * v) < δ) → ∃ v ∈ V, t ∈ C v)
    (hsum : ∑ v ∈ V, (volume (C v ∩ Ico 0 1)).toReal < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  obtain ⟨a, ha, hμ⟩ := halving (muC V C) (muC_add V C hC) (by simpa [muC] using hsum) J
  refine ⟨a, ha, ?_⟩
  by_contra hne
  push_neg at hne
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hI : dyad J a ⊆ Ico 0 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    rw [div_le_one hp]
    have : ((a : ℝ) + 1) ≤ 2 ^ J := by exact_mod_cast ha
    exact this
  have hsub : dyad J a ⊆ ⋃ v ∈ V, (C v ∩ dyad J a) := by
    intro t ht
    obtain ⟨v, hv, hlt⟩ : ∃ v ∈ V, dist1 (t * v) < δ := by
      by_contra hh
      push_neg at hh
      exact absurd (hne t ht) (by push_neg; exact hh)
    obtain ⟨w, hw, htw⟩ := hcover t (hI ht) ⟨v, hv, hlt⟩
    simp only [mem_iUnion]
    exact ⟨w, hw, htw, ht⟩
  have hvol : volume (dyad J a) = ENNReal.ofReal (1 / 2 ^ J) := by
    unfold dyad; rw [Real.volume_Ico]; congr 1; field_simp; ring
  have h1 : volume (dyad J a) ≤ ∑ v ∈ V, volume (C v ∩ dyad J a) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hfin : ∀ v ∈ V, volume (C v ∩ dyad J a) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have h2 : 1 / (2 : ℝ) ^ J ≤ muC V C (dyad J a) := by
    unfold muC
    rw [← ENNReal.toReal_sum hfin]
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) (hvol ▸ h1)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

/-! ### The union bound -/

theorem exists_dyadic_good (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hn : (V.card : ℝ) * (2 * δ) < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  apply exists_dyadic_good_of_cover V (fun v => B v δ) (fun v => B_meas v δ) (δ := δ)
  · intro t _ ⟨v, hv, hlt⟩
    exact ⟨v, hv, hlt⟩
  · calc ∑ v ∈ V, (volume (B v δ ∩ Ico 0 1)).toReal ≤ ∑ v ∈ V, 2 * δ := by
          apply Finset.sum_le_sum
          intro v hv
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol_arcs_le v (hpos v hv) δ hδ hδ2)
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
      _ = (V.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := hn

/-- Union bound: `2 n δ < 1` (`0 < δ ≤ 1/2`) makes `V` `δ`-lonely. -/
theorem lonely_of_union_bound (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hn : (V.card : ℝ) * (2 * δ) < 1) : Lonely V δ := by
  obtain ⟨a, _, t, _, ht⟩ := exists_dyadic_good V hpos hδ hδ2 hn 0
  exact ⟨t, ht⟩

/-! ### The threshold `1/(2n)` itself: trimming the end pieces of the arcs -/

lemma inner_subset (v : ℕ) (hv : 0 < v) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    B v δ ∩ Ico 0 1 ∩ Icc (δ / v) (1 - δ / v) ⊆
      ⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v) := by
  rintro t ⟨hB, hc1, hc2⟩
  rcases B_subset v hv δ hδ hδ2 hB with (h | h) | h
  · exact absurd h.2 (not_lt.2 hc1)
  · exact h
  · exact absurd h.1 (not_lt.2 hc2)

/-- The trimmed arcs: all of `B v δ` for the least speed, and `B v δ` without its two end
pieces for the other speeds. -/
def Ct (vmin : ℕ) (δ : ℝ) (v : ℕ) : Set ℝ :=
  if v = vmin then B v δ else B v δ ∩ Icc (δ / v) (1 - δ / v)

lemma Ct_meas (vmin : ℕ) (δ : ℝ) (v : ℕ) : MeasurableSet (Ct vmin δ v) := by
  unfold Ct
  split_ifs
  · exact B_meas v δ
  · exact (B_meas v δ).inter measurableSet_Icc

lemma vol_Ct_ne (vmin v : ℕ) (hv : 0 < v) (hne : v ≠ vmin) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (volume (Ct vmin δ v ∩ Ico 0 1)).toReal ≤ 2 * δ - 2 * δ / v := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have h0 : (0 : ℝ) ≤ ((v : ℝ) - 1) * (2 * δ / v) := mul_nonneg (by linarith) (by positivity)
  have hsub : Ct vmin δ v ∩ Ico 0 1 ⊆
      ⋃ s ∈ Finset.Ico (1 : ℤ) v, Ioo (((s : ℝ) - δ) / v) (((s : ℝ) + δ) / v) := by
    intro t ht
    simp only [Ct, if_neg hne] at ht
    exact inner_subset v hv δ hδ hδ2 ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans (vol_inner_le v hv δ))
  rw [ENNReal.toReal_ofReal h0] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

lemma vol_Ct_eq (vmin : ℕ) (hv : 0 < vmin) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (volume (Ct vmin δ vmin ∩ Ico 0 1)).toReal ≤ 2 * δ := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol_arcs_le vmin hv δ hδ hδ2)
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  simpa [Ct] using h1

theorem exists_dyadic_good_le (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card)
    {δ : ℝ} (hδ : 0 < δ) (hn : (V.card : ℝ) * (2 * δ) ≤ 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  set vmin := V.min' hne with hvmin
  have hmin_mem : vmin ∈ V := Finset.min'_mem V hne
  have hmin_le : ∀ v ∈ V, vmin ≤ v := fun v hv => Finset.min'_le V v hv
  have hc2 : (2 : ℝ) ≤ V.card := by exact_mod_cast hcard
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  have hvminpos := hpos vmin hmin_mem
  have hvminr : (0 : ℝ) < vmin := by exact_mod_cast hvminpos
  apply exists_dyadic_good_of_cover V (Ct vmin δ) (Ct_meas vmin δ) (δ := δ)
  · intro t ht ⟨v, hv, hlt⟩
    obtain ⟨ht0, ht1⟩ := ht
    by_cases hvv : v = vmin
    · refine ⟨v, hv, ?_⟩
      simp only [Ct, if_pos hvv]; exact hlt
    · by_cases hin : t ∈ Icc (δ / v) (1 - δ / v)
      · refine ⟨v, hv, ?_⟩
        simp only [Ct, if_neg hvv]; exact ⟨hlt, hin⟩
      · refine ⟨vmin, hmin_mem, ?_⟩
        simp only [Ct, if_pos rfl]
        have hvr : (0 : ℝ) < v := by exact_mod_cast hpos v hv
        have hle : (vmin : ℝ) ≤ v := by exact_mod_cast hmin_le v hv
        have hdiv : δ / v ≤ δ / vmin := div_le_div_of_nonneg_left hδ.le hvminr hle
        show dist1 (t * vmin) < δ
        by_cases hlow : t < δ / v
        · have : t * vmin < δ := by
            have : t < δ / vmin := lt_of_lt_of_le hlow hdiv
            rwa [lt_div_iff₀ hvminr] at this
          calc dist1 (t * vmin) ≤ |t * vmin - ((0 : ℤ) : ℝ)| := dist1_le_abs_sub _ 0
            _ = t * vmin := by rw [Int.cast_zero, sub_zero]; exact abs_of_nonneg (mul_nonneg ht0 hvminr.le)
            _ < δ := this
        · have hhigh : 1 - δ / v < t := by
            by_contra hh
            exact hin ⟨not_lt.1 hlow, not_lt.1 hh⟩
          have : (1 - t) * vmin < δ := by
            have : 1 - t < δ / vmin := by linarith
            rwa [lt_div_iff₀ hvminr] at this
          calc dist1 (t * vmin) ≤ |t * vmin - ((vmin : ℤ) : ℝ)| := dist1_le_abs_sub _ vmin
            _ = (1 - t) * vmin := by
                rw [show t * (vmin : ℝ) - ((vmin : ℤ) : ℝ) = -((1 - t) * vmin) by push_cast; ring,
                  abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hvminr.le)]
            _ < δ := this
  · have hsplit := Finset.add_sum_erase V (fun v => (volume (Ct vmin δ v ∩ Ico 0 1)).toReal) hmin_mem
    rw [← hsplit]
    have hb1 := vol_Ct_eq vmin hvminpos δ hδ hδ2
    have hb2 : ∑ v ∈ V.erase vmin, (volume (Ct vmin δ v ∩ Ico 0 1)).toReal
        ≤ ∑ v ∈ V.erase vmin, (2 * δ - 2 * δ / v) := by
      apply Finset.sum_le_sum
      intro v hv
      exact vol_Ct_ne vmin v (hpos v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv) δ hδ hδ2
    have hpos2 : 0 < ∑ v ∈ V.erase vmin, 2 * δ / (v : ℝ) := by
      apply Finset.sum_pos
      · intro v hv
        have : (0 : ℝ) < v := by exact_mod_cast hpos v (Finset.mem_of_mem_erase hv)
        positivity
      · apply Finset.card_pos.1
        rw [Finset.card_erase_of_mem hmin_mem]; omega
    have hcardE : ((V.erase vmin).card : ℝ) = V.card - 1 := by
      rw [Finset.card_erase_of_mem hmin_mem, Nat.cast_sub (by omega)]; simp
    have hsum : ∑ v ∈ V.erase vmin, (2 * δ - 2 * δ / (v : ℝ))
        = ((V.card : ℝ) - 1) * (2 * δ) - ∑ v ∈ V.erase vmin, 2 * δ / (v : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardE]
    linarith

/-- Existence form for the threshold `n δ ≤ 1/2`: `V` with `n ≥ 2` speeds is `δ`-lonely. -/
theorem lonely_of_union_bound_le (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card)
    {δ : ℝ} (hδ : 0 < δ) (hn : (V.card : ℝ) * (2 * δ) ≤ 1) : Lonely V δ := by
  obtain ⟨a, _, t, _, ht⟩ := exists_dyadic_good_le V hpos hcard hδ hn 0
  exact ⟨t, ht⟩


/-! ### Last step: the finite list of candidates -/

theorem good_candidate (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {δ x0 x1 t : ℝ} (hδ : 0 < δ)
    (hx0 : x0 ≤ t) (hx1 : t < x1) (hg : ∀ v ∈ V, δ ≤ dist1 (t * v)) :
    ∃ c : ℝ, (c = x0 ∨ ∃ v ∈ V, ∃ s : ℤ, c = ((s : ℝ) + δ) / v) ∧ x0 ≤ c ∧ c < x1 ∧
      ∀ v ∈ V, δ ≤ dist1 (c * v) := by
  classical
  let S : Finset ℝ := insert x0 (V.biUnion fun v =>
    (Finset.Icc ⌈(v : ℝ) * x0 - δ⌉ ⌊(v : ℝ) * t - δ⌋).image fun s : ℤ => ((s : ℝ) + δ) / v)
  have hS : S.Nonempty := ⟨x0, Finset.mem_insert_self _ _⟩
  have hmem : ∀ c ∈ S, (c = x0 ∨ ∃ v ∈ V, ∃ s : ℤ, c = ((s : ℝ) + δ) / v) ∧ x0 ≤ c ∧ c ≤ t := by
    intro c hc
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hc
    rcases hc with rfl | ⟨v, hv, s, ⟨hs1, hs2⟩, rfl⟩
    · exact ⟨Or.inl rfl, le_rfl, hx0⟩
    · have hvr : (0 : ℝ) < v := by exact_mod_cast hpos v hv
      refine ⟨Or.inr ⟨v, hv, s, rfl⟩, ?_, ?_⟩
      · rw [le_div_iff₀ hvr]
        have := Int.ceil_le.1 hs1
        linarith
      · rw [div_le_iff₀ hvr]
        have := Int.le_floor.1 hs2
        linarith
  set c := S.max' hS with hc
  have hcS : c ∈ S := Finset.max'_mem S hS
  obtain ⟨hc1, hc2, hc3⟩ := hmem c hcS
  refine ⟨c, hc1, hc2, lt_of_le_of_lt hc3 hx1, ?_⟩
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hvr : (0 : ℝ) < v := by exact_mod_cast hpos v hv
  have hB : |c * v - round (c * v)| < δ := hlt
  rw [abs_lt] at hB
  set s' := round (c * v) with hs'
  have hcv : c * v ≤ t * v := mul_le_mul_of_nonneg_right hc3 hvr.le
  have hxv : x0 * v ≤ c * v := mul_le_mul_of_nonneg_right hc2 hvr.le
  have hd := (hg v hv).trans (dist1_le_abs_sub (t * v) s')
  have htv : (s' : ℝ) + δ ≤ t * v := by
    rcases abs_cases (t * v - s') with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hd; linarith
    · rw [h] at hd; linarith [hB.1]
  have hin : ((s' : ℝ) + δ) / v ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    right
    refine ⟨v, hv, s', ⟨?_, ?_⟩, rfl⟩
    · apply Int.ceil_le.2; linarith [hB.2]
    · apply Int.le_floor.2; linarith
  have hgt : c < ((s' : ℝ) + δ) / v := by
    rw [lt_div_iff₀ hvr]; linarith [hB.2]
  have := Finset.le_max' S _ hin
  linarith

lemma cand_unique {v : ℕ} (hv : 0 < v) {δ x0 x1 : ℝ} (h : (v : ℝ) * (x1 - x0) ≤ 1) {s s' : ℤ}
    (h1 : x0 ≤ ((s : ℝ) + δ) / v) (h1' : ((s : ℝ) + δ) / v < x1)
    (h2 : x0 ≤ ((s' : ℝ) + δ) / v) (h2' : ((s' : ℝ) + δ) / v < x1) : s = s' := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  rw [le_div_iff₀ hvr] at h1 h2
  rw [div_lt_iff₀ hvr] at h1' h2'
  have a1 : (s : ℝ) - s' < 1 := by nlinarith
  have a2 : (s' : ℝ) - s < 1 := by nlinarith
  have b1 : s - s' < 1 := by exact_mod_cast a1
  have b2 : s' - s < 1 := by exact_mod_cast a2
  omega

/-- Correctness of the whole search at the discrete level: for `n ≥ 2` speeds and `2 n δ ≤ 1`, at
every depth `J` some dyadic interval `[x0, x1)` of length `2^{-J}` (chosen by halving) contains a
good candidate time, which is either its left end `x0` or an arc end `(s + δ)/v`.  By
`cand_unique`, when `2^{-J} v ≤ 1` there is at most one `s` per speed `v` in the interval, so the
interval has at most `|V| + 1` candidates. -/
theorem search_correct (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card)
    {δ : ℝ} (hδ : 0 < δ) (hn : (V.card : ℝ) * (2 * δ) ≤ 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ c : ℝ,
      (c = (a : ℝ) / 2 ^ J ∨ ∃ v ∈ V, ∃ s : ℤ, c = ((s : ℝ) + δ) / v) ∧
      (a : ℝ) / 2 ^ J ≤ c ∧ c < ((a : ℝ) + 1) / 2 ^ J ∧ ∀ v ∈ V, δ ≤ dist1 (c * v) := by
  obtain ⟨a, ha, t, ⟨ht1, ht2⟩, hg⟩ := exists_dyadic_good_le V hpos hcard hδ hn J
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := good_candidate V hpos hδ ht1 ht2 hg
  exact ⟨a, ha, c, hc, hc1, hc2, hc3⟩


end LonelyNP

#print axioms LonelyNP.vol_arcs_le
#print axioms LonelyNP.lonely_of_union_bound
#print axioms LonelyNP.exists_dyadic_good
#print axioms LonelyNP.good_candidate
#print axioms LonelyNP.cand_unique
#print axioms LonelyNP.lonely_of_union_bound_le
#print axioms LonelyNP.exists_dyadic_good_le
#print axioms LonelyNP.halving
#print axioms LonelyNP.search_correct
