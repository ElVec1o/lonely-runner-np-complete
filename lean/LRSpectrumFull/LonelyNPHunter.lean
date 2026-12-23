import LRSpectrumFull.LonelyNPSearch2

/-!
# The pointwise forest (Hunter-type) bound and its use for existence of a good time

Conventions as in `LonelyNPSearch2`: `B v δ = {t | dist1 (t v) < δ}`.

A forest on a finite set `V` of speeds is encoded by a *parent function* `par` together with a
*rank* `rk`: a subset `E ⊆ V` of non-root vertices, each `v ∈ E` having its parent `par v ∈ V`
of strictly smaller rank.  (Any forest, oriented from a chosen root in each component, is of this
form; the star centred at the least speed is `par = const (min V)`, `rk = id`.)

* `forest_count`: if `C v ⊆ B v ∩ B (par v)` for `v ∈ E`, then at every time `t`
  `1_{⋃ B} (t) + #{v ∈ E : t ∈ C v} ≤ #{v ∈ V : t ∈ B v}`  (natural-number form of the
  pointwise inequality `1_{⋃B} ≤ Σ 1_B − Σ 1_C`).
* `forest_measure`: the integrated form on any measurable set `I`.
* `lonely_of_forest_abstract`: if the sets `C v` have measures (in `[0,1)`) at least `wt v`
  and `2 δ |V| − Σ wt < 1`, then `V` is `δ`-lonely.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace LonelyNP

/-- Pointwise counting form of the forest bound. -/
theorem forest_count (V E : Finset ℕ) (hE : E ⊆ V) (par rk : ℕ → ℕ)
    (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) (B C : ℕ → Set ℝ)
    (hC : ∀ v ∈ E, C v ⊆ B v ∩ B (par v)) (t : ℝ) :
    (if ∃ v ∈ V, t ∈ B v then 1 else 0) + (E.filter (fun v => t ∈ C v)).card
      ≤ (V.filter (fun v => t ∈ B v)).card := by
  classical
  by_cases hex : ∃ v ∈ V, t ∈ B v
  · rw [if_pos hex]
    set S := V.filter (fun v => t ∈ B v) with hS
    have hne : S.Nonempty := by
      obtain ⟨v, hv, ht⟩ := hex
      exact ⟨v, by simp [hS, hv, ht]⟩
    obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S rk hne
    have hsub : E.filter (fun v => t ∈ C v) ⊆ S.erase m := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvE, hvt⟩ := hv
      have hb := hC v hvE hvt
      obtain ⟨hpV, hrk⟩ := hpar v hvE
      have hpS : par v ∈ S := by simp [hS, hpV, hb.2]
      rw [Finset.mem_erase]
      refine ⟨?_, by simp [hS, hE hvE, hb.1]⟩
      rintro rfl
      have := hmin _ hpS
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmS] at this
    have hpos : 0 < S.card := Finset.card_pos.2 hne
    omega
  · rw [if_neg hex]
    have : V.filter (fun v => t ∈ B v) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro v hv ht
      exact hex ⟨v, hv, ht⟩
    have h2 : E.filter (fun v => t ∈ C v) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro v hv ht
      exact hex ⟨v, hpar v hv |>.1 |> fun _ => hE hv, (hC v hv ht).1⟩
    simp [h2]

/-- Integrated form of the forest bound on a measurable set `I`. -/
theorem forest_measure (V E : Finset ℕ) (hE : E ⊆ V) (par rk : ℕ → ℕ)
    (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) (B C : ℕ → Set ℝ)
    (hBm : ∀ v, MeasurableSet (B v)) (hCm : ∀ v, MeasurableSet (C v))
    (hC : ∀ v ∈ E, C v ⊆ B v ∩ B (par v)) (I : Set ℝ) (hI : MeasurableSet I) :
    volume ((⋃ v ∈ V, B v) ∩ I) + ∑ v ∈ E, volume (C v ∩ I) ≤ ∑ v ∈ V, volume (B v ∩ I) := by
  classical
  have hUm : MeasurableSet (⋃ v ∈ V, B v) :=
    Finset.measurableSet_biUnion V (fun v _ => hBm v)
  have key : ∀ t : ℝ,
      (⋃ v ∈ V, B v).indicator (1 : ℝ → ENNReal) t + ∑ v ∈ E, (C v).indicator (1 : ℝ → ENNReal) t
        ≤ ∑ v ∈ V, (B v).indicator (1 : ℝ → ENNReal) t := by
    intro t
    have h := forest_count V E hE par rk hpar B C hC t
    have h' : (((if ∃ v ∈ V, t ∈ B v then 1 else 0 : ℕ)) + (E.filter (fun v => t ∈ C v)).card : ℕ)
        ≤ (V.filter (fun v => t ∈ B v)).card := h
    have h'' : ((((if ∃ v ∈ V, t ∈ B v then 1 else 0 : ℕ)) + (E.filter (fun v => t ∈ C v)).card : ℕ) : ENNReal)
        ≤ ((V.filter (fun v => t ∈ B v)).card : ℕ) := by exact_mod_cast h'
    have e1 : (⋃ v ∈ V, B v).indicator (1 : ℝ → ENNReal) t
        = ((if ∃ v ∈ V, t ∈ B v then 1 else 0 : ℕ) : ENNReal) := by
      by_cases hx : ∃ v ∈ V, t ∈ B v
      · have : t ∈ ⋃ v ∈ V, B v := by simpa using hx
        simp [Set.indicator_of_mem this, hx]
      · have : t ∉ ⋃ v ∈ V, B v := by simpa using hx
        simp [Set.indicator_of_notMem this, hx]
    have e2 : ∑ v ∈ E, (C v).indicator (1 : ℝ → ENNReal) t = ((E.filter (fun v => t ∈ C v)).card : ℕ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      by_cases hx : t ∈ C v <;> simp [hx]
    have e3 : ∑ v ∈ V, (B v).indicator (1 : ℝ → ENNReal) t = ((V.filter (fun v => t ∈ B v)).card : ℕ) := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      by_cases hx : t ∈ B v <;> simp [hx]
    rw [e1, e2, e3]
    push_cast at h'' ⊢
    exact h''
  have lint : ∀ S : Set ℝ, MeasurableSet S →
      ∫⁻ t in I, S.indicator (1 : ℝ → ENNReal) t = volume (S ∩ I) := by
    intro S hS
    rw [lintegral_indicator_one hS, Measure.restrict_apply hS]
  calc volume ((⋃ v ∈ V, B v) ∩ I) + ∑ v ∈ E, volume (C v ∩ I)
      = ∫⁻ t in I, ((⋃ v ∈ V, B v).indicator (1 : ℝ → ENNReal) t
          + ∑ v ∈ E, (C v).indicator (1 : ℝ → ENNReal) t) := by
        rw [lintegral_add_left (measurable_one.indicator hUm), lintegral_finsetSum]
        · rw [lint _ hUm]
          congr 1
          apply Finset.sum_congr rfl
          intro v _
          rw [lint _ (hCm v)]
        · intro v _
          exact measurable_one.indicator (hCm v)
    _ ≤ ∫⁻ t in I, ∑ v ∈ V, (B v).indicator (1 : ℝ → ENNReal) t := lintegral_mono key
    _ = ∑ v ∈ V, volume (B v ∩ I) := by
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro v _
          rw [lint _ (hBm v)]
        · intro v _
          exact measurable_one.indicator (hBm v)

/-- Existence of a good time from lower bounds `wt v` on the measures of the correction sets. -/
theorem lonely_of_forest_abstract (V E : Finset ℕ) (hE : E ⊆ V) (hpos : ∀ v ∈ V, 0 < v)
    (par rk : ℕ → ℕ) (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (C : ℕ → Set ℝ) (hCm : ∀ v, MeasurableSet (C v))
    (hC : ∀ v ∈ E, C v ⊆ B v δ ∩ B (par v) δ) (wt : ℕ → ℝ)
    (hwt : ∀ v ∈ E, wt v ≤ (volume (C v ∩ Set.Ico 0 1)).toReal)
    (hlt : 2 * δ * (V.card : ℝ) - ∑ v ∈ E, wt v < 1) : Lonely V δ := by
  by_contra hnl
  have hcov : Set.Ico (0 : ℝ) 1 ⊆ ⋃ v ∈ V, B v δ := by
    intro t _
    by_contra hnot
    apply hnl
    refine ⟨t, fun v hv => ?_⟩
    by_contra hlt'
    push Not at hlt'
    exact hnot (by simp only [mem_iUnion]; exact ⟨v, hv, hlt'⟩)
  have hm := forest_measure V E hE par rk hpar (fun v => B v δ) C (fun v => B_meas v δ) hCm hC
    (Set.Ico 0 1) measurableSet_Ico
  have hU : (⋃ v ∈ V, B v δ) ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 1 := inter_eq_right.2 hcov
  have h1 : volume (Set.Ico (0 : ℝ) 1) = 1 := by simp
  rw [hU, h1] at hm
  have hfinC : ∀ v ∈ E, volume (C v ∩ Set.Ico 0 1) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have hfinB : ∀ v ∈ V, volume (B v δ ∩ Set.Ico 0 1) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfinB) hm
  rw [ENNReal.toReal_add (by simp) (ENNReal.sum_ne_top.2 hfinC), ENNReal.toReal_sum hfinC,
    ENNReal.toReal_sum hfinB, ENNReal.toReal_one] at hr
  have hB2 : ∑ v ∈ V, (volume (B v δ ∩ Set.Ico 0 1)).toReal ≤ 2 * δ * V.card := by
    calc ∑ v ∈ V, (volume (B v δ ∩ Set.Ico 0 1)).toReal ≤ ∑ v ∈ V, 2 * δ := by
          apply Finset.sum_le_sum
          intro v hv
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol_arcs_le v (hpos v hv) δ hδ hδ2)
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
      _ = 2 * δ * V.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hW : ∑ v ∈ E, wt v ≤ ∑ v ∈ E, (volume (C v ∩ Set.Ico 0 1)).toReal :=
    Finset.sum_le_sum hwt
  linarith

end LonelyNP
