import LRSpectrumFull.LonelyNPSearch2
import LRSpectrumFull.LonelyNPHunter3

/-!
# Discrete correctness of the dyadic search below the tree-corrected threshold

The dyadic search keeps an interval `I` of length `2^{-J}` on which the *corrected defect*
`D(I) = Σ_{v ∈ V} |B_v ∩ I| − Σ_{v ∈ E} |C_v ∩ I|` stays below `|I|`.  The defect is additive
on adjacent half-open intervals, so halving (`LonelyNPSearch2.halving`) applies, and by the
pointwise forest bound (`LonelyNPHunter.forest_measure`) an interval with `D(I) < |I|` cannot be
covered by the forbidden arcs, hence contains a good time.

* `defect_add`: additivity of the defect.
* `exists_dyadic_forest`: abstract statement (sets `C v ⊆ B v ∩ B (par v)` with known lower
  bounds `wt v` on their measure; `2 δ |V| − Σ wt < 1`): at every depth `J` some dyadic
  interval has `D(I) < |I|` and contains a good time.
* `exists_dyadic_of_forest_pairs`, `exists_dyadic_star`: the same for the half-arc sets of
  `pair_set` (condition of `lonely_of_forest`) and for the star at the least speed.
* `search_correct_below_delta_star`: for `n ≥ 1` speeds and `δ (n + √((n-1)²+1)) < 1`, at every
  depth some dyadic interval `[x0, x1)` contains a good candidate time, which is `x0` or an arc
  end `(s + δ)/v` (`good_candidate`; at most one `s` per speed by `cand_unique`).
Running times are not formalised.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace LonelyNP

/-- The corrected defect of a family of arcs `B` and correction sets `C` on `I`. -/
noncomputable def defect (V E : Finset ℕ) (B C : ℕ → Set ℝ) (I : Set ℝ) : ℝ :=
  muC V B I - muC E C I

lemma defect_add (V E : Finset ℕ) (B C : ℕ → Set ℝ) (hB : ∀ v, MeasurableSet (B v))
    (hC : ∀ v, MeasurableSet (C v)) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    defect V E B C (Ico a c) = defect V E B C (Ico a b) + defect V E B C (Ico b c) := by
  unfold defect
  rw [muC_add V B hB a b c hab hbc, muC_add E C hC a b c hab hbc]
  ring

theorem exists_dyadic_forest (V E : Finset ℕ) (hE : E ⊆ V) (hpos : ∀ v ∈ V, 0 < v)
    (par rk : ℕ → ℕ) (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (C : ℕ → Set ℝ) (hCm : ∀ v, MeasurableSet (C v))
    (hC : ∀ v ∈ E, C v ⊆ B v δ ∩ B (par v) δ) (wt : ℕ → ℝ)
    (hwt : ∀ v ∈ E, wt v ≤ (volume (C v ∩ Set.Ico 0 1)).toReal)
    (hlt : 2 * δ * (V.card : ℝ) - ∑ v ∈ E, wt v < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ defect V E (fun v => B v δ) C (dyad J a) < 1 / 2 ^ J ∧
      ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  have hfin : ∀ (S : Finset ℕ) (D : ℕ → Set ℝ) (I : Set ℝ), I ⊆ Ico (0:ℝ) 1 →
      ∀ v ∈ S, volume (D v ∩ I) ≠ ⊤ := fun S D I hI v _ =>
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono (inter_subset_right.trans hI))
  have h0 : defect V E (fun v => B v δ) C (Ico 0 1) < 1 := by
    unfold defect muC
    have hB2 : ∑ v ∈ V, (volume (B v δ ∩ Set.Ico 0 1)).toReal ≤ 2 * δ * V.card := by
      calc ∑ v ∈ V, (volume (B v δ ∩ Set.Ico 0 1)).toReal ≤ ∑ v ∈ V, 2 * δ := by
            apply Finset.sum_le_sum
            intro v hv
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (vol_arcs_le v (hpos v hv) δ hδ hδ2)
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
        _ = 2 * δ * V.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hW : ∑ v ∈ E, wt v ≤ ∑ v ∈ E, (volume (C v ∩ Set.Ico 0 1)).toReal :=
      Finset.sum_le_sum hwt
    linarith
  obtain ⟨a, ha, hμ⟩ := halving (defect V E (fun v => B v δ) C)
    (defect_add V E _ C (fun v => B_meas v δ) hCm) h0 J
  refine ⟨a, ha, hμ, ?_⟩
  by_contra hne
  push Not at hne
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hI : dyad J a ⊆ Ico 0 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    rw [div_le_one hp]
    have : ((a : ℝ) + 1) ≤ 2 ^ J := by exact_mod_cast ha
    exact this
  have hIm : MeasurableSet (dyad J a) := measurableSet_Ico
  have hsub : dyad J a ⊆ ⋃ v ∈ V, B v δ := by
    intro t ht
    obtain ⟨v, hv, hlt'⟩ : ∃ v ∈ V, dist1 (t * v) < δ := by
      by_contra hh
      push Not at hh
      exact absurd (hne t ht) (by push Not; exact hh)
    simp only [mem_iUnion]
    exact ⟨v, hv, hlt'⟩
  have hm := forest_measure V E hE par rk hpar (fun v => B v δ) C (fun v => B_meas v δ) hCm hC
    (dyad J a) hIm
  have hU : (⋃ v ∈ V, B v δ) ∩ dyad J a = dyad J a := inter_eq_right.2 hsub
  have hvol : volume (dyad J a) = ENNReal.ofReal (1 / 2 ^ J) := by
    unfold dyad; rw [Real.volume_Ico]; congr 1; field_simp; ring
  rw [hU, hvol] at hm
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (hfin V _ _ hI)) hm
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 (hfin E _ _ hI)),
    ENNReal.toReal_sum (hfin E _ _ hI), ENNReal.toReal_sum (hfin V _ _ hI),
    ENNReal.toReal_ofReal (by positivity)] at hr
  have : defect V E (fun v => B v δ) C (dyad J a)
      = ∑ v ∈ V, (volume (B v δ ∩ dyad J a)).toReal
        - ∑ v ∈ E, (volume (C v ∩ dyad J a)).toReal := rfl
  linarith

/-- Dyadic correctness for the half-arc forest of `lonely_of_forest`. -/
theorem exists_dyadic_of_forest_pairs (V E : Finset ℕ) (hE : E ⊆ V) (hpos : ∀ v ∈ V, 0 < v)
    (par rk : ℕ → ℕ) (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hlt : 2 * δ * ((V.card : ℝ) - ∑ v ∈ E,
      (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
        ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)) < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ C : ℕ → Set ℝ, (∀ v, MeasurableSet (C v)) ∧
      defect V E (fun v => B v δ) C (dyad J a) < 1 / 2 ^ J ∧
      ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  have hex : ∀ v : ℕ, ∃ C : Set ℝ, MeasurableSet C ∧
      (v ∈ E → C ⊆ B v δ ∩ B (par v) δ ∧
        2 * δ * (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ) ≤ (volume (C ∩ Set.Ico 0 1)).toReal) := by
    intro v
    by_cases hv : v ∈ E
    · obtain ⟨hp, hr⟩ := hpar v hv
      have hne : v ≠ par v := by intro h; rw [← h] at hr; omega
      obtain ⟨C, h1, h2, h3, h4⟩ := pair_set v (par v) (hpos v (hE hv)) (hpos _ hp) hne hδ hδ2
      refine ⟨C, h1, fun _ => ⟨h2, ?_⟩⟩
      rwa [Set.inter_eq_left.2 h3]
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hv⟩
  choose C hCm hC using hex
  have hsum : ∑ v ∈ E, 2 * δ * (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)
      = 2 * δ * ∑ v ∈ E, (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  obtain ⟨a, ha, hd, ht⟩ := exists_dyadic_forest V E hE hpos par rk hpar hδ hδ2 C hCm
    (fun v hv => (hC v hv).1)
    (fun v => 2 * δ * (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ))
    (fun v hv => (hC v hv).2) (by rw [hsum]; linarith) J
  exact ⟨a, ha, C, hCm, hd, ht⟩

/-- Dyadic correctness for the star at the least speed (`2 n δ - 2 (n-1) δ² < 1`). -/
theorem exists_dyadic_star (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlt : 2 * (V.card : ℝ) * δ - 2 * ((V.card : ℝ) - 1) * δ ^ 2 < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  set m := V.min' hV with hm
  have hmV : m ∈ V := V.min'_mem hV
  have hcard : ((V.erase m).card : ℝ) = (V.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hmV, Nat.cast_sub (Finset.card_pos.2 ⟨m, hmV⟩)]; simp
  have hcond : 2 * δ * ((V.card : ℝ) - ∑ v ∈ V.erase m, (⌈δ * ((max v (m) / Nat.gcd v (m) : ℕ) : ℝ)⌉₊ : ℝ) / ((max v (m) / Nat.gcd v (m) : ℕ) : ℝ)) < 1 := by
    have hw : ∀ v ∈ V.erase m, δ ≤ (⌈δ * ((max v m / Nat.gcd v m : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v m / Nat.gcd v m : ℕ) : ℝ) := by
      intro v hv
      have hvV := Finset.mem_of_mem_erase hv
      have hg : 0 < Nat.gcd v m := Nat.gcd_pos_of_pos_left _ (hpos v hvV)
      have hdvd : Nat.gcd v m ∣ max v m := by
        rcases le_total v m with h | h
        · rw [max_eq_right h]; exact Nat.gcd_dvd_right v m
        · rw [max_eq_left h]; exact Nat.gcd_dvd_left v m
      have hb : 0 < max v m / Nat.gcd v m :=
        Nat.div_pos (Nat.le_of_dvd (lt_max_of_lt_left (hpos v hvV)) hdvd) hg
      have hbr : (0 : ℝ) < ((max v m / Nat.gcd v m : ℕ) : ℝ) := by exact_mod_cast hb
      rw [le_div_iff₀ hbr]
      have := Nat.le_ceil (δ * ((max v m / Nat.gcd v m : ℕ) : ℝ))
      linarith
    have hs : ((V.erase m).card : ℝ) * δ ≤ ∑ v ∈ V.erase m,
        (⌈δ * ((max v m / Nat.gcd v m : ℕ) : ℝ)⌉₊ : ℝ) / ((max v m / Nat.gcd v m : ℕ) : ℝ) := by
      calc ((V.erase m).card : ℝ) * δ = ∑ v ∈ V.erase m, δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hw
    rw [hcard] at hs
    show 2 * δ * ((V.card : ℝ) - ∑ v ∈ V.erase m, (⌈δ * ((max v m / Nat.gcd v m : ℕ) : ℝ)⌉₊ : ℝ) /
        ((max v m / Nat.gcd v m : ℕ) : ℝ)) < 1
    nlinarith
  obtain ⟨a, ha, C, _, _, ht⟩ := exists_dyadic_of_forest_pairs V (V.erase m)
    (Finset.erase_subset _ _) hpos (fun _ => m) id
    (fun v hv => ⟨hmV, by
      rw [Finset.mem_erase] at hv
      show m < v
      exact lt_of_le_of_ne (V.min'_le v hv.2) (Ne.symm hv.1)⟩) hδ hδ2 hcond J
  exact ⟨a, ha, ht⟩

/-- Dyadic existence below `δ*_n`. -/
theorem exists_dyadic_below_delta_star (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    {δ : ℝ} (hδ : 0 < δ)
    (hlt : δ * ((V.card : ℝ) + Real.sqrt (((V.card : ℝ) - 1) ^ 2 + 1)) < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ t ∈ dyad J a, ∀ v ∈ V, δ ≤ dist1 (t * v) := by
  set n : ℝ := (V.card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast Finset.card_pos.2 hV
  set s := Real.sqrt ((n - 1) ^ 2 + 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (n - 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by nlinarith
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  apply exists_dyadic_star V hV hpos hδ hδ2 _ J
  have h1 : 0 < 1 - δ * (n + s) := by linarith
  have h2 : 0 < 1 - δ * (n - s) := by nlinarith
  have h3 : 0 < (1 - δ * (n + s)) * (1 - δ * (n - s)) := mul_pos h1 h2
  nlinarith

/-- Discrete correctness of the dyadic search below `δ*_n = 1/(n + √((n-1)²+1))`: at every depth
`J` some dyadic interval `[a/2^J, (a+1)/2^J)` contains a good candidate time, namely its left
end or an arc end `(s + δ)/v`. -/
theorem search_correct_below_delta_star (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    {δ : ℝ} (hδ : 0 < δ)
    (hlt : δ * ((V.card : ℝ) + Real.sqrt (((V.card : ℝ) - 1) ^ 2 + 1)) < 1) (J : ℕ) :
    ∃ a : ℕ, a < 2 ^ J ∧ ∃ c : ℝ,
      (c = (a : ℝ) / 2 ^ J ∨ ∃ v ∈ V, ∃ s : ℤ, c = ((s : ℝ) + δ) / v) ∧
      (a : ℝ) / 2 ^ J ≤ c ∧ c < ((a : ℝ) + 1) / 2 ^ J ∧ ∀ v ∈ V, δ ≤ dist1 (c * v) := by
  obtain ⟨a, ha, t, ⟨ht1, ht2⟩, hg⟩ := exists_dyadic_below_delta_star V hV hpos hδ hlt J
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := good_candidate V hpos hδ ht1 ht2 hg
  exact ⟨a, ha, c, hc, hc1, hc2, hc3⟩

end LonelyNP

#print axioms LonelyNP.defect_add
#print axioms LonelyNP.exists_dyadic_forest
#print axioms LonelyNP.exists_dyadic_of_forest_pairs
#print axioms LonelyNP.exists_dyadic_star
#print axioms LonelyNP.search_correct_below_delta_star
