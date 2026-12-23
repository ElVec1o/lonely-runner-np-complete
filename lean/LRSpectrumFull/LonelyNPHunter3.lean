import LRSpectrumFull.LonelyNPHunter
import LRSpectrumFull.LonelyNPHunter2

/-!
# Existence of a good time from the tree-corrected (Hunter-type) bound

Combines the pointwise forest bound (`LonelyNPHunter`) with the half-arc measure bound
(`LonelyNPHunter2`).

* `pair_set`: for distinct positive speeds `v, w` and `0 < δ ≤ 1/2`, a measurable
  `C ⊆ B v δ ∩ B w δ ∩ [0,1)` of measure at least `2 δ ⌈δ b⌉ / b`, `b = max(v,w)/gcd(v,w)`.
* `lonely_of_forest`: for any forest (parent function `par`, rank `rk`) on `V`, if
  `2 δ (|V| - Σ_{v ∈ E} ⌈δ b_v⌉ / b_v) < 1` then `V` is `δ`-lonely.
* `lonely_hunter_star`: the star at the least speed: `2 n δ - 2 (n-1) δ² < 1` suffices.
* `lonely_below_delta_star`: `δ (n + √((n-1)²+1)) < 1` suffices (`n ≥ 1`).
-/

open Finset MeasureTheory Set
open scoped Classical

namespace LonelyNP

lemma pair_set (v w : ℕ) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) :
    ∃ C : Set ℝ, MeasurableSet C ∧ C ⊆ B v δ ∩ B w δ ∧ C ⊆ Set.Ico 0 1 ∧
      2 * δ * (⌈δ * ((max v w / Nat.gcd v w : ℕ) : ℝ)⌉₊ : ℝ) / ((max v w / Nat.gcd v w : ℕ) : ℝ)
        ≤ (volume C).toReal := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨C, h1, h2, h3, h4⟩ := pair_half_arcs v w hv h hδ hδ2
    exact ⟨C, h1, h2, h3, by rwa [max_eq_right h.le]⟩
  · obtain ⟨C, h1, h2, h3, h4⟩ := pair_half_arcs w v hw h hδ hδ2
    refine ⟨C, h1, ?_, h3, ?_⟩
    · intro t ht; exact ⟨(h2 ht).2, (h2 ht).1⟩
    · rw [max_eq_left h.le, Nat.gcd_comm]; exact h4

/-- Existence of a good time from any forest (parent function and rank). -/
theorem lonely_of_forest (V E : Finset ℕ) (hE : E ⊆ V) (hpos : ∀ v ∈ V, 0 < v)
    (par rk : ℕ → ℕ) (hpar : ∀ v ∈ E, par v ∈ V ∧ rk (par v) < rk v) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hlt : 2 * δ * ((V.card : ℝ) - ∑ v ∈ E,
      (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
        ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)) < 1) : Lonely V δ := by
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
  refine lonely_of_forest_abstract V E hE hpos par rk hpar hδ hδ2 C hCm
    (fun v hv => (hC v hv).1)
    (fun v => 2 * δ * (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ))
    (fun v hv => (hC v hv).2) ?_
  have : ∑ v ∈ E, 2 * δ * (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)
      = 2 * δ * ∑ v ∈ E, (⌈δ * ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ)⌉₊ : ℝ) /
          ((max v (par v) / Nat.gcd v (par v) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [this]
  linarith

/-- The star centred at the least speed: `2 n δ - 2 (n-1) δ² < 1` makes `V` `δ`-lonely. -/
theorem lonely_hunter_star (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlt : 2 * (V.card : ℝ) * δ - 2 * ((V.card : ℝ) - 1) * δ ^ 2 < 1) : Lonely V δ := by
  set m := V.min' hV with hm
  have hmV : m ∈ V := V.min'_mem hV
  have hcard : ((V.erase m).card : ℝ) = (V.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hmV, Nat.cast_sub (Finset.card_pos.2 ⟨m, hmV⟩)]; simp
  refine lonely_of_forest V (V.erase m) (Finset.erase_subset _ _) hpos (fun _ => m) id
    (fun v hv => ⟨hmV, ?_⟩) hδ hδ2 ?_
  · rw [Finset.mem_erase] at hv
    show m < v
    exact lt_of_le_of_ne (V.min'_le v hv.2) (Ne.symm hv.1)
  · have hw : ∀ v ∈ V.erase m, δ ≤ (⌈δ * ((max v m / Nat.gcd v m : ℕ) : ℝ)⌉₊ : ℝ) /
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

/-- Numerical form: `δ (n + √((n-1)² + 1)) < 1` suffices for `n ≥ 1` speeds. -/
theorem lonely_below_delta_star (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    {δ : ℝ} (hδ : 0 < δ)
    (hlt : δ * ((V.card : ℝ) + Real.sqrt (((V.card : ℝ) - 1) ^ 2 + 1)) < 1) : Lonely V δ := by
  set n : ℝ := (V.card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast Finset.card_pos.2 hV
  set s := Real.sqrt ((n - 1) ^ 2 + 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (n - 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by nlinarith
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  apply lonely_hunter_star V hV hpos hδ hδ2
  have h1 : 0 < 1 - δ * (n + s) := by linarith
  have h2 : 0 < 1 - δ * (n - s) := by nlinarith
  have h3 : 0 < (1 - δ * (n + s)) * (1 - δ * (n - s)) := mul_pos h1 h2
  nlinarith

end LonelyNP
