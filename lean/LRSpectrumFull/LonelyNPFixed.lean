import Mathlib
import LRSpectrumFull.LonelyNPReg2
import LRSpectrumFull.LonelyNPReg2b

/-!
# Existence of the fixed data for every rational `c > 1`

The regime theorem of `LonelyNPReg2b` is stated for a structure `FixedData` (primes
`ℓ₁, …, ℓ_J` not dividing `c₂` with a division-free density inequality
`∏ (ℓ - 1) · c₂ < ∏ ℓ · min (c₁ - c₂, c₂)`).  This file shows that such data exist for all
natural numbers `0 < c₂ < c₁`, using only the divergence of `∑ 1/p` over the primes
(Mathlib's `not_summable_one_div_on_primes`) and the bound `1 - x ≤ exp (-x)`.

Steps: (1) there is a finite set of primes outside `c₂` with `∑ 1/p ≥ T` for any `T`;
(2) for such a set `∏ (1 - 1/p) ≤ exp (-∑ 1/p)`; (3) with `T = c₂/m' + 1` this product is below
`m'/c₂`, which is the density inequality after clearing denominators.
Corollaries restate `regime_formula` without the `FixedData` hypothesis.
-/

namespace LonelyNPFixed
open Finset LonelyNP LonelyNPRegime LonelyNPReg2 LonelyNPReg2b

/-- Finite sets of primes not dividing `c₂` with arbitrarily large reciprocal sum. -/
theorem exists_prime_set_sum_ge (c2 : ℕ) (hc2 : 0 < c2) (T : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c2) ∧ T ≤ ∑ p ∈ S, (1 : ℝ) / p := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c2) → ∑ p ∈ S, (1 : ℝ) / p < T :=
    fun S hS => hcon S hS
  set A : ℝ := ∑ p ∈ c2.primeFactors, (1 : ℝ) / p with hA
  refine not_summable_one_div_on_primes (summable_of_sum_le (c := T + A) ?_ ?_)
  · intro n
    exact Set.indicator_nonneg (fun p _ => by positivity) n
  intro u
  have h1 : ∑ n ∈ u, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n
      = ∑ n ∈ u.filter Nat.Prime, (1 : ℝ) / n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hn : n.Prime
    · simp [Set.indicator, hn]
    · simp [Set.indicator, hn]
  rw [h1]
  have h2 := Finset.sum_filter_add_sum_filter_not (u.filter Nat.Prime) (fun p => p ∣ c2)
    (fun n => (1 : ℝ) / n)
  rw [← h2]
  have h3 : ∑ n ∈ (u.filter Nat.Prime).filter (fun p => ¬ p ∣ c2), (1 : ℝ) / n < T := by
    apply hall
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact ⟨hp.1.2, hp.2⟩
  have h4 : ∑ n ∈ (u.filter Nat.Prime).filter (fun p => p ∣ c2), (1 : ℝ) / n ≤ A := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨hp.1.2, hp.2, hc2.ne'⟩
    · intro i _ _; positivity
  linarith


/-- `∏ (1 - 1/p) ≤ exp (-∑ 1/p)` over a finite set of primes. -/
theorem prod_one_sub_le_exp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) := by
  have : Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) = ∏ p ∈ S, Real.exp (-((1 : ℝ) / p)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  rw [this]
  apply Finset.prod_le_prod
  · intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
    linarith
  · intro p _
    have := Real.add_one_le_exp (-((1 : ℝ) / p))
    linarith

/-- The primes of the fixed data: existence with the division-free density inequality. -/
theorem exists_ls (c1 c2 : ℕ) (hc2 : 0 < c2) (hc : c2 < c1) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, ¬ p ∣ c2) ∧
      (∏ l ∈ S, (l - 1)) * c2 < (∏ l ∈ S, l) * min (c1 - c2) c2 := by
  set m : ℕ := min (c1 - c2) c2 with hm
  have hmpos : 0 < m := by rw [hm]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hcR : (0 : ℝ) < c2 := by exact_mod_cast hc2
  obtain ⟨S, hS, hsum⟩ := exists_prime_set_sum_ge c2 hc2 ((c2 : ℝ) / m + 1)
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  refine ⟨S, hSp, fun p hp => (hS p hp).2, ?_⟩
  set s : ℝ := ∑ p ∈ S, (1 : ℝ) / p with hs
  have hspos : 0 < (c2 : ℝ) / m := by positivity
  have hsne : s ≠ 0 := by linarith
  have hE : s + 1 < Real.exp s := Real.add_one_lt_exp hsne
  have hlt : (c2 : ℝ) / m < Real.exp s := by linarith
  have hlt2 : (c2 : ℝ) < Real.exp s * m := by
    rwa [div_lt_iff₀ hmR] at hlt
  have hprod : ∏ p ∈ S, (1 - (1 : ℝ) / p) < (m : ℝ) / c2 := by
    have h1 := prod_one_sub_le_exp S hSp
    have hEE : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-s) := Real.exp_pos _
    have : Real.exp (-s) * c2 < m := by
      calc Real.exp (-s) * c2 < Real.exp (-s) * (Real.exp s * m) := by
            exact mul_lt_mul_of_pos_left hlt2 hpos
        _ = m := by rw [← mul_assoc, hEE, one_mul]
    have h2 : Real.exp (-s) < (m : ℝ) / c2 := by rw [lt_div_iff₀ hcR]; exact this
    exact lt_of_le_of_lt h1 h2
  have hcast : ∏ p ∈ S, (((p - 1 : ℕ)) : ℝ) = (∏ p ∈ S, (p : ℝ)) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := (hSp p hp).one_lt.le
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hSp p hp).ne_zero
    rw [Nat.cast_sub hp1]
    field_simp
    simp
  have hP : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (hSp p hp).pos)
  have key : (∏ p ∈ S, (((p - 1 : ℕ)) : ℝ)) * c2 < (∏ p ∈ S, (p : ℝ)) * m := by
    rw [hcast]
    have h3 : (∏ p ∈ S, (1 - (1 : ℝ) / p)) * c2 < m := by
      rwa [lt_div_iff₀ hcR] at hprod
    calc (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) * c2
        = (∏ p ∈ S, (p : ℝ)) * ((∏ p ∈ S, (1 - (1 : ℝ) / p)) * c2) := by ring
      _ < (∏ p ∈ S, (p : ℝ)) * m := mul_lt_mul_of_pos_left h3 hP
  have key' : (((∏ l ∈ S, (l - 1)) * c2 : ℕ) : ℝ) < (((∏ l ∈ S, l) * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    exact key
  exact Nat.cast_lt.1 key'

/-- **Existence of the fixed data** for every `c = c₁/c₂ > 1`. -/
theorem exists_fixedData (c1 c2 : ℕ) (hc2 : 0 < c2) (hc : c2 < c1) :
    ∃ F : FixedData, F.c1 = c1 ∧ F.c2 = c2 := by
  obtain ⟨S, hp, hn, hd⟩ := exists_ls c1 c2 hc2 hc
  exact ⟨{ c1 := c1, c2 := c2, hc2 := hc2, hc := hc, ls := S, hprime := hp, hndvd := hn,
           hdens := hd }, rfl, rfl⟩


/-- **The regime theorem for every rational `c = c₁/c₂ > 1`**, with no `FixedData` hypothesis.
For every formula `Φ` (nonempty clauses, distinct variables, width at most 3) there are a finite set
`V` of positive integers and `M ≥ 4` with `|V| + 1 = c M`, `c/(|V|+1) = 1/M`, `Φ` satisfiable iff
`V` is `c/(|V|+1)`-lonely, an unsatisfiable `Φ` giving a set not
`(c/(|V|+1) - c³/(|V|+1)³)`-lonely, and `V` never `δ`-lonely for `c/(|V|+1) < δ ≤ 1`. -/
theorem regime_formula_all (c1 c2 : ℕ) (hc2 : 0 < c2) (hc : c2 < c1) {ν : ℕ}
    (Φ : Finset (Clause ν))
    (hne : ∀ C ∈ Φ, C.Nonempty) (hdist : ∀ C ∈ Φ, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l')
    (hw : ∀ C ∈ Φ, C.card ≤ 3) :
    ∃ (V : Finset ℕ) (M : ℕ), 4 ≤ M ∧
      ((V.card : ℝ) + 1) = ((c1 : ℝ) / c2) * M ∧
      ((c1 : ℝ) / c2) / ((V.card : ℝ) + 1) = 1 / (M : ℝ) ∧
      (Sat Φ ↔ Lonely V (((c1 : ℝ) / c2) / ((V.card : ℝ) + 1))) ∧
      (¬ Sat Φ → ¬ Lonely V (((c1 : ℝ) / c2) / ((V.card : ℝ) + 1) -
        ((c1 : ℝ) / c2) ^ 3 / ((V.card : ℝ) + 1) ^ 3)) ∧
      (∀ δ : ℝ, ((c1 : ℝ) / c2) / ((V.card : ℝ) + 1) < δ → δ ≤ 1 → ¬ Lonely V δ) := by
  obtain ⟨F, h1, h2⟩ := exists_fixedData c1 c2 hc2 hc
  obtain ⟨V, M, hM, _, hc', hd, hl, hn, hup⟩ := regime_formula F Φ hne hdist hw
  rw [h1, h2] at hc' hd hl hn hup
  exact ⟨V, M, hM, hc', hd, hl, hn, hup⟩

/-- The same with the size bound on `M + 1` (explicit constants of the chosen fixed data). -/
theorem regime_formula_all_size (c1 c2 : ℕ) (hc2 : 0 < c2) (hc : c2 < c1) {ν : ℕ}
    (Φ : Finset (Clause ν))
    (hne : ∀ C ∈ Φ, C.Nonempty) (hdist : ∀ C ∈ Φ, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l')
    (hw : ∀ C ∈ Φ, C.card ≤ 3) :
    ∃ (Q J : ℕ) (V : Finset ℕ) (M : ℕ), 4 ≤ M ∧
      M + 1 < Q * max ((4 * (ν + J + 7) ^ 2) ^ 3 + 2)
        (2 * c2 * (J + ν * (4 * (ν + J + 7) ^ 2) + Φ.card + 2) + 1) ∧
      ((V.card : ℝ) + 1) = ((c1 : ℝ) / c2) * M ∧
      (Sat Φ ↔ Lonely V (((c1 : ℝ) / c2) / ((V.card : ℝ) + 1))) := by
  obtain ⟨F, h1, h2⟩ := exists_fixedData c1 c2 hc2 hc
  obtain ⟨V, M, hM, hsz, hc', _, hl, _, _⟩ := regime_formula F Φ hne hdist hw
  rw [h1, h2] at hc' hl
  rw [h2] at hsz
  exact ⟨F.Q, F.J, V, M, hM, hsz, hc', hl⟩

#print axioms exists_prime_set_sum_ge
#print axioms exists_ls
#print axioms exists_fixedData
#print axioms regime_formula_all
#print axioms regime_formula_all_size

end LonelyNPFixed
