import Mathlib

/-!
# Thresholds `c/(n+1)`: the prime lemma and the explicit modulus `h` (stages R1 and R2)

This file formalises two ingredients of the regime theorem (the thresholds `c/(n+1)`) that the
earlier module `LonelyNPRegime` left open.  It uses Mathlib only.

* R1 (the prime lemma).  The Chebyshev-type bound `π(2^j) ≥ (2^j - j - 1)/j`, obtained from
  `Chebyshev.pi_ge`; the consequence that `π(4^a) ≥ k` with `4^a < 4(k+6)^2` for
  `a = max 3 ⌈log₂(k+2)⌉`; and the existence of `ν` odd primes outside a given finite set of
  `J` primes, all below `4(ν+J+7)^2`.
* R2 (the explicit modulus).  The data `FixedData` of the fixed rational `c = c₁/c₂` (primes
  `ℓ₁..ℓ_J`, `P = ∏ ℓ`, `Q = P^φ(c₂)`), the number `h = Q^⌈log_Q X₀⌉`, and the properties of `h`
  used in the proof: `X₀ ≤ h < Q X₀`, `h ≡ 1 (mod c₂)`, the prime divisors of `h` are exactly the
  `ℓ`, `φ(h)·c₂ < h·min(c₁-c₂, c₂)`, and the arithmetic of the count `|V₀| + 1 ≤ c M`.
-/

open Finset Nat

namespace LonelyNPReg2

/-! ### R1 : the prime lemma -/

/-- Real form of the Chebyshev-type bound: `π(2^j) ≥ (2^j - j - 1)/j`. -/
theorem pi_two_pow_real (j : ℕ) (hj : 1 ≤ j) :
    (((2 : ℝ) ^ j - j - 1) / j) ≤ (Nat.primeCounting (2 ^ j) : ℝ) := by
  have h := Chebyshev.pi_ge (2 ^ j)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have e1 : Real.log (((2 ^ j : ℕ) : ℝ)) = j * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have e2 : Real.log (((2 ^ j : ℕ) : ℝ) + 1) ≤ (j + 1) * Real.log 2 := by
    have : (((2 ^ j : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (j + 1) := by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    calc Real.log (((2 ^ j : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
          Real.log_le_log (by positivity) this
      _ = (j + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  rw [e1] at h
  refine le_trans ?_ h
  have hden : 0 < (j : ℝ) * Real.log 2 := by positivity
  rw [div_le_div_iff₀ hj0 hden]
  push_cast at e2 ⊢
  nlinarith [mul_nonneg hj0.le (sub_nonneg.2 e2)]

/-- Natural-number form: `2^j - j - 1 ≤ j π(2^j)` (as integers). -/
theorem pi_two_pow_nat (j : ℕ) (hj : 1 ≤ j) :
    ((2 : ℤ) ^ j - j - 1) ≤ (j : ℤ) * (Nat.primeCounting (2 ^ j) : ℤ) := by
  have h := pi_two_pow_real j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rw [div_le_iff₀ hj0] at h
  have : (((2 : ℤ) ^ j - j - 1 : ℤ) : ℝ) ≤ (((j : ℤ) * (Nat.primeCounting (2 ^ j) : ℤ) : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

lemma two_pow_ge (a : ℕ) (ha : 3 ≤ a) : 2 * a + 1 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- The number `a = max 3 ⌈log₂(k+2)⌉` and the bounds on `4^a`. -/
theorem enough_primes_count (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Nat.primeCounting (4 ^ (max 3 (Nat.clog 2 (k + 2)))) ∧
      4 ^ (max 3 (Nat.clog 2 (k + 2))) < 4 * (k + 6) ^ 2 := by
  set a := max 3 (Nat.clog 2 (k + 2)) with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hk2 : k + 2 ≤ 2 ^ a := by
    calc k + 2 ≤ 2 ^ (Nat.clog 2 (k + 2)) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h4 : (4 : ℕ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
  constructor
  · have hp := pi_two_pow_nat (2 * a) (by omega)
    rw [← h4] at hp
    have hg := two_pow_ge a ha3
    have hprod : (k + 2) * (2 * a + 1) ≤ 4 ^ a := by
      calc (k + 2) * (2 * a + 1) ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul hk2 hg
        _ = 4 ^ a := by rw [← mul_pow]; norm_num
    have hz : (((k + 2) * (2 * a + 1) : ℕ) : ℤ) ≤ ((4 ^ a : ℕ) : ℤ) := by exact_mod_cast hprod
    push_cast at hz hp
    have : ((2 * a : ℕ) : ℤ) * (k : ℤ) ≤ (2 * a : ℤ) * (Nat.primeCounting (4 ^ a) : ℤ) := by
      push_cast; nlinarith
    have hapos : (0 : ℤ) < 2 * a := by omega
    have := le_of_mul_le_mul_left (by push_cast at this; linarith : (2 * a : ℤ) * k ≤ (2 * a : ℤ) * (Nat.primeCounting (4 ^ a) : ℤ)) hapos
    exact_mod_cast this
  · rcases le_total (Nat.clog 2 (k + 2)) 3 with hc | hc
    · have : a = 3 := by rw [ha]; exact max_eq_left hc
      rw [this]
      nlinarith
    · have : a = Nat.clog 2 (k + 2) := by rw [ha]; exact max_eq_right hc
      have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := k + 2) (by omega)
      have hpos : 0 < Nat.clog 2 (k + 2) := by omega
      have h2 : 2 ^ a < 2 * (k + 2) := by
        rw [this]
        have : 2 ^ (Nat.clog 2 (k + 2)) = 2 * 2 ^ (Nat.clog 2 (k + 2)).pred := by
          rw [← _root_.pow_succ']; congr 1
        omega
      have h4' : (4 : ℕ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
      rw [h4']
      nlinarith

/-- There are `ν` odd primes avoiding a given set of at most `J` primes, all below
`4 (ν + J + 7)^2` (the first `ν + J + 1` primes are below `4 (ν + J + 7)^2`). -/
theorem exists_small_odd_primes (ν J : ℕ) (F : Finset ℕ) (hF : F.card ≤ J) :
    ∃ T : Finset ℕ, T.card = ν ∧
      ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ F ∧ p < 4 * (ν + J + 7) ^ 2 := by
  obtain ⟨hc, hb⟩ := enough_primes_count (ν + J + 1) (by omega)
  set N := 4 ^ (max 3 (Nat.clog 2 (ν + J + 1 + 2))) with hN
  have hS : (Nat.primesLE N).card = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N
  have hsub : (Nat.primesLE N) \ (insert 2 F) ⊆ Nat.primesLE N := Finset.sdiff_subset
  have hcard : ν ≤ ((Nat.primesLE N) \ (insert 2 F)).card := by
    have h1 : (Nat.primesLE N).card ≤ ((Nat.primesLE N) \ (insert 2 F)).card + (insert 2 F).card := by
      have := Finset.card_le_card_sdiff_add_card (s := Nat.primesLE N) (t := insert 2 F)
      exact this
    have h2 : (insert 2 F).card ≤ F.card + 1 := Finset.card_insert_le _ _
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨T, hTc, fun p hp => ?_⟩
  have hp' := hT hp
  rw [Finset.mem_sdiff] at hp'
  obtain ⟨hp1, hp2⟩ := hp'
  rw [Nat.primesLE, Nat.mem_primesBelow] at hp1
  rw [Finset.mem_insert, not_or] at hp2
  refine ⟨hp1.2, hp2.1, hp2.2, ?_⟩
  have : N < 4 * (ν + J + 1 + 6) ^ 2 := hb
  have h7 : 4 * (ν + J + 1 + 6) ^ 2 = 4 * (ν + J + 7) ^ 2 := by ring_nf
  omega


/-! ### R2 : the fixed data and the explicit modulus `h = Q^⌈log_Q X₀⌉` -/

/-- The fixed data attached to a rational `c = c₁/c₂ > 1`: primes `ℓ₁, …, ℓ_J` not dividing `c₂`
with `∏ (1 - 1/ℓ) < ϱ'`, where `ϱ' = min(c - 1, 1)`, written without division as
`∏ (ℓ - 1) · c₂ < ∏ ℓ · min(c₁ - c₂, c₂)`.  (Their existence, from the divergence of `∑ 1/p`,
is not part of this structure.) -/
structure FixedData where
  c1 : ℕ
  c2 : ℕ
  hc2 : 0 < c2
  hc : c2 < c1
  ls : Finset ℕ
  hprime : ∀ l ∈ ls, l.Prime
  hndvd : ∀ l ∈ ls, ¬ l ∣ c2
  hdens : (∏ l ∈ ls, (l - 1)) * c2 < (∏ l ∈ ls, l) * min (c1 - c2) c2

namespace FixedData
variable (F : FixedData)

/-- `P = ℓ₁ ⋯ ℓ_J`. -/
def P : ℕ := ∏ l ∈ F.ls, l
/-- `Q = P^φ(c₂)`. -/
def Q : ℕ := F.P ^ Nat.totient F.c2
/-- `ϱ' c₂ = min(c₁ - c₂, c₂)`. -/
def m' : ℕ := min (F.c1 - F.c2) F.c2
/-- The number of primes `ℓ`. -/
def J : ℕ := F.ls.card
/-- The modulus `h = Q^⌈log_Q X₀⌉`. -/
def hOf (X0 : ℕ) : ℕ := F.Q ^ Nat.clog F.Q X0

lemma m'_pos : 1 ≤ F.m' := by
  unfold m'
  have := F.hc
  have := F.hc2
  omega

lemma m'_le_c2 : F.m' ≤ F.c2 := min_le_right _ _
lemma m'_le_d : F.m' ≤ F.c1 - F.c2 := min_le_left _ _

lemma ls_nonempty : F.ls.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := F.hdens
  rw [h] at this
  have h2 := F.m'_le_c2
  unfold m' at h2
  simp at this

lemma J_pos : 1 ≤ F.J := Finset.card_pos.2 F.ls_nonempty

lemma P_ge_two : 2 ≤ F.P := by
  obtain ⟨l, hl⟩ := F.ls_nonempty
  have hl2 := (F.hprime l hl).two_le
  have : l ∣ F.P := Finset.dvd_prod_of_mem _ hl
  have hP : 0 < F.P := Finset.prod_pos (fun l hl => (F.hprime l hl).pos)
  exact le_trans hl2 (Nat.le_of_dvd hP this)

lemma P_pos : 0 < F.P := by have := F.P_ge_two; omega

lemma coprime_P_c2 : Nat.Coprime F.P F.c2 := by
  apply Nat.Coprime.prod_left
  intro l hl
  exact (Nat.Prime.coprime_iff_not_dvd (F.hprime l hl)).2 (F.hndvd l hl)

lemma Q_ge_two : 2 ≤ F.Q := by
  have hP := F.P_ge_two
  have ht : 1 ≤ Nat.totient F.c2 := Nat.totient_pos.2 F.hc2
  unfold Q
  calc 2 ≤ F.P := hP
    _ = F.P ^ 1 := (pow_one _).symm
    _ ≤ F.P ^ Nat.totient F.c2 := Nat.pow_le_pow_right (by omega) ht

lemma Q_modEq : F.Q ≡ 1 [MOD F.c2] := by
  unfold Q
  exact Nat.ModEq.pow_totient F.coprime_P_c2

lemma P_dvd_Q : F.P ∣ F.Q := by
  have ht : 1 ≤ Nat.totient F.c2 := Nat.totient_pos.2 F.hc2
  unfold Q
  exact dvd_pow_self _ (by omega)

lemma Q_primeFactors : F.Q.primeFactors = F.ls := by
  have ht : Nat.totient F.c2 ≠ 0 := (Nat.totient_pos.2 F.hc2).ne'
  unfold Q P
  rw [Nat.primeFactors_pow _ ht]
  exact Nat.primeFactors_prod F.hprime

/-- `X₀ ≤ h`. -/
lemma le_hOf (X0 : ℕ) : X0 ≤ F.hOf X0 := Nat.le_pow_clog (by have := F.Q_ge_two; omega) X0

/-- `h < Q X₀` for `X₀ ≥ 2`. -/
lemma hOf_lt (X0 : ℕ) (hX : 2 ≤ X0) : F.hOf X0 < F.Q * X0 := by
  have hQ := F.Q_ge_two
  have hpos : 0 < Nat.clog F.Q X0 := Nat.clog_pos (by omega) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (b := F.Q) (by omega) (x := X0) (by omega)
  unfold hOf
  have : F.Q ^ Nat.clog F.Q X0 = F.Q * F.Q ^ (Nat.clog F.Q X0).pred := by
    rw [← _root_.pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos hpos).symm
  rw [this]
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

lemma hOf_pos (X0 : ℕ) (hX : 2 ≤ X0) : 0 < F.hOf X0 := by
  have := F.le_hOf X0; omega

/-- `h ≡ 1 (mod c₂)`, so `c₂ ∣ M = h - 1`. -/
lemma hOf_modEq (X0 : ℕ) : F.hOf X0 ≡ 1 [MOD F.c2] := by
  unfold hOf
  have := F.Q_modEq.pow (Nat.clog F.Q X0)
  simpa using this

lemma c2_dvd_hOf_sub_one (X0 : ℕ) (hX : 2 ≤ X0) : F.c2 ∣ F.hOf X0 - 1 := by
  have h1 := F.hOf_modEq X0
  have hp := F.hOf_pos X0 hX
  exact (Nat.modEq_iff_dvd' (by omega)).1 h1.symm

lemma clog_pos' (X0 : ℕ) (hX : 2 ≤ X0) : 0 < Nat.clog F.Q X0 :=
  Nat.clog_pos (by have := F.Q_ge_two; omega) (by omega)

/-- The prime divisors of `h` are exactly `ℓ₁, …, ℓ_J`. -/
lemma hOf_primeFactors (X0 : ℕ) (hX : 2 ≤ X0) : (F.hOf X0).primeFactors = F.ls := by
  unfold hOf
  rw [Nat.primeFactors_pow _ (F.clog_pos' X0 hX).ne']
  exact F.Q_primeFactors

lemma P_dvd_hOf (X0 : ℕ) (hX : 2 ≤ X0) : F.P ∣ F.hOf X0 := by
  unfold hOf
  exact F.P_dvd_Q.trans (dvd_pow_self _ (F.clog_pos' X0 hX).ne')

/-- A prime dividing `h` is one of the `ℓ`. -/
lemma mem_ls_of_dvd (X0 : ℕ) (hX : 2 ≤ X0) (p : ℕ) (hp : p.Prime) (hd : p ∣ F.hOf X0) : p ∈ F.ls := by
  rw [← F.hOf_primeFactors X0 hX]
  exact Nat.mem_primeFactors.2 ⟨hp, hd, (F.hOf_pos X0 hX).ne'⟩

/-- An `ℓ` divides `h` (needed for the converse: `b` coprime to `h` iff no `ℓ` divides `b`). -/
lemma ls_dvd_hOf (X0 : ℕ) (hX : 2 ≤ X0) (l : ℕ) (hl : l ∈ F.ls) : l ∣ F.hOf X0 := by
  have : l ∈ (F.hOf X0).primeFactors := by rw [F.hOf_primeFactors X0 hX]; exact hl
  exact (Nat.mem_primeFactors.1 this).2.1

/-- `b` is coprime to `h` iff no `ℓ` divides `b`. -/
lemma coprime_hOf_iff (X0 : ℕ) (hX : 2 ≤ X0) (b : ℕ) :
    Nat.Coprime b (F.hOf X0) ↔ ∀ l ∈ F.ls, ¬ l ∣ b := by
  constructor
  · intro hc l hl hlb
    have := Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hlb (F.ls_dvd_hOf X0 hX l hl))
    exact (F.hprime l hl).one_lt.ne' this
  · intro h
    by_contra hc
    obtain ⟨p, hp, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    exact h p (F.mem_ls_of_dvd X0 hX p hp hpd.2) hpd.1

/-- The density bound `φ(h) c₂ < h · min(c₁ - c₂, c₂)`, that is `φ(h)/h < ϱ'`. -/
lemma totient_hOf_lt (X0 : ℕ) (hX : 2 ≤ X0) :
    Nat.totient (F.hOf X0) * F.c2 < F.hOf X0 * F.m' := by
  have h1 := Nat.totient_mul_prod_primeFactors (F.hOf X0)
  rw [F.hOf_primeFactors X0 hX] at h1
  have hP : 0 < F.P := F.P_pos
  have hh := F.hOf_pos X0 hX
  have hd := F.hdens
  change (∏ l ∈ F.ls, (l - 1)) * F.c2 < F.P * F.m' at hd
  have h2 : Nat.totient (F.hOf X0) * F.P = F.hOf X0 * ∏ l ∈ F.ls, (l - 1) := h1
  have h3 : (Nat.totient (F.hOf X0) * F.c2) * F.P < (F.hOf X0 * F.m') * F.P := by
    calc (Nat.totient (F.hOf X0) * F.c2) * F.P
        = (Nat.totient (F.hOf X0) * F.P) * F.c2 := by ring
      _ = F.hOf X0 * ((∏ l ∈ F.ls, (l - 1)) * F.c2) := by rw [h2]; ring
      _ < F.hOf X0 * (F.P * F.m') := Nat.mul_lt_mul_of_pos_left hd hh
      _ = (F.hOf X0 * F.m') * F.P := by ring
  exact lt_of_mul_lt_mul_right h3 (Nat.zero_le _)

/-- The arithmetic behind `|V₀| + 1 ≤ cM`: `B` reference units with `2B + 2 ≤ φ(h)`, `J` primes
`ℓ`, `E` pairs of `Z ∪ X`, `M = h - 1`, `2 c₂ (J + E + 2) ≤ M` give
`c₂ (M + B + J + E) ≤ c₁ M`. -/
lemma count_arith (c1 c2 m' h B J E phi : ℕ) (hm1 : 1 ≤ m') (hm2 : m' ≤ c2) (hm3 : m' ≤ c1 - c2)
    (hc : c2 < c1) (hB : 2 * B + 2 ≤ phi) (hphi : phi * c2 < h * m') (hE : 2 * c2 * (J + E + 2) ≤ h - 1)
    (hh : 1 ≤ h) :
    c2 * ((h - 1) + B + J + E) ≤ c1 * (h - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, h = M + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hE ⊢
  obtain ⟨d, rfl⟩ : ∃ d, c1 = c2 + d := ⟨c1 - c2, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hm3
  have e1 : 2 * c2 * B + 2 * c2 ≤ phi * c2 := by nlinarith
  have e2 : M * m' ≤ M * d := Nat.mul_le_mul_left _ hm3
  have e3 : M ≤ M * m' := Nat.le_mul_of_pos_right _ hm1
  nlinarith

end FixedData

/-! ### Axiom audit -/

#print axioms pi_two_pow_real
#print axioms pi_two_pow_nat
#print axioms enough_primes_count
#print axioms exists_small_odd_primes
#print axioms FixedData.Q_modEq
#print axioms FixedData.hOf_lt
#print axioms FixedData.hOf_primeFactors
#print axioms FixedData.coprime_hOf_iff
#print axioms FixedData.totient_hOf_lt
#print axioms FixedData.count_arith

end LonelyNPReg2
