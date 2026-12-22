/-
# The chain lemma on the wide window `1/(K+3) < δ < 1/(K+1)`

Let `K ≥ 1`, `M = K+1`, `g = K+2`, `ε = 1/M - δ`.  The earlier files prove the chain lemma for
`0 < ε ≤ 1/(M(M+1))` (that is `1/(K+2) ≤ δ < 1/(K+1)`).  This file proves it under the weaker
hypothesis `0 < ε < 2/(M(M+2))` (that is `1/(K+3) < δ < 1/(K+1)`), following the three steps of
the written proof:

* Step 0: the intervals `a/M + I(a)` lie in `F_δ` (only `0 < ε < 1/M` is used);
* Step 1: `x ∈ F_δ` and `g x ∈ F_δ` force `x ∈ a/M + I(a) + ℤ` (Dirichlet approximation with
  `M + 1` multiples);
* Step 2: no jump, `(g+1) ε < 2/M`.

Main results: `chain_wide` (the wide chain lemma, same shape as `chain_sharp`),
`chain_wide_delta` (the same in terms of the threshold `δ`), `chain_wide_tc` (for a time `t` and a
positive integer `c`), `chain_sharp_of_wide` (the sharp-range chain lemma is a special case),
`wide_window_exists` (every `δ ∈ (0,1/2)` lies in a wide window), and `chain_wide_endpoint_fails`
(at `δ = 1/(K+3)` the equivalence fails at every depth `k ≥ 1`).
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp

open Finset LonelyNP LonelyNPSharp

namespace LonelyNPWide

/-- Hypothesis (E) of the wide window: `0 < ε < 2/(M(M+2))`, `M = K+1`. -/
def EHypW (K : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3))

/-! ### Basic facts on `U` and `I(a)` -/

lemma Ufacts (K : ℕ) (hK : 1 ≤ K) (a : ℕ) (ha : a ∈ Uset K) :
    1 ≤ a ∧ a ≤ K ∧ Nat.Coprime a (K + 1) ∧ 1 ≤ invMod (K + 1) a ∧ invMod (K + 1) a ≤ K ∧
      ∃ c : ℕ, a * invMod (K + 1) a = (K + 1) * c + 1 := by
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨h1, h2⟩, hc⟩ := ha
  obtain ⟨hj1, hjM, hm⟩ := invMod_spec (M := K + 1) (by omega) hc
  refine ⟨h1, h2, hc, hj1, by omega, a * invMod (K + 1) a / (K + 1), ?_⟩
  have := Nat.div_add_mod (a * invMod (K + 1) a) (K + 1)
  rw [hm] at this
  exact this.symm

lemma j2cast (K : ℕ) (a : ℕ) (hj : invMod (K + 1) a ≤ K) :
    ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) = (K : ℝ) + 1 - (invMod (K + 1) a : ℝ) := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma Iblk_iff (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) :
    θ ∈ Iblk K a ε ↔ -ε ≤ (invMod (K + 1) a : ℝ) * θ ∧
      ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ ≤ ε := by
  obtain ⟨_, _, _, hj1, hjK, _⟩ := Ufacts K hK a ha
  have hj1r : (0 : ℝ) < (invMod (K + 1) a : ℕ) := by exact_mod_cast hj1
  have hj2r : (0 : ℝ) < ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) := by
    have : 0 < K + 1 - invMod (K + 1) a := by omega
    exact_mod_cast this
  have e := j2cast K a hjK
  unfold Iblk
  rw [Set.mem_Icc, div_le_iff₀ hj1r, le_div_iff₀ hj2r, e]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- If `M ∣ P - j`, `0 < P` and `0 < j < M`, then `j ≤ P`. -/
lemma sep_le (M j P : ℤ) (hM : 0 < M) (hj : j < M) (hP : 0 < P) (hd : M ∣ P - j) : j ≤ P := by
  obtain ⟨t, ht⟩ := hd
  by_contra h
  push Not at h
  rcases lt_or_ge t 0 with ht0 | ht0
  · have : M * t ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hM.le
    linarith
  · have : 0 ≤ M * t := mul_nonneg hM.le ht0
    linarith

/-! ### Step 0 -/

lemma step0 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε0 : 0 < ε) (hεM : ε < 1 / ((K : ℝ) + 1))
    (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (hθ : θ ∈ Iblk K a ε) (n : ℤ) :
    (a : ℝ) / ((K : ℝ) + 1) + θ + n ∈ Fset K (1 / ((K : ℝ) + 1) - ε) := by
  rw [Iblk_iff K hK ε a ha] at hθ
  obtain ⟨ha1, haK, hcop, hj1, hj1K, c, hc⟩ := Ufacts K hK a ha
  generalize hj1d : invMod (K + 1) a = j1 at hj1 hj1K hc hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  intro j hj
  rw [mem_Icc] at hj
  obtain ⟨hjl, hjK⟩ := hj
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hδ0 : 0 < 1 / ((K : ℝ) + 1) - ε := by
    have : ε < 1 / ((K : ℝ) + 1) := hεM
    linarith
  obtain ⟨q, ρ, hq⟩ : ∃ q ρ : ℕ, (K + 1) * q + ρ = j * a ∧ ρ = (j * a) % (K + 1) :=
    ⟨(j * a) / (K + 1), (j * a) % (K + 1), Nat.div_add_mod _ _, rfl⟩
  obtain ⟨hq1, hρdef⟩ := hq
  have hρlt : ρ < K + 1 := by rw [hρdef]; exact Nat.mod_lt _ (by omega)
  have hρpos : 1 ≤ ρ := by
    by_contra h
    have hρ0 : ρ = 0 := by omega
    have hdvd : (K + 1) ∣ j * a := by
      apply Nat.dvd_of_mod_eq_zero; rw [← hρdef]; exact hρ0
    have h2 : (K + 1) ∣ j := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    have := Nat.le_of_dvd (by omega) h2
    omega
  -- integer relations
  have hq' : ((K : ℤ) + 1) * q + ρ = j * a := by exact_mod_cast hq1
  have hc' : (a : ℤ) * j1 = ((K : ℤ) + 1) * c + 1 := by exact_mod_cast hc
  have h1eq : (ρ : ℤ) * j1 - j = ((K : ℤ) + 1) * (j * c - q * j1) := by
    linear_combination (j1 : ℤ) * hq' + (j : ℤ) * hc'
  have hA : (j : ℤ) ≤ (ρ : ℤ) * j1 := by
    apply sep_le ((K : ℤ) + 1) j _ (by positivity) (by omega)
    · have : (0 : ℤ) < ρ := by exact_mod_cast hρpos
      have : (0 : ℤ) < j1 := by exact_mod_cast hj1
      positivity
    · exact ⟨_, h1eq⟩
  have hB : (j : ℤ) ≤ (((K : ℤ) + 1) - ρ) * (((K : ℤ) + 1) - j1) := by
    apply sep_le ((K : ℤ) + 1) j _ (by positivity) (by omega)
    · have h1 : (0 : ℤ) < ((K : ℤ) + 1) - ρ := by
        have : (ρ : ℤ) < (K : ℤ) + 1 := by exact_mod_cast hρlt
        linarith
      have h2 : (0 : ℤ) < ((K : ℤ) + 1) - j1 := by
        have : (j1 : ℤ) ≤ K := by exact_mod_cast hj1K
        linarith
      positivity
    · refine ⟨((K : ℤ) + 1) - ρ - j1 + (j * c - q * j1), ?_⟩
      linear_combination h1eq
  have hAr : (j : ℝ) ≤ (ρ : ℝ) * j1 := by exact_mod_cast hA
  have hBr : (j : ℝ) ≤ (((K : ℝ) + 1) - ρ) * (((K : ℝ) + 1) - j1) := by
    have h2 : (((j : ℤ) : ℤ) : ℝ) ≤ ((((K : ℤ) + 1 - ρ) * (((K : ℤ) + 1) - j1) : ℤ) : ℝ) := by
      exact_mod_cast hB
    push_cast at h2; exact h2
  have hjaR : (j : ℝ) * a = ((K : ℝ) + 1) * q + ρ := by exact_mod_cast hq1.symm
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρpos
  have hρr2 : (ρ : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast hρlt
  have hj1r : (1 : ℝ) ≤ j1 := by exact_mod_cast hj1
  have hj1Kr : (j1 : ℝ) ≤ K := by exact_mod_cast hj1K
  -- the value
  set M : ℝ := (K : ℝ) + 1 with hM
  have e : (j : ℝ) * ((a : ℝ) / M + θ + n) =
      ((ρ : ℝ) / M + j * θ) + ((q + j * n : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination hjaR
  rw [e, dist1_add_int, le_dist1_iff]
  have hjθlo : -((ρ : ℝ) * ε) ≤ j * θ := by
    rcases le_or_gt 0 θ with h | h
    · have : 0 ≤ (j : ℝ) * θ := by positivity
      have : 0 ≤ (ρ : ℝ) * ε := by positivity
      linarith
    · have h1 : (j : ℝ) * θ ≥ ((ρ : ℝ) * j1) * θ := by nlinarith
      nlinarith
  have hjθhi : (j : ℝ) * θ ≤ (M - ρ) * ε := by
    rcases le_or_gt θ 0 with h | h
    · have : (j : ℝ) * θ ≤ 0 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have : 0 ≤ (M - ρ) * ε := by
        apply mul_nonneg (by linarith) hε0.le
      linarith
    · have h1 : (j : ℝ) * θ ≤ ((M - ρ) * (M - j1)) * θ := by nlinarith
      have h2 : (M - j1) * θ ≤ ε := hθ2
      have hMρ : 0 ≤ M - ρ := by linarith
      nlinarith
  have hρe : (ρ : ℝ) / M = ρ * (1 / M) := by ring
  have h1M : M * (1 / M) = 1 := by field_simp
  have hlo : (1 / M - ε) ≤ (ρ : ℝ) / M + j * θ := by
    have hp : 0 ≤ ((ρ : ℝ) - 1) * (1 / M - ε) := mul_nonneg (by linarith) hδ0.le
    rw [hρe]; linarith
  have hhi : (ρ : ℝ) / M + j * θ ≤ 1 - (1 / M - ε) := by
    have hp : 0 ≤ (M - (ρ : ℝ) - 1) * (1 / M - ε) := mul_nonneg (by linarith) hδ0.le
    rw [hρe]; linarith
  have hy0 : 0 ≤ (ρ : ℝ) / M + j * θ := by linarith
  have hy1 : (ρ : ℝ) / M + j * θ < 1 := by linarith
  rw [Int.fract_eq_self.2 ⟨hy0, hy1⟩]
  exact ⟨hlo, hhi⟩

/-! ### Bridges: the multiples `j₁ x` and `j₂ x` -/

lemma dist_j1 (K : ℕ) (hK : 1 ≤ K) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (n : ℤ) :
    dist1 ((invMod (K + 1) a : ℝ) * ((a : ℝ) / ((K : ℝ) + 1) + θ + n)) =
      dist1 (1 / ((K : ℝ) + 1) + (invMod (K + 1) a : ℝ) * θ) := by
  obtain ⟨_, _, _, hj1, hjK, c, hc⟩ := Ufacts K hK a ha
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcR : (a : ℝ) * (invMod (K + 1) a : ℝ) = ((K : ℝ) + 1) * c + 1 := by exact_mod_cast hc
  have e : (invMod (K + 1) a : ℝ) * ((a : ℝ) / ((K : ℝ) + 1) + θ + n) =
      (1 / ((K : ℝ) + 1) + (invMod (K + 1) a : ℝ) * θ) +
        (((c : ℤ) + (invMod (K + 1) a : ℤ) * n : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination hcR
  rw [e, dist1_add_int]

lemma dist_j2 (K : ℕ) (hK : 1 ≤ K) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (n : ℤ) :
    dist1 (((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * ((a : ℝ) / ((K : ℝ) + 1) + θ + n)) =
      dist1 (1 / ((K : ℝ) + 1) - ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ) := by
  obtain ⟨_, _, _, hj1, hjK, c, hc⟩ := Ufacts K hK a ha
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcR : (a : ℝ) * (invMod (K + 1) a : ℝ) = ((K : ℝ) + 1) * c + 1 := by exact_mod_cast hc
  rw [j2cast K a hjK]
  have e : ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * ((a : ℝ) / ((K : ℝ) + 1) + θ + n) =
      -(1 / ((K : ℝ) + 1) - ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ) +
        ((((a : ℤ) - c) + ((K : ℤ) + 1 - (invMod (K + 1) a : ℤ)) * n : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hcR
  rw [e, dist1_add_int, dist1_neg]

/-- Consequence of `δ ≤ dist1 w`, for `w` near the origin. -/
lemma lo_gen (M : ℝ) (hM : 2 ≤ M) (δ w : ℝ) (hd : δ ≤ dist1 w) (h1 : -(1 / M) < w)
    (h2 : w < 2 / M) (h3 : -w < δ) : δ ≤ w := by
  have hMpos : 0 < M := by linarith
  have hM1 : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM
  have h2M : 2 / M ≤ 1 := by rw [div_le_one hMpos]; exact hM
  rcases le_or_gt 0 w with h | h
  · have hlt : w < 1 := by linarith
    have := ((le_dist1_iff δ w).1 hd).1
    rwa [Int.fract_eq_self.2 ⟨h, hlt⟩] at this
  · exfalso
    have habs : |w| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [dist1_of_abs_le habs, abs_of_neg h] at hd
    linarith

/-! ### Step 1 -/

lemma dist1_le_abs (z : ℝ) : dist1 z ≤ |z| := by
  unfold dist1
  have := round_le z 0
  simpa using this

lemma step1 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypW K ε) (x : ℝ)
    (hx0 : x ∈ Fset K (1 / ((K : ℝ) + 1) - ε))
    (hx1 : x * ((K : ℝ) + 2) ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) :
    ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, θ ∈ Iblk K a ε ∧ x = (a : ℝ) / ((K : ℝ) + 1) + θ + n := by
  obtain ⟨hε0, hεw⟩ := hε
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK3 : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set δ : ℝ := 1 / ((K : ℝ) + 1) - ε with hδdef
  have hδ : 1 / ((K : ℝ) + 3) < δ := by
    have e : 1 / ((K : ℝ) + 1) - 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) = 1 / ((K : ℝ) + 3) := by
      field_simp; ring
    rw [hδdef]; linarith
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  -- Dirichlet
  obtain ⟨s, k, hk0, hkn, hsk⟩ := Real.exists_int_int_abs_mul_sub_le x (n := K + 2) (by omega)
  lift k to ℕ using hk0.le
  have hkn' : k ≤ K + 2 := by exact_mod_cast hkn
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hsk' : |(k : ℝ) * x - s| ≤ 1 / ((K : ℝ) + 3) := by
    have h := hsk
    push_cast at h
    have e2 : (K : ℝ) + 2 + 1 = (K : ℝ) + 3 := by ring
    rw [e2] at h
    exact h
  have hdk : dist1 ((k : ℝ) * x) < δ := by
    have h1 : dist1 ((k : ℝ) * x) ≤ |(k : ℝ) * x - s| := by
      unfold dist1; exact round_le _ s
    linarith
  have hkM : k = K + 1 := by
    by_contra hne
    rcases lt_or_ge k (K + 1) with h | h
    · have := hx0 k (mem_Icc.2 ⟨hk0', by omega⟩)
      linarith
    · have hk2 : k = K + 2 := by omega
      subst hk2
      have := hx1 1 (mem_Icc.2 ⟨le_rfl, hK⟩)
      have e : ((1 : ℕ) : ℝ) * (x * ((K : ℝ) + 2)) = ((K + 2 : ℕ) : ℝ) * x := by push_cast; ring
      rw [e] at this
      linarith
  subst hkM
  push_cast at hsk'
  -- θ and the residue
  set θ : ℝ := x - (s : ℝ) / ((K : ℝ) + 1) with hθdef
  have hθb : |θ| ≤ 1 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by
    have e : θ = (((K : ℝ) + 1) * x - s) / ((K : ℝ) + 1) := by rw [hθdef]; field_simp
    rw [e, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |((K : ℝ) + 1) * x - s| ≤ 1 / ((K : ℝ) + 3) := hsk'
      _ = 1 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) * ((K : ℝ) + 1) := by field_simp
  -- reduce s modulo K+1
  obtain ⟨a, n0, haM, hsa⟩ : ∃ (a : ℕ) (n0 : ℤ), a < K + 1 ∧ s = (a : ℤ) + ((K : ℤ) + 1) * n0 := by
    refine ⟨(s % ((K : ℤ) + 1)).toNat, s / ((K : ℤ) + 1), ?_, ?_⟩
    · have h1 : 0 ≤ s % ((K : ℤ) + 1) := Int.emod_nonneg _ (by omega)
      have h2 : s % ((K : ℤ) + 1) < (K : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
      omega
    · have h1 : 0 ≤ s % ((K : ℤ) + 1) := Int.emod_nonneg _ (by omega)
      have := Int.emod_add_mul_ediv s ((K : ℤ) + 1)
      rw [Int.toNat_of_nonneg h1]
      linarith
  have hxe : x = (a : ℝ) / ((K : ℝ) + 1) + θ + n0 := by
    have : (s : ℝ) = a + ((K : ℝ) + 1) * n0 := by exact_mod_cast hsa
    rw [hθdef, this]; field_simp; ring
  -- coprimality
  have hcop : Nat.Coprime a (K + 1) := by
    by_contra hnc
    set d := Nat.gcd a (K + 1) with hd
    have hd1 : d ≠ 1 := hnc
    have hdM : d ∣ K + 1 := Nat.gcd_dvd_right _ _
    have hda : d ∣ a := Nat.gcd_dvd_left _ _
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdM (by omega)
    have hd2 : 2 ≤ d := by omega
    obtain ⟨j', hj'⟩ := hdM
    obtain ⟨a', ha'⟩ := hda
    have hj'0 : 0 < j' := by
      rcases Nat.eq_zero_or_pos j' with h | h
      · rw [h] at hj'; omega
      · exact h
    have h2j : 2 * j' ≤ K + 1 := by rw [hj']; nlinarith
    have hmem : j' ∈ Icc 1 K := by
      rw [mem_Icc]; constructor <;> [omega; (rcases Nat.lt_or_ge j' (K + 1) with h | h <;> [omega; omega])]
    have hjx := hx0 j' hmem
    have e : (j' : ℝ) * x = j' * θ + ((a' + j' * n0 : ℤ) : ℝ) := by
      have hjr : ((K : ℝ) + 1) = d * j' := by exact_mod_cast hj'
      have har : (a : ℝ) = d * a' := by exact_mod_cast ha'
      have hd0r : (0 : ℝ) < d := by exact_mod_cast hd0
      have hj0r : (0 : ℝ) < j' := by exact_mod_cast hj'0
      rw [hxe]; push_cast
      rw [har, hjr]; field_simp; ring
    rw [e, dist1_add_int] at hjx
    have h1 := dist1_le_abs ((j' : ℝ) * θ)
    have h2 : |(j' : ℝ) * θ| ≤ 1 / (2 * ((K : ℝ) + 3)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j')]
      have h2j' : 2 * (j' : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast h2j
      calc (j' : ℝ) * |θ| ≤ (j' : ℝ) * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 3))) :=
            mul_le_mul_of_nonneg_left hθb (Nat.cast_nonneg j')
        _ ≤ 1 / (2 * ((K : ℝ) + 3)) := by
            rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have h3 : 1 / (2 * ((K : ℝ) + 3)) < δ := by
      have : 1 / (2 * ((K : ℝ) + 3)) < 1 / ((K : ℝ) + 3) := by
        apply one_div_lt_one_div_of_lt hK3; linarith
      linarith
    linarith
  have haU : a ∈ Uset K := by
    have ha0 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        rw [Nat.coprime_zero_left] at hcop; omega
      · exact h
    simp only [Uset, mem_filter, mem_Icc]
    exact ⟨⟨ha0, by omega⟩, hcop⟩
  refine ⟨a, haU, n0, θ, ?_, hxe⟩
  -- the interval
  rw [Iblk_iff K hK ε a haU]
  obtain ⟨_, _, _, hj1, hjK, c, hc⟩ := Ufacts K hK a haU
  have hj1r : (1 : ℝ) ≤ (invMod (K + 1) a : ℝ) := by exact_mod_cast hj1
  have hj1Kr : (invMod (K + 1) a : ℝ) ≤ K := by exact_mod_cast hjK
  have hθ' : -(1 / (((K : ℝ) + 1) * ((K : ℝ) + 3))) ≤ θ ∧ θ ≤ 1 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) :=
    abs_le.1 hθb
  have hbd : ((K : ℝ)) / (((K : ℝ) + 1) * ((K : ℝ) + 3)) < 1 / ((K : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) hMpos]; nlinarith
  have hbd' : 1 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) * (K : ℝ) = (K : ℝ) / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by
    ring
  have hM2 : (2 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  constructor
  · -- lower end
    have hd1 := hx0 (invMod (K + 1) a) (mem_Icc.2 ⟨hj1, hjK⟩)
    rw [hxe, dist_j1 K hK a haU] at hd1
    have hjθ : |(invMod (K + 1) a : ℝ) * θ| ≤ (K : ℝ) / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc (invMod (K + 1) a : ℝ) * |θ| ≤ (K : ℝ) * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 3))) :=
            mul_le_mul hj1Kr hθb (abs_nonneg _) (by linarith)
        _ = _ := by rw [mul_comm, hbd']
    have hjθ' := abs_le.1 hjθ
    have := lo_gen ((K : ℝ) + 1) hM2 δ _ hd1 (by linarith [hjθ'.1]) (by
      have : 1 / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 1) := by ring
      linarith [hjθ'.2]) (by linarith [hjθ'.1])
    rw [hδdef] at this
    linarith
  · -- upper end
    have hj2 : 1 ≤ K + 1 - invMod (K + 1) a := by omega
    have hd1 := hx0 (K + 1 - invMod (K + 1) a) (mem_Icc.2 ⟨hj2, by omega⟩)
    rw [hxe, dist_j2 K hK a haU] at hd1
    have hj2r : (K : ℝ) + 1 - (invMod (K + 1) a : ℝ) ≤ K := by linarith
    have hj2r' : 0 ≤ (K : ℝ) + 1 - (invMod (K + 1) a : ℝ) := by linarith
    have hjθ : |((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ| ≤
        (K : ℝ) / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by
      rw [abs_mul, abs_of_nonneg hj2r']
      calc ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * |θ| ≤
            (K : ℝ) * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 3))) :=
            mul_le_mul hj2r hθb (abs_nonneg _) (by linarith)
        _ = _ := by rw [mul_comm, hbd']
    have hjθ' := abs_le.1 hjθ
    have := lo_gen ((K : ℝ) + 1) hM2 δ _ hd1 (by linarith [hjθ'.2]) (by
      have : 1 / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 1) := by ring
      linarith [hjθ'.1]) (by linarith [hjθ'.2])
    rw [hδdef] at this
    linarith

/-! ### Step 2 (no jump) -/

lemma step2 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypW K ε) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ)
    (hθ : θ ∈ Iblk K a ε) (z : ℤ)
    (hF : (a : ℝ) / ((K : ℝ) + 1) + ((K : ℝ) + 2) * θ + z ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) :
    ((K : ℝ) + 2) * θ ∈ Iblk K a ε := by
  obtain ⟨hε0, hεw⟩ := hε
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM2 : (2 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hgε : ((K : ℝ) + 3) * ε < 2 / ((K : ℝ) + 1) := by
    rw [lt_div_iff₀ hMpos]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1) * ((K : ℝ) + 3))).1 hεw
    nlinarith
  have hgε2 : ((K : ℝ) + 2) * ε < 2 / ((K : ℝ) + 1) := by nlinarith
  rw [Iblk_iff K hK ε a ha] at hθ ⊢
  obtain ⟨hl, hu⟩ := hθ
  obtain ⟨_, _, _, hj1, hjK, c, hc⟩ := Ufacts K hK a ha
  have hj1r : (1 : ℝ) ≤ (invMod (K + 1) a : ℝ) := by exact_mod_cast hj1
  have hj1Kr : (invMod (K + 1) a : ℝ) ≤ K := by exact_mod_cast hjK
  have hpos2 : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  have h2M : 2 / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) := by ring
  have hgpos : (0 : ℝ) ≤ (K : ℝ) + 2 := by linarith
  constructor
  · by_contra hcon
    push Not at hcon
    have hd1 := hF (invMod (K + 1) a) (mem_Icc.2 ⟨hj1, hjK⟩)
    rw [dist_j1 K hK a ha] at hd1
    have e1 : (invMod (K + 1) a : ℝ) * (((K : ℝ) + 2) * θ) =
        ((K : ℝ) + 2) * ((invMod (K + 1) a : ℝ) * θ) := by ring
    have e2 : ((K : ℝ) + 2) * (-ε) ≤ ((K : ℝ) + 2) * ((invMod (K + 1) a : ℝ) * θ) :=
      mul_le_mul_of_nonneg_left hl hgpos
    have := lo_gen ((K : ℝ) + 1) hM2 _ _ hd1 (by nlinarith) (by linarith) (by nlinarith)
    linarith
  · by_contra hcon
    push Not at hcon
    have hj2 : 1 ≤ K + 1 - invMod (K + 1) a := by omega
    have hd1 := hF (K + 1 - invMod (K + 1) a) (mem_Icc.2 ⟨hj2, by omega⟩)
    rw [dist_j2 K hK a ha] at hd1
    have e1 : ((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * (((K : ℝ) + 2) * θ) =
        ((K : ℝ) + 2) * (((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ) := by ring
    have e2 : ((K : ℝ) + 2) * (((K : ℝ) + 1 - (invMod (K + 1) a : ℝ)) * θ) ≤ ((K : ℝ) + 2) * ε :=
      mul_le_mul_of_nonneg_left hu hgpos
    have := lo_gen ((K : ℝ) + 1) hM2 _ _ hd1 (by nlinarith) (by linarith) (by nlinarith)
    linarith

/-! ### The wide chain lemma -/

theorem chain_wide (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypW K ε) (k : ℕ) (hk : 1 ≤ k)
    (y : ℝ) :
    (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
        y = a / ((K : ℝ) + 1) + θ + n := by
  have hε0 := hε.1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hg1 : (1 : ℝ) ≤ (K : ℝ) + 2 := by linarith
  constructor
  · intro h
    have h0 : y ∈ Fset K (1 / ((K : ℝ) + 1) - ε) := by simpa using h 0 (Nat.zero_le _)
    have h1 : y * ((K : ℝ) + 2) ∈ Fset K (1 / ((K : ℝ) + 1) - ε) := by simpa using h 1 hk
    obtain ⟨a, ha, n, θ, hθ, hy⟩ := step1 K hK ε hε y h0 h1
    refine ⟨a, ha, n, θ, ?_, hy⟩
    have claim : ∀ i ≤ k, ((K : ℝ) + 2) ^ i * θ ∈ Iblk K a ε := by
      intro i
      induction i with
      | zero => intro _; simpa using hθ
      | succ i ih =>
        intro hi
        have hθi := ih (by omega)
        obtain ⟨z, hz⟩ := hshift_gen K a n θ (i + 1)
        have hxe : y * ((K : ℝ) + 2) ^ (i + 1) =
            a / ((K : ℝ) + 1) + ((K : ℝ) + 2) * (((K : ℝ) + 2) ^ i * θ) + z := by
          rw [hy, hz]; ring_nf
        have hF := h (i + 1) hi
        rw [hxe] at hF
        have := step2 K hK ε hε a ha _ hθi z hF
        have e : ((K : ℝ) + 2) ^ (i + 1) * θ = ((K : ℝ) + 2) * (((K : ℝ) + 2) ^ i * θ) := by ring
        rw [e]; exact this
    exact claim k le_rfl
  · rintro ⟨a, ha, n, θ, hθ, rfl⟩ i hi
    have hεM : ε < 1 / ((K : ℝ) + 1) := by
      have := hε.2
      have h3 : 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) ≤ 1 / ((K : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hMpos]; nlinarith
      linarith
    obtain ⟨z, hz⟩ := hshift_gen K a n θ i
    rw [hz]
    apply step0 K hK ε hε0 hεM a ha _ _ z
    obtain ⟨_, hscale⟩ := Iblk_facts K a ε hε0 hK ha
    have hgk : ((K : ℝ) + 2) ^ k = ((K : ℝ) + 2) ^ i * ((K : ℝ) + 2) ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    have hpos : (0 : ℝ) < ((K : ℝ) + 2) ^ (k - i) := by positivity
    have hf1 : 1 / ((K : ℝ) + 2) ^ (k - i) ≤ 1 := by
      rw [div_le_one hpos]; exact one_le_pow₀ hg1
    have := hscale _ hθ (1 / ((K : ℝ) + 2) ^ (k - i)) (by positivity) hf1
    have e : 1 / ((K : ℝ) + 2) ^ (k - i) * (((K : ℝ) + 2) ^ k * θ) = ((K : ℝ) + 2) ^ i * θ := by
      rw [hgk]; field_simp
    rwa [e] at this

/-- The wide chain lemma in terms of the threshold `δ`, `1/(K+3) < δ < 1/(K+1)`. -/
theorem chain_wide_delta (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (h1 : 1 / ((K : ℝ) + 3) < δ)
    (h2 : δ < 1 / ((K : ℝ) + 1)) (k : ℕ) (hk : 1 ≤ k) (y : ℝ) :
    (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K δ) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈
          Iblk K a (1 / ((K : ℝ) + 1) - δ) ∧ y = a / ((K : ℝ) + 1) + θ + n := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hεw : EHypW K (1 / ((K : ℝ) + 1) - δ) := by
    refine ⟨by linarith, ?_⟩
    have e : 1 / ((K : ℝ) + 1) - 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) = 1 / ((K : ℝ) + 3) := by
      field_simp; ring
    linarith
  have := chain_wide K hK _ hεw k hk y
  have e : 1 / ((K : ℝ) + 1) - (1 / ((K : ℝ) + 1) - δ) = δ := by ring
  rw [e] at this
  exact this

/-- The wide chain lemma for a real time `t` and a positive integer `c`: the conditions
`dist1 (j · t c g^i) ≥ δ` for `1 ≤ j ≤ K`, `0 ≤ i ≤ k`, hold iff `t c ∈ a/M + I(a)/g^k + ℤ`. -/
theorem chain_wide_tc (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (h1 : 1 / ((K : ℝ) + 3) < δ)
    (h2 : δ < 1 / ((K : ℝ) + 1)) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (c : ℕ) (_hc : 1 ≤ c) :
    (∀ i ≤ k, ∀ j ∈ Icc 1 K, δ ≤ dist1 ((j : ℝ) * (t * c * ((K : ℝ) + 2) ^ i))) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈
          Iblk K a (1 / ((K : ℝ) + 1) - δ) ∧ t * c = a / ((K : ℝ) + 1) + θ + n :=
  chain_wide_delta K hK δ h1 h2 k hk (t * c)

/-- The sharp-range chain lemma (`LonelyNPSharp.chain_sharp`) is the special case
`ε ≤ 1/(M(M+1))` of the wide chain lemma. -/
theorem chain_sharp_of_wide (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypS K ε) (k : ℕ) (hk : 1 ≤ k)
    (y : ℝ) :
    (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
        y = a / ((K : ℝ) + 1) + θ + n := by
  apply chain_wide K hK ε _ k hk y
  refine ⟨hε.1, lt_of_le_of_lt hε.2 ?_⟩
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Every `δ ∈ (0,1/2)` lies in a wide window. -/
theorem wide_window_exists (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ K : ℕ, 1 ≤ K ∧ 1 / ((K : ℝ) + 3) < δ ∧ δ < 1 / ((K : ℝ) + 1) := by
  obtain ⟨K, ⟨hK, hl, hu⟩, _⟩ := tiling δ h0 h1
  refine ⟨K, hK, lt_of_lt_of_le ?_ hl, hu⟩
  apply one_div_lt_one_div_of_lt (by positivity); linarith

/-! ### Sharpness at the endpoint `δ = 1/(K+3)` -/

lemma pow_neg_one_mod (K i : ℕ) : ∃ m : ℤ,
    ((K : ℝ) + 2) ^ i = ((K : ℝ) + 3) * m + (-1) ^ i := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m * ((K : ℤ) + 2) + (-1) ^ i, ?_⟩
    push_cast
    rw [pow_succ, hm, pow_succ]
    ring

/-- At `δ = 1/(K+3)` (`ε = 2/(M(M+2))`) the point `1/(K+3)` keeps all of its multiples by
powers of `g = K+2` in `F_δ`, yet it is outside `a/M + I(a)/g^k + ℤ` for every depth `k ≥ 1`;
so the equivalence of the chain lemma fails at the endpoint. -/
theorem chain_wide_endpoint_fails (K : ℕ) (hK : 1 ≤ K) (k : ℕ) (hk : 1 ≤ k) :
    (∀ i : ℕ, 1 / ((K : ℝ) + 3) * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 3))) ∧
    ¬ ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈
        Iblk K a (2 / (((K : ℝ) + 1) * ((K : ℝ) + 3))) ∧
        1 / ((K : ℝ) + 3) = a / ((K : ℝ) + 1) + θ + n := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hN : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  constructor
  · intro i j hj
    rw [mem_Icc] at hj
    obtain ⟨hj1, hjK⟩ := hj
    obtain ⟨m, hm⟩ := pow_neg_one_mod K i
    have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjKr : (j : ℝ) ≤ K := by exact_mod_cast hjK
    have base : 1 / ((K : ℝ) + 3) ≤ dist1 ((j : ℝ) / ((K : ℝ) + 3)) := by
      rw [le_dist1_iff]
      have h0 : 0 ≤ (j : ℝ) / ((K : ℝ) + 3) := by positivity
      have h1 : (j : ℝ) / ((K : ℝ) + 3) < 1 := by rw [div_lt_one hN]; linarith
      rw [Int.fract_eq_self.2 ⟨h0, h1⟩]
      constructor
      · exact div_le_div_of_nonneg_right hj1r hN.le
      · have : (j : ℝ) / ((K : ℝ) + 3) + 1 / ((K : ℝ) + 3) ≤ 1 := by
          rw [← add_div, div_le_one hN]; linarith
        linarith
    rcases neg_one_pow_eq_or ℝ i with h | h
    · have e : (j : ℝ) * (1 / ((K : ℝ) + 3) * ((K : ℝ) + 2) ^ i) =
          (j : ℝ) / ((K : ℝ) + 3) + ((j * m : ℤ) : ℝ) := by
        rw [hm, h]; push_cast; field_simp; ring
      rw [e, dist1_add_int]; exact base
    · have e : (j : ℝ) * (1 / ((K : ℝ) + 3) * ((K : ℝ) + 2) ^ i) =
          -((j : ℝ) / ((K : ℝ) + 3)) + ((j * m : ℤ) : ℝ) := by
        rw [hm, h]; push_cast; field_simp; ring
      rw [e, dist1_add_int, dist1_neg]; exact base
  · rintro ⟨a, ha, n, θ, hθ, hx⟩
    obtain ⟨ha1, haK, _⟩ := Ufacts K hK a ha
    have hε0 : (0 : ℝ) < 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by positivity
    obtain ⟨hb, _⟩ := Iblk_facts K a _ hε0 hK ha
    have hb' := hb _ hθ
    have hgk : ((K : ℝ) + 2) ≤ ((K : ℝ) + 2) ^ k := by
      calc ((K : ℝ) + 2) = ((K : ℝ) + 2) ^ 1 := (pow_one _).symm
        _ ≤ ((K : ℝ) + 2) ^ k := pow_le_pow_right₀ (by linarith) hk
    have hθb : |θ| * ((K : ℝ) + 2) ≤ 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) := by
      have h1 : |θ| * ((K : ℝ) + 2) ≤ |θ| * ((K : ℝ) + 2) ^ k :=
        mul_le_mul_of_nonneg_left hgk (abs_nonneg _)
      have h2 : |((K : ℝ) + 2) ^ k * θ| = ((K : ℝ) + 2) ^ k * |θ| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      linarith [mul_comm |θ| (((K : ℝ) + 2) ^ k)]
    -- the integer
    set Z : ℤ := ((K : ℤ) + 1) - (a : ℤ) * ((K : ℤ) + 3) - n * (((K : ℤ) + 1) * ((K : ℤ) + 3))
      with hZ
    have hZr : (Z : ℝ) = (((K : ℝ) + 1) * ((K : ℝ) + 3)) * θ := by
      rw [hZ]; push_cast
      have : θ = 1 / ((K : ℝ) + 3) - a / ((K : ℝ) + 1) - n := by linarith
      rw [this]; field_simp
    have hZne : Z ≠ 0 := by
      intro h0
      rw [hZ] at h0
      have h3 : ((K : ℤ) + 1) = ((K : ℤ) + 3) * ((a : ℤ) + n * ((K : ℤ) + 1)) := by
        linarith
      generalize (a : ℤ) + n * ((K : ℤ) + 1) = t at h3
      rcases lt_or_ge t 1 with ht | ht
      · have : ((K : ℤ) + 3) * t ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        have : (0 : ℤ) ≤ K := by positivity
        linarith
      · have : ((K : ℤ) + 3) * 1 ≤ ((K : ℤ) + 3) * t :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        linarith
    have h1Z : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZne
    rw [hZr, abs_mul, abs_of_pos (by positivity)] at h1Z
    have hKK : (0 : ℝ) < ((K : ℝ) + 1) * ((K : ℝ) + 3) := by positivity
    have : |θ| ≤ 2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) / ((K : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]; exact hθb
    have h4 : (((K : ℝ) + 1) * ((K : ℝ) + 3)) * |θ| ≤
        (((K : ℝ) + 1) * ((K : ℝ) + 3)) * (2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) / ((K : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left this hKK.le
    have h5 : (((K : ℝ) + 1) * ((K : ℝ) + 3)) *
        (2 / (((K : ℝ) + 1) * ((K : ℝ) + 3)) / ((K : ℝ) + 2)) = 2 / ((K : ℝ) + 2) := by
      field_simp
    rw [h5] at h4
    have h6 : 2 / ((K : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith

end LonelyNPWide

#print axioms LonelyNPWide.chain_wide
#print axioms LonelyNPWide.chain_wide_delta
#print axioms LonelyNPWide.chain_wide_tc
#print axioms LonelyNPWide.chain_sharp_of_wide
#print axioms LonelyNPWide.wide_window_exists
#print axioms LonelyNPWide.chain_wide_endpoint_fails
