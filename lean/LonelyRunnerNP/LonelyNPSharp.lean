/-
# Sharp block and chain lemmas, tiling, and the reduction for all rational thresholds

Extends `LonelyNP` to the sharp range `1/(K+2) ≤ δ < 1/(K+1)` (hypothesis (E') of the note,
`0 < ε ≤ 1/((K+1)(K+2))` for `ε = 1/(K+1) - δ`).
-/
import LonelyRunnerNP.LonelyNP
import Mathlib.Tactic

open Finset LonelyNP

namespace LonelyNPSharp

/-- Hypothesis (E'): `0 < ε ≤ 1/(M(M+1))`, `M = K+1`. -/
def EHypS (K : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2))

/-- The exceptional set `E = {b/(M+1) : gcd(b,M+1)=1}` when `ε = 1/(M(M+1))`, empty otherwise. -/
def Esharp (K : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ε = 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) ∧
    ∃ b : ℤ, Int.gcd b ((K : ℤ) + 2) = 1 ∧ x = (b : ℝ) / ((K : ℝ) + 2)}

lemma sharp_lo (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (n : ℤ) (x : ℝ)
    (hxe : x = a / ((K : ℝ) + 1) + θ + n)
    (hb : |(invMod (K + 1) a : ℝ) * θ| ≤ 1 / ((K : ℝ) + 1))
    (hx : 1 / ((K : ℝ) + 1) - ε ≤ dist1 ((invMod (K + 1) a : ℝ) * x)) :
    -ε ≤ (invMod (K + 1) a : ℝ) * θ := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  generalize invMod (K + 1) a = j at hj1 hjM hmod hb hx ⊢
  have hc : a * j = (K + 1) * (a * j / (K + 1)) + 1 := by
    have := Nat.div_add_mod (a * j) (K + 1)
    rw [hmod] at this; linarith
  generalize a * j / (K + 1) = c at hc
  have hNj : (a : ℝ) * j = ((K : ℝ) + 1) * c + 1 := by exact_mod_cast hc
  have key : (j : ℝ) * x = (1 / ((K : ℝ) + 1) + j * θ) + ((c + j * n : ℤ) : ℝ) := by
    have : (j : ℝ) * ((a : ℝ) / ((K : ℝ) + 1)) = c + 1 / ((K : ℝ) + 1) := by
      rw [show (j : ℝ) * ((a : ℝ) / ((K : ℝ) + 1)) = ((a : ℝ) * j) / ((K : ℝ) + 1) by ring, hNj,
        add_div, mul_div_cancel_left₀ _ hMne]
    rw [hxe]; push_cast; rw [mul_add, mul_add, this]; ring
  rw [key, dist1_add_int, le_dist1_iff] at hx
  rw [abs_le] at hb
  have hw : 1 / ((K : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [Int.fract_eq_self.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩] at hx
  linarith [hx.1]

lemma sharp_hi (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (n : ℤ) (x : ℝ)
    (hxe : x = a / ((K : ℝ) + 1) + θ + n)
    (hb : |((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * θ| ≤ 1 / ((K : ℝ) + 1))
    (hx : 1 / ((K : ℝ) + 1) - ε ≤ dist1 (((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * x)) :
    ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * θ ≤ ε := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  generalize invMod (K + 1) a = j at hj1 hjM hmod hb hx ⊢
  have hc : a * j = (K + 1) * (a * j / (K + 1)) + 1 := by
    have := Nat.div_add_mod (a * j) (K + 1)
    rw [hmod] at this; linarith
  generalize a * j / (K + 1) = c at hc
  have hNj : (a : ℝ) * j = ((K : ℝ) + 1) * c + 1 := by exact_mod_cast hc
  have hj2 : ((K + 1 - j : ℕ) : ℝ) = (K : ℝ) + 1 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have key : ((K + 1 - j : ℕ) : ℝ) * x =
      (-(1 / ((K : ℝ) + 1) - ((K + 1 - j : ℕ) : ℝ) * θ)) +
        ((a - c + (K + 1 - j : ℕ) * n : ℤ) : ℝ) := by
    have : ((K + 1 - j : ℕ) : ℝ) * ((a : ℝ) / ((K : ℝ) + 1)) = a - c - 1 / ((K : ℝ) + 1) := by
      rw [hj2, show ((K : ℝ) + 1 - j) * ((a : ℝ) / ((K : ℝ) + 1)) =
        ((a : ℝ) * ((K : ℝ) + 1) - a * j) / ((K : ℝ) + 1) by ring, hNj]
      field_simp; ring
    rw [hxe]; push_cast; rw [mul_add, mul_add, this]; ring
  rw [key, dist1_add_int, dist1_neg, le_dist1_iff] at hx
  rw [abs_le] at hb
  have hw : 1 / ((K : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [Int.fract_eq_self.2 ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩] at hx
  linarith [hx.1]


lemma eps_w (K : ℕ) (ε : ℝ) (hε : EHypS K ε) :
    ε * ((K : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) ∧ 1 / ((K : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) - ε := by
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have h1 : ε * (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ 1 := by
    have := hε.2; rwa [le_div_iff₀ (by positivity)] at this
  constructor
  · rw [le_div_iff₀ hM]; nlinarith
  · have e : 1 / ((K : ℝ) + 1) - 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) = 1 / ((K : ℝ) + 2) := by
      field_simp; ring
    linarith [hε.2]

lemma block_bwd_sharp (K : ℕ) (hK2 : 2 ≤ K) (ε : ℝ) (hε : EHypS K ε)
    (a : ℕ) (ha : a ∈ Uset K) (θ : ℝ) (hθ : θ ∈ Iblk K a ε) (n : ℤ) (x : ℝ)
    (hxe : x = a / ((K : ℝ) + 1) + θ + n) :
    ∀ j ∈ Icc 1 K, 1 / ((K : ℝ) + 1) - ε ≤ dist1 ((j : ℝ) * x) := by
  have hε0 := hε.1
  obtain ⟨hεw, _⟩ := eps_w K ε hε
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMr : (3 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((K : ℝ) + 1) := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  have hMw : w * ((K : ℝ) + 1) = 1 := by rw [hw]; field_simp
  rw [← hw] at hεw ⊢
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  generalize hjdef : invMod (K + 1) a = j1 at hj1 hjM hmod hθ
  unfold Iblk at hθ
  rw [hjdef] at hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  have hj1r : (1 : ℝ) ≤ j1 := by exact_mod_cast hj1
  have hj2r : ((K + 1 - j1 : ℕ) : ℝ) = (K : ℝ) + 1 - j1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hj2pos : (0 : ℝ) < ((K + 1 - j1 : ℕ) : ℝ) := by
    have : 0 < K + 1 - j1 := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (by linarith)] at hθ1
  rw [le_div_iff₀ hj2pos] at hθ2
  have hθabs : |θ| ≤ ε := by
    rw [abs_le]
    constructor
    · by_cases h : 0 ≤ θ
      · linarith
      · push Not at h; nlinarith
    · by_cases h : θ ≤ 0
      · linarith
      · push Not at h
        have hj2ge : (1 : ℝ) ≤ ((K + 1 - j1 : ℕ) : ℝ) := by
          have : 1 ≤ K + 1 - j1 := by omega
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonneg_left hj2ge h.le]
  have hjθ : ∀ j : ℕ, j ≤ K → |(j : ℝ) * θ| ≤ w - 2 * ε := by
    intro j hjK
    rw [abs_mul, Nat.abs_cast]
    have hjr : (j : ℝ) ≤ K := by exact_mod_cast hjK
    calc (j : ℝ) * |θ| ≤ (K : ℝ) * ε := mul_le_mul hjr hθabs (abs_nonneg _) (by positivity)
      _ ≤ w - 2 * ε := by nlinarith
  intro j hj
  rw [mem_Icc] at hj
  obtain ⟨hjlo, hjhi⟩ := hj
  have hjr : (j : ℝ) ≤ K := by exact_mod_cast hjhi
  have hz := hjθ j hjhi
  rw [abs_le] at hz
  have hja := Nat.div_add_mod (j * a) (K + 1)
  have hρlt := Nat.mod_lt (j * a) (show K + 1 > 0 by omega)
  generalize hρdef : j * a % (K + 1) = ρ at hja hρlt
  generalize j * a / (K + 1) = q at hja
  have hjar : (j : ℝ) * a = ((K : ℝ) + 1) * q + ρ := by exact_mod_cast hja.symm
  have hkey : (j : ℝ) * x = ((ρ : ℝ) / ((K : ℝ) + 1) + j * θ) + ((q + j * n : ℤ) : ℝ) := by
    rw [hxe]; push_cast
    have : (j : ℝ) * (a / ((K : ℝ) + 1)) = q + ρ / ((K : ℝ) + 1) := by
      rw [show (j : ℝ) * (a / ((K : ℝ) + 1)) = ((j : ℝ) * a) / ((K : ℝ) + 1) by ring, hjar,
        add_div, mul_div_cancel_left₀ _ hMne]
    rw [mul_add, mul_add, this]; ring
  have hρM : (ρ : ℝ) / ((K : ℝ) + 1) = ρ * w := by rw [hw]; ring
  rw [hkey, dist1_add_int, hρM]
  have hρ0 : ρ ≠ 0 := by
    intro hρ0
    subst hρ0
    have hdvd : (K + 1) ∣ j * a := ⟨q, by linarith⟩
    have h1 := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    have h2 := Nat.le_of_dvd (by omega) h1
    omega
  have hρ1r : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  have hρKr : (ρ : ℝ) ≤ K := by exact_mod_cast (show ρ ≤ K by omega)
  have hKw : (K : ℝ) * w = 1 - w := by linarith
  have hρw1 := mul_le_mul_of_nonneg_right hρ1r hwpos.le
  have hρwK := mul_le_mul_of_nonneg_right hρKr hwpos.le
  have hy0 : 0 ≤ ρ * w + j * θ := by linarith
  have hy1 : ρ * w + j * θ < 1 := by linarith
  rw [dist1_eq_min, Int.fract_eq_self.2 ⟨hy0, hy1⟩, le_min_iff]
  constructor
  · -- lower
    by_cases hρ1 : ρ = 1
    · subst hρ1
      have hjj : j = j1 := by
        have h1 : a * j ≡ a * j1 [MOD (K + 1)] := by
          unfold Nat.ModEq
          rw [mul_comm a j, hρdef, hmod]
        have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
        unfold Nat.ModEq at h2
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hjM] at h2
      subst hjj
      simp only [Nat.cast_one]
      linarith
    · have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast (show 2 ≤ ρ by omega)
      have := mul_le_mul_of_nonneg_right hρ2 hwpos.le
      linarith
  · -- upper
    by_cases hρK : ρ = K
    · subst hρK
      have hjj : j + j1 = ρ + 1 := by
        have hdvd : (ρ + 1) ∣ a * (j + j1) := by
          apply Nat.dvd_of_mod_eq_zero
          rw [mul_add, Nat.add_mod, mul_comm a j, hρdef, hmod, Nat.mod_self]
        have h1 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
        obtain ⟨k, hk⟩ := h1
        rcases k with _ | _ | k
        · simp at hk; omega
        · simpa using hk
        · exfalso; nlinarith
      have hj' : (j : ℝ) = (ρ : ℝ) + 1 - j1 := by
        have := congrArg (Nat.cast : ℕ → ℝ) hjj; push_cast at this; linarith
      have hθ2' : θ * ((j : ℝ)) ≤ ε := by rw [hj']; rw [hj2r] at hθ2; exact hθ2
      linarith
    · have hρ3 : (ρ : ℝ) + 1 ≤ K := by exact_mod_cast (show ρ + 1 ≤ K by omega)
      have := mul_le_mul_of_nonneg_right hρ3 hwpos.le
      linarith


lemma sharp_core (K : ℕ) (hK2 : 2 ≤ K) (ε : ℝ) (hε : EHypS K ε)
    (N : ℕ) (hN1 : 1 ≤ N) (hNK : N ≤ K) (n : ℤ) (θ : ℝ)
    (hθ : |θ| * (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ 1) (x : ℝ)
    (hxe : x = N / ((K : ℝ) + 1) + θ + n)
    (hx : ∀ j ∈ Icc 1 K, 1 / ((K : ℝ) + 1) - ε ≤ dist1 ((j : ℝ) * x)) :
    N ∈ Uset K ∧ θ ∈ Iblk K N ε := by
  obtain ⟨hεw, hδ⟩ := eps_w K ε hε
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hMne : ((K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hjθ : ∀ j : ℕ, j ≤ K → |(j : ℝ) * θ| ≤ 1 / ((K : ℝ) + 1) := by
    intro j hjK
    rw [abs_mul, Nat.abs_cast, le_div_iff₀ hMpos]
    have hjr : (j : ℝ) ≤ (K : ℝ) + 2 := by
      have : (j : ℝ) ≤ K := by exact_mod_cast hjK
      linarith
    have h0 : 0 ≤ |θ| * ((K : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_right hjr h0
    nlinarith
  have hcop : Nat.Coprime N (K + 1) := by
    by_contra hnc
    have hd1 : Nat.gcd N (K + 1) ≠ 1 := hnc
    have hdpos : 0 < Nat.gcd N (K + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨N', hN'⟩ := Nat.gcd_dvd_left N (K + 1)
    obtain ⟨j, hjM⟩ := Nat.gcd_dvd_right N (K + 1)
    generalize Nat.gcd N (K + 1) = d at hd1 hdpos hN' hjM
    have hd2 : 2 ≤ d := by omega
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h] at hjM; omega
      · exact h
    have hjK : j ≤ K := by nlinarith
    have hMr' : ((K : ℝ) + 1) = d * j := by exact_mod_cast hjM
    have hN'r : (N : ℝ) = d * N' := by exact_mod_cast hN'
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
    have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hq : (j : ℝ) * (N / ((K : ℝ) + 1)) = N' := by
      rw [hMr', hN'r]; field_simp
    have key : (j : ℝ) * x = (j : ℝ) * θ + ((N' + j * n : ℤ) : ℝ) := by
      rw [hxe]; push_cast; rw [mul_add, mul_add, hq]; ring
    have h := hx j (mem_Icc.2 ⟨hj1, hjK⟩)
    have hjb := hjθ j hjK
    have hw3 : 1 / ((K : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith
    rw [key, dist1_add_int, dist1_of_abs_le (by linarith)] at h
    have h3 : 1 / ((K : ℝ) + 2) ≤ (j : ℝ) * |θ| := by
      rw [abs_mul, Nat.abs_cast] at h; linarith
    rw [div_le_iff₀ hgpos] at h3
    have h2j : 2 * (j : ℝ) ≤ (K : ℝ) + 1 := by nlinarith
    have hP : 0 ≤ |θ| * ((K : ℝ) + 2) := by positivity
    have := mul_le_mul_of_nonneg_right h2j hP
    nlinarith
  refine ⟨mem_filter.2 ⟨mem_Icc.2 ⟨hN1, hNK⟩, hcop⟩, ?_⟩
  have hU : N ∈ Uset K := mem_filter.2 ⟨mem_Icc.2 ⟨hN1, hNK⟩, hcop⟩
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
  have hlo := sharp_lo K hK2 ε N hU θ n x hxe (hjθ _ (by omega))
    (hx _ (mem_Icc.2 ⟨hj1, by omega⟩))
  have hhi := sharp_hi K hK2 ε N hU θ n x hxe (hjθ _ (by omega))
    (hx _ (mem_Icc.2 ⟨by omega, by omega⟩))
  have hj1r : (0 : ℝ) < (invMod (K + 1) N : ℕ) := by exact_mod_cast hj1
  have hj2r : (0 : ℝ) < ((K + 1 - invMod (K + 1) N : ℕ) : ℝ) := by
    have : 0 < K + 1 - invMod (K + 1) N := by omega
    exact_mod_cast this
  unfold Iblk
  rw [Set.mem_Icc, div_le_iff₀ hj1r, le_div_iff₀ hj2r]
  constructor <;> linarith

lemma pigeon (K : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ)
    (hx : ∀ j ∈ Icc 1 (K + 1), δ ≤ dist1 ((j : ℝ) * x)) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ K + 1 ∧ (N : ℝ) * δ ≤ Int.fract x ∧
      Int.fract x ≤ 1 - ((K : ℝ) + 2 - N) * δ := by
  obtain ⟨N, h1, h2, h3, h4⟩ := gap_position (K + 1) (by omega) δ hδ hδ1 x hx
  exact ⟨N, h1, h2, h3, by push_cast at h4; linarith⟩

lemma dist1_int (b : ℤ) : dist1 (b : ℝ) = 0 := by
  have h := dist1_add_int 0 b
  rw [zero_add] at h
  rw [h, dist1_eq_min]; simp

lemma gcd_one_of_dist (K : ℕ) (b : ℤ)
    (h : ∀ j ∈ Icc 1 (K + 1), 1 / ((K : ℝ) + 2) ≤ dist1 ((j : ℝ) * ((b : ℝ) / ((K : ℝ) + 2)))) :
    Int.gcd b ((K : ℤ) + 2) = 1 := by
  by_contra hg
  have hK2 : ((K : ℤ) + 2) ≠ 0 := by omega
  have hgpos : 0 < Int.gcd b ((K : ℤ) + 2) := Int.gcd_pos_of_ne_zero_right b hK2
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_left (a := b) (b := (K : ℤ) + 2)
  obtain ⟨j, hj⟩ := Int.gcd_dvd_right (a := b) (b := (K : ℤ) + 2)
  generalize Int.gcd b ((K : ℤ) + 2) = g at hg hgpos hb' hj
  have hg2 : (2 : ℤ) ≤ g := by omega
  have hjpos : 0 < j := by
    rcases lt_trichotomy j 0 with h0 | h0 | h0
    · nlinarith
    · rw [h0] at hj; omega
    · exact h0
  have hjK : j ≤ (K : ℤ) + 1 := by nlinarith
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = (jn : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg hjpos.le).symm⟩
  have hx := h jn (mem_Icc.2 ⟨by omega, by omega⟩)
  have hgr : (0 : ℝ) < g := by exact_mod_cast (show (0 : ℤ) < g by omega)
  have hjr : (0 : ℝ) < jn := by exact_mod_cast (show (0 : ℤ) < jn by omega)
  have hjr2 : ((K : ℝ) + 2) = g * jn := by exact_mod_cast hj
  have hbr : (b : ℝ) = g * b' := by exact_mod_cast hb'
  have e : (jn : ℝ) * ((b : ℝ) / ((K : ℝ) + 2)) = (b' : ℝ) := by
    rw [hjr2, hbr]; field_simp
  rw [e, dist1_int] at hx
  have : (0 : ℝ) < 1 / ((K : ℝ) + 2) := by positivity
  linarith

lemma Esharp_sub (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (x : ℝ) (hx : x ∈ Esharp K ε) :
    x ∈ Fset K (1 / ((K : ℝ) + 1) - ε) := by
  obtain ⟨hε, b, hb, rfl⟩ := hx
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hδ : 1 / ((K : ℝ) + 1) - ε = 1 / ((K : ℝ) + 2) := by
    rw [hε]; field_simp; ring
  rw [hδ]
  intro j hj
  rw [mem_Icc] at hj
  have hcop : IsCoprime ((K : ℤ) + 2) b := (Int.isCoprime_iff_gcd_eq_one.2 hb).symm
  obtain ⟨q, r, hr0, hrlt, hqr⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < (K : ℤ) + 2 ∧
      (j : ℤ) * b = ((K : ℤ) + 2) * q + r :=
    ⟨(j : ℤ) * b / ((K : ℤ) + 2), (j : ℤ) * b % ((K : ℤ) + 2),
      Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.mul_ediv_add_emod _ _).symm⟩
  have hrne : r ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hqr
    have hd : ((K : ℤ) + 2) ∣ (j : ℤ) * b := ⟨q, hqr⟩
    have h1 : ((K : ℤ) + 2) ∣ (j : ℤ) := hcop.dvd_of_dvd_mul_right hd
    have h2 := Int.le_of_dvd (by omega) h1
    omega
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  have hr2 : (r : ℝ) + 1 ≤ (K : ℝ) + 2 := by exact_mod_cast (show r + 1 ≤ (K : ℤ) + 2 by omega)
  have hqr' : (j : ℝ) * b = ((K : ℝ) + 2) * q + r := by exact_mod_cast hqr
  have e : (j : ℝ) * ((b : ℝ) / ((K : ℝ) + 2)) = (r / ((K : ℝ) + 2)) + ((q : ℤ) : ℝ) := by
    field_simp; linarith
  rw [e, dist1_add_int, dist1_eq_min, Int.fract_eq_self.2 ⟨by positivity, by
    rw [div_lt_one hgpos]; linarith⟩, le_min_iff]
  constructor
  · exact div_le_div_of_nonneg_right hr1 hgpos.le
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hgpos]; linarith


lemma sharp_fwd (K : ℕ) (hK2 : 2 ≤ K) (ε : ℝ) (hε : EHypS K ε) (x : ℝ)
    (hx : x ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) :
    (∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ ∈ Iblk K a ε, x = a / ((K : ℝ) + 1) + θ + n) ∨
      x ∈ Esharp K ε := by
  obtain ⟨hεw, hδ⟩ := eps_w K ε hε
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  by_cases hd : dist1 (((K : ℝ) + 1) * x) ≤ 1 / ((K : ℝ) + 2)
  · left
    obtain ⟨s, hsdef⟩ : ∃ s : ℤ, s = round (((K : ℝ) + 1) * x) := ⟨_, rfl⟩
    obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = ((K : ℝ) + 1) * x - s := ⟨_, rfl⟩
    have hde : dist1 (((K : ℝ) + 1) * x) = |e| := by
      unfold dist1; rw [hedef, hsdef]
    rw [hde] at hd
    obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = e / ((K : ℝ) + 1) := ⟨_, rfl⟩
    have hθ : |θ| * (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ 1 := by
      rw [hθdef, abs_div, abs_of_pos hMpos]
      have : |e| * ((K : ℝ) + 2) ≤ 1 := by rwa [le_div_iff₀ hgpos] at hd
      calc |e| / ((K : ℝ) + 1) * (((K : ℝ) + 1) * ((K : ℝ) + 2)) = |e| * ((K : ℝ) + 2) := by
            field_simp
        _ ≤ 1 := this
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = s / ((K : ℤ) + 1) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = s % ((K : ℤ) + 1) := ⟨_, rfl⟩
    have hs : ((K : ℤ) + 1) * n + r = s := by rw [hn, hr]; exact Int.mul_ediv_add_emod _ _
    have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (by omega)
    have hr1 : r < (K : ℤ) + 1 := by rw [hr]; exact Int.emod_lt_of_pos _ (by omega)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr0⟩
    have hsR : (s : ℝ) = ((K : ℝ) + 1) * n + N := by
      have : (s : ℤ) = ((K : ℤ) + 1) * n + N := by rw [hN]; exact hs.symm
      exact_mod_cast this
    have hxe : x = N / ((K : ℝ) + 1) + θ + n := by
      have h1 : x = (s : ℝ) / ((K : ℝ) + 1) + θ := by
        rw [hθdef, hedef]; field_simp; ring
      have h2 : (s : ℝ) / ((K : ℝ) + 1) = n + N / ((K : ℝ) + 1) := by
        rw [hsR]; field_simp
      rw [h1, h2]; ring
    have hNK : N ≤ K := by omega
    have hN1 : 1 ≤ N := by
      by_contra hN0
      have hN0' : N = 0 := by omega
      subst hN0'
      have h1 := hx 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
      have e1 : (((1 : ℕ) : ℝ)) * x = θ + (n : ℝ) := by
        rw [hxe]; push_cast; ring
      rw [e1, dist1_add_int] at h1
      have hθb : |θ| * ((K : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) := by
        rw [le_div_iff₀ hMpos]; nlinarith [hθ]
      have hw1 : 1 / ((K : ℝ) + 1) < 1 := by
        rw [div_lt_one hMpos]; linarith
      have hθ12 : |θ| ≤ 1 / 2 := by
        have : |θ| * 4 ≤ |θ| * ((K : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg θ)
        linarith
      rw [dist1_of_abs_le hθ12] at h1
      have h3 : 1 / ((K : ℝ) + 2) ≤ |θ| := by linarith
      rw [div_le_iff₀ hgpos] at h3
      linarith
    obtain ⟨hU, hI⟩ := sharp_core K hK2 ε hε N hN1 hNK n θ hθ x hxe (fun j hj => hx j hj)
    exact ⟨N, hU, n, θ, hI, hxe⟩
  · right
    push Not at hd
    have hε1 : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hMpos]; linarith
    by_cases hεeq : ε = 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2))
    · have hδe : 1 / ((K : ℝ) + 1) - ε = 1 / ((K : ℝ) + 2) := by
        rw [hεeq]; field_simp; ring
      have hall : ∀ j ∈ Icc 1 (K + 1), 1 / ((K : ℝ) + 2) ≤ dist1 ((j : ℝ) * x) := by
        intro j hj
        rw [mem_Icc] at hj
        by_cases hjK : j ≤ K
        · have := hx j (mem_Icc.2 ⟨hj.1, hjK⟩)
          rwa [hδe] at this
        · have hj' : j = K + 1 := by omega
          subst hj'
          push_cast
          exact hd.le
      obtain ⟨N, h1, h2, h3, h4⟩ := pigeon K (1 / ((K : ℝ) + 2)) (by positivity)
        (by rw [div_le_one hgpos]; linarith) x hall
      have e1 : ((K : ℝ) + 2 - N) * (1 / ((K : ℝ) + 2)) = 1 - N * (1 / ((K : ℝ) + 2)) := by
        field_simp
      have hf : Int.fract x = N * (1 / ((K : ℝ) + 2)) := by linarith
      obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (N : ℤ) + ((K : ℤ) + 2) * ⌊x⌋ := ⟨_, rfl⟩
      have hxb : x = (b : ℝ) / ((K : ℝ) + 2) := by
        have hfl := Int.floor_add_fract x
        have : (b : ℝ) = N + ((K : ℝ) + 2) * ⌊x⌋ := by rw [hb]; push_cast; ring
        rw [this]
        field_simp
        have : x = ⌊x⌋ + Int.fract x := hfl.symm
        rw [hf] at this
        field_simp at this
        linarith
      refine ⟨hεeq, b, gcd_one_of_dist K b (by rw [← hxb]; exact hall), hxb⟩
    · exfalso
      have hεlt : ε < 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := lt_of_le_of_ne hε.2 hεeq
      have e : 1 / ((K : ℝ) + 1) - 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) = 1 / ((K : ℝ) + 2) := by
        field_simp; ring
      have hδ' : 1 / ((K : ℝ) + 2) < 1 / ((K : ℝ) + 1) - ε := by linarith
      have hmin : 1 / ((K : ℝ) + 2) < min (1 / ((K : ℝ) + 1) - ε) (dist1 (((K : ℝ) + 1) * x)) :=
        lt_min hδ' hd
      have hall : ∀ j ∈ Icc 1 (K + 1), min (1 / ((K : ℝ) + 1) - ε) (dist1 (((K : ℝ) + 1) * x)) ≤
          dist1 ((j : ℝ) * x) := by
        intro j hj
        rw [mem_Icc] at hj
        by_cases hjK : j ≤ K
        · exact (min_le_left _ _).trans (hx j (mem_Icc.2 ⟨hj.1, hjK⟩))
        · have hj' : j = K + 1 := by omega
          subst hj'
          push_cast
          exact min_le_right _ _
      have hpos : 0 < 1 / ((K : ℝ) + 2) := by positivity
      obtain ⟨N, h1, h2, h3, h4⟩ := pigeon K _ (hpos.trans hmin)
        ((min_le_left _ _).trans (by linarith [hε1, hε.1])) x hall
      have hNr : (N : ℝ) ≤ (K : ℝ) + 2 := by
        have : N ≤ K + 2 := by omega
        exact_mod_cast this
      generalize min (1 / ((K : ℝ) + 1) - ε) (dist1 (((K : ℝ) + 1) * x)) = D at hmin h3 h4
      have hD : 1 < ((K : ℝ) + 2) * D := by
        rw [div_lt_iff₀ hgpos] at hmin; linarith
      nlinarith

theorem block_sharp (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypS K ε) :
    Fset K (1 / ((K : ℝ) + 1) - ε) =
      {x | ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ ∈ Iblk K a ε, x = a / ((K : ℝ) + 1) + θ + n} ∪
        Esharp K ε := by
  by_cases h1 : K = 1
  · subst h1
    have hε4 : ε < 1 / 4 := by
      have := hε.2
      have h6 : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2)) = 1 / 6 := by norm_num
      rw [h6] at this; linarith
    have hE : Esharp 1 ε ⊆ Fset 1 (1 / (((1 : ℕ) : ℝ) + 1) - ε) :=
      fun x hx => Esharp_sub 1 le_rfl ε x hx
    rw [block_K1 ε hε.1 hε4] at hE ⊢
    exact Set.eq_of_subset_of_subset Set.subset_union_left (Set.union_subset subset_rfl hE)
  have hK2 : 2 ≤ K := by omega
  ext x
  constructor
  · intro hx
    rcases sharp_fwd K hK2 ε hε x hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨a, ha, n, θ, hθ, rfl⟩ | h)
    · exact block_bwd_sharp K hK2 ε hε a ha θ hθ n _ rfl
    · exact Esharp_sub K hK ε x h


lemma hshift_gen (K : ℕ) (a : ℕ) (n : ℤ) (θ : ℝ) (i : ℕ) : ∃ z : ℤ,
    ((a : ℝ) / ((K : ℝ) + 1) + θ + n) * ((K : ℝ) + 2) ^ i =
      a / ((K : ℝ) + 1) + ((K : ℝ) + 2) ^ i * θ + z := by
  have hMne : ((K : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := pow_g K i
  refine ⟨a * m + ((K : ℤ) + 2) ^ i * n, ?_⟩
  have e1 : (a : ℝ) / ((K : ℝ) + 1) * ((K : ℝ) + 2) ^ i = a / ((K : ℝ) + 1) + a * m := by
    rw [hm]; field_simp
  push_cast
  linear_combination e1

/-- **Sharp chain lemma** (`g = K+2`, depth `k ≥ 1`, `0 < ε ≤ 1/((K+1)(K+2))`). -/
theorem chain_sharp (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : EHypS K ε) (k : ℕ) (hk : 1 ≤ k)
    (y : ℝ) :
    (∀ i ≤ k, y * ((K : ℝ) + 2) ^ i ∈ Fset K (1 / ((K : ℝ) + 1) - ε)) ↔
      ∃ a ∈ Uset K, ∃ n : ℤ, ∃ θ : ℝ, ((K : ℝ) + 2) ^ k * θ ∈ Iblk K a ε ∧
        y = a / ((K : ℝ) + 1) + θ + n := by
  by_cases hK1 : K = 1
  · subst hK1
    have hε4 : ε < 1 / 4 := by
      have := hε.2
      have h6 : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2)) = 1 / 6 := by norm_num
      rw [h6] at this; linarith
    exact chain_lemma 1 hK ε ⟨hε.1, fun _ => hε4, fun h => absurd h (by norm_num)⟩ k y
  have hK2 : 2 ≤ K := by omega
  obtain ⟨hεw, hδ⟩ := eps_w K ε hε
  have hε0 := hε.1
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hgpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hg1 : (1 : ℝ) ≤ (K : ℝ) + 2 := by linarith
  constructor
  · intro h
    have h0 := h 0 (Nat.zero_le _)
    rw [pow_zero, mul_one, block_sharp K hK ε hε] at h0
    rcases h0 with ⟨a, ha, n, θ, hθ, hy⟩ | ⟨hεeq, b, hb, hyb⟩
    · refine ⟨a, ha, n, θ, ?_, hy⟩
      have ha' := ha
      simp only [Uset, mem_filter, mem_Icc] at ha'
      obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha'
      obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := K + 1) (by omega) hcop
      have hj1r : (0 : ℝ) < (invMod (K + 1) a : ℕ) := by exact_mod_cast hj1
      have hj2r : (0 : ℝ) < ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) := by
        have : 0 < K + 1 - invMod (K + 1) a := by omega
        exact_mod_cast this
      have claim : ∀ i ≤ k, ((K : ℝ) + 2) ^ i * θ ∈ Iblk K a ε := by
        intro i
        induction i with
        | zero => intro _; simpa using hθ
        | succ i ih =>
          intro hi
          have hθi := ih (by omega)
          obtain ⟨z, hz⟩ := hshift_gen K a n θ (i + 1)
          have hxe : y * ((K : ℝ) + 2) ^ (i + 1) =
              a / ((K : ℝ) + 1) + ((K : ℝ) + 2) ^ (i + 1) * θ + z := by rw [hy]; exact hz
          have hF := h (i + 1) hi
          have hpowe : ((K : ℝ) + 2) ^ (i + 1) * θ = ((K : ℝ) + 2) * (((K : ℝ) + 2) ^ i * θ) := by
            ring
          have hlo := hF (invMod (K + 1) a) (mem_Icc.2 ⟨hj1, by omega⟩)
          have hhi := hF (K + 1 - invMod (K + 1) a) (mem_Icc.2 ⟨by omega, by omega⟩)
          unfold Iblk at hθi ⊢
          rw [Set.mem_Icc, div_le_iff₀ hj1r, le_div_iff₀ hj2r] at hθi
          rw [Set.mem_Icc, div_le_iff₀ hj1r, le_div_iff₀ hj2r]
          obtain ⟨hl, hu⟩ := hθi
          generalize ((K : ℝ) + 2) ^ i * θ = θi at hl hu hpowe
          rw [hpowe] at hxe ⊢
          rcases lt_or_ge θi 0 with hneg | hnn
          · have hb : |(invMod (K + 1) a : ℝ) * (((K : ℝ) + 2) * θi)| ≤ 1 / ((K : ℝ) + 1) := by
              have h1 := mul_le_mul_of_nonneg_left hl hgpos.le
              have h2 : (invMod (K + 1) a : ℝ) * θi < 0 := by
                nlinarith
              rw [abs_le]; constructor <;> nlinarith
            have := sharp_lo K hK2 ε a ha _ z _ hxe hb hlo
            constructor
            · linarith
            · have h3 : θi * ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) < 0 :=
                mul_neg_of_neg_of_pos hneg hj2r
              have := mul_pos hgpos (neg_pos.2 h3)
              linarith
          · have hb : |((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * (((K : ℝ) + 2) * θi)| ≤
                1 / ((K : ℝ) + 1) := by
              have h1 := mul_le_mul_of_nonneg_left hu hgpos.le
              have h2 : 0 ≤ ((K + 1 - invMod (K + 1) a : ℕ) : ℝ) * θi := by positivity
              rw [abs_le]; constructor <;> nlinarith
            have := sharp_hi K hK2 ε a ha _ z _ hxe hb hhi
            constructor
            · have := mul_nonneg (mul_nonneg hgpos.le hnn) hj1r.le
              linarith
            · linarith
      exact claim k le_rfl
    · exfalso
      have h1 := h 1 hk
      have := h1 1 (mem_Icc.2 ⟨le_rfl, hK⟩)
      rw [hyb] at this
      have e : (b : ℝ) / ((K : ℝ) + 2) * ((K : ℝ) + 2) ^ 1 = (b : ℝ) := by field_simp
      rw [e, Nat.cast_one, one_mul, dist1_int] at this
      have : (0 : ℝ) < 1 / ((K : ℝ) + 2) := by positivity
      linarith
  · rintro ⟨a, ha, n, θ, hθ, rfl⟩ i hi
    rw [block_sharp K hK ε hε]
    left
    obtain ⟨z, hz⟩ := hshift_gen K a n θ i
    refine ⟨a, ha, z, ((K : ℝ) + 2) ^ i * θ, ?_, hz⟩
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


/-! ### The parametric reduction in the sharp range (copy of `NPData` with (E')) -/

/-- The data of the reduction of Section 4, with the arithmetic facts (F1)-(F4) of the note as
hypotheses (fields).  `mo i` is `m_i`, `β i` is `β_i = a_i n_i`, `T = A + q`; `k0, ki, ku` are the
chain depths; `η k = ε / g^k`. -/
structure NPDataS where
  K : ℕ
  hK : 1 ≤ K
  ε : ℝ
  hE : EHypS K ε
  m : ℕ
  a : ℕ → ℕ
  T : ℕ
  mo : ℕ → ℕ
  β : ℕ → ℕ
  k0 : ℕ
  ki : ℕ → ℕ
  ku : ℕ
  /-- (F1) `m_i ≡ 1 (mod M)`. -/
  hmo1 : ∀ i ∈ Icc 1 m, mo i % (K + 1) = 1
  /-- (F1) pairwise coprime moduli. -/
  hmocop : ∀ i ∈ Icc 1 m, ∀ j ∈ Icc 1 m, i ≠ j → Nat.Coprime (mo i) (mo j)
  /-- (F1) `M ∣ β_i`. -/
  hβM : ∀ i ∈ Icc 1 m, (K + 1) ∣ β i
  /-- (F4). -/
  hF4 : ∀ i ∈ Icc 1 m, (β i : ℝ) / (((K : ℝ) + 1) * mo i) =
    (a i : ℝ) / (((K : ℝ) + 1) * T) * (1 - 1 / (mo i : ℝ))
  /-- `T > A`. -/
  hT : ∑ i ∈ Icc 1 m, a i < T
  /-- `1 ≤ η_i M m_i`. -/
  hηi : ∀ i ∈ Icc 1 m, 1 ≤ ε / ((K : ℝ) + 2) ^ (ki i) * ((K : ℝ) + 1) * mo i
  /-- (F2). -/
  hF2 : ∀ i ∈ Icc 1 m, ε / ((K : ℝ) + 2) ^ (ki i) * ((K : ℝ) + 1) * mo i +
    K * ((K : ℝ) + 1) ^ 2 * (ε / ((K : ℝ) + 2) ^ k0) < (K : ℝ) + 2
  /-- (F3), first half: `K E₁ ≤ η_u`. -/
  hF3a : (K : ℝ) * ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * T * mo i) ≤
    ε / ((K : ℝ) + 2) ^ ku
  /-- (F3), second half: `η_u + E₁ + E₀ < 1/(M T)`. -/
  hF3b : ε / ((K : ℝ) + 2) ^ ku + ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * T * mo i) +
    ε / ((K : ℝ) + 2) ^ k0 * (1 + ((K : ℝ) + 1) * ∑ i ∈ Icc 1 m, (β i : ℝ) / mo i) <
      1 / (((K : ℝ) + 1) * T)
  /-- all chains have depth at least 1 (needed for the sharp chain lemma) -/
  hk0 : 1 ≤ k0
  hki : ∀ i ∈ Icc 1 m, 1 ≤ ki i
  hku : 1 ≤ ku


namespace NPDataS

variable (D : NPDataS)

/-- `L = ∏ m_i`. -/
def L : ℕ := ∏ i ∈ Icc 1 D.m, D.mo i
/-- `c_i = M L / m_i`. -/
def cc (i : ℕ) : ℕ := (D.K + 1) * ∏ j ∈ (Icc 1 D.m).erase i, D.mo j
/-- `u = L + ∑ β_i c_i`. -/
def u : ℕ := D.L + ∑ i ∈ Icc 1 D.m, D.β i * D.cc i
/-- The threshold `δ = 1/M - ε`. -/
noncomputable def δ : ℝ := 1 / ((D.K : ℝ) + 1) - D.ε
/-- The set of speeds `V = B(L,k₀) ∪ ⋃ B(c_i,k_i) ∪ B(u,k_u)`. -/
def V : Finset ℕ :=
  Bset D.K D.L D.k0 ∪ (Icc 1 D.m).biUnion (fun i => Bset D.K (D.cc i) (D.ki i)) ∪
    Bset D.K D.u D.ku


/-- Loneliness of `V` unpacked through the sharp chain lemma. -/
theorem lonely_iff_conds : Lonely D.V D.δ ↔ ∃ t : ℝ, CondC D.K D.ε t D.L D.k0 ∧
    (∀ i ∈ Icc 1 D.m, CondC D.K D.ε t (D.cc i) (D.ki i)) ∧ CondC D.K D.ε t D.u D.ku := by
  have key : ∀ (t : ℝ) (c k : ℕ), 1 ≤ k → ((∀ v ∈ Bset D.K c k, D.δ ≤ dist1 (t * v)) ↔
      CondC D.K D.ε t c k) := by
    intro t c k hk
    rw [Bset_iff, CondC]
    exact chain_sharp D.K D.hK D.ε D.hE k hk (t * c)
  unfold Lonely
  apply exists_congr
  intro t
  constructor
  · intro h
    refine ⟨(key t _ _ D.hk0).1 (fun v hv => h v (by simp only [V, mem_union]; tauto)),
      fun i hi => (key t _ _ (D.hki i hi)).1 (fun v hv => h v ?_),
      (key t _ _ D.hku).1 (fun v hv => h v ?_)⟩
    · simp only [V, mem_union, mem_biUnion]; exact Or.inl (Or.inr ⟨i, hi, hv⟩)
    · simp only [V, mem_union]; exact Or.inr hv
  · rintro ⟨h0, hi, hu⟩ v hv
    simp only [V, mem_union, mem_biUnion] at hv
    rcases hv with (hv | ⟨i, hi', hv⟩) | hv
    · exact (key t _ _ D.hk0).2 h0 v hv
    · exact (key t _ _ (D.hki i hi')).2 (hi i hi') v hv
    · exact (key t _ _ D.hku).2 hu v hv

end NPDataS

/-- **Proposition (completeness).**  A signed partition gives a good time. -/
theorem NPDataS.complete (D : NPDataS) (h : PartitionYes D.a D.m) : Lonely D.V D.δ := by
  obtain ⟨σ, hσ, hsum⟩ := h
  rw [D.lonely_iff_conds]
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hKpos : (0 : ℝ) < D.K := by exact_mod_cast hK
  have hT0 : (0 : ℝ) < D.T := by
    have := D.hT
    have h0 : 0 < D.T := lt_of_le_of_lt (Nat.zero_le _) this
    exact_mod_cast h0
  have hmo0 : ∀ i ∈ Icc 1 D.m, 0 < D.mo i := by
    intro i hi
    rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
    · have := D.hmo1 i hi; rw [h0] at this; simp at this
    · exact h0
  have hmor : ∀ i ∈ Icc 1 D.m, (0 : ℝ) < D.mo i := fun i hi => by exact_mod_cast hmo0 i hi
  have hq : ∀ i ∈ Icc 1 D.m, D.mo i = (D.K + 1) * (D.mo i / (D.K + 1)) + 1 := by
    intro i hi
    have := Nat.div_add_mod (D.mo i) (D.K + 1)
    rw [D.hmo1 i hi] at this; exact this.symm
  -- residues and digits
  let xres : ℕ → ℕ := fun i =>
    if σ i = 1 then D.K * (D.mo i / (D.K + 1)) + 1 else D.mo i / (D.K + 1)
  let aσ : ℕ → ℕ := fun i => if σ i = 1 then D.K else 1
  have hx : ∀ i ∈ Icc 1 D.m, ((D.K : ℝ) + 1) * (xres i : ℝ) =
      (σ i : ℝ) + (aσ i : ℝ) * D.mo i := by
    intro i hi
    have hmoq : (D.mo i : ℝ) = ((D.K : ℝ) + 1) * ((D.mo i / (D.K + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq i hi
    rcases hσ i hi with h1 | h1
    · simp only [xres, aσ, h1, if_true]; push_cast; rw [hmoq]; ring
    · have h1' : σ i ≠ 1 := by rw [h1]; norm_num
      simp only [xres, aσ, h1', if_false, h1]; push_cast; rw [hmoq]; ring
  -- Chinese remainder theorem
  have hs : ∀ i ∈ insert 0 (Icc 1 D.m),
      (fun i => if i = 0 then D.K + 1 else D.mo i) i ≠ 0 := by
    intro i hi
    by_cases h0 : i = 0
    · simp [h0]
    · have : i ∈ Icc 1 D.m := by
        rcases mem_insert.1 hi with h | h
        · exact absurd h h0
        · exact h
      simp only [h0, if_false]; exact (hmo0 i this).ne'
  have hcopM : ∀ i ∈ Icc 1 D.m, Nat.Coprime (D.K + 1) (D.mo i) := by
    intro i hi
    unfold Nat.Coprime
    rw [Nat.gcd_rec, D.hmo1 i hi]; simp
  have hne0 : ∀ i ∈ Icc 1 D.m, i ≠ 0 := fun i hi => by have := mem_Icc.1 hi; omega
  have pp : Set.Pairwise (↑(insert 0 (Icc 1 D.m)) : Set ℕ)
      (Function.onFun Nat.Coprime (fun i => if i = 0 then D.K + 1 else D.mo i)) := by
    intro i hi j hj hij
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hi hj
    simp only [Function.onFun]
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · simp only [hne0 j hj, if_false, if_true]; exact hcopM j hj
    · simp only [hne0 i hi, if_false, if_true]; exact (hcopM i hi).symm
    · simp only [hne0 i hi, hne0 j hj, if_false]; exact D.hmocop i hi j hj hij
  obtain ⟨N, hN⟩ := Nat.chineseRemainderOfFinset (fun i => if i = 0 then 1 else xres i)
    (fun i => if i = 0 then D.K + 1 else D.mo i) (insert 0 (Icc 1 D.m)) hs pp
  have hN0 : N ≡ 1 [MOD D.K + 1] := by
    have := hN 0 (mem_insert_self _ _); simpa using this
  have hNi : ∀ i ∈ Icc 1 D.m, N ≡ xres i [MOD D.mo i] := by
    intro i hi
    have := hN i (mem_insert_of_mem hi)
    simpa [hne0 i hi] using this
  obtain ⟨s0, hs0⟩ := Nat.modEq_iff_dvd.1 hN0
  have hNr : (N : ℝ) = 1 + ((D.K : ℝ) + 1) * ((-s0 : ℤ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hs0
    push_cast at this ⊢; linarith
  have hz : ∀ i ∈ Icc 1 D.m, ∃ z : ℤ, (xres i : ℤ) - N = D.mo i * z := by
    intro i hi
    exact Nat.modEq_iff_dvd.1 (hNi i hi)
  choose! z hz using hz
  have hNi_r : ∀ i ∈ Icc 1 D.m, (N : ℝ) = (xres i : ℝ) - D.mo i * z i := by
    intro i hi
    have := congrArg (Int.cast : ℤ → ℝ) (hz i hi)
    push_cast at this; linarith
  -- the time
  have hLpos : (0 : ℝ) < D.L := by
    unfold NPDataS.L; push_cast
    exact Finset.prod_pos (fun i hi => hmor i hi)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (N : ℝ) / (((D.K : ℝ) + 1) * D.L) := ⟨_, rfl⟩
  have htL : t * D.L = 1 / ((D.K : ℝ) + 1) + ((-s0 : ℤ) : ℝ) := by
    have : t * D.L = (N : ℝ) / ((D.K : ℝ) + 1) := by rw [ht]; field_simp
    rw [this, hNr]; field_simp
  have hcc : ∀ i ∈ Icc 1 D.m, (D.cc i : ℝ) * D.mo i = ((D.K : ℝ) + 1) * D.L := by
    intro i hi
    have h : D.cc i * D.mo i = (D.K + 1) * D.L := by
      unfold NPDataS.cc NPDataS.L; rw [mul_assoc, Finset.prod_erase_mul _ _ hi]
    exact_mod_cast h
  have hcc' : ∀ i ∈ Icc 1 D.m, t * (D.cc i : ℝ) = (N : ℝ) / D.mo i := by
    intro i hi
    rw [eq_div_iff (hmor i hi).ne']
    calc t * (D.cc i : ℝ) * D.mo i = t * ((D.cc i : ℝ) * D.mo i) := by ring
      _ = N / (((D.K : ℝ) + 1) * D.L) * (((D.K : ℝ) + 1) * D.L) := by rw [hcc i hi, ht]
      _ = N := by field_simp
  have hbit : ∀ i ∈ Icc 1 D.m, t * (D.cc i : ℝ) = (aσ i : ℝ) / ((D.K : ℝ) + 1) +
      (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i) + ((-(z i) : ℤ) : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have hxr : (xres i : ℝ) = ((σ i : ℝ) + aσ i * D.mo i) / ((D.K : ℝ) + 1) := by
      rw [eq_div_iff hMne]; linarith [hx i hi]
    rw [hcc' i hi, hNi_r i hi, hxr]
    push_cast
    field_simp
    ring
  -- clock
  have hclock : CondC D.K D.ε t D.L D.k0 := by
    refine ⟨1, one_mem_Uset _ hK, -s0, 0, ?_, ?_⟩
    · apply Iblk_of_abs_le _ _ _ hε0 hK (one_mem_Uset _ hK)
      simp; positivity
    · rw [htL]; push_cast; ring
  -- bits
  have hbits : ∀ i ∈ Icc 1 D.m, CondC D.K D.ε t (D.cc i) (D.ki i) := by
    intro i hi
    have hm := hmor i hi
    have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ (D.ki i) := by positivity
    have hbd := gk_bound (((D.K : ℝ) + 2) ^ (D.ki i)) D.ε ((D.K : ℝ) + 1) (D.mo i) hG hMpos hm
      (D.hηi i hi)
    have hpos : 0 ≤ ((D.K : ℝ) + 2) ^ (D.ki i) * (1 / (((D.K : ℝ) + 1) * D.mo i)) := by positivity
    have heq : ((D.K : ℝ) + 2) ^ (D.ki i) * (1 / (((D.K : ℝ) + 1) * D.mo i)) =
        ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) := by ring
    have hnegK : -D.ε / (D.K : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hKpos.le
    have hposK : 0 ≤ D.ε / (D.K : ℝ) := by positivity
    rcases hσ i hi with h1 | h1
    · have haσ : aσ i = D.K := by simp [aσ, h1]
      have e1 : ((σ i : ℤ) : ℝ) = 1 := by rw [h1]; norm_num
      have hb := hbit i hi
      rw [haσ] at hb
      refine ⟨D.K, pred_mem_Uset _ hK, -(z i), (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i), ?_, hb⟩
      apply Iblk_pred_mem _ hK
      · rw [e1]; linarith [hpos, hnegK]
      · rw [e1]; linarith [hbd, heq]
    · have haσ : aσ i = 1 := by simp [aσ, h1]
      have e1 : ((σ i : ℤ) : ℝ) = -1 := by rw [h1]; norm_num
      have hb := hbit i hi
      rw [haσ] at hb
      refine ⟨1, one_mem_Uset _ hK, -(z i), (σ i : ℝ) / (((D.K : ℝ) + 1) * D.mo i), ?_, hb⟩
      have heq' : ((D.K : ℝ) + 2) ^ (D.ki i) * (-1 / (((D.K : ℝ) + 1) * D.mo i)) =
          -(((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i)) := by ring
      have hpos' : 0 ≤ ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) := by positivity
      apply Iblk_one_mem _ hK
      · rw [e1, heq']; linarith [hbd]
      · rw [e1, heq']; linarith [hposK]
  -- the sum
  have hu_real : (D.u : ℝ) = D.L + ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) * D.cc i := by
    unfold NPDataS.u; push_cast; rfl
  have hw : ∀ i ∈ Icc 1 D.m, ∃ w : ℤ, (D.β i : ℝ) * (t * D.cc i) =
      (σ i : ℝ) * ((D.β i : ℝ) / (((D.K : ℝ) + 1) * D.mo i)) + w := by
    intro i hi
    obtain ⟨b, hb⟩ := D.hβM i hi
    have hbr : (D.β i : ℝ) = ((D.K : ℝ) + 1) * b := by exact_mod_cast hb
    have hm := hmor i hi
    refine ⟨((b * aσ i : ℕ) : ℤ) + (D.β i : ℤ) * (-(z i)), ?_⟩
    rw [hbit i hi]; push_cast; rw [hbr]; field_simp; ring
  choose! w hw using hw
  have hsumR : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ) = 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) hsum
    push_cast at this; exact this
  have hterm : ∀ i ∈ Icc 1 D.m, t * ((D.β i : ℝ) * D.cc i) =
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) -
        (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) + (w i : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have h1 : t * ((D.β i : ℝ) * D.cc i) = (D.β i : ℝ) * (t * D.cc i) := by ring
    rw [h1, hw i hi, D.hF4 i hi]
    field_simp
  have htu : t * (D.u : ℝ) = 1 / ((D.K : ℝ) + 1) +
      (-(∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)))) +
        ((-s0 + ∑ i ∈ Icc 1 D.m, w i : ℤ) : ℝ) := by
    rw [hu_real, mul_add, htL, Finset.mul_sum,
      Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) = 0 := by
      have : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) =
          (∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ)) / (((D.K : ℝ) + 1) * D.T) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this, hsumR]; simp
    rw [h2]; push_cast; ring
  have hu : CondC D.K D.ε t D.u D.ku := by
    refine ⟨1, one_mem_Uset _ hK, -s0 + ∑ i ∈ Icc 1 D.m, w i,
      -(∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))), ?_, ?_⟩
    · apply Iblk_of_abs_le _ _ _ hε0 hK (one_mem_Uset _ hK)
      have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.ku := by positivity
      have hE1 : |∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| ≤
          ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) := by
        calc _ ≤ ∑ i ∈ Icc 1 D.m, |(σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            have hm := hmor i hi
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D.a i : ℝ) /
              (((D.K : ℝ) + 1) * D.T * D.mo i))]
            rcases hσ i hi with h | h <;> simp [h]
      rw [mul_neg, abs_neg, abs_mul, abs_of_pos hG]
      have hGE : ((D.K : ℝ) + 2) ^ D.ku * ∑ i ∈ Icc 1 D.m,
          (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) ≤ D.ε / D.K := by
        rw [le_div_iff₀ hKpos]
        calc _ = ((D.K : ℝ) + 2) ^ D.ku * ((D.K : ℝ) * ∑ i ∈ Icc 1 D.m,
              (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) := by ring
          _ ≤ ((D.K : ℝ) + 2) ^ D.ku * (D.ε / ((D.K : ℝ) + 2) ^ D.ku) :=
              mul_le_mul_of_nonneg_left D.hF3a hG.le
          _ = D.ε := by field_simp
      exact (mul_le_mul_of_nonneg_left hE1 hG.le).trans hGE
    · rw [htu]; push_cast; ring
  exact ⟨t, hclock, hbits, hu⟩

theorem NPDataS.cc_mul (D : NPDataS) (i : ℕ) (hi : i ∈ Icc 1 D.m) :
    (D.cc i : ℝ) * D.mo i = ((D.K : ℝ) + 1) * D.L := by
  have h : D.cc i * D.mo i = (D.K + 1) * D.L := by
    unfold NPDataS.cc NPDataS.L; rw [mul_assoc, Finset.prod_erase_mul _ _ hi]
  exact_mod_cast h


lemma disp_bound (Mr mo θ e0 η η0 K j : ℝ) (hMmo : 0 ≤ Mr * mo) (hj0 : 0 ≤ j) (hjK : j ≤ K)
    (hη0 : 0 ≤ η0) (he0 : |e0| ≤ η0) (hθj : θ * j ≤ η)
    (hF : η * Mr * mo + K * Mr ^ 2 * η0 < K + 2) :
    (Mr * mo * θ - Mr ^ 2 * e0) * j < K + 2 := by
  have he0' := abs_le.1 he0
  have e1 : (Mr * mo * θ - Mr ^ 2 * e0) * j = Mr * mo * (θ * j) - Mr ^ 2 * (e0 * j) := by ring
  have a1 : Mr * mo * (θ * j) ≤ Mr * mo * η := mul_le_mul_of_nonneg_left hθj hMmo
  have h5 : -(η0 * K) ≤ e0 * j := by
    calc -(η0 * K) ≤ -(η0 * j) := by
          have := mul_le_mul_of_nonneg_left hjK hη0; linarith
      _ = (-η0) * j := by ring
      _ ≤ e0 * j := mul_le_mul_of_nonneg_right he0'.1 hj0
  have a2 : -(Mr ^ 2 * (η0 * K)) ≤ Mr ^ 2 * (e0 * j) := by
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg Mr)
    linarith
  rw [e1]
  have : η * Mr * mo = Mr * mo * η := by ring
  have : K * Mr ^ 2 * η0 = Mr ^ 2 * (η0 * K) := by ring
  linarith

lemma digit_pos (Mi a j1 c q w : ℤ) (hM : 2 ≤ Mi) (hcZ : a * j1 = Mi * c + 1)
    (hq : w = -a + Mi * q) (hw1 : 1 ≤ w) (hj2 : 1 ≤ Mi - j1) (hlt : w * (Mi - j1) < Mi + 1) :
    w = 1 := by
  have h3 : w * (Mi - j1) = 1 + Mi * (c - a + q * (Mi - j1)) := by
    rw [hq]; linear_combination hcZ
  generalize c - a + q * (Mi - j1) = r at h3
  have hp : 1 ≤ w * (Mi - j1) := by nlinarith
  have l1 : 0 ≤ r := by by_contra hh; push Not at hh; nlinarith
  have l2 : r ≤ 0 := by by_contra hh; push Not at hh; nlinarith
  have : r = 0 := by omega
  rw [this] at h3
  nlinarith

lemma digit_neg (Mi a j1 c q w : ℤ) (hM : 2 ≤ Mi) (hcZ : a * j1 = Mi * c + 1)
    (hq : w = -a + Mi * q) (hw1 : w ≤ -1) (hj1 : 1 ≤ j1) (hlt : (-w) * j1 < Mi + 1) :
    w = -1 := by
  have h3 : (-w) * j1 = 1 + Mi * (c - q * j1) := by
    rw [hq]; linear_combination hcZ
  generalize c - q * j1 = r at h3
  have hp : 1 ≤ (-w) * j1 := by nlinarith
  have l1 : 0 ≤ r := by by_contra hh; push Not at hh; nlinarith
  have l2 : r ≤ 0 := by by_contra hh; push Not at hh; nlinarith
  have : r = 0 := by omega
  rw [this] at h3
  nlinarith

set_option maxHeartbeats 800000 in

/-- The digit extraction for one block: the condition `C(c_i,k_i)` together with the clock forces
the displacement `w = ±1` (the note's "bit"). -/
theorem NPDataS.bit_sign (D : NPDataS) (i : ℕ) (hi : i ∈ Icc 1 D.m) (t e0 : ℝ) (N : ℤ)
    (he0 : |e0| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.k0)
    (htL : t * (D.L : ℝ) = (N : ℝ) / ((D.K : ℝ) + 1) + e0)
    (hC : CondC D.K D.ε t (D.cc i) (D.ki i)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ (a : ℕ) (n : ℤ), t * (D.cc i : ℝ) =
      (a : ℝ) / ((D.K : ℝ) + 1) + (σ : ℝ) / (((D.K : ℝ) + 1) * D.mo i) +
        ((D.K : ℝ) + 1) * e0 / D.mo i + n := by
  obtain ⟨a, ha, n, θ, hθ, hteq⟩ := hC
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hKr : (1 : ℝ) ≤ D.K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hmo0 : 0 < D.mo i := by
    rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
    · have := D.hmo1 i hi; rw [h0] at this; simp at this
    · exact h0
  have hmor : (0 : ℝ) < D.mo i := by exact_mod_cast hmo0
  have hq : D.mo i = (D.K + 1) * (D.mo i / (D.K + 1)) + 1 := by
    have := Nat.div_add_mod (D.mo i) (D.K + 1)
    rw [D.hmo1 i hi] at this; exact this.symm
  generalize D.mo i / (D.K + 1) = qi at hq
  simp only [Uset, mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haK⟩, hcop⟩ := ha
  obtain ⟨hj1, hjM, hmod⟩ := invMod_spec (M := D.K + 1) (by omega) hcop
  generalize hjdef : invMod (D.K + 1) a = j1 at hj1 hjM hmod hθ
  have hc : a * j1 = (D.K + 1) * (a * j1 / (D.K + 1)) + 1 := by
    have := Nat.div_add_mod (a * j1) (D.K + 1)
    rw [hmod] at this; exact this.symm
  generalize a * j1 / (D.K + 1) = c at hc
  unfold Iblk at hθ
  rw [hjdef, Set.mem_Icc] at hθ
  obtain ⟨hθ1, hθ2⟩ := hθ
  -- real facts about j1, j2
  have hj1r : (1 : ℝ) ≤ j1 := by exact_mod_cast hj1
  have hj1K : (j1 : ℝ) ≤ D.K := by exact_mod_cast (show j1 ≤ D.K by omega)
  have hj2r : ((D.K + 1 - j1 : ℕ) : ℝ) = (D.K : ℝ) + 1 - j1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hj2pos : (0 : ℝ) < ((D.K + 1 - j1 : ℕ) : ℝ) := by
    have : 0 < D.K + 1 - j1 := by omega
    exact_mod_cast this
  have hj2K : (((D.K : ℝ) + 1 - j1)) ≤ D.K := by linarith
  have hj2one : (1 : ℝ) ≤ (D.K : ℝ) + 1 - j1 := by
    have : 1 ≤ D.K + 1 - j1 := by omega
    have h' : (1 : ℝ) ≤ ((D.K + 1 - j1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hj2r] at h'
  have hG : (0 : ℝ) < ((D.K : ℝ) + 2) ^ (D.ki i) := by positivity
  rw [div_le_iff₀ (by linarith)] at hθ1
  rw [le_div_iff₀ hj2pos, hj2r] at hθ2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D.ε / ((D.K : ℝ) + 2) ^ (D.ki i) := ⟨_, rfl⟩
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = D.ε / ((D.K : ℝ) + 2) ^ D.k0 := ⟨_, rfl⟩
  have hη0nn : 0 ≤ η0 := by rw [hη0]; positivity
  have hη1 : -η ≤ θ * j1 := by
    rw [hη, ← neg_div, div_le_iff₀ hG]; linarith
  have hη2 : θ * ((D.K : ℝ) + 1 - j1) ≤ η := by
    rw [hη, le_div_iff₀ hG]; linarith
  have hF2 := D.hF2 i hi
  rw [← hη, ← hη0] at hF2
  rw [← hη0] at he0
  have he0' := abs_le.1 he0
  -- the displacement w
  have hcc := D.cc_mul i hi
  have htm : (a / ((D.K : ℝ) + 1) + θ + n) * D.mo i = N + ((D.K : ℝ) + 1) * e0 := by
    rw [← hteq]
    calc t * (D.cc i : ℝ) * D.mo i = t * ((D.cc i : ℝ) * D.mo i) := by ring
      _ = ((D.K : ℝ) + 1) * (t * D.L) := by rw [hcc]; ring
      _ = _ := by rw [htL]; field_simp
  have key : ((D.K : ℝ) + 1) * ((a / ((D.K : ℝ) + 1) + θ + n) * D.mo i) =
      a * D.mo i + ((D.K : ℝ) + 1) * D.mo i * θ + ((D.K : ℝ) + 1) * D.mo i * n := by
    field_simp
  rw [htm] at key
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = ((D.K : ℤ) + 1) * N - (a : ℤ) * D.mo i -
      ((D.K : ℤ) + 1) * D.mo i * n := ⟨_, rfl⟩
  have hw_real : (w : ℝ) = ((D.K : ℝ) + 1) * D.mo i * θ - ((D.K : ℝ) + 1) ^ 2 * e0 := by
    rw [hw]; push_cast; linarith
  -- integer congruences
  have hmoZ : (D.mo i : ℤ) = ((D.K : ℤ) + 1) * qi + 1 := by exact_mod_cast hq
  have hcZ : (a : ℤ) * j1 = ((D.K : ℤ) + 1) * c + 1 := by exact_mod_cast hc
  obtain ⟨q, hq'⟩ : ∃ q : ℤ, w = -(a : ℤ) + ((D.K : ℤ) + 1) * q :=
    ⟨N - a * qi - (D.mo i) * n, by rw [hw, hmoZ]; ring⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at hq'
    have h1 : (a : ℤ) = ((D.K : ℤ) + 1) * q := by linarith
    have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
    have haK' : (a : ℤ) ≤ D.K := by exact_mod_cast haK
    rcases le_or_gt q 0 with hq0 | hq0
    · nlinarith
    · nlinarith
  have hj1Z : (1 : ℤ) ≤ j1 := by exact_mod_cast hj1
  have hj1KZ : (j1 : ℤ) ≤ D.K := by exact_mod_cast (show j1 ≤ D.K by omega)
  have hKZ : (1 : ℤ) ≤ D.K := by exact_mod_cast hK
  have hMmo : 0 ≤ ((D.K : ℝ) + 1) * D.mo i := by positivity
  have hF2' : η * ((D.K : ℝ) + 1) * D.mo i + D.K * ((D.K : ℝ) + 1) ^ 2 * η0 < D.K + 2 := hF2
  refine ⟨w, ?_, a, n, ?_⟩
  · rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · right
      have h1 := disp_bound ((D.K : ℝ) + 1) (D.mo i) (-θ) (-e0) η η0 D.K j1 hMmo (Nat.cast_nonneg _) hj1K
        hη0nn (by rwa [abs_neg]) (by linarith only [hη1]) hF2'
      have h1' : (-(w : ℝ)) * j1 < (D.K : ℝ) + 2 := by
        have : (-(w : ℝ)) * j1 = (((D.K : ℝ) + 1) * D.mo i * (-θ) -
            ((D.K : ℝ) + 1) ^ 2 * (-e0)) * j1 := by rw [hw_real]; ring
        rw [this]; exact h1
      have h2 : (-w) * (j1 : ℤ) < (D.K : ℤ) + 1 + 1 := by exact_mod_cast h1'
      exact digit_neg ((D.K : ℤ) + 1) a j1 c q w (by omega) hcZ hq' (by omega) hj1Z h2
    · left
      have h1 := disp_bound ((D.K : ℝ) + 1) (D.mo i) θ e0 η η0 D.K ((D.K : ℝ) + 1 - j1) hMmo
        (by linarith only [hj2one]) hj2K hη0nn he0 hη2 hF2'
      have h1' : (w : ℝ) * ((D.K : ℝ) + 1 - j1) < (D.K : ℝ) + 2 := by rw [hw_real]; exact h1
      have h2 : w * ((D.K : ℤ) + 1 - j1) < (D.K : ℤ) + 1 + 1 := by exact_mod_cast h1'
      exact digit_pos ((D.K : ℤ) + 1) a j1 c q w (by omega) hcZ hq' (by omega) (by omega) h2
  · have hθeq : θ = (w : ℝ) / (((D.K : ℝ) + 1) * D.mo i) + ((D.K : ℝ) + 1) * e0 / D.mo i := by
      rw [hw_real]; field_simp; ring
    rw [hteq, hθeq]; ring

/-- **Proposition (soundness).**  A good time forces a signed partition. -/
theorem NPDataS.sound (D : NPDataS) (h : Lonely D.V D.δ) : PartitionYes D.a D.m := by
  obtain ⟨t, hclock, hbits, hu⟩ := (D.lonely_iff_conds).1 h
  have hK := D.hK
  have hε0 : 0 < D.ε := D.hE.1
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hMne : ((D.K : ℝ) + 1) ≠ 0 := hMpos.ne'
  have hT0 : (0 : ℝ) < D.T := by
    have h0 : 0 < D.T := lt_of_le_of_lt (Nat.zero_le _) D.hT
    exact_mod_cast h0
  have hmor : ∀ i ∈ Icc 1 D.m, (0 : ℝ) < D.mo i := by
    intro i hi
    have h0 : 0 < D.mo i := by
      rcases Nat.eq_zero_or_pos (D.mo i) with h0 | h0
      · have := D.hmo1 i hi; rw [h0] at this; simp at this
      · exact h0
    exact_mod_cast h0
  -- clock
  obtain ⟨a0, ha0, n0, θ0, hθ0, ht0⟩ := hclock
  obtain ⟨hIa, _⟩ := Iblk_facts D.K a0 D.ε hε0 hK ha0
  have hG0 : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.k0 := by positivity
  have he0 : |θ0| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.k0 := by
    have := hIa _ hθ0
    rw [abs_mul, abs_of_pos hG0] at this
    rw [le_div_iff₀ hG0]; linarith
  have htL : t * (D.L : ℝ) = ((a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℝ) / ((D.K : ℝ) + 1) + θ0 := by
    rw [ht0]; push_cast; field_simp; ring
  have hbs := fun i (hi : i ∈ Icc 1 D.m) =>
    D.bit_sign i hi t θ0 (a0 + ((D.K : ℤ) + 1) * n0) he0 htL (hbits i hi)
  choose! σ hσ a n hn using hbs
  -- integer parts of the bit blocks
  have hz : ∀ i ∈ Icc 1 D.m, ∃ z : ℤ, (D.β i : ℝ) * (t * D.cc i) =
      (σ i : ℝ) * ((D.β i : ℝ) / (((D.K : ℝ) + 1) * D.mo i)) +
        θ0 * (((D.K : ℝ) + 1) * ((D.β i : ℝ) / D.mo i)) + z := by
    intro i hi
    obtain ⟨b, hb⟩ := D.hβM i hi
    have hbr : (D.β i : ℝ) = ((D.K : ℝ) + 1) * b := by exact_mod_cast hb
    have hm := hmor i hi
    refine ⟨((b * a i : ℕ) : ℤ) + (D.β i : ℤ) * n i, ?_⟩
    rw [hn i hi]; push_cast; rw [hbr]; field_simp; ring
  choose! z hz using hz
  have hu_real : (D.u : ℝ) = D.L + ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) * D.cc i := by
    unfold NPDataS.u; push_cast; rfl
  have hterm : ∀ i ∈ Icc 1 D.m, t * ((D.β i : ℝ) * D.cc i) =
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) -
        (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) +
        θ0 * (((D.K : ℝ) + 1) * ((D.β i : ℝ) / D.mo i)) + (z i : ℝ) := by
    intro i hi
    have hm := hmor i hi
    have h1 : t * ((D.β i : ℝ) * D.cc i) = (D.β i : ℝ) * (t * D.cc i) := by ring
    rw [h1, hz i hi, D.hF4 i hi]
    field_simp
  -- the final computation
  obtain ⟨au, hau, nu, θu, hθu, htu⟩ := hu
  obtain ⟨hIu, _⟩ := Iblk_facts D.K au D.ε hε0 hK hau
  have hGu : (0 : ℝ) < ((D.K : ℝ) + 2) ^ D.ku := by positivity
  have hθub : |θu| ≤ D.ε / ((D.K : ℝ) + 2) ^ D.ku := by
    have := hIu _ hθu
    rw [abs_mul, abs_of_pos hGu] at this
    rw [le_div_iff₀ hGu]; linarith
  -- abbreviations
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ i ∈ Icc 1 D.m,
      (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : ℝ, S3 = ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) / D.mo i := ⟨_, rfl⟩
  have hS3nn : 0 ≤ S3 := by
    rw [hS3]; exact Finset.sum_nonneg (fun i hi => div_nonneg (Nat.cast_nonneg _) (hmor i hi).le)
  obtain ⟨Dsum, hDsum⟩ : ∃ Dsum : ℤ, Dsum = ∑ i ∈ Icc 1 D.m, σ i * (D.a i : ℤ) := ⟨_, rfl⟩
  have hDR : (Dsum : ℝ) = ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * (D.a i : ℝ) := by
    rw [hDsum]; push_cast; rfl
  have hS1 : ∑ i ∈ Icc 1 D.m, (σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T)) =
      (Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) := by
    rw [hDR, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  have htu_eq : t * (D.u : ℝ) = ((a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℝ) / ((D.K : ℝ) + 1) +
      θ0 * (1 + ((D.K : ℝ) + 1) * S3) + ((Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) - S2) +
        ((∑ i ∈ Icc 1 D.m, z i : ℤ) : ℝ) := by
    rw [hu_real, mul_add, htL, Finset.mul_sum, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS1, ← hS2,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hS3]
    push_cast; ring
  -- the error
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = θu - θ0 * (1 + ((D.K : ℝ) + 1) * S3) + S2 := ⟨_, rfl⟩
  have hEb : |E| < 1 / (((D.K : ℝ) + 1) * D.T) := by
    have h1 : |S2| ≤ ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) := by
      rw [hS2]
      calc _ ≤ ∑ i ∈ Icc 1 D.m, |(σ i : ℝ) * ((D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hm := hmor i hi
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D.a i : ℝ) /
            (((D.K : ℝ) + 1) * D.T * D.mo i))]
          rcases hσ i hi with h | h <;> simp [h]
    have h2 : |θ0 * (1 + ((D.K : ℝ) + 1) * S3)| ≤
        D.ε / ((D.K : ℝ) + 2) ^ D.k0 * (1 + ((D.K : ℝ) + 1) * S3) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ((D.K : ℝ) + 1) * S3)]
      exact mul_le_mul_of_nonneg_right he0 (by positivity)
    have h3 := D.hF3b
    rw [← hS3] at h3
    calc |E| ≤ |θu - θ0 * (1 + ((D.K : ℝ) + 1) * S3)| + |S2| := by rw [hE]; exact abs_add_le _ _
      _ ≤ |θu| + |θ0 * (1 + ((D.K : ℝ) + 1) * S3)| + |S2| := by
          have := abs_sub (θu) (θ0 * (1 + ((D.K : ℝ) + 1) * S3)); linarith
      _ < _ := by linarith
  -- integer conclusion
  obtain ⟨Zint, hZ⟩ : ∃ Zint : ℤ, Zint = au - (a0 + ((D.K : ℤ) + 1) * n0) +
      ((D.K : ℤ) + 1) * (nu - ∑ i ∈ Icc 1 D.m, z i) := ⟨_, rfl⟩
  have hint : ((Dsum - (D.T : ℤ) * Zint : ℤ) : ℝ) = ((D.K : ℝ) + 1) * D.T * E := by
    have e1 : (Dsum : ℝ) = (Dsum / (((D.K : ℝ) + 1) * D.T)) * (((D.K : ℝ) + 1) * D.T) := by
      field_simp
    have e2 : (Dsum : ℝ) / (((D.K : ℝ) + 1) * D.T) =
        (((au : ℤ) - (a0 + ((D.K : ℤ) + 1) * n0 : ℤ) : ℤ) : ℝ) / ((D.K : ℝ) + 1) +
          (nu - ((∑ i ∈ Icc 1 D.m, z i : ℤ) : ℝ)) + E := by
      have := htu_eq
      rw [htu] at this
      have f1 : ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0) / ((D.K : ℝ) + 1) =
          a0 / ((D.K : ℝ) + 1) + n0 := by field_simp
      have f2 : ((au : ℝ) - ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0)) / ((D.K : ℝ) + 1) =
          au / ((D.K : ℝ) + 1) - ((a0 : ℝ) + ((D.K : ℝ) + 1) * n0) / ((D.K : ℝ) + 1) :=
        sub_div _ _ _
      rw [hE]; push_cast at this ⊢; linarith
    rw [hZ]; push_cast
    rw [e1, e2]; push_cast
    field_simp; ring
  have hD0 : Dsum = 0 := by
    have hlt : |((Dsum - (D.T : ℤ) * Zint : ℤ) : ℝ)| < 1 := by
      rw [hint, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((D.K : ℝ) + 1) * D.T)]
      have := hEb
      rw [lt_div_iff₀ (by positivity)] at this
      linarith [mul_comm (|E|) (((D.K : ℝ) + 1) * D.T)]
    have h1 : |Dsum - (D.T : ℤ) * Zint| < 1 := by exact_mod_cast hlt
    have h2 : Dsum = (D.T : ℤ) * Zint := by
      have := Int.abs_lt_one_iff.1 h1; linarith
    have hAbs : |Dsum| < D.T := by
      rw [hDsum]
      calc _ ≤ ∑ i ∈ Icc 1 D.m, |σ i * (D.a i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Icc 1 D.m, (D.a i : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [abs_mul]; rcases hσ i hi with h | h <;> simp [h]
        _ < D.T := by exact_mod_cast D.hT
    have hZ0 : Zint = 0 := by
      rw [h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hAbs
      have hTpos : (0 : ℤ) < D.T := by exact_mod_cast (show 0 < D.T from by
        have := D.hT; omega)
      have : |Zint| < 1 := by nlinarith [abs_nonneg Zint]
      exact Int.abs_lt_one_iff.1 this
    rw [h2, hZ0]; simp
  exact ⟨σ, hσ, by rw [← hDsum]; exact hD0⟩

/-- **Proposition (Section 4), parametric form.**  For data satisfying the arithmetic facts
(F1)-(F4) (the fields of `NPDataS`), the speed set `D.V` is `δ`-lonely iff the PARTITION instance
`a₁..a_m` is a yes instance. -/
theorem NPDataS.main (D : NPDataS) : Lonely D.V D.δ ↔ PartitionYes D.a D.m :=
  ⟨D.sound, D.complete⟩



/-! ### S3: tiling -/

lemma EHypS_iff (K : ℕ) (δ : ℝ) :
    EHypS K (1 / ((K : ℝ) + 1) - δ) ↔ 1 / ((K : ℝ) + 2) ≤ δ ∧ δ < 1 / ((K : ℝ) + 1) := by
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have e : 1 / ((K : ℝ) + 1) - 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) = 1 / ((K : ℝ) + 2) := by
    field_simp; ring
  unfold EHypS
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma tile_lt (δ : ℝ) (K K' : ℕ) (h : K < K') (h1 : 1 / ((K : ℝ) + 2) ≤ δ)
    (h2 : δ < 1 / ((K' : ℝ) + 1)) : False := by
  have hK : (K : ℝ) + 2 ≤ (K' : ℝ) + 1 := by
    have : K + 2 ≤ K' + 1 := by omega
    exact_mod_cast this
  have : 1 / ((K' : ℝ) + 1) ≤ 1 / ((K : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) hK
  linarith

/-- **S3 (tiling).**  Every real `δ ∈ (0,1/2)` (in particular every rational) lies in exactly one
interval `[1/(K+2), 1/(K+1))`, `K ≥ 1`. -/
theorem tiling (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃! K : ℕ, 1 ≤ K ∧ 1 / ((K : ℝ) + 2) ≤ δ ∧ δ < 1 / ((K : ℝ) + 1) := by
  have hinv : 2 < 1 / δ := by rw [lt_div_iff₀ h0]; linarith
  have hc3 : 2 < ⌈1 / δ⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hinv)
  have hle : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize ⌈1 / δ⌉₊ = c at hc3 hle hlt
  have hK : (((c - 2 : ℕ)) : ℝ) = (c : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hex : 1 ≤ c - 2 ∧ 1 / (((c - 2 : ℕ) : ℝ) + 2) ≤ δ ∧ δ < 1 / (((c - 2 : ℕ) : ℝ) + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hK, show (c : ℝ) - 2 + 2 = c by ring, div_le_iff₀ hcpos]
      have := (div_le_iff₀ h0).1 hle
      linarith
    · rw [hK, show (c : ℝ) - 2 + 1 = c - 1 by ring]
      have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
        have : (3 : ℝ) ≤ c := by exact_mod_cast hc3
        linarith
      rw [lt_div_iff₀ hc1]
      have := (lt_div_iff₀ h0).1 (show (c : ℝ) - 1 < 1 / δ by linarith)
      linarith
  refine ⟨c - 2, hex, ?_⟩
  rintro K' ⟨hK1, hl, hu⟩
  rcases lt_trichotomy K' (c - 2) with h | h | h
  · exact (tile_lt δ K' _ h hl hex.2.2).elim
  · exact h
  · exact (tile_lt δ _ K' h hex.2.1 hu).elim

/-! ### S4: the concrete data in the sharp range -/

lemma Ck0_pos (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) (hm : 1 ≤ m) :
    1 ≤ Ck0 K p q m a := by
  by_contra h
  have h0 : Ck0 K p q m a = 0 := by omega
  have hs := Ck0_spec K p q m a hK hp
  rw [h0, pow_zero, div_one] at hs
  have hmo : (q : ℝ) < Cmo K q m a m := by exact_mod_cast Cmo_gt_q K q m hK a hq hm
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMr : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hF : (1 : ℝ) ≤ (p : ℝ) * K * ((K : ℝ) + 1) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpr hKr) hMr
  have h1 : (q : ℝ) ≤ (p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * Cmo K q m a m := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Cmo K q m a m) hF
    linarith
  have h2 : 1 / ((p : ℝ) * K * ((K : ℝ) + 1) ^ 3 * (Cmo K q m a m : ℝ)) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hqr h1
  have h3 : 1 / (q : ℝ) ≤ Ceps p q := by
    unfold Ceps; exact div_le_div_of_nonneg_right hpr hqr.le
  linarith

lemma Cki_pos (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) {i : ℕ}
    (hi : 1 ≤ i) : 1 ≤ Cki K p q m a i := by
  by_contra h
  have h0 : Cki K p q m a i = 0 := by omega
  have hs := Cki_spec K p q m a i
  rw [h0, pow_zero, div_one] at hs
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hκ : K + 2 ≤ Ckap K m := by
    have hf := Nat.factorial_pos m
    have : Ckap K m = (K + 2) * (2 * K * (K + 1) * m.factorial) := by unfold Ckap; ring
    rw [this]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hmo : q * Ckap K m + 1 ≤ Cmo K q m a i := by
    unfold Cmo
    have hT : q ≤ CT q m a := by unfold CT; omega
    have : q * Ckap K m ≤ CT q m a * (Ckap K m * i) :=
      Nat.mul_le_mul hT (Nat.le_mul_of_pos_right _ hi)
    omega
  have hmoR : (q : ℝ) * Ckap K m + 1 ≤ Cmo K q m a i := by exact_mod_cast hmo
  have hκR : (K : ℝ) + 2 ≤ Ckap K m := by exact_mod_cast hκ
  have hε : 1 / (q : ℝ) ≤ Ceps p q := by
    unfold Ceps; exact div_le_div_of_nonneg_right hpr hqr.le
  have hmo0 : (0 : ℝ) < Cmo K q m a i := by exact_mod_cast Cmo_pos K q m a i
  have h1 : (Ckap K m : ℝ) < 1 / (q : ℝ) * Cmo K q m a i := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hqr]; nlinarith
  have h2 : 1 / (q : ℝ) * Cmo K q m a i ≤ Ceps p q * Cmo K q m a i :=
    mul_le_mul_of_nonneg_right hε hmo0.le
  have h3 : Ceps p q * Cmo K q m a i ≤ Ceps p q * ((K : ℝ) + 1) * Cmo K q m a i := by
    have : 0 ≤ Ceps p q * Cmo K q m a i := by unfold Ceps; positivity
    nlinarith
  linarith

lemma Cku_pos (K p q m : ℕ) (a : ℕ → ℕ) (hp : 0 < p) (hq : 0 < q) : 1 ≤ Cku K p q m a := by
  by_contra h
  have h0 : Cku K p q m a = 0 := by omega
  have hT : (q : ℝ) ≤ CT q m a := by
    have : q ≤ CT q m a := by unfold CT; omega
    exact_mod_cast this
  have hTpos : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hM : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hspec := Cku_spec K p q m a hq
  rw [h0, pow_zero, div_one] at hspec
  have hε : 1 / (q : ℝ) ≤ Ceps p q := by
    unfold Ceps; exact div_le_div_of_nonneg_right hpr hqr.le
  have h1 : 1 / (2 * ((K : ℝ) + 1) * (CT q m a : ℝ)) < 1 / (q : ℝ) := by
    apply one_div_lt_one_div_of_lt hqr
    nlinarith
  linarith

/-- The concrete instance in the sharp range (`T = A + q`). -/
noncomputable def concreteDataS (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hm : 1 ≤ m) (hE : EHypS K (Ceps p q)) : NPDataS where
  K := K
  hK := hK
  ε := Ceps p q
  hE := hE
  m := m
  a := a
  T := CT q m a
  mo := Cmo K q m a
  β := Cbeta K m a
  k0 := Ck0 K p q m a
  ki := Cki K p q m a
  ku := Cku K p q m a
  hmo1 := fun i _ => Cmo_mod K q m hK a i
  hmocop := fun i hi j hj hij => by
    have hi1 := (mem_Icc.1 hi).1
    have hj1 := (mem_Icc.1 hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · exact Cmo_cop K q m a i j hi1 h (mem_Icc.1 hj).2
    · exact (Cmo_cop K q m a j i hj1 h (mem_Icc.1 hi).2).symm
  hβM := fun i _ => Cbeta_dvd K m a i
  hF4 := fun i _ => Cbeta_F4 K q m a hq i
  hT := CT_gt q m a hq
  hηi := fun i hi => Cki_ge K p q m a hK hp hq (mem_Icc.1 hi).1
  hF2 := fun i hi => C_F2 K p q m a hK hp hq hi
  hF3a := C_F3a K p q m a hK hp hq
  hF3b := C_F3b K p q m a hK hp hq hm
  hk0 := Ck0_pos K p q m a hK hp hq hm
  hki := fun i hi => Cki_pos K p q m a hK hp hq (mem_Icc.1 hi).1
  hku := Cku_pos K p q m a hp hq

/-- **S4 (reduction correctness, sharp range).**  For `K ≥ 1`, `p,q > 0`, `m ≥ 1` and
`0 < p/q ≤ 1/((K+1)(K+2))` (i.e. `1/(K+2) ≤ δ < 1/(K+1)` for `δ = 1/(K+1) - p/q`): the speed set
of the reduction is `δ`-lonely iff the PARTITION instance is a yes instance. -/
theorem reduction_correct_sharp (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p)
    (hq : 0 < q) (hm : 1 ≤ m) (hE : EHypS K (Ceps p q)) :
    Lonely (concreteDataS K p q m a hK hp hq hm hE).V (1 / ((K : ℝ) + 1) - Ceps p q) ↔
      PartitionYes a m :=
  (concreteDataS K p q m a hK hp hq hm hE).main

/-- **S4 for all rational thresholds.**  For every rational `δ ∈ (0,1/2)` there are `K ≥ 1`,
`p, q > 0` with `δ = 1/(K+1) - p/q` and `(E')`, such that for every PARTITION instance the
reduction is correct at the threshold `δ`. -/
theorem reduction_all_delta (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ (K p q : ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) (hE : EHypS K (Ceps p q)),
      ((δ : ℚ) : ℝ) = 1 / ((K : ℝ) + 1) - Ceps p q ∧
      ∀ (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℕ),
        Lonely (concreteDataS K p q m a hK hp hq hm hE).V ((δ : ℚ) : ℝ) ↔ PartitionYes a m := by
  have h0r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast h0
  have h1r : (δ : ℝ) < 1 / 2 := by
    have : ((δ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using this
  obtain ⟨K, ⟨hK, hl, hu⟩, _⟩ := tiling (δ : ℝ) h0r h1r
  have hMpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hnum : 0 < δ.num := Rat.num_pos.2 h0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = δ.num := ⟨δ.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have hd : 0 < δ.den := δ.den_pos
  have hδ : (δ : ℝ) = (n : ℝ) / (δ.den : ℝ) := by
    rw [Rat.cast_def (K := ℝ) δ, ← hn]; push_cast; rfl
  have hdr : (0 : ℝ) < (δ.den : ℝ) := by exact_mod_cast hd
  have hnr : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) / (δ.den : ℝ) := hδ ▸ h0r
    exact (div_pos_iff_of_pos_right hdr).1 this
  have hlt : (n : ℝ) * ((K : ℝ) + 1) < δ.den := by
    have hu2 := hu
    rw [hδ, div_lt_div_iff₀ hdr hMpos] at hu2
    linarith
  have hltN : n * (K + 1) < δ.den := by exact_mod_cast hlt
  refine ⟨K, δ.den - n * (K + 1), δ.den * (K + 1), hK, by omega, by positivity, ?_⟩
  have hCe : Ceps (δ.den - n * (K + 1)) (δ.den * (K + 1)) = 1 / ((K : ℝ) + 1) - (δ : ℝ) := by
    unfold Ceps
    rw [Nat.cast_sub hltN.le, hδ]
    push_cast
    field_simp
  have hE : EHypS K (Ceps (δ.den - n * (K + 1)) (δ.den * (K + 1))) := by
    rw [hCe]; exact (EHypS_iff K _).2 ⟨hl, hu⟩
  refine ⟨hE, by rw [hCe]; ring, ?_⟩
  intro m hm a
  have := reduction_correct_sharp K (δ.den - n * (K + 1)) (δ.den * (K + 1)) m a hK (by omega)
    (by positivity) hm hE
  rw [hCe] at this
  have e : 1 / ((K : ℝ) + 1) - (1 / ((K : ℝ) + 1) - (δ : ℝ)) = (δ : ℝ) := by ring
  rw [e] at this
  exact this


/-! ### S5: the strict version -/

lemma C_F3a_strict (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) :
    (K : ℝ) * ∑ i ∈ Icc 1 m, (a i : ℝ) / (((K : ℝ) + 1) * CT q m a * Cmo K q m a i) <
      Ceps p q / ((K : ℝ) + 2) ^ (Cku K p q m a) := by
  have hT : (0 : ℝ) < CT q m a := by exact_mod_cast CT_pos q m a hq
  have hAT : (CA m a : ℝ) ≤ CT q m a := by exact_mod_cast (CT_gt q m a hq).le
  have hA : (0 : ℝ) ≤ CA m a := Nat.cast_nonneg _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hg : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hbig := Cmo_big K q m a hK hq
  have hmo1 : (0 : ℝ) < Cmo K q m a 1 := by exact_mod_cast Cmo_pos K q m a 1
  have hE1 := C_E1_le K q m a hq
  have hgt := Cku_gt K p q m a hp hq
  refine lt_of_le_of_lt ?_ hgt
  refine (mul_le_mul_of_nonneg_left hE1 (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  set P : ℝ := 2 * ((K : ℝ) + 2) * K * ((K : ℝ) + 1) * CT q m a with hP
  have hPpos : 0 < P := by rw [hP]; positivity
  have h1 : (K : ℝ) * CA m a * (2 * ((K : ℝ) + 2) * ((K : ℝ) + 1) * CT q m a) = P * CA m a := by
    rw [hP]; ring
  rw [h1]
  have h2 : (CA m a : ℝ) ≤ ((K : ℝ) + 1) * CT q m a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hPpos.le,
    mul_lt_mul_of_pos_left hbig (by positivity : (0 : ℝ) < ((K : ℝ) + 1) * CT q m a)]

lemma cop_succ_mul (q c : ℕ) : Nat.Coprime (q * c + 1) q := by
  have h1 := Nat.gcd_dvd_left (q * c + 1) q
  have h2 : Nat.gcd (q * c + 1) q ∣ q * c :=
    (Nat.gcd_dvd_right (q * c + 1) q).trans (Dvd.intro c rfl)
  have : Nat.gcd (q * c + 1) q ∣ 1 := (Nat.dvd_add_right h2).1 h1
  exact Nat.eq_one_of_dvd_one this

lemma Cki_gt (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hqa : q ∣ CA m a) {i : ℕ} (hi : 1 ≤ i) :
    1 < Ceps p q / ((K : ℝ) + 2) ^ (Cki K p q m a i) * ((K : ℝ) + 1) * (Cmo K q m a i : ℝ) := by
  have hge := Cki_ge K p q m a hK hp hq hi
  rcases hge.lt_or_eq with h | h
  · exact h
  · exfalso
    generalize Cki K p q m a i = k at h
    have hg : (0 : ℝ) < ((K : ℝ) + 2) ^ k := by positivity
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have key : (p : ℝ) * ((K : ℝ) + 1) * Cmo K q m a i = q * ((K : ℝ) + 2) ^ k := by
      unfold Ceps at h
      field_simp at h
      linarith
    have keyN : p * (K + 1) * Cmo K q m a i = q * (K + 2) ^ k := by exact_mod_cast key
    have hdvd : Cmo K q m a i ∣ q * (K + 2) ^ k := ⟨p * (K + 1), by rw [← keyN]; ring⟩
    obtain ⟨c0, hc0⟩ : q ∣ CT q m a := Dvd.dvd.add hqa dvd_rfl
    obtain ⟨c1, hc1⟩ : (K + 2) ∣ Ckap K m := by
      refine ⟨2 * K * (K + 1) * m.factorial, ?_⟩; unfold Ckap; ring
    have hmoq : Cmo K q m a i = q * (c0 * (Ckap K m * i)) + 1 := by
      unfold Cmo; rw [hc0]; ring
    have hmog : Cmo K q m a i = (K + 2) * (CT q m a * c1 * i) + 1 := by
      unfold Cmo; rw [hc1]; ring
    have hcq : Nat.Coprime (Cmo K q m a i) q := by rw [hmoq]; exact cop_succ_mul _ _
    have hcg : Nat.Coprime (Cmo K q m a i) ((K + 2) ^ k) := by
      apply Nat.Coprime.pow_right
      rw [hmog]; exact cop_succ_mul _ _
    have h1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right hcq hcg) hdvd
    have hκ := Ckap_pos K m hK
    have hT := CT_pos q m a hq
    have : 0 < CT q m a * (Ckap K m * i) := Nat.mul_pos hT (Nat.mul_pos hκ hi)
    unfold Cmo at h1
    omega

theorem NPDataS.strict_complete (D : NPDataS) (h : PartitionYes D.a D.m)
    (hηs : ∀ i ∈ Icc 1 D.m,
      1 < D.ε / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i)
    (hF3s : (D.K : ℝ) * ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) <
      D.ε / ((D.K : ℝ) + 2) ^ D.ku) :
    ∃ t : ℝ, ∀ v ∈ D.V, D.δ < dist1 (t * v) := by
  have hgpos : (0 : ℝ) < (D.K : ℝ) + 2 := by positivity
  have hMpos : (0 : ℝ) < (D.K : ℝ) + 1 := by positivity
  have hε0 := D.hE.1
  have hex : ∀ S : Finset ℕ, (∀ i ∈ S, ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) <
      D.ε) → ∃ e : ℝ, e < D.ε ∧ ∀ i ∈ S,
        ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) ≤ e := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, hε0, by simp⟩
    | insert j S hj ih =>
      intro hS
      obtain ⟨e, he, hle⟩ := ih (fun i hi => hS i (mem_insert_of_mem hi))
      refine ⟨max e (((D.K : ℝ) + 2) ^ (D.ki j) / (((D.K : ℝ) + 1) * D.mo j)),
        max_lt he (hS j (mem_insert_self _ _)), ?_⟩
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact le_max_right _ _
      · exact (hle i hi).trans (le_max_left _ _)
  have hmopos : ∀ i ∈ Icc 1 D.m, (0 : ℝ) < D.mo i := by
    intro i hi
    have h1 : 1 ≤ (D.ε / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i) := D.hηi i hi
    by_contra hneg
    have : (D.mo i : ℝ) = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [this] at h1; simp at h1; linarith
  obtain ⟨e1, he1, hle1⟩ := hex (Icc 1 D.m) (by
    intro i hi
    have hm := hmopos i hi
    have := hηs i hi
    have e : D.ε / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i =
        D.ε * (((D.K : ℝ) + 1) * D.mo i) / ((D.K : ℝ) + 2) ^ (D.ki i) := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity)] at this
    rw [div_lt_iff₀ (by positivity)]
    linarith)
  have hu1 : ((D.K : ℝ) * ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) *
      ((D.K : ℝ) + 2) ^ D.ku < D.ε := by
    rwa [lt_div_iff₀ (by positivity)] at hF3s
  obtain ⟨ε'', hε''⟩ : ∃ ε'' : ℝ, ε'' = max (max e1 ((D.K * ∑ i ∈ Icc 1 D.m,
      (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i)) * ((D.K : ℝ) + 2) ^ D.ku)) (D.ε / 2) :=
    ⟨_, rfl⟩
  have hlt : ε'' < D.ε := by
    rw [hε'']; exact max_lt (max_lt he1 hu1) (by linarith)
  have hpos : 0 < ε'' := by
    rw [hε'']; exact lt_max_of_lt_right (by linarith)
  have hle : ε'' ≤ D.ε := hlt.le
  have hmon : ∀ k : ℕ, ε'' / ((D.K : ℝ) + 2) ^ k ≤ D.ε / ((D.K : ℝ) + 2) ^ k :=
    fun k => div_le_div_of_nonneg_right hle (by positivity)
  have hE'' : EHypS D.K ε'' := ⟨hpos, hle.trans D.hE.2⟩
  have hηi'' : ∀ i ∈ Icc 1 D.m,
      1 ≤ ε'' / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i := by
    intro i hi
    have hm := hmopos i hi
    have h1 : ((D.K : ℝ) + 2) ^ (D.ki i) / (((D.K : ℝ) + 1) * D.mo i) ≤ ε'' :=
      by rw [hε'']; exact (hle1 i hi).trans ((le_max_left _ _).trans (le_max_left _ _))
    have e : ε'' / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i =
        ε'' * (((D.K : ℝ) + 1) * D.mo i) / ((D.K : ℝ) + 2) ^ (D.ki i) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hF2'' : ∀ i ∈ Icc 1 D.m, ε'' / ((D.K : ℝ) + 2) ^ (D.ki i) * ((D.K : ℝ) + 1) * D.mo i +
      D.K * ((D.K : ℝ) + 1) ^ 2 * (ε'' / ((D.K : ℝ) + 2) ^ D.k0) < (D.K : ℝ) + 2 := by
    intro i hi
    refine lt_of_le_of_lt ?_ (D.hF2 i hi)
    have := hmon (D.ki i)
    have := hmon D.k0
    gcongr
  have hF3a'' : (D.K : ℝ) * ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) ≤
      ε'' / ((D.K : ℝ) + 2) ^ D.ku := by
    rw [le_div_iff₀ (by positivity)]
    rw [hε'']
    exact (le_max_right _ _).trans ((le_max_left _ _))
  have hF3b'' : ε'' / ((D.K : ℝ) + 2) ^ D.ku +
      ∑ i ∈ Icc 1 D.m, (D.a i : ℝ) / (((D.K : ℝ) + 1) * D.T * D.mo i) +
      ε'' / ((D.K : ℝ) + 2) ^ D.k0 * (1 + ((D.K : ℝ) + 1) * ∑ i ∈ Icc 1 D.m, (D.β i : ℝ) / D.mo i) <
        1 / (((D.K : ℝ) + 1) * D.T) := by
    refine lt_of_le_of_lt ?_ D.hF3b
    have := hmon D.ku
    have := hmon D.k0
    gcongr
  let D' : NPDataS :=
    { D with
      ε := ε''
      hE := hE''
      hηi := hηi''
      hF2 := hF2''
      hF3a := hF3a''
      hF3b := hF3b'' }
  obtain ⟨t, ht⟩ := NPDataS.complete D' h
  refine ⟨t, fun v hv => lt_of_lt_of_le ?_ (ht v hv)⟩
  show 1 / ((D.K : ℝ) + 1) - D.ε < 1 / ((D.K : ℝ) + 1) - ε''
  linarith

/-- **S5 (strict version, sharp range).**  Take `K ≥ 1`, `p,q > 0`, `m ≥ 1`,
`0 < p/q ≤ 1/((K+1)(K+2))`, `δ = 1/(K+1) - p/q`.  Run the reduction on the scaled instance
`q·a_i`, so that `T = A' + q = q (A + 1)` (here `A = ∑ a_i`).  A yes instance gives a time with
`dist (t v) > δ` for all speeds `v` (so `ML > δ`); a no instance gives `¬ Lonely V δ`
(so `ML < δ`). -/
theorem strict_reduction (K p q m : ℕ) (a : ℕ → ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q)
    (hm : 1 ≤ m) (hE : EHypS K (Ceps p q)) :
    let D := concreteDataS K p q m (fun i => q * a i) hK hp hq hm hE
    D.T = q * (CA m a + 1) ∧
    (PartitionYes a m → ∃ t : ℝ, ∀ v ∈ D.V, 1 / ((K : ℝ) + 1) - Ceps p q < dist1 (t * v)) ∧
    (¬ PartitionYes a m → ¬ Lonely D.V (1 / ((K : ℝ) + 1) - Ceps p q)) := by
  intro D
  have hCA : CA m (fun i => q * a i) = q * CA m a := by
    unfold CA; rw [Finset.mul_sum]
  have hpart : PartitionYes (fun i => q * a i) m ↔ PartitionYes a m := by
    unfold PartitionYes
    constructor <;> rintro ⟨σ, hσ, hs⟩ <;> refine ⟨σ, hσ, ?_⟩
    · have : (q : ℤ) * ∑ i ∈ Icc 1 m, σ i * (a i : ℤ) = 0 := by
        rw [Finset.mul_sum]; rw [← hs]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by exact_mod_cast hq.ne')
      · exact h
    · rw [← mul_zero (q : ℤ), ← hs, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · show CT q m (fun i => q * a i) = _
    unfold CT; rw [hCA]; ring
  · intro hy
    have hy' := hpart.2 hy
    apply NPDataS.strict_complete D hy'
    · intro i hi
      exact Cki_gt K p q m _ hK hp hq (by rw [hCA]; exact Dvd.intro _ rfl) (mem_Icc.1 hi).1
    · exact C_F3a_strict K p q m _ hK hp hq
  · intro hn hl
    exact hn (hpart.1 (NPDataS.sound D hl))

/-- **S5 for all rational thresholds.** -/
theorem strict_all_delta (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ (K p q : ℕ) (hK : 1 ≤ K) (hp : 0 < p) (hq : 0 < q) (hE : EHypS K (Ceps p q)),
      ((δ : ℚ) : ℝ) = 1 / ((K : ℝ) + 1) - Ceps p q ∧
      ∀ (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℕ),
        (PartitionYes a m → ∃ t : ℝ, ∀ v ∈
          (concreteDataS K p q m (fun i => q * a i) hK hp hq hm hE).V, ((δ : ℚ) : ℝ) < dist1 (t * v)) ∧
        (¬ PartitionYes a m →
          ¬ Lonely (concreteDataS K p q m (fun i => q * a i) hK hp hq hm hE).V ((δ : ℚ) : ℝ)) := by
  obtain ⟨K, p, q, hK, hp, hq, hE, hδ, _⟩ := reduction_all_delta δ h0 h1
  refine ⟨K, p, q, hK, hp, hq, hE, hδ, fun m hm a => ?_⟩
  obtain ⟨_, h2, h3⟩ := strict_reduction K p q m a hK hp hq hm hE
  rw [hδ]
  exact ⟨h2, h3⟩

end LonelyNPSharp

open LonelyNPSharp in
#print axioms block_sharp
open LonelyNPSharp in
#print axioms chain_sharp
open LonelyNPSharp in
#print axioms tiling
open LonelyNPSharp in
#print axioms reduction_correct_sharp
open LonelyNPSharp in
#print axioms reduction_all_delta
open LonelyNPSharp in
#print axioms strict_reduction
open LonelyNPSharp in
#print axioms strict_all_delta
open LonelyNPSharp in
#print axioms NPDataS.main
open LonelyNPSharp in
#print axioms NPDataS.strict_complete
