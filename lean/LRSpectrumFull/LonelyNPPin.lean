import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelyNPRegime

/-!
# The pinned anchor `{1, ..., a-1, 2a}`: value, maximisers and stability

For an integer `a ≥ 4` put `q = 2a + 1` and let `anchor a = {1, ..., a-1} ∪ {2a}` (a set of `a`
speeds).  Writing `dist1` for the distance to the nearest integer, this file proves, over the reals
and without any complexity-class language:

* `anchor_val` : at the times `m ± 2/q` every speed of the anchor is at distance at least `2/q`
  from the integers.
* `pin_ii` (the pinning lemma) : if `0 ≤ ε < 1/((a+1) q)` and every speed of the anchor is at
  distance at least `2/q - ε` at time `t`, then `t` lies within `ε` of `m + 2/q` or of `m - 2/q`
  for some integer `m`.
* `pin_iii` : the case `ε = 0`: the times at which all anchor speeds are at distance at least `2/q`
  are exactly `m ± 2/q`.
* `isML_anchor` : the exact value `IsML (anchor a) (2/(2a+1))` for `a ≥ 4`.  This is derived here
  directly from the pinning lemma; no value from the literature is used.
-/

open Finset

namespace LonelyNPPin

open LonelyNP

/-- The anchor `{1, ..., a-1} ∪ {2a}`. -/
def anchor (a : ℕ) : Finset ℕ := insert (2 * a) (Finset.Icc 1 (a - 1))

lemma mem_anchor {a b : ℕ} : b ∈ anchor a ↔ b = 2 * a ∨ (1 ≤ b ∧ b ≤ a - 1) := by
  unfold anchor; simp [Finset.mem_insert, Finset.mem_Icc]

lemma two_a_mem (a : ℕ) : 2 * a ∈ anchor a := by unfold anchor; simp

lemma dist1_le_abs_sub (x : ℝ) (n : ℤ) : dist1 x ≤ |x - n| := by
  unfold dist1; exact round_le x n

lemma dist1_le_abs (x : ℝ) : dist1 x ≤ |x| := by
  have := dist1_le_abs_sub x 0
  simpa using this

lemma dist1_mul_neg (t b : ℝ) : dist1 (-t * b) = dist1 (t * b) := by
  rw [show -t * b = -(t * b) by ring, dist1_neg]

/-- Value of `dist1` at `2/q`. -/
lemma dist1_two_div (a : ℕ) (ha : 4 ≤ a) : dist1 (2 / (2 * (a : ℝ) + 1)) = 2 / (2 * a + 1) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  rw [dist1_of_abs_le, abs_of_pos (by positivity)]
  rw [abs_of_pos (by positivity), div_le_div_iff₀ hq (by norm_num)]
  linarith

/-- At time `2/q` every anchor speed is at distance at least `2/q`. -/
lemma anchor_val_pos (a : ℕ) (ha : 4 ≤ a) (b : ℕ) (hb : b ∈ anchor a) :
    2 / (2 * (a : ℝ) + 1) ≤ dist1 (2 / (2 * (a : ℝ) + 1) * b) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  rcases mem_anchor.1 hb with rfl | ⟨h1, h2⟩
  · have : 2 / (2 * (a : ℝ) + 1) * ((2 * a : ℕ) : ℝ) = -(2 / (2 * (a : ℝ) + 1)) + (2 : ℤ) := by
      push_cast; field_simp; ring
    rw [this, dist1_add_int, dist1_neg, dist1_two_div a ha]
  · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast h1
    have hb2 : (b : ℝ) ≤ a - 1 := by
      have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast this
      linarith
    rw [le_dist1_iff]
    have hfr : Int.fract (2 / (2 * (a : ℝ) + 1) * b) = 2 / (2 * (a : ℝ) + 1) * b := by
      apply Int.fract_eq_self.2
      constructor
      · positivity
      · rw [div_mul_eq_mul_div, div_lt_one hq]; nlinarith
    rw [hfr]
    constructor
    · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]; nlinarith
    · have e : 1 - 2 / (2 * (a : ℝ) + 1) - 2 / (2 * (a : ℝ) + 1) * b
          = (2 * a - 1 - 2 * b) / (2 * a + 1) := by field_simp; ring
      have : 0 ≤ (2 * (a : ℝ) - 1 - 2 * b) / (2 * a + 1) := div_nonneg (by linarith) hq.le
      linarith

lemma anchor_val (a : ℕ) (ha : 4 ≤ a) (m : ℤ) (b : ℕ) (hb : b ∈ anchor a) :
    (2 / (2 * (a : ℝ) + 1) ≤ dist1 ((m + 2 / (2 * (a : ℝ) + 1)) * b)) ∧
    (2 / (2 * (a : ℝ) + 1) ≤ dist1 ((m - 2 / (2 * (a : ℝ) + 1)) * b)) := by
  constructor
  · have : (m + 2 / (2 * (a : ℝ) + 1)) * b = 2 / (2 * (a : ℝ) + 1) * b + ((m * b : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, dist1_add_int]; exact anchor_val_pos a ha b hb
  · have : (m - 2 / (2 * (a : ℝ) + 1)) * b = -(2 / (2 * (a : ℝ) + 1) * b) + ((m * b : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, dist1_add_int, dist1_neg]; exact anchor_val_pos a ha b hb

/-! ### The core of the pinning lemma: the case `θ' > 0` -/

lemma pin_core (a : ℕ) (ha : 4 ≤ a) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (((a : ℝ) + 1) * (2 * a + 1)))
    (t : ℝ) (s : ℤ) (θ' : ℝ) (hts : t = s / a + θ') (hθ : θ' ≤ 1 / ((a : ℝ) * (a + 1)))
    (hpos : 0 < θ') (hcop : IsCoprime s (a : ℤ))
    (h : ∀ b ∈ anchor a, 2 / (2 * (a : ℝ) + 1) - ε ≤ dist1 (t * b)) :
    ∃ (c : ℤ) (θ : ℝ), |θ| ≤ ε ∧ t = c - 2 / (2 * (a : ℝ) + 1) + θ := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hA : (0 : ℝ) < a := by linarith
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  set δ : ℝ := 2 / (2 * (a : ℝ) + 1) - ε with hδ
  -- δ > 1/(a+1)
  have hδ1 : 1 / ((a : ℝ) + 1) < δ := by
    have e : 2 / (2 * (a : ℝ) + 1) - 1 / ((a : ℝ) + 1) = 1 / (((a : ℝ) + 1) * (2 * a + 1)) := by
      field_simp; ring
    linarith
  have hδpos : 0 < δ := lt_trans (by positivity) hδ1
  have hat : (a : ℝ) * t = s + a * θ' := by rw [hts]; field_simp
  have hθa : (a : ℝ) * θ' ≤ 1 / ((a : ℝ) + 1) := by
    calc (a : ℝ) * θ' ≤ a * (1 / ((a : ℝ) * (a + 1))) := by gcongr
      _ = 1 / ((a : ℝ) + 1) := by field_simp
  -- speed 2a
  have h2a : δ ≤ 2 * a * θ' := by
    have hb := h (2 * a) (two_a_mem a)
    have e : t * ((2 * a : ℕ) : ℝ) = ((2 * s : ℤ) : ℝ) + 2 * a * θ' := by
      push_cast; nlinarith [hat]
    have hz : |2 * (a : ℝ) * θ'| ≤ 1 / 2 := by
      rw [abs_of_pos (by positivity)]
      have : 1 / ((a : ℝ) + 1) ≤ 1 / 5 := by
        apply one_div_le_one_div_of_le (by norm_num); linarith
      nlinarith
    rw [e, dist1_add_int_of_abs_le _ hz, abs_of_pos (by positivity)] at hb
    exact hb
  -- the unit j2
  obtain ⟨u, v, huv⟩ := hcop
  set aZ : ℤ := (a : ℤ) with haZ
  have haZpos : (0 : ℤ) < aZ := by omega
  set j2z : ℤ := (-u) % aZ with hj2z
  have hj2z0 : 0 ≤ j2z := Int.emod_nonneg _ (by omega)
  have hj2za : j2z < aZ := Int.emod_lt_of_pos _ haZpos
  have hdvd : aZ ∣ j2z * s + 1 := by
    have hdef : j2z = -u - aZ * ((-u) / aZ) := by rw [hj2z]; exact Int.emod_def _ _
    refine ⟨v - ((-u) / aZ) * s, ?_⟩
    rw [hdef]; linear_combination (-1 : ℤ) * huv
  have hj2z_ne : j2z ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hdvd
    have : (aZ : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨j2, hj2⟩ : ∃ j2 : ℕ, (j2 : ℤ) = j2z := ⟨j2z.toNat, Int.toNat_of_nonneg hj2z0⟩
  have hj2a : j2 ≤ a - 1 := by omega
  have hj21 : 1 ≤ j2 := by omega
  obtain ⟨c2, hc2⟩ := hdvd
  rw [← hj2] at hc2
  have hc2R : (j2 : ℝ) * s + 1 = a * c2 := by exact_mod_cast hc2
  have hj2R : (j2 : ℝ) ≤ a - 1 := by
    have : j2 + 1 ≤ a := by omega
    have : (j2 : ℝ) + 1 ≤ a := by exact_mod_cast this
    linarith
  have hj2R1 : (1 : ℝ) ≤ j2 := by exact_mod_cast hj21
  have hmem : j2 ∈ anchor a := mem_anchor.2 (Or.inr ⟨hj21, hj2a⟩)
  -- speed j2
  have hspeed : δ ≤ 1 / (a : ℝ) - j2 * θ' := by
    have hb := h j2 hmem
    have e : t * (j2 : ℝ) = (c2 : ℝ) + (-(1 / (a : ℝ)) + j2 * θ') := by
      rw [hts]
      have : (j2 : ℝ) * s = a * c2 - 1 := by linarith
      field_simp
      nlinarith [this]
    have hjθ : (j2 : ℝ) * θ' ≤ (a - 1) * (1 / ((a : ℝ) * (a + 1))) := by
      apply mul_le_mul hj2R hθ hpos.le (by linarith)
    have hlt : (a - 1 : ℝ) * (1 / ((a : ℝ) * (a + 1))) < 1 / a := by
      rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hA]
      nlinarith
    have hz : |-(1 / (a : ℝ)) + j2 * θ'| ≤ 1 / 2 := by
      rw [abs_le]
      have h4 : 1 / (a : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ha'
      have : 0 ≤ (j2 : ℝ) * θ' := by positivity
      constructor <;> linarith
    rw [e, dist1_add_int_of_abs_le _ hz, abs_of_neg (by linarith)] at hb
    linarith
  -- j2 = 1
  have hj2one : j2 = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ j2 := by
      have : 2 ≤ j2 := by omega
      exact_mod_cast this
    have h3 : 2 * θ' ≤ j2 * θ' := by nlinarith
    -- δ ≤ 1/a - 2θ',  δ ≤ 2 a θ'
    have h4 : δ * (a + 1) ≤ 1 := by
      have : δ ≤ 1 / (a : ℝ) - 2 * θ' := by linarith
      have h5 : δ / a ≤ 2 * θ' := by
        rw [div_le_iff₀ hA]; nlinarith
      have h6 : δ + δ / a ≤ 1 / a := by linarith
      have : δ * ((a : ℝ) + 1) = a * (δ + δ / a) := by field_simp
      rw [this]
      calc (a : ℝ) * (δ + δ / a) ≤ a * (1 / a) := by gcongr
        _ = 1 := by field_simp
    have : 1 < δ * ((a : ℝ) + 1) := by
      have := hδ1
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    linarith
  subst hj2one
  have hc : (s : ℝ) + 1 = a * c2 := by simpa using hc2R
  refine ⟨c2, θ' - 1 / ((a : ℝ) * (2 * a + 1)), ?_, ?_⟩
  · have e1 : 1 / (a : ℝ) - 2 / (2 * (a : ℝ) + 1) = 1 / ((a : ℝ) * (2 * a + 1)) := by
      field_simp; ring
    have hup : θ' ≤ 1 / ((a : ℝ) * (2 * a + 1)) + ε := by
      have : (((1 : ℕ) : ℝ)) = 1 := by norm_num
      simp only [this, one_mul] at hspeed
      linarith
    have hlo : 1 / ((a : ℝ) * (2 * a + 1)) - ε / (2 * a) ≤ θ' := by
      have e2 : δ / (2 * a) = 1 / ((a : ℝ) * (2 * a + 1)) - ε / (2 * a) := by
        rw [hδ]; field_simp
      rw [← e2, div_le_iff₀ (by positivity)]; linarith
    rw [abs_le]
    have hεa : ε / (2 * a) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    constructor <;> linarith
  · rw [hts]
    have : (s : ℝ) / a = c2 - 1 / a := by field_simp; linarith
    rw [this]
    have e1 : 1 / (a : ℝ) - 2 / (2 * (a : ℝ) + 1) = 1 / ((a : ℝ) * (2 * a + 1)) := by
      field_simp; ring
    rw [← e1]; ring

/-! ### The pinning lemma -/

/-- **Pinning lemma.** For `a ≥ 4`, `0 ≤ ε < 1/((a+1)(2a+1))`: if every anchor speed is at distance
at least `2/q - ε` at time `t` (`q = 2a+1`) then `t` is within `ε` of `m + 2/q` or of `m - 2/q`. -/
theorem pin_ii (a : ℕ) (ha : 4 ≤ a) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (((a : ℝ) + 1) * (2 * a + 1))) (t : ℝ)
    (h : ∀ b ∈ anchor a, 2 / (2 * (a : ℝ) + 1) - ε ≤ dist1 (t * b)) :
    ∃ (m : ℤ) (θ : ℝ), |θ| ≤ ε ∧
      (t = m + 2 / (2 * (a : ℝ) + 1) + θ ∨ t = m - 2 / (2 * (a : ℝ) + 1) + θ) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hA : (0 : ℝ) < a := by linarith
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  set δ : ℝ := 2 / (2 * (a : ℝ) + 1) - ε with hδ
  have hδ1 : 1 / ((a : ℝ) + 1) < δ := by
    have e : 2 / (2 * (a : ℝ) + 1) - 1 / ((a : ℝ) + 1) = 1 / (((a : ℝ) + 1) * (2 * a + 1)) := by
      field_simp; ring
    linarith
  have hδpos : 0 < δ := lt_trans (by positivity) hδ1
  -- Dirichlet
  obtain ⟨s, k, hk0, hka, hk⟩ := Real.exists_int_int_abs_mul_sub_le t (n := a) (by omega)
  have hk_eq : k = a := by
    by_contra hne
    have hk' : k ≤ (a : ℤ) - 1 := by omega
    obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
    have hkn : kn ∈ anchor a := mem_anchor.2 (Or.inr ⟨by omega, by omega⟩)
    have := h kn hkn
    have h2 := dist1_le_abs_sub (t * kn) s
    have h3 : |t * (kn : ℝ) - s| ≤ 1 / ((a : ℝ) + 1) := by
      have : (((kn : ℤ)) : ℝ) = (kn : ℝ) := by simp
      rw [mul_comm, ← this]; exact hk
    linarith
  subst hk_eq
  simp only [Int.cast_natCast] at hk
  set θ' : ℝ := t - s / a with hθ'
  have hts : t = s / a + θ' := by rw [hθ']; ring
  have hθ'b : |θ'| ≤ 1 / ((a : ℝ) * (a + 1)) := by
    have : |(a : ℝ) * θ'| ≤ 1 / ((a : ℝ) + 1) := by
      have e : (a : ℝ) * θ' = a * t - s := by rw [hθ']; field_simp
      rw [e]; exact hk
    rw [abs_mul, abs_of_pos hA] at this
    rw [show 1 / ((a : ℝ) * (a + 1)) = (1 / ((a : ℝ) + 1)) / a by field_simp]
    rw [le_div_iff₀ hA]; linarith
  -- coprimality
  have hcop : IsCoprime s (a : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    set d := Int.gcd s (a : ℤ) with hd
    have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_right _ (by omega)
    have hd2 : 2 ≤ d := by omega
    obtain ⟨a', ha'e⟩ : d ∣ a := by
      have := Int.gcd_dvd_right (a := s) (b := (a : ℤ))
      exact_mod_cast this
    obtain ⟨s', hs'⟩ : (d : ℤ) ∣ s := Int.gcd_dvd_left s (a : ℤ)
    have ha'pos : 0 < a' := by
      rcases Nat.eq_zero_or_pos a' with h0 | h0
      · subst h0; omega
      · exact h0
    have ha'le : a' ≤ a - 1 := by
      have : 2 * a' ≤ a := by rw [ha'e]; nlinarith
      omega
    have hmem : a' ∈ anchor a := mem_anchor.2 (Or.inr ⟨ha'pos, ha'le⟩)
    have hb := h a' hmem
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have haR : (a : ℝ) = d * a' := by exact_mod_cast ha'e
    have hsR : (s : ℝ) = d * s' := by exact_mod_cast hs'
    have e : t * (a' : ℝ) = (s' : ℝ) + a' * θ' := by
      rw [hts, hsR, haR]
      have : (d : ℝ) ≠ 0 := by positivity
      have : (a' : ℝ) ≠ 0 := by positivity
      field_simp
    have hbd : (a' : ℝ) * |θ'| ≤ 1 / (2 * ((a : ℝ) + 1)) := by
      have h1 : (a' : ℝ) * |θ'| ≤ a' * (1 / ((a : ℝ) * (a + 1))) := by gcongr
      have h2 : (a' : ℝ) * (1 / ((a : ℝ) * (a + 1))) = 1 / (d * ((a : ℝ) + 1)) := by
        rw [haR]
        have : (d : ℝ) ≠ 0 := by positivity
        have : (a' : ℝ) ≠ 0 := by positivity
        field_simp
      have h3 : 1 / ((d : ℝ) * ((a : ℝ) + 1)) ≤ 1 / (2 * ((a : ℝ) + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
    have h4 : dist1 (t * a') ≤ a' * |θ'| := by
      have := dist1_le_abs_sub (t * a') s'
      have e2 : t * (a' : ℝ) - s' = a' * θ' := by rw [e]; ring
      rw [e2, abs_mul, abs_of_pos (by exact_mod_cast ha'pos)] at this
      exact this
    have hlt : 1 / (2 * ((a : ℝ) + 1)) < 1 / ((a : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity); linarith
    linarith
  -- sign of θ'
  have hneg : ∀ (t : ℝ) (s : ℤ) (θ' : ℝ), t = s / a + θ' → θ' < 0 →
      (|θ'| ≤ 1 / ((a : ℝ) * (a + 1))) → IsCoprime s (a : ℤ) →
      (∀ b ∈ anchor a, δ ≤ dist1 (t * b)) →
      ∃ (m : ℤ) (θ : ℝ), |θ| ≤ ε ∧ t = m + 2 / (2 * (a : ℝ) + 1) + θ := by
    intro t s θ' hts hlt hb hcop h
    obtain ⟨c, θ, hθ, e⟩ := pin_core a ha ε hε0 hε (-t) (-s) (-θ')
      (by rw [hts]; push_cast; ring) (by rw [abs_of_neg hlt] at hb; exact hb) (by linarith)
      (by simpa using hcop.neg_left)
      (by intro b hb; have := h b hb; rw [dist1_mul_neg]; exact this)
    refine ⟨-c, -θ, by rwa [abs_neg], ?_⟩
    push_cast; linarith
  rcases lt_trichotomy θ' 0 with hlt | heq | hgt
  · obtain ⟨m, θ, hθ, e⟩ := hneg t s θ' hts hlt hθ'b hcop h
    exact ⟨m, θ, hθ, Or.inl e⟩
  · exfalso
    have hb := h (2 * a) (two_a_mem a)
    have e : t * ((2 * a : ℕ) : ℝ) = ((2 * s : ℤ) : ℝ) := by
      rw [hts, heq]; push_cast; field_simp; ring
    rw [e] at hb
    have : dist1 (((2 * s : ℤ) : ℝ)) = 0 := by
      have := dist1_add_int (0 : ℝ) (2 * s)
      simpa [dist1] using this
    linarith
  · obtain ⟨c, θ, hθ, e⟩ := pin_core a ha ε hε0 hε t s θ' hts (le_trans (le_abs_self _) hθ'b) hgt hcop h
    exact ⟨c, θ, hθ, Or.inr (by linarith)⟩

/-- Pinning lemma, `ε = 0`: the maximisers of the anchor profile are exactly `m ± 2/q`. -/
theorem pin_iii (a : ℕ) (ha : 4 ≤ a) (t : ℝ)
    (h : ∀ b ∈ anchor a, 2 / (2 * (a : ℝ) + 1) ≤ dist1 (t * b)) :
    ∃ m : ℤ, t = m + 2 / (2 * (a : ℝ) + 1) ∨ t = m - 2 / (2 * (a : ℝ) + 1) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨m, θ, hθ, e⟩ := pin_ii a ha 0 le_rfl (by positivity) t (by simpa using h)
  have : θ = 0 := by simpa using hθ
  subst this
  exact ⟨m, by simpa using e⟩

/-- The exact value of the anchor. -/
theorem isML_anchor (a : ℕ) (ha : 4 ≤ a) : IsML (anchor a) (2 / (2 * (a : ℝ) + 1)) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  refine ⟨⟨2 / (2 * (a : ℝ) + 1), fun v hv => anchor_val_pos a ha v hv⟩, ?_⟩
  intro δ hδ ⟨t, ht⟩
  obtain ⟨m, hm⟩ := pin_iii a ha t (fun b hb => le_trans hδ.le (ht b hb))
  have hb := ht (2 * a) (two_a_mem a)
  have key : ∀ x : ℝ, x = m + 2 / (2 * (a : ℝ) + 1) ∨ x = m - 2 / (2 * (a : ℝ) + 1) →
      dist1 (x * ((2 * a : ℕ) : ℝ)) = 2 / (2 * (a : ℝ) + 1) := by
    intro x hx
    rcases hx with rfl | rfl
    · have : (m + 2 / (2 * (a : ℝ) + 1)) * ((2 * a : ℕ) : ℝ)
          = -(2 / (2 * (a : ℝ) + 1)) + ((2 * m * a + 2 : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [this, dist1_add_int, dist1_neg, dist1_two_div a ha]
    · have : (m - 2 / (2 * (a : ℝ) + 1)) * ((2 * a : ℕ) : ℝ)
          = 2 / (2 * (a : ℝ) + 1) + ((2 * m * a - 2 : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [this, dist1_add_int, dist1_two_div a ha]
  rw [key t hm] at hb
  linarith

/-! ### The criterion for pinned instances -/

/-- Distance of the integer `x` to the nearest multiple of `N`. -/
def cdist (x : ℤ) (N : ℕ) : ℤ := min (x % (N : ℤ)) ((N : ℤ) - x % (N : ℤ))

lemma cdist_nonneg (x : ℤ) (N : ℕ) (hN : 0 < N) : 0 ≤ cdist x N := by
  unfold cdist
  have h1 := Int.emod_nonneg x (show (N : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < N by omega)
  omega

lemma dist1_intdiv (x : ℤ) (N : ℕ) (hN : 0 < N) :
    dist1 ((x : ℝ) / N) = (cdist x N : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [dist1_eq_min, Int.fract_div_intCast_eq_div_intCast_mod]
  have h1 : 1 - ((x % (N : ℤ) : ℤ) : ℝ) / N = ((N : ℝ) - ((x % (N : ℤ) : ℤ) : ℝ)) / N := by
    field_simp
  rw [h1, min_div_div_right hN'.le]
  unfold cdist
  push_cast
  rfl

/-- For `0 < N`, `cdist x N < B` iff some multiple of `N` is within `B` of `x`. -/
lemma cdist_lt_iff (x : ℤ) (N : ℕ) (hN : 0 < N) (B : ℤ) :
    cdist x N < B ↔ ∃ k : ℤ, |x - N * k| < B := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hdef : x % (N : ℤ) = x - N * (x / N) := Int.emod_def x N
  have h1 := Int.emod_nonneg x hN0
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < N by omega)
  constructor
  · intro h
    unfold cdist at h
    rcases min_lt_iff.mp h with h | h
    · refine ⟨x / N, ?_⟩
      rw [← hdef, abs_of_nonneg h1]; exact h
    · refine ⟨x / N + 1, ?_⟩
      have : x - N * (x / N + 1) = x % (N : ℤ) - N := by rw [hdef]; ring
      rw [this, abs_of_nonpos (by linarith)]; linarith
  · rintro ⟨k, hk⟩
    unfold cdist
    have e : x - N * k = x % (N : ℤ) + N * (x / N - k) := by rw [hdef]; ring
    rw [e] at hk
    rcases le_or_gt 0 (x / N - k) with hj | hj
    · have : 0 ≤ (N : ℤ) * (x / N - k) := mul_nonneg (by omega) hj
      rw [abs_of_nonneg (by linarith)] at hk
      exact min_lt_iff.mpr (Or.inl (by linarith))
    · have : (N : ℤ) * (x / N - k) ≤ -N := by nlinarith
      rw [abs_of_nonpos (by linarith)] at hk
      exact min_lt_iff.mpr (Or.inr (by linarith))

lemma two_le_cdist_of_mod (x : ℕ) (q : ℕ) (hq : 0 < q) (h0 : x % q ≠ 0) (h1 : x % q ≠ 1)
    (h2 : x % q ≠ q - 1) :
    (2 : ℤ) ≤ cdist (x : ℤ) q := by
  unfold cdist
  rw [← Int.natCast_mod]
  have hlt : x % q < q := Nat.mod_lt _ hq
  generalize x % q = r at *
  omega

/-- **Criterion for pinned instances.**  `V` consists of the dilated anchor and padding `L • (anchor ∪ P)`
together with extra speeds `W`.  Then `V` is `2/q`-lonely iff some integer `m` has
`2L ≤ cdist (w (2 + q m)) (q L)` for all `w ∈ W`. -/
theorem pinned_criterion (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (P W V : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (hV : ∀ v, v ∈ V ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ W) :
    Lonely V (2 / (2 * (a : ℝ) + 1)) ↔
      ∃ m : ℤ, ∀ w ∈ W, (2 * L : ℤ) ≤ cdist (w * (2 + (2 * a + 1 : ℕ) * m)) ((2 * a + 1) * L) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hqL : 0 < (2 * a + 1) * L := Nat.mul_pos (by omega) hL
  have hqLR : (0 : ℝ) < (((2 * a + 1) * L : ℕ) : ℝ) := by exact_mod_cast hqL
  -- value of dist1 at a W-speed for the time (2 + q m)/(q L)
  have hW : ∀ (m : ℤ) (w : ℕ), dist1 ((2 + ((2 * a + 1 : ℕ) : ℝ) * m) / (((2 * a + 1 : ℕ) : ℝ) * L) * w)
      = (cdist (w * (2 + (2 * a + 1 : ℕ) * m)) ((2 * a + 1) * L) : ℝ) / (((2 * a + 1) * L : ℕ) : ℝ) := by
    intro m w
    have : (2 + ((2 * a + 1 : ℕ) : ℝ) * m) / (((2 * a + 1 : ℕ) : ℝ) * L) * w
        = ((w * (2 + (2 * a + 1 : ℕ) * m) : ℤ) : ℝ) / (((2 * a + 1) * L : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]; exact dist1_intdiv _ _ hqL
  constructor
  · rintro ⟨t, ht⟩
    -- reduce to the sign +
    obtain ⟨t', ht', m, hm⟩ : ∃ t' : ℝ, (∀ v ∈ V, 2 / (2 * (a : ℝ) + 1) ≤ dist1 (t' * v)) ∧
        ∃ m : ℤ, t' * L = m + 2 / (2 * (a : ℝ) + 1) := by
      have hanc : ∀ b ∈ anchor a, 2 / (2 * (a : ℝ) + 1) ≤ dist1 ((t * L) * b) := by
        intro b hb
        have := ht (L * b) ((hV _).2 (Or.inl ⟨b, Finset.mem_union_left _ hb, rfl⟩))
        rw [show t * ((L * b : ℕ) : ℝ) = (t * L) * b by push_cast; ring] at this
        exact this
      obtain ⟨m, hm | hm⟩ := pin_iii a ha (t * L) hanc
      · exact ⟨t, ht, m, hm⟩
      · refine ⟨-t, fun v hv => ?_, -m, ?_⟩
        · rw [dist1_mul_neg]; exact ht v hv
        · push_cast; linarith
    refine ⟨m, fun w hw => ?_⟩
    have htt : t' = (2 + ((2 * a + 1 : ℕ) : ℝ) * m) / (((2 * a + 1 : ℕ) : ℝ) * L) := by
      rw [eq_div_iff (by positivity)]
      push_cast
      field_simp at hm ⊢
      nlinarith [hm]
    have := ht' w ((hV _).2 (Or.inr hw))
    rw [htt, hW] at this
    rw [le_div_iff₀ hqLR] at this
    have e : (2 / (2 * (a : ℝ) + 1)) * (((2 * a + 1) * L : ℕ) : ℝ) = 2 * L := by
      push_cast; field_simp
    rw [e] at this
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨(2 + ((2 * a + 1 : ℕ) : ℝ) * m) / (((2 * a + 1 : ℕ) : ℝ) * L), fun v hv => ?_⟩
    rcases (hV v).1 hv with ⟨b, hb, rfl⟩ | hw
    · have e : (2 + ((2 * a + 1 : ℕ) : ℝ) * m) / (((2 * a + 1 : ℕ) : ℝ) * L) * ((L * b : ℕ) : ℝ)
          = (m + 2 / (2 * (a : ℝ) + 1)) * b := by
        push_cast; field_simp; ring
      rw [e]
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (anchor_val a ha m b hb).1
      · obtain ⟨h0, h1, h2⟩ := hP b hb
        have hc := two_le_cdist_of_mod (2 * b) (2 * a + 1) (by omega) h0 h1 (by omega)
        have e2 : (m + 2 / (2 * (a : ℝ) + 1)) * b = (((2 * b : ℕ) : ℝ) / ((2 * a + 1 : ℕ) : ℝ))
            + ((m * b : ℤ) : ℝ) := by
          push_cast; field_simp; ring
        rw [e2, dist1_add_int]
        have := dist1_intdiv ((2 * b : ℕ) : ℤ) (2 * a + 1) (by omega)
        push_cast at this ⊢
        rw [this, div_le_div_iff_of_pos_right (by positivity)]
        push_cast at hc
        exact_mod_cast hc
    · have := hm _ hw
      rw [hW, le_div_iff₀ hqLR]
      have e : (2 / (2 * (a : ℝ) + 1)) * (((2 * a + 1) * L : ℕ) : ℝ) = 2 * L := by
        push_cast; field_simp
      rw [e]
      exact_mod_cast this

/-- If the criterion holds, then `2/q` is the exact value of `V`. -/
theorem pinned_isML (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (P W V : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (hV : ∀ v, v ∈ V ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ W)
    (hm : ∃ m : ℤ, ∀ w ∈ W, (2 * L : ℤ) ≤ cdist (w * (2 + (2 * a + 1 : ℕ) * m)) ((2 * a + 1) * L)) :
    IsML V (2 / (2 * (a : ℝ) + 1)) := by
  refine ⟨(pinned_criterion a L ha hL P W V hP hV).2 hm, ?_⟩
  intro δ hδ ⟨t, ht⟩
  apply (isML_anchor a ha).2 δ hδ
  refine ⟨t * L, fun b hb => ?_⟩
  have := ht (L * b) ((hV _).2 (Or.inl ⟨b, Finset.mem_union_left _ hb, rfl⟩))
  rwa [show t * ((L * b : ℕ) : ℝ) = (t * L) * b by push_cast; ring] at this

/-! ### Kill sets: a speed rules out few residue classes -/

lemma ceil_diff (A B r M : ℤ) (hM : 0 < M) :
    (⌈((A : ℚ) - r) / (M : ℚ)⌉ - ⌈((B : ℚ) - r) / (M : ℚ)⌉) * M < A - B + M := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have h1 := Int.ceil_lt_add_one (((A : ℚ) - r) / (M : ℚ))
  have h2 := Int.le_ceil (((B : ℚ) - r) / (M : ℚ))
  have h3 : ((⌈((A : ℚ) - r) / (M : ℚ)⌉ - ⌈((B : ℚ) - r) / (M : ℚ)⌉ : ℤ) : ℚ) * M < A - B + M := by
    push_cast
    have e : ((A : ℚ) - r) / (M : ℚ) - ((B : ℚ) - r) / (M : ℚ) = ((A : ℚ) - B) / M := by
      field_simp; ring
    have h4 : (⌈((A : ℚ) - r) / (M : ℚ)⌉ : ℚ) - ⌈((B : ℚ) - r) / (M : ℚ)⌉ < ((A : ℚ) - B) / M + 1 := by
      linarith
    have h5 := mul_lt_mul_of_pos_right h4 hMq
    have e2 : (((A : ℚ) - B) / M + 1) * M = A - B + M := by field_simp
    linarith
  exact_mod_cast h3

/-- The number of integers in `(-2L, 2L)` in one residue class modulo `M` is at most `⌈4L/M⌉`. -/
lemma card_window (L : ℕ) (M : ℕ) (hM : 0 < M) (r : ℤ) :
    (((Finset.Ico (-2 * (L : ℤ) + 1) (2 * L)).filter (fun x => x ≡ r [ZMOD (M : ℤ)])).card)
      ≤ (4 * L + M - 1) / M := by
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have h := Int.Ico_filter_modEq_card (-2 * (L : ℤ) + 1) (2 * L) hM' r
  have hc := ceil_diff (2 * L) (-2 * L + 1) r M hM'
  rw [Nat.le_div_iff_mul_le hM]
  generalize (((Finset.Ico (-2 * (L : ℤ) + 1) (2 * L)).filter (fun x => x ≡ r [ZMOD (M : ℤ)])).card) = n at h ⊢
  generalize (⌈(((2 * (L : ℤ) : ℤ) : ℚ) - r) / (((M : ℤ)) : ℚ)⌉ -
    ⌈(((-2 * (L : ℤ) + 1 : ℤ) : ℚ) - r) / (((M : ℤ)) : ℚ)⌉) = D at h hc
  have h6 : (n : ℤ) * M ≤ 4 * L + M - 1 := by
    rw [h]
    rcases le_total D 0 with hD | hD
    · rw [max_eq_right hD]; nlinarith
    · rw [max_eq_left hD]; omega
  have : ((n * M : ℕ) : ℤ) ≤ ((4 * L + M - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; exact h6
  exact_mod_cast this

/-- Core of the kill-set lemma, with `w = d w'` and `L = d L'`, `gcd (w', L') = 1`. -/
lemma kill_core (q d w' L' : ℕ) (hq : 0 < q) (hd : 0 < d) (hL' : 0 < L') (hcop : Nat.Coprime w' L') :
    ∃ C : Finset ℤ, C.card ≤ (4 * (d * L') + q * d - 1) / (q * d) ∧
      ∀ m : ℤ, cdist ((d * w' : ℕ) * (2 + (q : ℤ) * m)) (q * (d * L')) < 2 * ((d * L' : ℕ) : ℤ) ↔
        ∃ c ∈ C, m ≡ c [ZMOD (L' : ℤ)] := by
  obtain ⟨ub, vb, hbez⟩ : IsCoprime (w' : ℤ) (L' : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  -- ub * w' + vb * L' = 1
  have hM : 0 < q * d := Nat.mul_pos hq hd
  have hMz : ((q * d : ℕ) : ℤ) = (q : ℤ) * d := by push_cast; ring
  set Lz : ℤ := ((d * L' : ℕ) : ℤ) with hLz
  have hLz' : Lz = (d : ℤ) * L' := by rw [hLz]; push_cast; ring
  set wz : ℤ := ((d * w' : ℕ) : ℤ) with hwz
  have hwz' : wz = (d : ℤ) * w' := by rw [hwz]; push_cast; ring
  set S := (Finset.Ico (-2 * Lz + 1) (2 * Lz)).filter (fun x => x ≡ 2 * wz [ZMOD ((q * d : ℕ) : ℤ)]) with hS
  refine ⟨S.image (fun v => ub * ((v - 2 * wz) / ((q * d : ℕ) : ℤ))), ?_, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    have := card_window (d * L') (q * d) hM (2 * wz)
    simpa [hS, hLz] using this
  · intro m
    rw [cdist_lt_iff _ _ (by positivity)]
    constructor
    · rintro ⟨k, hk⟩
      set v : ℤ := wz * (2 + (q : ℤ) * m) - ((q * (d * L') : ℕ) : ℤ) * k with hv
      have hqL : ((q * (d * L') : ℕ) : ℤ) = (q : ℤ) * Lz := by rw [hLz']; push_cast; ring
      have hvj : v - 2 * wz = ((q * d : ℕ) : ℤ) * (w' * m - L' * k) := by
        rw [hv, hqL, hMz, hLz', hwz']; ring
      have hvmem : v ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Ico]
        rw [abs_lt] at hk
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have : -2 * Lz < v := by
            have : wz * (2 + (q : ℤ) * m) - ((q * (d * L') : ℕ) : ℤ) * k = v := hv.symm
            linarith [hk.1]
          linarith
        · have : v < 2 * Lz := by linarith [hk.2]
          linarith
        · rw [Int.modEq_iff_dvd]
          exact ⟨-(w' * m - L' * k), by linarith⟩
      refine ⟨ub * (w' * m - L' * k), Finset.mem_image.2 ⟨v, hvmem, ?_⟩, ?_⟩
      · rw [hvj, mul_comm ((q * d : ℕ) : ℤ), Int.mul_ediv_cancel _ (by exact_mod_cast hM.ne')]
      · rw [Int.modEq_iff_dvd]
        exact ⟨-(vb * m + ub * k), by linear_combination m * hbez⟩
    · rintro ⟨c, hc, hmc⟩
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.1 hc
      rw [hS, Finset.mem_filter, Finset.mem_Ico, Int.modEq_iff_dvd] at hvS
      obtain ⟨⟨hv1, hv2⟩, j', hj'⟩ := hvS
      -- 2 wz - v = M * j'   so v = 2wz + M * (-j')
      set j : ℤ := -j' with hj
      have hvj : v = 2 * wz + ((q * d : ℕ) : ℤ) * j := by rw [hj]; linarith
      have hjdiv : (v - 2 * wz) / ((q * d : ℕ) : ℤ) = j := by
        rw [hvj]; simp only [add_sub_cancel_left]
        exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')
      rw [hjdiv] at hmc
      obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.1 hmc
      have hm : m = ub * j - L' * z := by linarith
      refine ⟨-vb * j - w' * z, ?_⟩
      have e : wz * (2 + (q : ℤ) * m) - ((q * (d * L') : ℕ) : ℤ) * (-vb * j - w' * z) = v := by
        rw [hvj, hm, hwz', hMz]
        push_cast
        linear_combination ((q : ℤ) * d * j) * hbez
      rw [e, abs_lt]
      constructor <;> linarith

/-- **Kill sets (D110, W2), over `ℤ`.**  For a speed `w`, the set of `m` with
`cdist (w (2 + q m)) (q L) < 2L` is a union of at most `⌈4L/(q d)⌉` residue classes modulo
`L/d`, where `d = gcd (w, L)`. -/
theorem kill_classes (q L w : ℕ) (hq : 0 < q) (hL : 0 < L) :
    ∃ C : Finset ℤ, C.card ≤ (4 * L + q * Nat.gcd w L - 1) / (q * Nat.gcd w L) ∧
      ∀ m : ℤ, cdist ((w : ℤ) * (2 + (q : ℤ) * m)) (q * L) < 2 * (L : ℤ) ↔
        ∃ c ∈ C, m ≡ c [ZMOD ((L / Nat.gcd w L : ℕ) : ℤ)] := by
  obtain ⟨w', L', hcop, hw, hLe⟩ := Nat.exists_coprime w L
  set d := Nat.gcd w L with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hL
  have hw2 : w = d * w' := by rw [hw]; ring
  have hL2 : L = d * L' := by rw [hLe]; ring
  have hLd : L / d = L' := by rw [hL2]; exact Nat.mul_div_cancel_left _ hdpos
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · rw [h] at hL2; omega
    · exact h
  obtain ⟨C, hC1, hC2⟩ := kill_core q d w' L' hq hdpos hL'pos hcop
  refine ⟨C, ?_, ?_⟩
  · rw [hL2]; exact hC1
  · intro m
    rw [hLd]
    have := hC2 m
    rw [← hw2, ← hL2] at this
    exact this

/-- When `4L ≤ q d`, a speed kills at most one class. -/
theorem kill_classes_one (q L w : ℕ) (hq : 0 < q) (hL : 0 < L)
    (h : 4 * L ≤ q * Nat.gcd w L) :
    ∃ C : Finset ℤ, C.card ≤ 1 ∧
      ∀ m : ℤ, cdist ((w : ℤ) * (2 + (q : ℤ) * m)) (q * L) < 2 * (L : ℤ) ↔
        ∃ c ∈ C, m ≡ c [ZMOD ((L / Nat.gcd w L : ℕ) : ℤ)] := by
  obtain ⟨C, h1, h2⟩ := kill_classes q L w hq hL
  refine ⟨C, le_trans h1 ?_, h2⟩
  have hdpos : 0 < Nat.gcd w L := Nat.gcd_pos_of_pos_right _ hL
  have hM : 0 < q * Nat.gcd w L := Nat.mul_pos hq hdpos
  rw [Nat.div_le_iff_le_mul_add_pred hM]
  omega

/-! ### One speed, one class: the gadget -/

/-- Data of a gadget speed `c` for the class `x ≡ ρ (mod Q)` over the modulus `q`:
`0 < c < q Q`, `2c ≡ g (mod q)` with `g = gcd (ρ, Q)`, and `c ≡ u (mod Q)` for a unit `u`
with `u ρ ≡ g (mod Q)`. -/
def GadgetSpec (q Q : ℕ) (ρ : ℤ) (c : ℕ) : Prop :=
  0 < c ∧ c < q * Q ∧ (2 * (c : ℤ) ≡ (Int.gcd ρ Q : ℤ) [ZMOD (q : ℤ)]) ∧
    ∃ u : ℤ, IsCoprime u (Q : ℤ) ∧ u * ρ ≡ (Int.gcd ρ Q : ℤ) [ZMOD (Q : ℤ)] ∧
      (c : ℤ) ≡ u [ZMOD (Q : ℤ)]

lemma gcd_le_Q (ρ : ℤ) (Q : ℕ) (hQ : 0 < Q) : (Int.gcd ρ Q : ℤ) ≤ Q := by
  have : Int.gcd ρ Q ≤ Q := by
    unfold Int.gcd
    exact Nat.gcd_le_right _ (by simpa using hQ)
  exact_mod_cast this

lemma gadget_modq (q Q c : ℕ) (ρ s : ℤ) (hc : GadgetSpec q Q ρ c) (hs : s ≡ 2 [ZMOD (q : ℤ)]) :
    (c : ℤ) * s ≡ (Int.gcd ρ Q : ℤ) [ZMOD (q : ℤ)] := by
  obtain ⟨-, -, h2, -⟩ := hc
  have : (c : ℤ) * s ≡ c * 2 [ZMOD (q : ℤ)] := Int.ModEq.mul_left _ hs
  exact this.trans (by rw [mul_comm]; exact h2)

lemma gadget_modQ (q Q c : ℕ) (ρ s : ℤ) (hc : GadgetSpec q Q ρ c) (hcop : Nat.Coprime q Q)
    (hs : s ≡ 2 [ZMOD (q : ℤ)]) (hρ : s ≡ ρ [ZMOD (Q : ℤ)]) :
    (c : ℤ) * s ≡ (Int.gcd ρ Q : ℤ) [ZMOD ((q * Q : ℕ) : ℤ)] := by
  have h1 := gadget_modq q Q c ρ s hc hs
  obtain ⟨-, -, -, u, -, hu, hcu⟩ := hc
  have h2 : (c : ℤ) * s ≡ (Int.gcd ρ Q : ℤ) [ZMOD (Q : ℤ)] := by
    have : (c : ℤ) * s ≡ u * ρ [ZMOD (Q : ℤ)] := Int.ModEq.mul hcu hρ
    exact this.trans hu
  have := (Int.modEq_and_modEq_iff_modEq_mul (a := (c : ℤ) * s) (b := (Int.gcd ρ Q : ℤ))
    (m := (q : ℤ)) (n := (Q : ℤ)) (by simpa using hcop)).1 ⟨h1, h2⟩
  simpa using this

/-- `cdist < 2Q` for the gadget product exactly when `s ≡ ρ (mod Q)`, for `s ≡ 2 (mod q)`. -/
theorem gadget_kill_iff (q Q c : ℕ) (ρ s : ℤ) (hc : GadgetSpec q Q ρ c) (hcop : Nat.Coprime q Q)
    (hQ : 1 ≤ Q) (h3 : 3 * Q ≤ q) (hs : s ≡ 2 [ZMOD (q : ℤ)]) :
    cdist ((c : ℤ) * s) (q * Q) < 2 * (Q : ℤ) ↔ s ≡ ρ [ZMOD (Q : ℤ)] := by
  have hqQ : 0 < q * Q := Nat.mul_pos (by omega) hQ
  have hg := gcd_le_Q ρ Q hQ
  have hg0 : (0 : ℤ) ≤ (Int.gcd ρ Q : ℤ) := by positivity
  rw [cdist_lt_iff _ _ hqQ]
  constructor
  · rintro ⟨k, hk⟩
    have hmq := gadget_modq q Q c ρ s hc hs
    -- z ≡ g mod q
    obtain ⟨j', hj'⟩ : ((q : ℤ)) ∣ ((c : ℤ) * s - ((q * Q : ℕ) : ℤ) * k) - (Int.gcd ρ Q : ℤ) := by
      have h1 : ((q : ℤ)) ∣ (Int.gcd ρ Q : ℤ) - (c : ℤ) * s := Int.modEq_iff_dvd.1 hmq
      have h2 : (q : ℤ) ∣ ((q * Q : ℕ) : ℤ) * k := ⟨Q * k, by push_cast; ring⟩
      have := dvd_sub (dvd_neg.2 h1) h2
      have e : ((c : ℤ) * s - ((q * Q : ℕ) : ℤ) * k) - (Int.gcd ρ Q : ℤ)
          = -((Int.gcd ρ Q : ℤ) - (c : ℤ) * s) - ((q * Q : ℕ) : ℤ) * k := by ring
      rw [e]; exact this
    rw [abs_lt] at hk
    have hq3 : (3 : ℤ) * Q ≤ q := by exact_mod_cast h3
    rcases lt_trichotomy j' 0 with hj | hj | hj
    · exfalso
      have : (q : ℤ) * j' ≤ -q := by nlinarith
      linarith [hk.1]
    · subst hj
      -- c s ≡ g mod Q
      have hcsg : (c : ℤ) * s ≡ (Int.gcd ρ Q : ℤ) [ZMOD (Q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-(q * k), ?_⟩
        push_cast at hj' ⊢
        linarith
      obtain ⟨-, -, -, u, hucop, hu, hcu⟩ := hc
      have h4 : u * s ≡ u * ρ [ZMOD (Q : ℤ)] := by
        have : u * s ≡ (c : ℤ) * s [ZMOD (Q : ℤ)] := Int.ModEq.mul_right _ hcu.symm
        exact this.trans (hcsg.trans hu.symm)
      obtain ⟨ub, vb, hbez⟩ := hucop
      rw [Int.modEq_iff_dvd] at h4 ⊢
      obtain ⟨z, hz⟩ := h4
      exact ⟨ub * z + vb * (ρ - s), by linear_combination (-(ρ - s)) * hbez + ub * hz⟩
    · exfalso
      have : (q : ℤ) ≤ q * j' := by nlinarith
      linarith [hk.2]
  · intro hρ
    have := gadget_modQ q Q c ρ s hc hcop hs hρ
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 this.symm)
    refine ⟨k, ?_⟩
    have e : (c : ℤ) * s - ((q * Q : ℕ) : ℤ) * k = (Int.gcd ρ Q : ℤ) := by linarith
    rw [e, abs_of_nonneg hg0]
    linarith

/-- A unit modulo `n` lifts to a unit modulo any multiple `m` of `n` (the surjectivity of
`(ℤ/m)ˣ → (ℤ/n)ˣ`, in elementary form; the argument is the one of `ZMod.unitsMap_surjective`). -/
lemma lift_coprime (x n m : ℕ) (hm : 0 < m) (hx : Nat.Coprime x n) :
    ∃ k : ℕ, Nat.Coprime (x + k * n) m := by
  let ps : Finset ℕ := {p ∈ m.primeFactors | ¬p ∣ x}
  refine ⟨ps.prod id, ?_⟩
  apply Nat.coprime_of_dvd
  intro p pp hp hpn
  by_cases hpx : p ∣ x
  · have h := Nat.dvd_sub hp hpx
    rw [add_comm, Nat.add_sub_cancel] at h
    rcases pp.dvd_mul.mp h with h | h
    · have ⟨q, hq, hq'⟩ := (pp.prime.dvd_finsetProd_iff id).mp h
      rw [Finset.mem_filter, Nat.mem_primeFactors,
        ← (Nat.prime_dvd_prime_iff_eq pp hq.1.1).mp hq'] at hq
      exact hq.2 hpx
    · have hpn' : p ∣ n := h
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, pp, hpx, hpn'⟩ hx
  · have pps : p ∈ ps := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, hpn, hm.ne'⟩, hpx⟩
    have h := Nat.dvd_sub hp ((Finset.dvd_prod_of_mem id pps).mul_right n)
    rw [Nat.add_sub_cancel] at h
    contradiction

/-- Gadget speeds exist for every class `(ρ, Q)` with `Q ≥ 2` coprime to the odd modulus `q`. -/
theorem gadget_exists (q Q : ℕ) (ρ : ℤ) (hq : q % 2 = 1) (hcop : Nat.Coprime q Q) (hQ : 2 ≤ Q) :
    ∃ c : ℕ, GadgetSpec q Q ρ c := by
  have hQ0 : 0 < Q := by omega
  set g : ℕ := Int.gcd ρ Q with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨ρ', hρ'⟩ : (g : ℤ) ∣ ρ := Int.gcd_dvd_left ρ (Q : ℤ)
  obtain ⟨Q', hQ'⟩ : g ∣ Q := by
    have := Int.gcd_dvd_right ρ (Q : ℤ)
    exact_mod_cast this
  have hQ'pos : 0 < Q' := by
    rcases Nat.eq_zero_or_pos Q' with h | h
    · rw [h] at hQ'; omega
    · exact h
  -- ρ' and Q' are coprime
  have hcopρ : IsCoprime ρ' (Q' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 : Int.gcd (ρ / g) ((Q : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd (by exact_mod_cast hgpos)
    have e1 : ρ / (g : ℤ) = ρ' := by rw [hρ']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    have e2 : (Q : ℤ) / g = Q' := by
      rw [hQ']; push_cast; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    rw [e1, e2] at h1; exact h1
  obtain ⟨ub, vb, hbez⟩ := hcopρ
  -- a unit x modulo Q' with x ρ' ≡ 1
  set x : ℕ := (ub % (Q' : ℤ)).toNat with hx
  have hxz : (x : ℤ) = ub % (Q' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hxcop : Nat.Coprime x Q' := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨ρ', vb + ρ' * (ub / Q'), ?_⟩
    have hdef : ub % (Q' : ℤ) = ub - Q' * (ub / Q') := Int.emod_def _ _
    rw [hxz, hdef]; linear_combination hbez
  obtain ⟨k, hk⟩ := lift_coprime x Q' Q hQ0 hxcop
  set U' : ℕ := x + k * Q' with hU'
  have hUz : (U' : ℤ) = ub - Q' * (ub / Q') + k * Q' := by
    rw [hU']; push_cast; rw [hxz, Int.emod_def]
  have hUdvd : (Q : ℤ) ∣ (g : ℤ) - (U' : ℤ) * ρ := by
    refine ⟨vb + ρ' * (ub / Q') - k * ρ', ?_⟩
    rw [hUz, hρ', hQ']; push_cast
    linear_combination (-(g : ℤ)) * hbez
  obtain ⟨c, hc1, hc2, hclt⟩ : ∃ c : ℕ, c ≡ g * ((q + 1) / 2) [MOD q] ∧ c ≡ U' [MOD Q] ∧
      c < q * Q :=
    ⟨(Nat.chineseRemainder hcop (g * ((q + 1) / 2)) U').1,
      (Nat.chineseRemainder hcop (g * ((q + 1) / 2)) U').2.1,
      (Nat.chineseRemainder hcop (g * ((q + 1) / 2)) U').2.2,
      Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega)⟩
  have hhalf : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hhalfZ : (2 : ℤ) * (((q + 1) / 2 : ℕ) : ℤ) = q + 1 := by exact_mod_cast hhalf
  refine ⟨c, ?_, hclt, ?_, (U' : ℤ), ?_, ?_, ?_⟩
  · by_contra h0
    have h00 : c = 0 := by omega
    rw [h00] at hc2
    have : Q ∣ U' := (Nat.modEq_zero_iff_dvd).1 hc2.symm
    have hcU : Nat.Coprime U' Q := hk
    have := Nat.Coprime.eq_one_of_dvd hcU.symm this
    omega
  · have h1 : (c : ℤ) ≡ ((g * ((q + 1) / 2) : ℕ) : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.2 hc1
    have h2 := Int.ModEq.mul_left 2 h1
    refine h2.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(g : ℤ), ?_⟩
    push_cast
    nlinarith [hhalfZ]
  · rw [Nat.isCoprime_iff_coprime]; exact hk
  · rw [Int.modEq_iff_dvd]; exact hUdvd
  · exact Int.natCast_modEq_iff.2 hc2

/-! ### Systems of incongruences and the pinned reduction -/

lemma cdist_mul (k : ℕ) (x : ℤ) (N : ℕ) (hk : 0 < k) :
    cdist ((k : ℤ) * x) (k * N) = (k : ℤ) * cdist x N := by
  unfold cdist
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have e : ((k * N : ℕ) : ℤ) = (k : ℤ) * N := by push_cast; ring
  rw [e, Int.mul_emod_mul_of_pos _ _ hk']
  rw [← mul_sub, ← mul_min_of_nonneg _ _ hk'.le]

lemma gadget_cdist (q Q c L : ℕ) (hQL : Q ∣ L) (hQ0 : 0 < Q) (hL : 0 < L) (s : ℤ) :
    cdist (((c * (L / Q) : ℕ) : ℤ) * s) (q * L) = ((L / Q : ℕ) : ℤ) * cdist ((c : ℤ) * s) (q * Q) := by
  obtain ⟨K, hK⟩ := hQL
  have hKdiv : L / Q = K := by rw [hK]; exact Nat.mul_div_cancel_left _ hQ0
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hK; omega
    · exact h
  have e1 : ((c * K : ℕ) : ℤ) * s = (K : ℤ) * ((c : ℤ) * s) := by push_cast; ring
  have e2 : q * L = K * (q * Q) := by rw [hK]; ring
  rw [hKdiv, e1, e2]
  exact cdist_mul K _ (q * Q) hKpos

/-- The gadget speeds of a system `S` (one speed per class). -/
def gadgetSpeeds (L : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) : Finset ℕ :=
  S.image (fun y => cc y * (L / y.2))

/-- The hypotheses on a system `S` (classes `x ≡ ρ (mod Q)`) and gadget data `cc`. -/
def SysOK (a L : ℕ) (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) : Prop :=
  ∀ y ∈ S, 2 ≤ y.2 ∧ y.2 ∣ L ∧ 3 * y.2 ≤ 2 * a + 1 ∧ Nat.Coprime (2 * a + 1) y.2 ∧
    GadgetSpec (2 * a + 1) y.2 y.1 (cc y)

/-- Gadget data exist for every system with moduli at least `2` coprime to `2a+1`. -/
theorem exists_cc (a : ℕ) (S : Finset (ℤ × ℕ)) (h : ∀ y ∈ S, 2 ≤ y.2 ∧ Nat.Coprime (2 * a + 1) y.2) :
    ∃ cc : ℤ × ℕ → ℕ, ∀ y ∈ S, GadgetSpec (2 * a + 1) y.2 y.1 (cc y) := by
  classical
  have : ∀ y ∈ S, ∃ c : ℕ, GadgetSpec (2 * a + 1) y.2 y.1 c := fun y hy =>
    gadget_exists (2 * a + 1) y.2 y.1 (by omega) (h y hy).2 (h y hy).1
  choose! cc hcc using this
  exact ⟨cc, hcc⟩

/-- **Pinned reduction, equivalence.**  For a system `S` with gadget data, the set
`V = L • (anchor ∪ P) ∪ gadgetSpeeds` is `2/q`-lonely iff some integer avoids every class of `S`. -/
theorem reduction_iff (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (hqL : Nat.Coprime (2 * a + 1) L)
    (P : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (hS : SysOK a L S cc) (V : Finset ℕ)
    (hV : ∀ v, v ∈ V ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ gadgetSpeeds L cc S) :
    Lonely V (2 / (2 * (a : ℝ) + 1)) ↔ ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)] := by
  rw [pinned_criterion a L ha hL P (gadgetSpeeds L cc S) V hP hV]
  have key : ∀ (m : ℤ) (y : ℤ × ℕ), y ∈ S →
      ((2 * L : ℤ) ≤ cdist (((cc y * (L / y.2) : ℕ) : ℤ) * (2 + ((2 * a + 1 : ℕ) : ℤ) * m))
        ((2 * a + 1) * L) ↔ ¬ (2 + ((2 * a + 1 : ℕ) : ℤ) * m) ≡ y.1 [ZMOD (y.2 : ℤ)]) := by
    intro m y hy
    obtain ⟨hQ2, hQL, h3, hcop, hspec⟩ := hS y hy
    have hs : (2 + ((2 * a + 1 : ℕ) : ℤ) * m) ≡ 2 [ZMOD ((2 * a + 1 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-m, by ring⟩
    rw [gadget_cdist (2 * a + 1) y.2 (cc y) L hQL (by omega) hL]
    have hK : (0 : ℤ) < ((L / y.2 : ℕ) : ℤ) := by
      have : 0 < L / y.2 := Nat.div_pos (Nat.le_of_dvd hL hQL) (by omega)
      exact_mod_cast this
    have hLQ : (L : ℤ) = ((L / y.2 : ℕ) : ℤ) * (y.2 : ℤ) := by
      have := Nat.div_mul_cancel hQL
      exact_mod_cast this.symm
    rw [hLQ, show (2 : ℤ) * (((L / y.2 : ℕ) : ℤ) * y.2) = ((L / y.2 : ℕ) : ℤ) * (2 * y.2) by ring,
      mul_le_mul_iff_right₀ hK, ← not_lt, not_iff_not]
    exact gadget_kill_iff (2 * a + 1) y.2 (cc y) y.1 _ hspec hcop (by omega) h3 hs
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨2 + ((2 * a + 1 : ℕ) : ℤ) * m, fun y hy => ?_⟩
    exact (key m y hy).1 (hm _ (Finset.mem_image.2 ⟨y, hy, rfl⟩))
  · rintro ⟨x, hx⟩
    obtain ⟨u, v, huv⟩ : IsCoprime ((2 * a + 1 : ℕ) : ℤ) (L : ℤ) := Nat.isCoprime_iff_coprime.2 hqL
    refine ⟨u * (x - 2), fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
    rw [key _ y hy]
    intro hcon
    apply hx y hy
    have hQL : (y.2 : ℤ) ∣ (L : ℤ) := by exact_mod_cast (hS y hy).2.1
    have e : 2 + ((2 * a + 1 : ℕ) : ℤ) * (u * (x - 2)) ≡ x [ZMOD (y.2 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨r, hr⟩ := hQL
      exact ⟨(x - 2) * v * r, by linear_combination (-(x - 2)) * huv + ((x - 2) * v) * hr⟩
    exact e.symm.trans hcon

lemma isML_of_lonely (a L : ℕ) (ha : 4 ≤ a) (V : Finset ℕ) (hanc : ∀ b ∈ anchor a, L * b ∈ V)
    (h : Lonely V (2 / (2 * (a : ℝ) + 1))) : IsML V (2 / (2 * (a : ℝ) + 1)) := by
  refine ⟨h, ?_⟩
  intro δ hδ ⟨t, ht⟩
  apply (isML_anchor a ha).2 δ hδ
  refine ⟨t * L, fun b hb => ?_⟩
  have := ht (L * b) (hanc b hb)
  rwa [show t * ((L * b : ℕ) : ℝ) = (t * L) * b by push_cast; ring] at this

/-- If some integer avoids every class of `S`, then `ML V = 2/q` exactly. -/
theorem reduction_yes (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (hqL : Nat.Coprime (2 * a + 1) L)
    (P : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (hS : SysOK a L S cc) (V : Finset ℕ)
    (hV : ∀ v, v ∈ V ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ gadgetSpeeds L cc S)
    (hx : ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    IsML V (2 / (2 * (a : ℝ) + 1)) :=
  isML_of_lonely a L ha V (fun b hb => (hV _).2 (Or.inl ⟨b, Finset.mem_union_left _ hb, rfl⟩))
    ((reduction_iff a L ha hL hqL P hP S cc hS V hV).2 hx)

lemma gadget_dist_bound (q Q c g θ ε : ℝ) (hq : 0 < q) (hQ : 0 < Q) (hc0 : 0 ≤ c)
    (hcle : c ≤ q * Q) (hg0 : 0 ≤ g) (hgle : g ≤ Q) (hε : ε = 1 / (4 * q ^ 2)) (hθ : |θ| ≤ ε) :
    |(g + c * (q * θ)) / (q * Q)| ≤ 5 / (4 * q) := by
  have hqQ : (0 : ℝ) < q * Q := mul_pos hq hQ
  have hθq : q * |θ| ≤ q * ε := by gcongr
  have hεq : ε * (4 * q ^ 2) = 1 := by rw [hε]; field_simp
  rw [abs_div, abs_of_pos hqQ, div_le_div_iff₀ hqQ (by positivity)]
  have h1 : |g + c * (q * θ)| ≤ g + c * (q * |θ|) := by
    calc |g + c * (q * θ)| ≤ |g| + |c * (q * θ)| := abs_add_le _ _
      _ = g + c * (q * |θ|) := by
        rw [abs_of_nonneg hg0, abs_mul, abs_of_nonneg hc0, abs_mul, abs_of_pos hq]
  have h2 : c * (q * |θ|) ≤ c * (q * ε) := by gcongr
  have h3 : c * (q * ε) * (4 * q) ≤ q * Q := by
    have : c * (q * ε) * (4 * q) = c * (ε * (4 * q ^ 2)) := by ring
    rw [this, hεq]; linarith
  nlinarith [hgle, hg0, hq]

lemma num_gap (q : ℝ) (hq : 1 ≤ q) : 5 / (4 * q) < 2 / q - 1 / (4 * q ^ 2) := by
  have hq0 : 0 < q := by linarith
  have : 2 / q - 1 / (4 * q ^ 2) - 5 / (4 * q) = (3 * q - 1) / (4 * q ^ 2) := by
    field_simp; ring
  have h4 : 0 < (3 * q - 1) / (4 * q ^ 2) := div_pos (by linarith) (by positivity)
  linarith

/-- **Gap on the covering side.**  If the classes of `S` cover `ℤ`, then no time is
`(2/q - 1/(4 q²))`-lonely for `V`. -/
theorem reduction_no (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L)
    (P : Finset ℕ) (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (hS : SysOK a L S cc) (V : Finset ℕ)
    (hV : ∀ v, v ∈ V ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ gadgetSpeeds L cc S)
    (hcov : ∀ x : ℤ, ∃ y ∈ S, x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    ¬ Lonely V (2 / (2 * (a : ℝ) + 1) - 1 / (4 * (2 * (a : ℝ) + 1) ^ 2)) := by
  rintro ⟨t, ht⟩
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a + 1 := by linarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set q : ℝ := 2 * (a : ℝ) + 1 with hqdef
  set ε : ℝ := 1 / (4 * q ^ 2) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεlt : ε < 1 / (((a : ℝ) + 1) * (2 * a + 1)) := by
    rw [hε, ← hqdef]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  -- the anchor at time t L
  have hanc : ∀ b ∈ anchor a, 2 / (2 * (a : ℝ) + 1) - ε ≤ dist1 ((t * L) * b) := by
    intro b hb
    have := ht (L * b) ((hV _).2 (Or.inl ⟨b, Finset.mem_union_left _ hb, rfl⟩))
    rw [show t * ((L * b : ℕ) : ℝ) = (t * L) * b by push_cast; ring] at this
    exact this
  obtain ⟨m0, θ0, hθ0, hm0⟩ := pin_ii a ha ε hε0 hεlt (t * L) hanc
  -- normalise the sign
  obtain ⟨t', ht', j, θ, hθ, e⟩ : ∃ t' : ℝ, (∀ v ∈ V, 2 / (2 * (a : ℝ) + 1) - ε ≤ dist1 (t' * v)) ∧
      ∃ (j : ℤ) (θ : ℝ), |θ| ≤ ε ∧ t' * L = j + 2 / (2 * (a : ℝ) + 1) + θ := by
    rcases hm0 with h | h
    · exact ⟨t, ht, m0, θ0, hθ0, h⟩
    · refine ⟨-t, fun v hv => ?_, -m0, -θ0, by rwa [abs_neg], ?_⟩
      · rw [dist1_mul_neg]; exact ht v hv
      · push_cast; linarith
  -- the covering class
  obtain ⟨y, hy, hcl⟩ := hcov (2 + ((2 * a + 1 : ℕ) : ℤ) * j)
  obtain ⟨hQ2, hQL, h3, hcop, hspec⟩ := hS y hy
  have hs : (2 + ((2 * a + 1 : ℕ) : ℤ) * j) ≡ 2 [ZMOD ((2 * a + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-j, by ring⟩
  have hmod := gadget_modQ (2 * a + 1) y.2 (cc y) y.1 _ hspec hcop hs hcl.symm.symm
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod.symm
  -- hk : cc y * s - g = q Q k
  have hgQ := gcd_le_Q y.1 y.2 (by omega)
  obtain ⟨-, hclt, -, -⟩ := hspec
  obtain ⟨K, hK⟩ := hQL
  have hKdiv : L / y.2 = K := by rw [hK]; exact Nat.mul_div_cancel_left _ (by omega)
  have hmemw : cc y * (L / y.2) ∈ V := (hV _).2 (Or.inr (Finset.mem_image.2 ⟨y, hy, rfl⟩))
  have hdist := ht' _ hmemw
  -- real quantities
  set Q : ℝ := (y.2 : ℝ) with hQdef
  have hQpos : (0 : ℝ) < Q := by rw [hQdef]; exact_mod_cast (show 0 < y.2 by omega)
  set c : ℝ := (cc y : ℝ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcle : c ≤ q * Q := by
    rw [hcdef, hQdef, hqdef]; exact_mod_cast hclt.le
  set g : ℝ := (Int.gcd y.1 y.2 : ℝ) with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hgle : g ≤ Q := by rw [hgdef, hQdef]; exact_mod_cast hgQ
  have hkR : c * (2 + q * (j : ℝ)) = g + q * Q * k := by
    have := hk
    have h2 : ((cc y : ℤ) : ℝ) * (2 + ((2 * a + 1 : ℕ) : ℝ) * j) - g
        = (((2 * a + 1 : ℕ) : ℤ) * y.2 : ℤ) * k := by
      rw [hgdef]; exact_mod_cast this
    push_cast at h2
    rw [hcdef, hQdef, hqdef]; push_cast at h2 ⊢; linarith
  have hLK : (L : ℝ) = Q * K := by rw [hQdef]; exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by
    have : (0 : ℝ) < L := hL'
    rw [hLK] at this
    exact pos_of_mul_pos_right this hQpos.le
  have hw : t' * (((cc y * (L / y.2) : ℕ) : ℝ)) = (k : ℝ) + (g + c * (q * θ)) / (q * Q) := by
    rw [hKdiv]; push_cast
    have e1 : Q * (t' * (c * K)) = c * (t' * L) := by rw [hLK]; ring
    have e' : t' * L = j + 2 / q + θ := by rw [hqdef]; exact e
    rw [e'] at e1
    have : t' * (c * K) = (c * (j + 2 / q + θ)) / Q := by
      rw [eq_div_iff hQpos.ne']; linarith [e1]
    rw [this]
    field_simp
    nlinarith [hkR]
  rw [hw, add_comm (k : ℝ), dist1_add_int] at hdist
  have hdist' : 2 / q - ε ≤ dist1 ((g + c * (q * θ)) / (q * Q)) := by rw [hqdef]; exact hdist
  have hz1 := dist1_le_abs ((g + c * (q * θ)) / (q * Q))
  have hz := gadget_dist_bound q Q c g θ ε hq hQpos hc0 hcle hg0 hgle hε hθ
  have hfin := num_gap q (by rw [hqdef]; linarith)
  rw [← hε] at hfin
  linarith

/-! ### The instance attached to a system, and the dichotomy -/

/-- The speed set of the pinned instance of a system: the dilated anchor with padding `P`,
and one gadget speed per class. -/
def sysV (a L : ℕ) (P : Finset ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) : Finset ℕ :=
  (anchor a ∪ P).image (fun b => L * b) ∪ gadgetSpeeds L cc S

lemma mem_sysV (a L : ℕ) (P : Finset ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (v : ℕ) :
    v ∈ sysV a L P cc S ↔ (∃ b ∈ anchor a ∪ P, v = L * b) ∨ v ∈ gadgetSpeeds L cc S := by
  unfold sysV
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨b, hb, rfl⟩ | h)
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr h
  · rintro (⟨b, hb, rfl⟩ | h)
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr h

/-- **Pinned reduction (D110, Proposition gadget and Theorem equiv).**  For a system `S` of
classes with moduli `Q ≥ 2`, `Q ∣ L`, `3Q ≤ q = 2a+1`, `q` coprime to `L`:
if some integer avoids every class then `ML V = 2/q`; if the classes cover `ℤ` then every
maximum loneliness `M` of `V` satisfies `M < 2/q - 1/(4q²)`. -/
theorem pinned_dichotomy (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (hqL : Nat.Coprime (2 * a + 1) L)
    (P : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (hS : SysOK a L S cc) :
    ((∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]) →
        IsML (sysV a L P cc S) (2 / (2 * (a : ℝ) + 1))) ∧
    ((∀ x : ℤ, ∃ y ∈ S, x ≡ y.1 [ZMOD (y.2 : ℤ)]) →
        ∀ M : ℝ, IsML (sysV a L P cc S) M → M < 2 / (2 * (a : ℝ) + 1) - 1 / (4 * (2 * (a : ℝ) + 1) ^ 2)) := by
  refine ⟨fun hx => reduction_yes a L ha hL hqL P hP S cc hS _ (mem_sysV a L P cc S) hx, ?_⟩
  intro hcov M hM
  by_contra hge
  push Not at hge
  apply reduction_no a L ha hL P S cc hS _ (mem_sysV a L P cc S) hcov
  obtain ⟨t, ht⟩ := hM.1
  exact ⟨t, fun v hv => le_trans hge (ht v hv)⟩

/-- The threshold form: `ML V ≥ 2/q` exactly when the system does not cover. -/
theorem pinned_ge_iff (a L : ℕ) (ha : 4 ≤ a) (hL : 0 < L) (hqL : Nat.Coprime (2 * a + 1) L)
    (P : Finset ℕ)
    (hP : ∀ b ∈ P, (2 * b) % (2 * a + 1) ≠ 0 ∧ (2 * b) % (2 * a + 1) ≠ 1 ∧
      (2 * b) % (2 * a + 1) ≠ 2 * a)
    (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (hS : SysOK a L S cc) :
    Lonely (sysV a L P cc S) (2 / (2 * (a : ℝ) + 1)) ↔ ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)] :=
  reduction_iff a L ha hL hqL P hP S cc hS _ (mem_sysV a L P cc S)

/-! ### From a CNF formula (`LonelyNPRegime.CNFData`) -/

section CNF

open LonelyNPRegime

variable {ν : ℕ} (D : CNFData ν)

/-- The system of incongruences of a formula: `p ∣ x` for the primes, and the set `X`. -/
noncomputable def cnfSys : Finset (ℤ × ℕ) := D.Z.image (fun p => ((0 : ℤ), p)) ∪ D.X

lemma cnfSys_iff : (∃ x : ℤ, ∀ y ∈ cnfSys D, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]) ↔ ∃ x : ℤ, D.SolvesZX x := by
  unfold cnfSys CNFData.SolvesZX
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun p hp h => ?_, fun rq hrq => hx rq (Finset.mem_union_right _ hrq)⟩
    exact hx ((0 : ℤ), p) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
      ((Int.modEq_zero_iff_dvd).2 h)
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      intro hc
      exact hx1 p hp ((Int.modEq_zero_iff_dvd).1 hc)
    · exact hx2 y h

lemma cnfSys_mod (y : ℤ × ℕ) (hy : y ∈ cnfSys D) : 3 ≤ y.2 ∧ y.2 ∣ ∏ i, D.π i := by
  unfold cnfSys at hy
  have hπ : ∀ i, D.π i ∣ ∏ i, D.π i := fun i => Finset.dvd_prod_of_mem D.π (Finset.mem_univ i)
  rcases Finset.mem_union.1 hy with h | h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (by simpa [CNFData.Z] using hp : p ∈ Finset.univ.image D.π)
    exact ⟨D.hge3 i, hπ i⟩
  · unfold CNFData.X at h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
      exact ⟨D.hge3 i, hπ i⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
      refine ⟨D.qC_ge C hC, ?_⟩
      show D.qC C ∣ ∏ i, D.π i
      unfold CNFData.qC
      have hinj : Set.InjOn Prod.fst (C : Set (Fin ν × Bool)) := by
        intro l hl l' hl' h
        exact D.hdist C hC l hl l' hl' h
      rw [show ∏ l ∈ C, D.π l.1 = ∏ i ∈ C.image Prod.fst, D.π i from
        (Finset.prod_image hinj).symm]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

/-- **Pinned reduction from a CNF formula.**  Take `L = ∏ πᵢ`, `a ≥ 4` with `q = 2a+1`
coprime to every `πᵢ` and `3 Q ≤ q` for every modulus `Q` of the system.  Then a satisfiable
formula gives `ML V = 2/q`, an unsatisfiable one gives `ML V < 2/q - 1/(4q²)`. -/
theorem cnf_pinned (a : ℕ) (ha : 4 ≤ a) (hq : ∀ i, Nat.Coprime (2 * a + 1) (D.π i))
    (hbig : ∀ y ∈ cnfSys D, 3 * y.2 ≤ 2 * a + 1) :
    ∃ (cc : ℤ × ℕ → ℕ), SysOK a (∏ i, D.π i) (cnfSys D) cc ∧
      ((Sat D.Φ → IsML (sysV a (∏ i, D.π i) ∅ cc (cnfSys D)) (2 / (2 * (a : ℝ) + 1))) ∧
       (¬ Sat D.Φ → ∀ M : ℝ, IsML (sysV a (∏ i, D.π i) ∅ cc (cnfSys D)) M →
          M < 2 / (2 * (a : ℝ) + 1) - 1 / (4 * (2 * (a : ℝ) + 1) ^ 2))) := by
  have hLpos : 0 < ∏ i, D.π i := Finset.prod_pos (fun i _ => (D.hprime i).pos)
  have hqL : Nat.Coprime (2 * a + 1) (∏ i, D.π i) := Nat.Coprime.prod_right (fun i _ => hq i)
  have hcop : ∀ y ∈ cnfSys D, 2 ≤ y.2 ∧ Nat.Coprime (2 * a + 1) y.2 := fun y hy =>
    ⟨by have := (cnfSys_mod D y hy).1; omega, Nat.Coprime.coprime_dvd_right (cnfSys_mod D y hy).2 hqL⟩
  obtain ⟨cc, hcc⟩ := exists_cc a (cnfSys D) hcop
  have hS : SysOK a (∏ i, D.π i) (cnfSys D) cc := fun y hy =>
    ⟨(hcop y hy).1, (cnfSys_mod D y hy).2, hbig y hy, (hcop y hy).2, hcc y hy⟩
  refine ⟨cc, hS, ?_, ?_⟩
  · intro hsat
    exact (pinned_dichotomy a _ ha hLpos hqL ∅ (by simp) _ cc hS).1
      ((cnfSys_iff D).2 ((CNFData.sat_iff_solves D).1 hsat))
  · intro hunsat
    refine (pinned_dichotomy a _ ha hLpos hqL ∅ (by simp) _ cc hS).2 ?_
    intro x
    by_contra hcon
    push Not at hcon
    exact hunsat ((CNFData.sat_iff_solves D).2 ((cnfSys_iff D).1 ⟨x, hcon⟩))

end CNF

/-! ### A concrete control (`a = 4`, `q = 9`, `L = 2`) -/

section Control

/-- Gadget data: `c = 1` for the class `x ≡ 0 (2)`, `c = 5` for `x ≡ 1 (2)`. -/
def ccCtl (y : ℤ × ℕ) : ℕ := if y.1 = 0 then 1 else 5

/-- The kill sets of the gadget speed `5` over `q L = 18`, checked by `decide`. -/
example : ∀ m ∈ Finset.range 18,
    (cdist (5 * (2 + 9 * (m : ℤ))) 18 < 4 ↔ (2 + 9 * (m : ℤ)) % 2 = 1) := by decide

lemma sysOK_ctl (S : Finset (ℤ × ℕ)) (hS : S ⊆ {(0, 2), (1, 2)}) : SysOK 4 2 S ccCtl := by
  intro y hy
  have hy' := hS hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl
  · refine ⟨by norm_num, dvd_refl _, by norm_num, by decide, ?_⟩
    refine ⟨by simp [ccCtl], by simp [ccCtl], by norm_num [ccCtl, Int.ModEq], 1, ⟨1, 0, by norm_num⟩, ?_, ?_⟩ <;>
      norm_num [ccCtl, Int.ModEq]
  · refine ⟨by norm_num, dvd_refl _, by norm_num, by decide, ?_⟩
    refine ⟨by simp [ccCtl], by simp [ccCtl], by norm_num [ccCtl, Int.ModEq], 1, ⟨1, 0, by norm_num⟩, ?_, ?_⟩ <;>
      norm_num [ccCtl, Int.ModEq]

/-- The system `{x ≡ 0, x ≡ 1 (mod 2)}` covers: `ML V < 2/9 - 1/324`. -/
example : ∀ M : ℝ, IsML (sysV 4 2 ∅ ccCtl {(0, 2), (1, 2)}) M → M < 2 / 9 - 1 / 324 := by
  intro M hM
  have := (pinned_dichotomy 4 2 le_rfl (by norm_num) (by decide) ∅ (by simp) _ ccCtl
    (sysOK_ctl _ subset_rfl)).2 (by
      intro x
      by_cases h : x % 2 = 0
      · exact ⟨(0, 2), by simp, by simpa [Int.ModEq] using h⟩
      · exact ⟨(1, 2), by simp, by simp [Int.ModEq]; omega⟩) M hM
  norm_num at this ⊢
  linarith

/-- The system `{x ≡ 0 (mod 2)}` does not cover: `ML V = 2/9`. -/
example : IsML (sysV 4 2 ∅ ccCtl {(0, 2)}) (2 / 9) := by
  have hsub : ({(0, 2)} : Finset (ℤ × ℕ)) ⊆ {(0, 2), (1, 2)} := by
    intro y hy; rw [Finset.mem_singleton] at hy; rw [hy]; simp
  have := (pinned_dichotomy 4 2 le_rfl (by norm_num) (by decide) ∅ (by simp) {(0, 2)} ccCtl
    (sysOK_ctl _ hsub)).1
    ⟨1, by intro y hy; rw [Finset.mem_singleton] at hy; subst hy; decide⟩
  norm_num at this ⊢
  exact this

end Control

end LonelyNPPin

