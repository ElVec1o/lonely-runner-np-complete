/-
# Natural states for the complete reference family

Conventions as in `LonelyNP`: `dist1 x` is the distance from `x` to the nearest integer.

* `residue_collapse_exists`, `residue_collapse_ge`, `residue_collapse_min` : if `gcd (a, b) = 1`
  then `min_{0 ≤ k < b} dist1 (k a / b + β) = dist1 (b β) / b`.
* `refstep_gen` : the generalised decoding lemma.  If the multiples `c s / h`, for
  `h ≤ M c` and `2 c ≤ h`, are all at distance `≥ δ` from `ℤ` and `h/(M (Z+1)) + 1 < δ h`, then
  `h ∤ s` and `s ≡ ε z₀⁻¹ (mod h)` for some sign `ε` and some `1 ≤ z₀ ≤ Z`.
* `Surv` : a state `(b, a)` survives the complete reference family
  `u = k h + c'`, `0 ≤ k ≤ 2C-2`, `⌈h/M⌉ ≤ c' ≤ ⌊h/2⌋`, at level `1/(K C M)`.
* `ns_complete` : for `h` prime with `h ≥ 2 K C M`, every surviving state `(b, a)` with
  `1 ≤ b ≤ 2C-1`, `gcd (a, b) = 1` is natural: `h ∤ a` and `z₁ a ≡ ±1 (mod h)` with `b z₁ ≤ 2 K C`.
* `surv_of_natural` : every state with `a ≡ ε z⁻¹ (mod h)` and `b z ≤ K C` survives.
* Decidable controls for `C = 2, M = 8, h = 131` and a failing control for `K = 5`.
No complexity classes are formalised here.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2

open LonelyNP

namespace LonelyNPNS

/-! ### N1 : residue collapse -/

/-- `dist1 (b y) ≤ b * dist1 y`. -/
lemma dist1_mul_le (b : ℕ) (y : ℝ) : dist1 ((b : ℝ) * y) ≤ b * dist1 y := by
  have h := LonelyNPGap.dist1_le_int ((b : ℝ) * y) ((b : ℤ) * round y)
  refine h.trans (le_of_eq ?_)
  unfold dist1
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]

/-- Lower bound: for every integer `k`, `dist1 (b β) / b ≤ dist1 (k a / b + β)`. -/
lemma residue_collapse_ge (b : ℕ) (hb : 0 < b) (a k : ℤ) (β : ℝ) :
    dist1 ((b : ℝ) * β) / b ≤ dist1 ((k : ℝ) * a / b + β) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 := dist1_mul_le b ((k : ℝ) * a / b + β)
  have e : (b : ℝ) * ((k : ℝ) * a / b + β) = (b : ℝ) * β + ((k * a : ℤ) : ℝ) := by
    push_cast; field_simp <;> ring
  rw [e, dist1_add_int] at h1
  linarith

/-- Upper bound: some `0 ≤ k < b` attains `dist1 (b β) / b` (needs `gcd (a, b) = 1`). -/
lemma residue_collapse_exists (b : ℕ) (hb : 0 < b) (a : ℤ) (hab : IsCoprime a (b : ℤ)) (β : ℝ) :
    ∃ k : ℕ, k < b ∧ dist1 ((k : ℝ) * a / b + β) ≤ dist1 ((b : ℝ) * β) / b := by
  obtain ⟨u, v, huv⟩ := hab
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set n : ℤ := round ((b : ℝ) * β) with hn
  set k : ℤ := (-n * u) % (b : ℤ) with hk
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hbz.ne'
  have hkb : k < b := Int.emod_lt_of_pos _ hbz
  have hdef : k = -n * u - (b : ℤ) * ((-n * u) / (b : ℤ)) := by
    rw [hk]; exact Int.emod_def _ _
  set q : ℤ := (-n * u) / (b : ℤ)
  have hkm : k * a + n = (b : ℤ) * (n * v - q * a) := by
    rw [hdef]; linear_combination (-n) * huv
  refine ⟨k.toNat, by omega, ?_⟩
  have hc : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
  have hcr : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hc
  rw [hcr]
  have h1 := LonelyNPGap.dist1_le_int ((k : ℝ) * a / b + β) (n * v - q * a)
  refine h1.trans (le_of_eq ?_)
  have hkmR : (k : ℝ) * a + n = (b : ℝ) * ((n * v - q * a : ℤ) : ℝ) := by
    exact_mod_cast hkm
  have e : (k : ℝ) * a / b + β - ((n * v - q * a : ℤ) : ℝ) = ((b : ℝ) * β - n) / b := by
    field_simp
    linear_combination hkmR
  rw [e, abs_div, abs_of_pos hb']
  unfold dist1
  rw [← hn]

/-- Residue collapse: the minimum over `0 ≤ k < b` of `dist1 (k a / b + β)` is `dist1 (b β) / b`. -/
theorem residue_collapse_min (b : ℕ) (hb : 0 < b) (a : ℤ) (hab : IsCoprime a (b : ℤ)) (β : ℝ) :
    (∃ k : ℕ, k < b ∧ dist1 ((k : ℝ) * a / b + β) = dist1 ((b : ℝ) * β) / b) ∧
    (∀ k : ℤ, dist1 ((b : ℝ) * β) / b ≤ dist1 ((k : ℝ) * a / b + β)) := by
  refine ⟨?_, fun k => residue_collapse_ge b hb a k β⟩
  obtain ⟨k, hk, h⟩ := residue_collapse_exists b hb a hab β
  exact ⟨k, hk, le_antisymm h (by simpa using residue_collapse_ge b hb a k β)⟩

/-! ### N2 : the generalised reference step -/

/-- Arithmetic of `y₁ = ⌈h/(M z₀)⌉`, without any bound relating `z₀` and `C`. -/
lemma exists_y1_gen (h M z0 : ℕ) (hM : 4 ≤ M) (hz : 1 ≤ z0) (hMz : M * z0 < h) :
    ∃ y1 : ℕ, 1 ≤ y1 ∧ h ≤ y1 * (M * z0) ∧ 2 * (y1 * z0) < h ∧ y1 * (M * z0) < h + M * z0 := by
  have hMz0 : 0 < M * z0 := Nat.mul_pos (by omega) (by omega)
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 1 := ⟨h - 1, by omega⟩
  have hdm := Nat.div_add_mod H (M * z0)
  have hlt := Nat.mod_lt H hMz0
  set k := H / (M * z0) with hk
  set r := H % (M * z0) with hr
  have e1 : (k + 1) * (M * z0) ≤ H + M * z0 := by nlinarith
  refine ⟨k + 1, Nat.le_add_left 1 k, ?_, ?_, ?_⟩
  · nlinarith
  · have h2 : M * ((k + 1) * z0) < 2 * (H + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_right ((k + 1) * z0) hM
    nlinarith
  · omega

/-- The generalised reference step (decoding lemma). -/
theorem refstep_gen (h M Z : ℕ) (hh : h.Prime) (h3 : 3 ≤ h) (hM : 4 ≤ M) (δ : ℝ) (s : ℤ)
    (hcond : (h : ℝ) / (M * (Z + 1)) + 1 < δ * h)
    (hall : ∀ c : ℕ, h ≤ M * c → 2 * c ≤ h → δ ≤ dist1 (((s * c : ℤ) : ℝ) / h)) :
    ¬ (h : ℤ) ∣ s ∧ ∃ z0 : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z0 ∧ 2 * z0 < h ∧ z0 ≤ Z ∧
      ε * z0 * s ≡ 1 [ZMOD h] := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hδh : 1 < δ * h := by
    have : (0 : ℝ) ≤ (h : ℝ) / (M * (Z + 1)) := by positivity
    linarith
  have hδ : 0 < δ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hhs : ¬ (h : ℤ) ∣ s := by
    rintro ⟨e, he⟩
    have hc3 : h ≤ M * ((h - 1) / 2) := by
      have h1 : h ≤ 4 * ((h - 1) / 2) := by omega
      have h2 : 4 * ((h - 1) / 2) ≤ M * ((h - 1) / 2) := Nat.mul_le_mul_right _ hM
      omega
    have hr := hall ((h - 1) / 2) hc3 (by omega)
    have : ((s * (((h - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) / (h : ℕ) =
        ((e * (((h - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [he]; push_cast; field_simp
    rw [this, LonelyNPSharp.dist1_int] at hr
    linarith
  refine ⟨hhs, ?_⟩
  obtain ⟨z0, ε, hε, hz1, hz2, hz⟩ := LonelyNPGap.GSys.exists_zeps h hh h3 s hhs
  refine ⟨z0, ε, hε, hz1, hz2, ?_, hz⟩
  have hMz : M * z0 < h := by
    by_contra hc
    push Not at hc
    have hr := hall z0 hc hz2.le
    have hd := LonelyNPGap.GSys.dist1_yz0 h (by omega) s ε z0 hε hz 1
    simp only [Nat.one_mul, Nat.cast_one] at hd
    have h2 : δ ≤ 1 / (h : ℝ) := by
      refine hr.trans (le_trans (le_of_eq ?_) hd)
      push_cast
      rfl
    rw [le_div_iff₀ hhr] at h2
    linarith
  by_contra hzZ
  push Not at hzZ
  obtain ⟨y1, hy1, hy2, hy3, hy4⟩ := exists_y1_gen h M z0 hM hz1 hMz
  have hr := hall (y1 * z0) (by nlinarith) hy3.le
  have hd := LonelyNPGap.GSys.dist1_yz0 h (by omega) s ε z0 hε hz y1
  have h5 : δ ≤ (y1 : ℝ) / h := by
    refine hr.trans (le_trans (le_of_eq ?_) hd)
    push_cast
    rfl
  rw [le_div_iff₀ hhr] at h5
  have hz0r : ((Z : ℝ) + 1) ≤ z0 := by exact_mod_cast hzZ
  have hMz0 : (0 : ℝ) < M * z0 := by
    have : (0 : ℝ) < z0 := by exact_mod_cast hz1
    positivity
  have h6 : (y1 : ℝ) < h / (M * z0) + 1 := by
    have h7 : (y1 : ℝ) * (M * z0) < h + M * z0 := by exact_mod_cast hy4
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hMz0]
    nlinarith
  have h8 : (h : ℝ) / (M * z0) ≤ h / (M * ((Z : ℝ) + 1)) := by
    apply div_le_div_of_nonneg_left hhr.le (by positivity)
    exact mul_le_mul_of_nonneg_left hz0r hMr.le
  linarith

/-! ### N3 : the survivor characterisation -/

/-- Distance of the integer `x` to the nearest multiple of `N`. -/
def cdist (x : ℤ) (N : ℕ) : ℤ := min (x % (N : ℤ)) ((N : ℤ) - x % (N : ℤ))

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

/-- The state `(b, a)` survives the complete reference family
`u = k h + c'`, `0 ≤ k ≤ 2C-2`, `⌈h/M⌉ ≤ c' ≤ ⌊h/2⌋` at level `1/(K C M)`:
`dist1 (u a / (b h)) ≥ 1/(K C M)` for every such `u`. -/
def Surv (C K M h b : ℕ) (a : ℤ) : Prop :=
  ∀ k c : ℕ, k < 2 * C - 1 → h ≤ M * c → 2 * c ≤ h →
    1 / ((K : ℝ) * C * M) ≤ dist1 (((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ))

/-- The same condition in decidable integer form. -/
def SurvI (C K M h b : ℕ) (a : ℤ) : Prop :=
  ∀ k < 2 * C - 1, ∀ c ≤ h / 2, h ≤ M * c →
    ((b * h : ℕ) : ℤ) ≤ ((K * C * M : ℕ) : ℤ) * cdist (((k * h + c : ℕ) : ℤ) * a) (b * h)

instance (C K M h b : ℕ) (a : ℤ) : Decidable (SurvI C K M h b a) := by
  unfold SurvI; infer_instance

lemma surv_iff (C K M h b : ℕ) (a : ℤ) (hC : 1 ≤ C) (hK : 1 ≤ K) (hM : 1 ≤ M) (hb : 1 ≤ b)
    (hh : 1 ≤ h) : Surv C K M h b a ↔ SurvI C K M h b a := by
  have hA : (0 : ℝ) < (K : ℝ) * C * M := by positivity
  have hD : 0 < b * h := Nat.mul_pos hb hh
  have hDr : (0 : ℝ) < ((b * h : ℕ) : ℝ) := by exact_mod_cast hD
  have key : ∀ k c : ℕ, (1 / ((K : ℝ) * C * M) ≤
      dist1 (((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ))) ↔
      (((b * h : ℕ) : ℤ) ≤ ((K * C * M : ℕ) : ℤ) * cdist (((k * h + c : ℕ) : ℤ) * a) (b * h)) := by
    intro k c
    rw [dist1_intdiv _ _ hD, div_le_div_iff₀ hA hDr]
    constructor
    · intro hx
      have : (((b * h : ℕ) : ℤ) : ℝ) ≤ (((K * C * M : ℕ) : ℤ) * cdist (((k * h + c : ℕ) : ℤ) * a) (b * h) : ℤ) := by
        push_cast; push_cast at hx; linarith
      exact_mod_cast this
    · intro hx
      have : (((b * h : ℕ) : ℤ) : ℝ) ≤ (((K * C * M : ℕ) : ℤ) * cdist (((k * h + c : ℕ) : ℤ) * a) (b * h) : ℤ) := by
        exact_mod_cast hx
      push_cast at this ⊢; linarith
  constructor
  · intro hs k hk c hc hMc
    exact (key k c).1 (hs k c hk hMc (by omega))
  · intro hs k c hk hMc h2c
    exact (key k c).2 (hs k hk c (by omega) hMc)

/-- **Natural states (unconditional).**  For `h` prime with `h ≥ 2 K C M`, every state `(b, a)`,
`1 ≤ b ≤ 2C-1`, `gcd (a, b) = 1`, surviving the complete reference family is natural. -/
theorem ns_complete (C K M h b : ℕ) (a : ℤ) (hh : h.Prime) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hM : 4 ≤ M) (hhb : 2 * K * C * M ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * C - 1)
    (hab : IsCoprime a (b : ℤ)) (hs : Surv C K M h b a) :
    ¬ (h : ℤ) ∣ a ∧ ∃ z1 : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z1 ∧ 2 * z1 < h ∧
      b * z1 ≤ 2 * K * C ∧ ε * z1 * a ≡ 1 [ZMOD h] := by
  have hKC : 1 ≤ K * C := Nat.mul_pos hK hC
  have hKCM : 4 ≤ K * C * M := by nlinarith
  have h3 : 3 ≤ h := by nlinarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hMr : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hhr : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hA : (0 : ℝ) < (K : ℝ) * C * M := by positivity
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by positivity
  -- the hypothesis of the reference step
  have hall : ∀ c : ℕ, h ≤ M * c → 2 * c ≤ h →
      (b : ℝ) / ((K : ℝ) * C * M) ≤ dist1 (((a * c : ℤ) : ℝ) / h) := by
    intro c hc1 hc2
    set β : ℝ := (((c : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) with hβ
    obtain ⟨k, hk, hkd⟩ := residue_collapse_exists b hb0 a hab β
    have hbβ : (b : ℝ) * β = ((a * c : ℤ) : ℝ) / h := by
      rw [hβ]; push_cast; field_simp <;> ring
    have hkeq : (k : ℝ) * a / b + β = ((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) := by
      rw [hβ]; push_cast; field_simp <;> ring
    have h1 := hs k c (by omega) hc1 hc2
    rw [← hkeq] at h1
    have h2 := h1.trans hkd
    rw [hbβ] at h2
    rw [le_div_iff₀ hbpos] at h2
    calc (b : ℝ) / ((K : ℝ) * C * M) = 1 / ((K : ℝ) * C * M) * b := by ring
      _ ≤ _ := h2
  have hZ : 2 * K * C < b * (2 * K * C / b + 1) := by
    have := Nat.div_add_mod (2 * K * C) b
    have := Nat.mod_lt (2 * K * C) hb0
    nlinarith
  have hZr : (2 * K * C : ℝ) < b * (((2 * K * C / b : ℕ) : ℝ) + 1) := by exact_mod_cast hZ
  have hcond : (h : ℝ) / (M * (((2 * K * C / b : ℕ) : ℝ) + 1)) + 1 < (b : ℝ) / ((K : ℝ) * C * M) * h := by
    set X : ℝ := ((2 * K * C / b : ℕ) : ℝ) + 1 with hX
    have hXp : 0 < X := by positivity
    have e1 : (h : ℝ) / (M * X) < b * h / (2 * ((K : ℝ) * C * M)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := mul_lt_mul_of_pos_left hZr (mul_pos hhr (by positivity : (0 : ℝ) < M))
      nlinarith
    have e2 : 1 ≤ (b : ℝ) * h / (2 * ((K : ℝ) * C * M)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 * K * C * M : ℝ) ≤ h := by exact_mod_cast hhb
      nlinarith
    have e3 : (b : ℝ) / ((K : ℝ) * C * M) * h = 2 * ((b : ℝ) * h / (2 * ((K : ℝ) * C * M))) := by
      field_simp
    rw [e3]; linarith
  obtain ⟨hns, z0, ε, hε, hz1, hz2, hzZ, hz⟩ :=
    refstep_gen h M (2 * K * C / b) hh h3 hM _ a hcond hall
  refine ⟨hns, z0, ε, hε, hz1, hz2, ?_, hz⟩
  calc b * z0 ≤ b * (2 * K * C / b) := Nat.mul_le_mul_left _ hzZ
    _ ≤ 2 * K * C := Nat.mul_div_le _ _

/-- The case `K = 2`: `Z = 4 C` and `h ≥ 4 C M`. -/
theorem ns_complete_K2 (C M h b : ℕ) (a : ℤ) (hh : h.Prime) (hC : 1 ≤ C)
    (hM : 4 ≤ M) (hhb : 4 * C * M ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * C - 1)
    (hab : IsCoprime a (b : ℤ)) (hs : Surv C 2 M h b a) :
    ¬ (h : ℤ) ∣ a ∧ ∃ z1 : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z1 ∧ 2 * z1 < h ∧
      b * z1 ≤ 4 * C ∧ ε * z1 * a ≡ 1 [ZMOD h] := by
  have := ns_complete C 2 M h b a hh hC (by norm_num) hM (by nlinarith) hb1 hb2 hab hs
  simpa [show 2 * 2 * C = 4 * C by ring] using this

/-! ### N4 : every state with `b z ≤ K C` survives -/

theorem surv_of_natural (C K M h b : ℕ) (a : ℤ) (hC : 1 ≤ C) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hb1 : 1 ≤ b) (hh : 1 ≤ h) (z : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hz1 : 1 ≤ z)
    (hz : (z : ℤ) * a ≡ ε [ZMOD h]) (hbz : b * z ≤ K * C) : Surv C K M h b a := by
  intro k c hk hc1 hc2
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hA : (0 : ℝ) < (K : ℝ) * C * M := by positivity
  set β : ℝ := (((c : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) with hβ
  have hbβ : (b : ℝ) * β = (((c : ℤ) * a : ℤ) : ℝ) / h := by
    rw [hβ]; push_cast; field_simp
  have hkeq : (k : ℝ) * a / b + β = ((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) := by
    rw [hβ]; push_cast; field_simp <;> ring
  have hcol := residue_collapse_ge b hb0 a (k : ℤ) β
  rw [hbβ] at hcol
  simp only [Int.cast_natCast] at hcol
  have key : (b : ℝ) / ((K : ℝ) * C * M) ≤ dist1 ((((c : ℤ) * a : ℤ) : ℝ) / h) := by
    by_contra hlt
    push Not at hlt
    set x : ℝ := (((c : ℤ) * a : ℤ) : ℝ) / h with hx
    set n : ℤ := round x with hn
    set w : ℤ := (c : ℤ) * a - n * h with hw
    have hxn : x - n = (w : ℝ) / h := by
      rw [hw, hx]; push_cast; field_simp
    have hd : dist1 x = |(w : ℝ)| / h := by
      unfold dist1; rw [← hn, hxn, abs_div, abs_of_pos hhr]
    rw [hd, div_lt_div_iff₀ hhr hA] at hlt
    have hW : |w| * ((K * C * M : ℕ) : ℤ) < (b : ℤ) * h := by
      have : ((|w| : ℤ) : ℝ) * ((K * C * M : ℕ) : ℝ) < (b : ℝ) * h := by
        rw [Int.cast_abs]; push_cast; linarith
      exact_mod_cast this
    have hz0 : (0 : ℤ) ≤ z := Int.natCast_nonneg z
    have hbz' : (b : ℤ) * z ≤ K * C := by exact_mod_cast hbz
    have hKC : (0 : ℤ) < K * C := by positivity
    have e1 : ((z : ℤ) * |w| * M) * (K * C) < (h : ℤ) * (K * C) := by
      have hzp : (0 : ℤ) < z := by exact_mod_cast hz1
      have s1 := mul_lt_mul_of_pos_left hW hzp
      have s2 : ((b : ℤ) * z) * h ≤ (K * C) * h := mul_le_mul_of_nonneg_right hbz' (by positivity)
      push_cast at s1
      nlinarith
    have e2 : (z : ℤ) * |w| * M < h := lt_of_mul_lt_mul_right e1 hKC.le
    have hcz : (M : ℤ) * c ≥ h := by exact_mod_cast hc1
    have e3 : (M : ℤ) * (|(z : ℤ) * w|) < (M : ℤ) * c := by
      rw [abs_mul, abs_of_nonneg hz0]; nlinarith
    have e4 : |(z : ℤ) * w| < c := lt_of_mul_lt_mul_left e3 (by positivity)
    obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd.1 hz.symm)
    have e5 : (z : ℤ) * w = ε * c + h * ((c : ℤ) * q - z * n) := by
      rw [hw]; linear_combination (c : ℤ) * hq
    have hc2' : 2 * (c : ℤ) ≤ h := by exact_mod_cast hc2
    have hh0 : (0 : ℤ) ≤ h := by positivity
    rw [abs_lt] at e4
    generalize (z : ℤ) * w = t at e4 e5
    generalize (c : ℤ) * q - z * n = m at e5
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have hm1 : m ≤ -1 := by omega
      have h5 : (h : ℤ) * m ≤ h * (-1) := mul_le_mul_of_nonneg_left hm1 hh0
      rcases hε with rfl | rfl <;> linarith [e4.1, e4.2]
    · subst hm
      rcases hε with rfl | rfl <;> linarith [e4.1, e4.2]
    · have hm1 : 1 ≤ m := by omega
      have h5 : (h : ℤ) * 1 ≤ h * m := mul_le_mul_of_nonneg_left hm1 hh0
      rcases hε with rfl | rfl <;> linarith [e4.1, e4.2]
  rw [← hkeq]
  refine le_trans ?_ hcol
  rw [le_div_iff₀ hbpos]
  calc 1 / ((K : ℝ) * C * M) * b = b / ((K : ℝ) * C * M) := by ring
    _ ≤ _ := key

/-! ### Controls (kernel `decide`, no `native_decide`) -/

/-- A natural state with bound `Z`: `z a ≡ ±1 (mod h)` with `1 ≤ z`, `b z ≤ Z`. -/
def NatSt (Z h b : ℕ) (a : ℤ) : Prop :=
  ∃ z < Z + 1, 1 ≤ z ∧ b * z ≤ Z ∧
    (((z : ℤ) * a) % (h : ℤ) = 1 ∨ ((z : ℤ) * a) % (h : ℤ) = (h : ℤ) - 1)

instance (Z h b : ℕ) (a : ℤ) : Decidable (NatSt Z h b a) := by
  unfold NatSt; infer_instance

/-- Exhaustive control for `C = 2, K = 2, M = 8, h = 131, Z = 4C = 8`: every state `(b, a)`,
`1 ≤ b ≤ 3`, `a < b h`, `gcd (a, b) = 1`, that survives the reference family is natural. -/
theorem control_C2_M8_h131 :
    ∀ b < 4, 1 ≤ b → ∀ a < b * 131, Nat.Coprime a b → SurvI 2 2 8 131 b (a : ℤ) →
      NatSt 8 131 b (a : ℤ) := by
  decide +kernel

/-- The control is not vacuous: the state `(1, 1)` survives (as a real statement about `Surv`). -/
theorem control_surv_one : Surv 2 2 8 131 1 1 :=
  (surv_iff 2 2 8 131 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by decide +kernel)

/-- Must-fail control for `K = 5`, `C = 2`, `M = 8`, `h = 163 ≥ 2 K C M`: the state
`(b, a) = (1, 49)` (`10 a ≡ 1`) survives, is natural with bound `Z = 2 K C = 20`, but is not natural
with the bound `Z = 4 C = 8` of the case `K = 2`. -/
theorem K5_failure :
    Surv 2 5 8 163 1 49 ∧ NatSt 20 163 1 49 ∧ ¬ NatSt 8 163 1 49 := by
  refine ⟨(surv_iff 2 5 8 163 1 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by decide +kernel), by decide +kernel, by decide +kernel⟩

end LonelyNPNS

