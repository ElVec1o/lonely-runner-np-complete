/-
# The size statement of the exponent-1/3 construction with a real exponent

`CxGap5d` proves, for the reduction `red3` (instances `(V, M, C)` with `C = |u| + 8`), the size bound
`|V| ≤ 5000 * C^3 * (size C + 1)^2`, and `|V| ≤ C^4` once `C ≥ 2^23`.  This module turns the bound into
the form used in the paper: for every real `ε` with `0 < ε < 1/3` there is an explicit natural number
`C0 ε` such that `C ≥ C0 ε` implies `C ≥ |V|^(1/3 - ε)`.

Method.  Put `m = ⌈(1 - 3ε)/(9ε)⌉ + 1` and `C0 ε = 2^(256 m^2 + 70)`.  A natural-number lemma shows
`(5000 (size C + 1)^2)^m ≤ C` for `C ≥ C0 ε`, so the polylogarithmic factor is at most `C^(1/m)`, hence at
most `C^d` with `d = 9ε/(1 - 3ε) = 1/(1/3 - ε) - 3`.  Then `|V| ≤ C^(3+d) = C^(1/(1/3-ε))`, and the
`(1/3 - ε)`-th power gives the claim.  A purely natural-number version for `ε = 1/k` is also given
(`card_pow_le_nat`: `|V|^(k-3) ≤ C^(3k)`).  The last section applies this to `red3` and to `gap3_red`.
The exponent-`1/2` construction has no size statement in Lean, so nothing is stated for it.
-/
import Mathlib
import LRSpectrumFull.CxGap5d

namespace LonelyCxGapExp

open LonelyCxGap LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. A natural-number estimate -/

/-- `2 (n+1)^k ≤ 2^n` once `n ≥ 16 k^2`. -/
lemma aux_pow (k n : ℕ) (hk : 1 ≤ k) (hn : 16 * k ^ 2 ≤ n) : 2 * (n + 1) ^ k ≤ 2 ^ n := by
  have hk0 : 0 < 2 * k := by omega
  have h1 : 2 * k * (n / (2 * k)) ≤ n := Nat.mul_div_le n (2 * k)
  have h2 : n < 2 * k * (n / (2 * k) + 1) := by
    have := Nat.lt_mul_div_succ n hk0
    linarith
  have h3 : 8 * k ≤ n / (2 * k) := by
    apply (Nat.le_div_iff_mul_le hk0).2
    nlinarith
  generalize n / (2 * k) = r at h1 h2 h3
  have h4 : (n + 1) ^ k ≤ (2 * k * (r + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  have h5 : (r + 1) ^ k ≤ (2 ^ (r + 1)) ^ k :=
    Nat.pow_le_pow_left (Nat.lt_two_pow_self).le k
  have h6 : (2 * k) ^ k ≤ (2 ^ (2 * k)) ^ k :=
    Nat.pow_le_pow_left (Nat.lt_two_pow_self).le k
  have h7 : 2 * (n + 1) ^ k ≤ 2 * ((2 ^ (2 * k)) ^ k * (2 ^ (r + 1)) ^ k) := by
    have : (n + 1) ^ k ≤ (2 ^ (2 * k)) ^ k * (2 ^ (r + 1)) ^ k := by
      calc (n + 1) ^ k ≤ (2 * k * (r + 1)) ^ k := h4
        _ = (2 * k) ^ k * (r + 1) ^ k := by rw [mul_pow]
        _ ≤ _ := Nat.mul_le_mul h6 h5
    omega
  have h8 : 2 * ((2 ^ (2 * k)) ^ k * (2 ^ (r + 1)) ^ k) = 2 ^ (1 + 2 * k * k + k * (r + 1)) := by
    rw [← pow_mul, ← pow_mul]
    ring
  have h9 : 1 + 2 * k * k + k * (r + 1) ≤ n := by nlinarith
  calc 2 * (n + 1) ^ k ≤ _ := h7
    _ = _ := h8
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h9

/-- The natural-number threshold: `256 m^2 + 70`. -/
def s0 (m : ℕ) : ℕ := 256 * m ^ 2 + 70

/-- For `C ≥ 2^(s0 m)`: `(5000 (size C + 1)^2)^m ≤ C`. -/
lemma polylog_pow (m C : ℕ) (hm : 1 ≤ m) (hC : 2 ^ s0 m ≤ C) :
    (5000 * (Nat.size C + 1) ^ 2) ^ m ≤ C := by
  have hs : s0 m ≤ Nat.size C := by
    by_contra h
    have h' : Nat.size C ≤ s0 m := by omega
    have := Nat.size_le.1 (show Nat.size C ≤ s0 m from h')
    have hlt : 2 ^ s0 m ≤ C := hC
    -- size C < s0 m means C < 2^(size C) ≤ 2^(s0 m - 1)
    have hl : C < 2 ^ Nat.size C := Nat.lt_size_self C
    have : 2 ^ Nat.size C ≤ 2 ^ s0 m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Nat.size C < 2 ^ s0 m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  set s := Nat.size C with hsdef
  have hs70 : 70 ≤ s := le_trans (by unfold s0; omega) hs
  have h1 : 5000 ≤ (s + 1) ^ 2 := by nlinarith
  have h2 : 5000 * (s + 1) ^ 2 ≤ (s + 1) ^ 4 := by
    calc 5000 * (s + 1) ^ 2 ≤ (s + 1) ^ 2 * (s + 1) ^ 2 := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ h1
      _ = (s + 1) ^ 4 := by ring
  have h3 : (5000 * (s + 1) ^ 2) ^ m ≤ (s + 1) ^ (4 * m) := by
    calc _ ≤ ((s + 1) ^ 4) ^ m := Nat.pow_le_pow_left h2 m
      _ = _ := by rw [← pow_mul]
  have h4 : 2 * (s + 1) ^ (4 * m) ≤ 2 ^ s :=
    aux_pow (4 * m) s (by omega) (by unfold s0 at hs; nlinarith)
  have h5 : 2 ^ (s - 1) ≤ C := (Nat.lt_size).1 (by omega)
  have h6 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (5000 * (s + 1) ^ 2) ^ m ≤ (s + 1) ^ (4 * m) := h3
    _ ≤ 2 ^ (s - 1) := by omega
    _ ≤ C := h5

/-! ## 2. The real-exponent statement -/

/-- The integer `m(ε) = ⌈(1 - 3ε)/(9ε)⌉ + 1`; satisfies `m ≥ 1` and `1/m ≤ 9ε/(1 - 3ε)`. -/
noncomputable def mEps (ε : ℝ) : ℕ := ⌈(1 - 3 * ε) / (9 * ε)⌉₊ + 1

/-- The explicit threshold `C0(ε) = 2^(256 m(ε)^2 + 70)`. -/
noncomputable def C0 (ε : ℝ) : ℕ := 2 ^ s0 (mEps ε)

lemma mEps_pos (ε : ℝ) : 1 ≤ mEps ε := by unfold mEps; omega

lemma mEps_ge (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    (1 : ℝ) / (mEps ε) ≤ 9 * ε / (1 - 3 * ε) := by
  have hpos : 0 < 1 - 3 * ε := by linarith
  have hc := Nat.le_ceil ((1 - 3 * ε) / (9 * ε))
  have hm : (1 - 3 * ε) / (9 * ε) ≤ (mEps ε : ℝ) := by
    unfold mEps; push_cast; linarith
  have hmpos : (0 : ℝ) < mEps ε := by exact_mod_cast mEps_pos ε
  rw [div_le_div_iff₀ hmpos hpos]
  rw [div_le_iff₀ (by positivity)] at hm
  nlinarith

/-- **Real-exponent form of the size statement.**  For `0 < ε < 1/3` and `C ≥ C0 ε`: if
`|V| ≤ 5000 C^3 (size C + 1)^2` then `|V|^(1/3 - ε) ≤ C`. -/
theorem size_rpow (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) (C N : ℕ) (hC : C0 ε ≤ C)
    (hN : N ≤ 5000 * C ^ 3 * (Nat.size C + 1) ^ 2) :
    (N : ℝ) ^ (1 / 3 - ε) ≤ (C : ℝ) := by
  set m := mEps ε with hm
  have hm1 : 1 ≤ m := mEps_pos ε
  have hq : 0 < 1 - 3 * ε := by linarith
  set d : ℝ := 9 * ε / (1 - 3 * ε) with hd
  have hdm : (1 : ℝ) / m ≤ d := mEps_ge ε h0 h1
  have hC1 : 1 ≤ C := le_trans (Nat.one_le_two_pow) hC
  have hC1r : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hCpos : (0 : ℝ) < C := by linarith
  -- x := 5000 (size C + 1)^2
  set x : ℕ := 5000 * (Nat.size C + 1) ^ 2 with hx
  have hxm : x ^ m ≤ C := polylog_pow m C hm1 hC
  have hxm' : ((x : ℝ)) ^ m ≤ C := by exact_mod_cast hxm
  have hxr : (x : ℝ) ≤ (C : ℝ) ^ ((1 : ℝ) / m) := by
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    calc (x : ℝ) = (((x : ℝ)) ^ m) ^ ((1 : ℝ) / m) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
      _ ≤ (C : ℝ) ^ ((1 : ℝ) / m) :=
          Real.rpow_le_rpow (by positivity) hxm' (by positivity)
  have hxd : (x : ℝ) ≤ (C : ℝ) ^ d := hxr.trans (Real.rpow_le_rpow_of_exponent_le hC1r hdm)
  have hNr : (N : ℝ) ≤ (C : ℝ) ^ 3 * (C : ℝ) ^ d := by
    have : (N : ℝ) ≤ (C : ℝ) ^ 3 * x := by
      have h' : N ≤ C ^ 3 * x := by
        calc N ≤ _ := hN
          _ = C ^ 3 * x := by rw [hx]; ring
      exact_mod_cast h'
    exact this.trans (by gcongr)
  -- exponent bookkeeping: (3 + d) * (1/3 - ε) = 1
  have hexp : (3 + d) * (1 / 3 - ε) = 1 := by
    rw [hd]; field_simp; ring
  have hCa : (C : ℝ) ^ 3 * (C : ℝ) ^ d = (C : ℝ) ^ (3 + d) := by
    rw [Real.rpow_add hCpos]; norm_cast
  have hpos' : 0 ≤ 1 / 3 - ε := by linarith
  calc (N : ℝ) ^ (1 / 3 - ε) ≤ ((C : ℝ) ^ (3 + d)) ^ (1 / 3 - ε) :=
        Real.rpow_le_rpow (by positivity) (hNr.trans_eq hCa) hpos'
    _ = (C : ℝ) ^ ((3 + d) * (1 / 3 - ε)) := by rw [← Real.rpow_mul hCpos.le]
    _ = C := by rw [hexp, Real.rpow_one]

/-- The equivalent form `|V| ≤ C^(1/(1/3 - ε))`. -/
theorem size_le_rpow (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) (C N : ℕ) (hC : C0 ε ≤ C)
    (hN : N ≤ 5000 * C ^ 3 * (Nat.size C + 1) ^ 2) :
    (N : ℝ) ≤ (C : ℝ) ^ (1 / (1 / 3 - ε)) := by
  have h := size_rpow ε h0 h1 C N hC hN
  have hq : 0 < 1 / 3 - ε := by linarith
  have hCpos : (0 : ℝ) < C := by
    have : 1 ≤ C := le_trans (Nat.one_le_two_pow) hC
    exact_mod_cast this
  calc (N : ℝ) = ((N : ℝ) ^ (1 / 3 - ε)) ^ (1 / (1 / 3 - ε)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)

/-! ## 3. The natural-number version for `ε = 1/k` -/

/-- For `ε = 1/k` (`k ≥ 4`) the exponent `1/3 - 1/k = (k-3)/(3k)`; the threshold is `2^(s0 ((k-3)/9 + 1))`. -/
theorem card_pow_le_nat (k C N : ℕ) (hk : 4 ≤ k) (hC : 2 ^ s0 ((k - 3) / 9 + 1) ≤ C)
    (hN : N ≤ 5000 * C ^ 3 * (Nat.size C + 1) ^ 2) : N ^ (k - 3) ≤ C ^ (3 * k) := by
  set m := (k - 3) / 9 + 1 with hm
  set x : ℕ := 5000 * (Nat.size C + 1) ^ 2 with hx
  have hxm : x ^ m ≤ C := polylog_pow m C (by omega) hC
  have hx1 : 1 ≤ x := by
    have : 1 ≤ (Nat.size C + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hx]; omega
  have hkm : k - 3 ≤ 9 * m := by omega
  have h1 : x ^ (k - 3) ≤ C ^ 9 := by
    calc x ^ (k - 3) ≤ x ^ (m * 9) := Nat.pow_le_pow_right hx1 (by omega)
      _ = (x ^ m) ^ 9 := by rw [pow_mul]
      _ ≤ C ^ 9 := Nat.pow_le_pow_left hxm 9
  calc N ^ (k - 3) ≤ (C ^ 3 * x) ^ (k - 3) := by
        apply Nat.pow_le_pow_left
        calc N ≤ _ := hN
          _ = C ^ 3 * x := by rw [hx]; ring
    _ = C ^ (3 * (k - 3)) * x ^ (k - 3) := by rw [mul_pow, ← pow_mul]
    _ ≤ C ^ (3 * (k - 3)) * C ^ 9 := Nat.mul_le_mul_left _ h1
    _ = C ^ (3 * k) := by rw [← pow_add]; congr 1; omega

/-! ## 4. The reduction `red3` -/

/-- **Real exponent for the produced instance.**  For `a` in the domain `WF (aC a) a.2` with
`C0 ε ≤ aC a = |u| + 8`: `C ≥ |V|^(1/3 - ε)` for the instance `(V, M, C) = red3 a`. -/
theorem red3_rpow (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) (a : List Unit × Form)
    (hwf : WF (aC a) a.2) (hC : C0 ε ≤ a.1.length + 8) :
    (((red3 a).1.toFinset.card : ℕ) : ℝ) ^ (1 / 3 - ε) ≤ ((red3 a).2.2 : ℕ) := by
  have h2 : (red3 a).2.2 = aC a := rfl
  have h3 := (red3_correct a hwf).2.2.2.1
  rw [h2] at h3 ⊢
  exact size_rpow ε h0 h1 (aC a) _ hC h3

/-- The reduction relation with the real-exponent size clause: `gap3_red` together with
`C ≥ |V|^(1/3 - ε)` whenever the padded parameter is at least `C0 ε`. -/
def LonelyGapRedExp (ε : ℝ) {α : Type} [Enc α] (Dom : α → Prop) (A : α → Prop) (Cof : α → ℕ) :
    Prop :=
  ∃ f : α → List ℕ × ℕ × ℕ, PTime f ∧ ∀ a, Dom a →
    (A a → GSys.YesInst (f a).1.toFinset (f a).2.1) ∧
    (¬ A a → GSys.NoInst (f a).1.toFinset (f a).2.1 (f a).2.2) ∧
    (f a).1.Nodup ∧ 8 ≤ (f a).2.2 ∧ (f a).2.2 = Cof a ∧
    (C0 ε ≤ Cof a → (((f a).1.toFinset.card : ℕ) : ℝ) ^ (1 / 3 - ε) ≤ (((f a).2.2 : ℕ) : ℝ))

/-- **The exponent-`1/3` gap reduction with a real exponent**: for every `ε ∈ (0, 1/3)` the `PTime`
map `red3` of `gap3_red`, with `C = |u| + 8`, has `C ≥ |V|^(1/3 - ε)` as soon as `|u| + 8 ≥ C0 ε`. -/
theorem gap3_red_exp (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    LonelyGapRedExp ε (fun a : List Unit × Form => WF (aC a) a.2)
      (fun a : List Unit × Form => SatL a.2) (fun a => a.1.length + 8) := by
  refine ⟨red3, ptime_red3, fun a hwf => ?_⟩
  have hc := red3_correct a hwf
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2, rfl, fun hC => ?_⟩
  exact red3_rpow ε h0 h1 a hwf hC

#print axioms aux_pow
#print axioms polylog_pow
#print axioms size_rpow
#print axioms size_le_rpow
#print axioms card_pow_le_nat
#print axioms red3_rpow
#print axioms gap3_red_exp

end LonelyCxGapExp
