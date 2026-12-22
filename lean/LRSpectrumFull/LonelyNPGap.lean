/-
# The long clock lemma and the gap proposition for `C`-systems

Conventions as in `LonelyNP`: `dist1 x` is the distance from `x` to the nearest integer and
`Lonely V δ` says that some real time `t` has `δ ≤ dist1 (t * v)` for every speed `v ∈ V`.

* `long_clock` : if `dist1 (j x) ≥ 1/(C M)` for all `j ≤ N` with `M ∤ j`, where `N ≥ 2 C M`, then
  `x = a/(M b) + θ` with `1 ≤ b ≤ 2C - 1`, `gcd (a, M b) = 1` and `|θ| < 1/(M b N)`.
* `clock_decode` : the same along the chain `g^i j L`, `i ≤ k`; it decodes `t M B L = s + σ` with
  `s` an integer and `|σ| < 1/(2 C M)`, where `B` is divisible by `1, …, 2C - 1`.
* `GSys` : a `C`-system with offsets (a set of primes, a set `Z`, a set `Y` of exclusions
  `(r, q, j)`, the clock data `h, g, k, N, B`); `GSys.V` is its speed set.
  `GSys.complete` (an admissible solution gives a `1/M`-lonely set), `GSys.not_lonely_above`
  (no `δ > 1/M` is achieved), `GSys.sound` (no solution gives no `1/(C M)`-lonely time).
* `GSys.gap_plain`, `GSys.lonely_iff_solvable`, `GSys.promise_plain` : the gap proposition for
  plain systems (offset `1`, moduli `≤ M - 1`); `GSys.promise_offset` : with offsets.
* `YesInst`, `NoInst` : the two sides of the promise, `ML(V) = 1/M` versus `ML(V) < 1/(C M)`.
* `offset_arith`, `Bp_dvd`, `Bp_coprime_hP` : the numerical inequality of the offset lemma and the
  properties of `B' = lcm (1, …, 2C - 1)`.
No complexity classes are formalised here.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPWide

open Finset LonelyNP LonelyNPSharp LonelyNPRegime

namespace LonelyNPGap

/-! ### Basic facts on `dist1` -/

lemma dist1_le_int (y : ℝ) (n : ℤ) : dist1 y ≤ |y - n| := round_le y n

lemma dist1_le_add (x y : ℝ) : dist1 x ≤ dist1 (x + y) + |y| := by
  unfold dist1
  calc |x - round x| ≤ |x - round (x + y)| := round_le x _
    _ = |((x + y) - round (x + y)) - y| := by congr 1; ring
    _ ≤ |(x + y) - round (x + y)| + |y| := abs_sub _ _

/-! ### G1 : the long clock lemma -/

theorem long_clock (M C N : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (hN : 2 * C * M ≤ N) (x : ℝ)
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ N → ¬ M ∣ j → 1 / ((C : ℝ) * M) ≤ dist1 ((j : ℝ) * x)) :
    ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 * C - 1 ∧ Int.gcd a ((M : ℤ) * b) = 1 ∧
      ∃ θ : ℝ, x = (a : ℝ) / (M * b) + θ ∧ |θ| < 1 / ((M : ℝ) * b * N) := by
  have hNpos : 0 < N := by nlinarith
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (2 : ℝ) * C * M ≤ N := by exact_mod_cast hN
  have hNr0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le x hNpos
  have hg : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right _ hk0.ne'
  obtain ⟨g, a, q, hg0, hgcd, hja, hkq⟩ := Int.exists_gcd_one' hg
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hq0 : 0 < q := by
    rcases lt_trichotomy q 0 with h | h | h
    · exfalso; have : (q : ℤ) * g < 0 := by nlinarith
      rw [← hkq] at this; omega
    · rw [h] at hkq; simp at hkq; omega
    · exact h
  have hqg : q ≤ k := by rw [hkq]; nlinarith
  have hqN : q ≤ N := le_trans hqg hkN
  -- |q x - a| < 1/N
  have hqa : |(q : ℝ) * x - a| < 1 / N := by
    have h1 : (k : ℝ) * x - j = ((q : ℝ) * x - a) * g := by
      rw [hkq, hja]; push_cast; ring
    rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)] at hjk
    have h2 : |(q : ℝ) * x - a| ≤ |(q : ℝ) * x - a| * g := by nlinarith [abs_nonneg ((q : ℝ) * x - a)]
    have h3 : 1 / ((N : ℝ) + 1) < 1 / N := one_div_lt_one_div_of_lt hNr0 (by linarith)
    linarith
  -- q is a multiple of M
  obtain ⟨qn, rfl⟩ : ∃ qn : ℕ, q = qn := ⟨q.toNat, (Int.toNat_of_nonneg hq0.le).symm⟩
  have hqn0 : 0 < qn := by exact_mod_cast hq0
  have hMq : M ∣ qn := by
    by_contra hnd
    have h1 := hx qn hqn0 (by exact_mod_cast hqN) hnd
    have h2 := dist1_le_int ((qn : ℝ) * x) a
    have h3 : 1 / (N : ℝ) ≤ 1 / (2 * C * M) :=
      one_div_le_one_div_of_le (by positivity) hNr
    have h4 : 1 / ((C : ℝ) * M) = 2 * (1 / (2 * C * M)) := by field_simp
    have h5 : 0 < 1 / (2 * (C : ℝ) * M) := by positivity
    push_cast at hqa h2
    linarith
  obtain ⟨b, hb⟩ := hMq
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hqr : (qn : ℝ) = M * b := by rw [hb]; push_cast; ring
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hMb : (0 : ℝ) < M * b := by positivity
  have hgcd' : Int.gcd a ((M : ℤ) * b) = 1 := by
    have : ((M : ℤ) * b) = (qn : ℤ) := by rw [hb]; push_cast; ring
    rw [this]; exact hgcd
  -- the inverse
  obtain ⟨u, v, huv⟩ : IsCoprime a (qn : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rw [← hgcd']
    congr 1; rw [hb]; push_cast; ring
  set j0 : ℕ := (u % (qn : ℤ)).toNat with hj0
  have hj0c : (j0 : ℤ) = u % (qn : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hqn0.ne'))
  have hj0lt : j0 < qn := by
    have := Int.emod_lt_of_pos u (by exact_mod_cast hqn0 : (0 : ℤ) < qn)
    rw [← hj0c] at this; exact_mod_cast this
  have hj0a : ∃ m : ℤ, (j0 : ℤ) * a = 1 + m * qn := by
    refine ⟨-(v) - (u / qn) * a, ?_⟩
    have h1 : (j0 : ℤ) = u - (qn : ℤ) * (u / qn) := by rw [hj0c]; have := Int.emod_add_mul_ediv u (qn : ℤ); linarith [Int.mul_ediv_add_emod u (qn : ℤ)]
    rw [h1]; nlinarith [huv]
  obtain ⟨m, hm⟩ := hj0a
  have hj0pos : 1 ≤ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · exfalso; rw [h] at hm; simp at hm
      have : (qn : ℤ) ∣ 1 := ⟨-m, by linarith⟩
      have h1 : qn ∣ 1 := by exact_mod_cast this
      have := Nat.le_of_dvd one_pos h1
      have h2 : M ≤ qn := by rw [hb]; nlinarith
      omega
    · exact h
  have hMj0 : ¬ M ∣ j0 := by
    intro hd
    have h1 : (M : ℤ) ∣ (j0 : ℤ) * a := Dvd.dvd.mul_right (by exact_mod_cast hd) _
    have h2 : (M : ℤ) ∣ (m * qn : ℤ) := ⟨m * b, by rw [hb]; push_cast; ring⟩
    have h3 : (M : ℤ) ∣ 1 := by
      have := dvd_sub h1 h2
      rwa [hm, add_sub_cancel_right] at this
    have : M ∣ 1 := by exact_mod_cast h3
    have := Nat.le_of_dvd one_pos this
    omega
  have hj0N : j0 ≤ N := by omega
  have hdist := hx j0 hj0pos hj0N hMj0
  set θ : ℝ := x - (a : ℝ) / (M * b) with hθ
  have hθq : |θ| < 1 / ((M : ℝ) * b * N) := by
    have h1 : θ = ((qn : ℝ) * x - a) / (M * b) := by
      rw [hθ, hqr]; field_simp
    rw [h1, abs_div, abs_of_pos hMb, div_lt_iff₀ hMb]
    calc |(qn : ℝ) * x - a| < 1 / N := hqa
      _ = 1 / (M * b * N) * (M * b) := by field_simp
  -- distance of j0 x
  have hj0x : (j0 : ℝ) * x = m + (1 / (M * b) + j0 * θ) := by
    have h1 : (j0 : ℝ) * a = 1 + m * qn := by exact_mod_cast hm
    rw [hθ]; rw [hqr] at h1
    field_simp
    linear_combination h1
  have hd2 : dist1 ((j0 : ℝ) * x) ≤ 1 / (M * b) + |(j0 : ℝ) * θ| := by
    have := dist1_le_int ((j0 : ℝ) * x) m
    rw [hj0x] at this ⊢
    refine this.trans ?_
    have e : (m : ℝ) + (1 / (M * b) + j0 * θ) - m = 1 / (M * b) + j0 * θ := by ring
    rw [e]
    calc |1 / ((M : ℝ) * b) + j0 * θ| ≤ |1 / ((M : ℝ) * b)| + |(j0 : ℝ) * θ| := abs_add_le _ _
      _ = _ := by rw [abs_of_pos (by positivity)]
  have hj0r : (j0 : ℝ) ≤ M * b := by
    rw [← hqr]; exact_mod_cast hj0lt.le
  have hj0θ : |(j0 : ℝ) * θ| < 1 / N := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (j0 : ℝ) * |θ| ≤ (M * b) * |θ| := mul_le_mul_of_nonneg_right hj0r (abs_nonneg _)
    have h2 : (M * b : ℝ) * |θ| < (M * b) * (1 / (M * b * N)) := mul_lt_mul_of_pos_left hθq hMb
    have h3 : (M * b : ℝ) * (1 / (M * b * N)) = 1 / N := by field_simp
    linarith
  have hfin : 1 / ((C : ℝ) * M) < 1 / (M * b) + 1 / (2 * C * M) := by
    have h3 : 1 / (N : ℝ) ≤ 1 / (2 * C * M) := one_div_le_one_div_of_le (by positivity) hNr
    linarith
  have hb2 : b ≤ 2 * C - 1 := by
    by_contra hcon
    have h1 : (2 * (C : ℝ)) ≤ b := by
      have : 2 * C ≤ b := by omega
      exact_mod_cast this
    have h2 : 1 / ((M : ℝ) * b) ≤ 1 / (2 * C * M) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h4 : 1 / ((C : ℝ) * M) = 2 * (1 / (2 * C * M)) := by field_simp
    have h5 : 0 < 1 / (2 * (C : ℝ) * M) := by positivity
    linarith
  exact ⟨a, b, hb1, hb2, hgcd', θ, by rw [hθ]; ring, hθq⟩


/-- One step of the chain: if `x₂ = g x₁` and both are close to fractions with denominators
`M b₁`, `M b₂`, then the errors satisfy `θ₂ = g θ₁`. -/
lemma chain_step (M E g N : ℕ) (hM : 2 ≤ M) (hE : 1 ≤ E) (hN : (g + 1) * E ^ 2 ≤ N)
    (a1 a2 : ℤ) (b1 b2 : ℕ) (hb1 : 1 ≤ b1) (hb1' : b1 ≤ E) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ E)
    (θ1 θ2 : ℝ) (hθ1 : |θ1| < 1 / ((M : ℝ) * b1 * N)) (hθ2 : |θ2| < 1 / ((M : ℝ) * b2 * N))
    (h : (a2 : ℝ) / (M * b2) + θ2 = g * ((a1 : ℝ) / (M * b1) + θ1)) : θ2 = g * θ1 := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hb1r : (1 : ℝ) ≤ b1 := by exact_mod_cast hb1
  have hb2r : (1 : ℝ) ≤ b2 := by exact_mod_cast hb2
  have hb1e : (b1 : ℝ) ≤ E := by exact_mod_cast hb1'
  have hb2e : (b2 : ℝ) ≤ E := by exact_mod_cast hb2'
  have hNr : ((g : ℝ) + 1) * (E : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
  have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < ((g : ℝ) + 1) * (E : ℝ) ^ 2 := by positivity
    linarith
  have hn : ((g * a1 * b2 - a2 * b1 : ℤ) : ℝ) = M * b1 * b2 * (θ2 - g * θ1) := by
    push_cast
    field_simp at h ⊢
    linear_combination (-(1 : ℝ)) * h
  set n : ℤ := g * a1 * b2 - a2 * b1 with hndef
  have hlt : |(n : ℝ)| < 1 := by
    rw [hn, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M * b1 * b2)]
    have h1 : |θ2 - g * θ1| ≤ |θ2| + g * |θ1| := by
      calc |θ2 - g * θ1| ≤ |θ2| + |(g : ℝ) * θ1| := abs_sub _ _
        _ = |θ2| + g * |θ1| := by rw [abs_mul, abs_of_nonneg hgr]
    have h2 : |θ2| + g * |θ1| < 1 / ((M : ℝ) * b2 * N) + g * (1 / ((M : ℝ) * b1 * N)) := by
      have : (g : ℝ) * |θ1| ≤ g * (1 / ((M : ℝ) * b1 * N)) :=
        mul_le_mul_of_nonneg_left hθ1.le hgr
      linarith
    have h3 : (M : ℝ) * b1 * b2 * (1 / ((M : ℝ) * b2 * N) + g * (1 / ((M : ℝ) * b1 * N))) =
        ((b1 : ℝ) + g * b2) / N := by field_simp
    have h4 : (M : ℝ) * b1 * b2 * |θ2 - g * θ1| <
        (M : ℝ) * b1 * b2 * (1 / ((M : ℝ) * b2 * N) + g * (1 / ((M : ℝ) * b1 * N))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) (by positivity)
    rw [h3] at h4
    have h5 : ((b1 : ℝ) + g * b2) / N ≤ 1 := by
      rw [div_le_one hNpos]
      have hE2 : (E : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
      have e1 : (b1 : ℝ) ≤ (E : ℝ) ^ 2 := hb1e.trans hE2
      have e2 : (g : ℝ) * b2 ≤ g * (E : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hb2e.trans hE2) hgr
      nlinarith
    linarith
  have hn0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hlt
    have := abs_lt.1 this
    omega
  have : (M : ℝ) * b1 * b2 * (θ2 - g * θ1) = 0 := by rw [← hn, hn0]; simp
  have hpos : (M : ℝ) * b1 * b2 ≠ 0 := by positivity
  have := (mul_eq_zero.1 this).resolve_left hpos
  linarith

theorem clock_decode (M C N g k B : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (hN : 2 * C * M ≤ N)
    (hg : 1 ≤ g) (hchain : 1 ≤ k → (g + 1) * (2 * C - 1) ^ 2 ≤ N)
    (hBd : ∀ b : ℕ, 1 ≤ b → b ≤ 2 * C - 1 → b ∣ B) (hNB : 2 * C * M * B ≤ N * g ^ k) (y : ℝ)
    (hx : ∀ i : ℕ, i ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ N → ¬ M ∣ j →
      1 / ((C : ℝ) * M) ≤ dist1 (((g ^ i * j : ℕ) : ℝ) * y)) :
    ∃ s : ℤ, ∃ σ : ℝ, (M : ℝ) * B * y = s + σ ∧ |σ| < 1 / (2 * (C : ℝ) * M) := by
  have hex : ∀ i : ℕ, ∃ a : ℤ, ∃ b : ℕ, ∃ θ : ℝ, i ≤ k →
      (1 ≤ b ∧ b ≤ 2 * C - 1 ∧ (g : ℝ) ^ i * y = (a : ℝ) / (M * b) + θ ∧
        |θ| < 1 / ((M : ℝ) * b * N)) := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨a, b, hb1, hb2, -, θ, hxθ, hθ⟩ := long_clock M C N hM hC hN ((g : ℝ) ^ i * y)
        (fun j h1 h2 h3 => by
          have := hx i hi j h1 h2 h3
          push_cast at this
          rw [show (j : ℝ) * ((g : ℝ) ^ i * y) = (g : ℝ) ^ i * j * y by ring]
          exact this)
      exact ⟨a, b, θ, fun _ => ⟨hb1, hb2, hxθ, hθ⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hi⟩
  choose a b θ h using hex
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hθk : ∀ i : ℕ, i ≤ k → θ i = (g : ℝ) ^ i * θ 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hik : i ≤ k := by omega
      obtain ⟨hb1, hb1', hx1, hθ1⟩ := h i hik
      obtain ⟨hb2, hb2', hx2, hθ2⟩ := h (i + 1) hi
      have hE : 1 ≤ 2 * C - 1 := by omega
      have key := chain_step M (2 * C - 1) g N hM hE (hchain (by omega)) (a i) (a (i + 1))
        (b i) (b (i + 1)) hb1 hb1' hb2 hb2' (θ i) (θ (i + 1)) hθ1 hθ2 (by
          rw [← hx1, ← hx2]; rw [pow_succ]; ring)
      rw [key, ih hik, pow_succ]; ring
  obtain ⟨hb1, hb1', hx0, hθ0⟩ := h 0 (Nat.zero_le _)
  obtain ⟨hbk1, hbk', hxk, hθkb⟩ := h k le_rfl
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (2 : ℝ) * C * M ≤ N := by exact_mod_cast hN
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hNpos : (0 : ℝ) < N := by nlinarith
  have hgk : (1 : ℝ) ≤ (g : ℝ) ^ k := one_le_pow₀ hgr
  have hgk0 : (0 : ℝ) < (g : ℝ) ^ k := by linarith
  -- bound on θ 0
  have hθ0b : |θ 0| < 1 / ((M : ℝ) * N * (g : ℝ) ^ k) := by
    have h1 : |θ k| = (g : ℝ) ^ k * |θ 0| := by
      rw [hθk k le_rfl, abs_mul, abs_of_pos hgk0]
    have hbk1r : (1 : ℝ) ≤ b k := by exact_mod_cast hbk1
    have h2 : 1 / ((M : ℝ) * b k * N) ≤ 1 / ((M : ℝ) * N) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos (by linarith : (0 : ℝ) < M) hNpos])
    have h3 : (g : ℝ) ^ k * |θ 0| < 1 / ((M : ℝ) * N) := by linarith
    rw [lt_div_iff₀ (by positivity)]
    have : |θ 0| < 1 / ((M : ℝ) * N) / (g : ℝ) ^ k := by
      rw [lt_div_iff₀ hgk0]; linarith
    calc |θ 0| * ((M : ℝ) * N * (g : ℝ) ^ k) = |θ 0| * (g : ℝ) ^ k * (M * N) := by ring
      _ < 1 / ((M : ℝ) * N) * (M * N) := by
        apply mul_lt_mul_of_pos_right _ (by positivity); linarith
      _ = 1 := by field_simp
  obtain ⟨B1, hB1⟩ := hBd (b 0) hb1 hb1'
  refine ⟨B1 * a 0, M * B * θ 0, ?_, ?_⟩
  · have hb0 : (0 : ℝ) < b 0 := by exact_mod_cast hb1
    have hBr : (B : ℝ) = b 0 * B1 := by rw [hB1]; push_cast; ring
    have : (g : ℝ) ^ 0 * y = y := by simp
    rw [this] at hx0
    rw [hx0, hBr]
    push_cast
    field_simp
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M * B)]
    have hBr : (B : ℝ) * (2 * C * M) ≤ N * (g : ℝ) ^ k := by
      have : ((2 * C * M * B : ℕ) : ℝ) ≤ ((N * g ^ k : ℕ) : ℝ) := by exact_mod_cast hNB
      push_cast at this; linarith
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have h1 : (M : ℝ) * B * |θ 0| ≤ M * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left hθ0b.le (by positivity)
    have h2 : (M : ℝ) * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) = B / (N * (g : ℝ) ^ k) := by
      field_simp
    have h3 : (B : ℝ) / (N * (g : ℝ) ^ k) ≤ 1 / (2 * C * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    -- strictness from hθ0b
    have h4 : (M : ℝ) * B * |θ 0| < M * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) ∨ (B : ℝ) = 0 := by
      rcases eq_or_lt_of_le hB0 with h0 | h0
      · right; exact h0.symm
      · left; exact mul_lt_mul_of_pos_left hθ0b (by positivity)
    rcases h4 with h4 | h4
    · linarith
    · rw [h4]; simp; positivity


/-! ### Chinese remainder helper -/

lemma crt2 (m n : ℕ) (hmn : Nat.Coprime m n) (u v : ℤ) :
    ∃ a : ℤ, a ≡ u [ZMOD m] ∧ a ≡ v [ZMOD n] := by
  have h1 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hmn
  obtain ⟨m', n', h⟩ := h1
  refine ⟨u * (n' * n) + v * (m' * m), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨m' * (u - v), by linear_combination (-u) * h⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨n' * (v - u), by linear_combination (-v) * h⟩

lemma dist1_cong (n m : ℤ) (D : ℕ) (hD : 0 < D) (h : n ≡ m [ZMOD D]) :
    dist1 ((n : ℝ) / D) = dist1 ((m : ℝ) / D) := by
  obtain ⟨e, he⟩ := Int.modEq_iff_dvd.1 h
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : (m : ℝ) / D = (n : ℝ) / D + (e : ℤ) := by
    have h1 : (m : ℝ) = n + D * e := by
      have : m - n = D * e := he
      have h2 : (m : ℝ) - n = D * e := by exact_mod_cast this
      linarith
    rw [h1]; field_simp
  rw [this, dist1_add_int]

lemma dist1_le_of_mod (n y : ℤ) (D : ℕ) (hD : 0 < D) (h : n ≡ y [ZMOD D]) :
    dist1 ((n : ℝ) / D) ≤ |(y : ℝ)| / D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [dist1_cong n y D hD h]
  have := dist1_le_int ((y : ℝ) / D) 0
  simp only [Int.cast_zero, sub_zero, abs_div, abs_of_pos hD0] at this
  exact this

/-! ### The systems -/

open Classical in
/-- The offset multiplier: the residue modulo `h q` of `z j c₀`, where `c₀ ≡ 1 (h)`, `c₀ r ≡ 1 (q)`;
for `j = 1` this is the integer `c_{z,r,q}` of the paper. -/
noncomputable def coff (h : ℕ) (r : ℤ) (q j z : ℕ) : ℕ := (z * j * cfun h r q) % (h * q)

lemma coff_lt (h : ℕ) (r : ℤ) (q j z : ℕ) (hq : 0 < h * q) : coff h r q j z < h * q :=
  Nat.mod_lt _ hq

lemma coff_modeq (h : ℕ) (r : ℤ) (q j z : ℕ) :
    (coff h r q j z : ℤ) ≡ (z : ℤ) * j * cfun h r q [ZMOD ((h * q : ℕ) : ℤ)] := by
  have : coff h r q j z ≡ z * j * cfun h r q [MOD h * q] := Nat.mod_modEq _ _
  have := Int.natCast_modEq_iff.2 this
  push_cast at this
  exact this

/-- A system of incongruences with offsets (the extended `C`-system of the paper), together with the
data `h, g, k, N, B` of the clock.  `Y` is a set of triples `(r, q, j)`: the exclusion `x ≢ r (mod q)`
with offset `j`; `j = 1` is the unoffset exclusion. -/
structure GSys where
  C : ℕ
  M : ℕ
  h : ℕ
  g : ℕ
  k : ℕ
  N : ℕ
  B : ℕ
  P : Finset ℕ
  Z : Finset ℕ
  Y : Finset (ℤ × ℕ × ℕ)
  hC : 1 ≤ C
  hM : 4 ≤ M
  hh : h.Prime
  hhb : 4 * C * (2 * C + 1) * M ≤ h
  hPp : ∀ p ∈ P, p.Prime
  hP2C : ∀ p ∈ P, 2 * C < p
  hPM : ∀ p ∈ P, p ≤ M
  hPd : ∀ p ∈ P, ¬ p ∣ M
  hZP : Z ⊆ P
  hY : ∀ y ∈ Y, (∃ Q ⊆ P, y.2.1 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2.1 ∧ IsCoprime y.1 (y.2.1 : ℤ) ∧
    1 ≤ y.2.2 ∧ 2 * C * M * y.2.2 < h * y.2.1
  hg : 1 ≤ g
  hgM : Nat.Coprime g M
  hN : 2 * C * M ≤ N
  hchain : 1 ≤ k → (g + 1) * (2 * C - 1) ^ 2 ≤ N
  hBd : ∀ b : ℕ, 1 ≤ b → b ≤ 2 * C - 1 → b ∣ B
  hBc : Nat.Coprime B (h * ∏ p ∈ P, p)
  hNB : 2 * C * M * B ≤ N * g ^ k

namespace GSys

variable (S : GSys)

def Pr : ℕ := ∏ p ∈ S.P, p

def L : ℕ := S.h * S.Pr

/-- `x` is a solution: `p ∤ x` for `p ∈ Z` and `x ≢ r (mod q)` for `(r, q, j) ∈ Y`. -/
def Solves (x : ℤ) : Prop :=
  (∀ p ∈ S.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ y ∈ S.Y, ¬ x ≡ y.1 [ZMOD y.2.1])

/-- Admissibility of a solution `x` at one exclusion `y = (r, q, j)` (equation `eq:adm` of the paper). -/
def AdmAt (y : ℤ × ℕ × ℕ) (x : ℤ) : Prop :=
  ∀ z : ℕ, 1 ≤ z → z ≤ 2 * S.C → ∀ u : ℤ, u ≡ 1 [ZMOD S.h] → u * y.1 ≡ x [ZMOD y.2.1] →
    1 / (S.M : ℝ) ≤ dist1 (((z : ℤ) * y.2.2 * u : ℤ) / ((S.h * y.2.1 : ℕ) : ℝ))

/-- Admissibility of a solution: admissible at every exclusion. -/
def Adm (x : ℤ) : Prop := ∀ y ∈ S.Y, S.AdmAt y x

def Vclock : Finset ℕ :=
  (((range (S.k + 1) ×ˢ Icc 1 S.N)).filter (fun ij => ¬ S.M ∣ ij.2)).image
    (fun ij => S.g ^ ij.1 * ij.2 * S.L)

def Vref : Finset ℕ :=
  ((Icc 1 ((S.h - 1) / 2)).filter (fun c => S.h ≤ S.M * c)).image
    (fun c => c * S.M * S.B * S.Pr)

def VZ : Finset ℕ := S.Z.image (fun p => S.M * S.B * S.h * (S.Pr / p))

noncomputable def VY : Finset ℕ :=
  S.Y.biUnion (fun y => (Icc 1 (2 * S.C)).image
    (fun z => coff S.h y.1 y.2.1 y.2.2 z * S.M * S.B * (S.Pr / y.2.1)))

/-- The speed set. -/
noncomputable def V : Finset ℕ := S.Vclock ∪ S.Vref ∪ S.VZ ∪ S.VY

lemma mem_V_iff (v : ℕ) :
    v ∈ S.V ↔
      (∃ i, i ≤ S.k ∧ ∃ j, 1 ≤ j ∧ j ≤ S.N ∧ ¬ S.M ∣ j ∧ v = S.g ^ i * j * S.L) ∨
      (∃ c, 1 ≤ c ∧ 2 * c < S.h ∧ S.h ≤ S.M * c ∧ v = c * S.M * S.B * S.Pr) ∨
      (∃ p ∈ S.Z, v = S.M * S.B * S.h * (S.Pr / p)) ∨
      (∃ y ∈ S.Y, ∃ z, 1 ≤ z ∧ z ≤ 2 * S.C ∧
        v = coff S.h y.1 y.2.1 y.2.2 z * S.M * S.B * (S.Pr / y.2.1)) := by
  simp only [V, Vclock, Vref, VZ, VY, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion]
  constructor
  · rintro (((⟨⟨i, j⟩, ⟨⟨hi, hj1, hj2⟩, hd⟩, rfl⟩ | ⟨c, ⟨⟨hc1, hc2⟩, hc3⟩, rfl⟩) | ⟨p, hp, rfl⟩) |
      ⟨y, hy, z, ⟨hz1, hz2⟩, rfl⟩)
    · exact Or.inl ⟨i, by omega, j, hj1, hj2, hd, rfl⟩
    · exact Or.inr (Or.inl ⟨c, hc1, by omega, hc3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, z, hz1, hz2, rfl⟩))
  · rintro (⟨i, hi, j, hj1, hj2, hd, rfl⟩ | ⟨c, hc1, hc2, hc3, rfl⟩ | ⟨p, hp, rfl⟩ |
      ⟨y, hy, z, hz1, hz2, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨⟨i, j⟩, ⟨⟨by omega, hj1, hj2⟩, hd⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨c, ⟨⟨hc1, by omega⟩, hc3⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨y, hy, z, ⟨hz1, hz2⟩, rfl⟩

lemma Pr_pos : 0 < S.Pr := by
  unfold Pr
  exact Finset.prod_pos (fun p hp => (S.hPp p hp).pos)

lemma hpos : 0 < S.h := S.hh.pos

lemma M_pos : 0 < S.M := by have := S.hM; omega

lemma M_lt_h : S.M < S.h := by
  have := S.hM
  have h1 : 4 * S.C * (2 * S.C + 1) * S.M ≤ S.h := S.hhb
  have h2 : 1 ≤ S.C := S.hC
  have h3 : 12 ≤ 4 * S.C * (2 * S.C + 1) := by nlinarith
  have := Nat.mul_le_mul_right S.M h3
  omega

lemma coprime_h_Pr : Nat.Coprime S.h S.Pr := by
  unfold Pr
  apply Nat.Coprime.prod_right
  intro p hp
  have hpM := S.hPM p hp
  have := S.M_lt_h
  exact (Nat.coprime_primes S.hh (S.hPp p hp)).2 (by omega)

lemma coprime_M_h : Nat.Coprime S.M S.h := by
  have := S.M_lt_h
  have := S.M_pos
  exact ((Nat.Prime.coprime_iff_not_dvd S.hh).2 (fun hd => by
    have := Nat.le_of_dvd S.M_pos hd; omega)).symm

lemma coprime_M_Pr : Nat.Coprime S.M S.Pr := by
  unfold Pr
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((Nat.Prime.coprime_iff_not_dvd (S.hPp p hp)).2 (S.hPd p hp)).symm

lemma coprime_M_L : Nat.Coprime S.M S.L := Nat.Coprime.mul_right S.coprime_M_h S.coprime_M_Pr

lemma coprime_B_L : Nat.Coprime S.B S.L := S.hBc

lemma L_pos : 0 < S.L := Nat.mul_pos S.hpos S.Pr_pos

lemma q_dvd_Pr (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) : y.2.1 ∣ S.Pr := by
  obtain ⟨Q, hQ, hq⟩ := (S.hY y hy).1
  rw [hq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hQ

lemma q_pos (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) : 0 < y.2.1 := by have := (S.hY y hy).2.1; omega

lemma coprime_h_q (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) : Nat.Coprime S.h y.2.1 :=
  Nat.Coprime.coprime_dvd_right (S.q_dvd_Pr y hy) S.coprime_h_Pr

lemma p_dvd_Pr (p : ℕ) (hp : p ∈ S.P) : p ∣ S.Pr := Finset.dvd_prod_of_mem _ hp

lemma B_pos : 0 < S.B := by
  rcases Nat.eq_zero_or_pos S.B with h | h
  · exfalso
    have := S.hBc
    rw [h, Nat.coprime_zero_left] at this
    have e : S.h * ∏ p ∈ S.P, p = S.h * S.Pr := rfl
    rw [e] at this
    nlinarith [S.hh.two_le, S.Pr_pos]
  · exact h

/-- The integer `a` of the paper: `a ≡ 1 (M)`, `B a ≡ 1 (h)`, `B a ≡ x (Pr)`. -/
lemma exists_a (x : ℤ) :
    ∃ a : ℤ, a ≡ 1 [ZMOD S.M] ∧ (S.B : ℤ) * a ≡ 1 [ZMOD S.h] ∧ (S.B : ℤ) * a ≡ x [ZMOD S.Pr] := by
  have hBL : IsCoprime (S.B : ℤ) (S.L : ℤ) := Nat.isCoprime_iff_coprime.2 S.coprime_B_L
  obtain ⟨a0, b0, hab⟩ := hBL
  obtain ⟨n, hn1, hn2⟩ := crt2 S.Pr S.h S.coprime_h_Pr.symm x 1
  obtain ⟨a, ha1, ha2⟩ := crt2 S.L S.M S.coprime_M_L.symm (a0 * n) 1
  have hBa : (S.B : ℤ) * a ≡ n [ZMOD S.L] := by
    have h1 : (S.B : ℤ) * a ≡ S.B * (a0 * n) [ZMOD S.L] := ha1.mul_left _
    have h2 : (S.B : ℤ) * (a0 * n) ≡ n [ZMOD S.L] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨n * b0, by linear_combination (-n) * hab⟩
    exact h1.trans h2
  have hdh : ((S.h : ℕ) : ℤ) ∣ (S.L : ℤ) := by unfold L; push_cast; exact Dvd.intro _ rfl
  have hdP : ((S.Pr : ℕ) : ℤ) ∣ (S.L : ℤ) := by unfold L; push_cast; exact Dvd.intro_left _ rfl
  exact ⟨a, ha2, (Int.ModEq.of_dvd hdh hBa).trans hn2, (Int.ModEq.of_dvd hdP hBa).trans hn1⟩


/-! ### G2/G3 : completeness -/

lemma ge_clock (a : ℤ) (ha : a ≡ 1 [ZMOD S.M]) (i j : ℕ) (hd : ¬ S.M ∣ j) :
    1 / (S.M : ℝ) ≤ dist1 (((a * ((S.g ^ i * j : ℕ) : ℤ) : ℤ) : ℝ) / (S.M : ℕ)) := by
  have := dist1_ge_of_int (a * ((S.g ^ i * j : ℕ) : ℤ)) S.M S.M_pos 1 (fun k => ?_)
  · simpa using this
  · apply Int.one_le_abs
    intro h0
    have hMa : IsCoprime (S.M : ℤ) a := by
      obtain ⟨m', hm'⟩ := Int.modEq_iff_dvd.1 ha.symm
      exact ⟨-m', 1, by linear_combination hm'⟩
    have hMg : IsCoprime (S.M : ℤ) ((S.g ^ i : ℕ) : ℤ) := by
      have : Nat.Coprime S.M (S.g ^ i) := (S.hgM.symm).pow_right i
      exact Nat.isCoprime_iff_coprime.2 this
    have hdvd : (S.M : ℤ) ∣ a * ((S.g ^ i * j : ℕ) : ℤ) := ⟨k, by linarith⟩
    have h1 := hMa.dvd_of_dvd_mul_left hdvd
    have h1' : (S.M : ℤ) ∣ ((S.g ^ i : ℕ) : ℤ) * (j : ℤ) := by
      have := h1; push_cast at this ⊢; exact this
    have h2 := hMg.dvd_of_dvd_mul_left h1'
    exact hd (by exact_mod_cast h2)

lemma ge_ref (s : ℤ) (hs : s ≡ 1 [ZMOD S.h]) (c : ℕ) (hc2 : 2 * c < S.h) (hc3 : S.h ≤ S.M * c) :
    1 / (S.M : ℝ) ≤ dist1 (((s * c : ℤ) : ℝ) / (S.h : ℕ)) := by
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have key := dist1_ge_of_int (s * c) S.h S.hpos c (fun k => ?_)
  · refine le_trans ?_ key
    rw [div_le_div_iff₀ hMr hhr]
    have : (S.h : ℝ) ≤ S.M * c := by exact_mod_cast hc3
    linarith
  · obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 hs.symm
    have e : s * (c : ℤ) - k * (S.h : ℤ) = c + (S.h : ℤ) * ((w * c) - k) := by
      have : s = 1 + S.h * w := by linarith
      rw [this]; ring
    rw [e]
    exact abs_ge_of_lt c S.h (by positivity) (by exact_mod_cast hc2) _

lemma ge_Z (s x : ℤ) (hsx : s ≡ x [ZMOD S.Pr]) (p : ℕ) (hp : p ∈ S.P) (hpx : ¬ (p : ℤ) ∣ x)
    (hpM : p ≤ S.M) : 1 / (S.M : ℝ) ≤ dist1 ((s : ℝ) / p) := by
  have hp0 : 0 < p := (S.hPp p hp).pos
  have key := dist1_ge_of_int s p hp0 1 (fun k => ?_)
  · refine le_trans ?_ key
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
    have : (p : ℝ) ≤ S.M := by exact_mod_cast hpM
    push_cast
    rw [div_le_div_iff₀ hMr hpr]; linarith
  · apply Int.one_le_abs
    intro h0
    apply hpx
    have h1 : (p : ℤ) ∣ s := ⟨k, by linarith⟩
    have h2 : (p : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast S.p_dvd_Pr p hp
    have h3 : (p : ℤ) ∣ x - s := dvd_trans h2 (Int.modEq_iff_dvd.1 hsx)
    have := dvd_add h3 h1
    simpa using this

theorem complete (x : ℤ) (hx : S.Solves x) (hadm : S.Adm x) : Lonely S.V (1 / (S.M : ℝ)) := by
  obtain ⟨a, ha1, ha2, ha3⟩ := S.exists_a x
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hPr : (0 : ℝ) < S.Pr := by exact_mod_cast S.Pr_pos
  have hLe : (S.L : ℝ) = S.h * S.Pr := by unfold L; push_cast; ring
  refine ⟨(a : ℝ) / (S.M * S.L), fun v hv => ?_⟩
  rcases (S.mem_V_iff v).1 hv with ⟨i, hi, j, hj1, hj2, hd, rfl⟩ | ⟨c, hc1, hc2, hc3, rfl⟩ |
    ⟨p, hp, rfl⟩ | ⟨y, hy, z, hz1, hz2, rfl⟩
  · have e : (a : ℝ) / (S.M * S.L) * ((S.g ^ i * j * S.L : ℕ) : ℝ) =
        ((a * ((S.g ^ i * j : ℕ) : ℤ) : ℤ) : ℝ) / (S.M : ℕ) := by
      push_cast; field_simp
    rw [e]; exact S.ge_clock a ha1 i j hd
  · have e : (a : ℝ) / (S.M * S.L) * ((c * S.M * S.B * S.Pr : ℕ) : ℝ) =
        ((((S.B : ℤ) * a) * c : ℤ) : ℝ) / (S.h : ℕ) := by
      rw [hLe]; push_cast; field_simp
    rw [e]; exact S.ge_ref _ ha2 c hc2 hc3
  · have hpP : p ∈ S.P := S.hZP hp
    obtain ⟨e', he'⟩ := S.p_dvd_Pr p hpP
    have hp0 : 0 < p := (S.hPp p hpP).pos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have hdiv : S.Pr / p = e' := by rw [he']; exact Nat.mul_div_cancel_left e' hp0
    have he'r : (S.Pr : ℝ) = p * e' := by exact_mod_cast he'
    have he0 : (0 : ℝ) < e' := by
      have : 0 < S.Pr := S.Pr_pos
      rw [he'] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have e : (a : ℝ) / (S.M * S.L) * ((S.M * S.B * S.h * (S.Pr / p) : ℕ) : ℝ) =
        (((S.B : ℤ) * a : ℤ) : ℝ) / p := by
      rw [hdiv, hLe, he'r]; push_cast; field_simp
    rw [e]
    exact S.ge_Z _ x ha3 p hpP (hx.1 p hp) (S.hPM p hpP)
  · obtain ⟨r, q, j⟩ := y
    have hyq := S.hY (r, q, j) hy
    have hq0 : 0 < q := S.q_pos (r, q, j) hy
    have hqd := S.q_dvd_Pr (r, q, j) hy
    obtain ⟨f, hf⟩ := hqd
    have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
    have hdiv : S.Pr / q = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    have hfr : (S.Pr : ℝ) = q * f := by exact_mod_cast hf
    have hcop := S.coprime_h_q (r, q, j) hy
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hyq.2.2.1
    set c0 := cfun S.h r q with hc0
    have e : (a : ℝ) / (S.M * S.L) * ((coff S.h r q j z * S.M * S.B * (S.Pr / q) : ℕ) : ℝ) =
        ((((S.B : ℤ) * a) * (coff S.h r q j z : ℕ) : ℤ) : ℝ) / ((S.h * q : ℕ) : ℝ) := by
      rw [hdiv, hLe, hfr]; push_cast
      have hf0 : (f : ℝ) ≠ 0 := by
        have : 0 < S.Pr := S.Pr_pos
        rw [hf] at this
        exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
      field_simp
    rw [e]
    have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
    set u : ℤ := (c0 : ℤ) * ((S.B : ℤ) * a) with hu
    have hmod : (((S.B : ℤ) * a) * (coff S.h r q j z : ℕ) : ℤ) ≡ (z : ℤ) * j * u [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have h1 := (coff_modeq S.h r q j z).mul_left ((S.B : ℤ) * a)
      have h2 : ((S.B : ℤ) * a) * ((z : ℤ) * j * c0) = (z : ℤ) * j * u := by rw [hu]; ring
      rw [h2] at h1
      exact h1
    rw [dist1_cong _ _ (S.h * q) hD hmod]
    have hc0h : (c0 : ℤ) ≡ 1 [ZMOD S.h] := by
      have : c0 ≡ 1 [MOD S.h] := by
        unfold Nat.ModEq; rw [hcmod, Nat.mod_eq_of_lt S.hh.one_lt]
      exact_mod_cast Int.natCast_modEq_iff.2 this
    have hu1 : u ≡ 1 [ZMOD S.h] := by
      have := hc0h.mul ha2
      rw [hu]; simpa using this
    have hqPr : ((q : ℕ) : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast (⟨f, hf⟩ : q ∣ S.Pr)
    have hu2 : u * r ≡ x [ZMOD q] := by
      have h1 : u * r = ((S.B : ℤ) * a) * ((c0 : ℤ) * r) := by rw [hu]; ring
      have h2 : ((S.B : ℤ) * a) * ((c0 : ℤ) * r) ≡ ((S.B : ℤ) * a) * 1 [ZMOD q] := hcr.mul_left _
      rw [h1]
      exact h2.trans (by simpa using Int.ModEq.of_dvd hqPr ha3)
    exact hadm (r, q, j) hy z hz1 hz2 u hu1 hu2

/-- The clock gives `ML(V) ≤ 1/M`: no `δ ∈ (1/M, 1]` is achieved. -/
theorem not_lonely_above (δ : ℝ) (h1 : 1 / (S.M : ℝ) < δ) (h2 : δ ≤ 1) : ¬ Lonely S.V δ := by
  rintro ⟨t, ht⟩
  have hM := S.hM
  have hM0 : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hδ : 0 < δ := lt_trans (by positivity) h1
  obtain ⟨K, hK⟩ : ∃ K, S.M = K + 2 := ⟨S.M - 2, by omega⟩
  have hNM := S.hN
  have key := pigeon K δ hδ h2 (t * S.L) (by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem : j * S.L ∈ S.V := (S.mem_V_iff _).2 (Or.inl ⟨0, Nat.zero_le _, j, hj.1,
      by nlinarith [S.hC], by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega, by simp⟩)
    have := ht _ hmem
    push_cast at this
    rw [show t * ((j : ℝ) * S.L) = (j : ℝ) * (t * S.L) by ring] at this
    exact this)
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := key
  have hMK : (S.M : ℝ) = (K : ℝ) + 2 := by rw [hK]; push_cast; ring
  have : (S.M : ℝ) * δ ≤ 1 := by
    rw [hMK]
    nlinarith
  rw [div_lt_iff₀ hM0] at h1
  linarith

/-! ### G2/G3 : soundness -/

/-- Arithmetic of the integer `y₁ = ⌈h/(M z₀)⌉`. -/
lemma exists_y1 (h M C z0 : ℕ) (hM : 4 ≤ M) (hC : 1 ≤ C) (hhb : 4 * C * (2 * C + 1) * M ≤ h)
    (hz : 2 * C + 1 ≤ z0) (hMz : M * z0 < h) :
    ∃ y1 : ℕ, 1 ≤ y1 ∧ h ≤ y1 * (M * z0) ∧ 2 * (y1 * z0) < h ∧ 2 * C * M * y1 ≤ h := by
  have hMz0 : 0 < M * z0 := Nat.mul_pos (by omega) (by omega)
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 1 := ⟨h - 1, by omega⟩
  have hdm := Nat.div_add_mod H (M * z0)
  have hlt := Nat.mod_lt H hMz0
  set k := H / (M * z0) with hk
  set r := H % (M * z0) with hr
  refine ⟨k + 1, Nat.le_add_left 1 k, ?_, ?_, ?_⟩
  · nlinarith
  · have h1 : (k + 1) * (M * z0) ≤ H + M * z0 := by nlinarith
    have h2 : M * ((k + 1) * z0) < 2 * (H + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_right ((k + 1) * z0) hM
    nlinarith
  · have h1 : k * (M * (2 * C + 1)) ≤ H := by
      have : k * (M * (2 * C + 1)) ≤ k * (M * z0) := by
        apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ hz
      nlinarith
    have h2 : (2 * C + 1) * (2 * C * M * (k + 1)) ≤ (2 * C + 1) * (H + 1) := by
      have e : (2 * C + 1) * (2 * C * M * (k + 1)) =
          2 * C * (k * (M * (2 * C + 1))) + 2 * C * M * (2 * C + 1) := by ring
      rw [e]
      have h3 : 2 * C * (k * (M * (2 * C + 1))) ≤ 2 * C * H := Nat.mul_le_mul_left _ h1
      have h4 : 2 * (2 * C * M * (2 * C + 1)) ≤ H + 1 := by nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Reference speeds at a general time with `t Λ = s + σ`. -/
lemma ref_star (t : ℝ) (ht : ∀ v ∈ S.V, 1 / ((S.C : ℝ) * S.M) ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * ((S.M * S.B * S.L : ℕ) : ℝ) = s + σ) (hσ : |σ| < 1 / (2 * (S.C : ℝ) * S.M))
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : 2 * c < S.h) (hc3 : S.h ≤ S.M * c) :
    1 / (2 * (S.C : ℝ) * S.M) < dist1 (((s * c : ℤ) : ℝ) / (S.h : ℕ)) := by
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hCr : (1 : ℝ) ≤ S.C := by exact_mod_cast S.hC
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hmem : c * S.M * S.B * S.Pr ∈ S.V :=
    (S.mem_V_iff _).2 (Or.inr (Or.inl ⟨c, hc1, hc2, hc3, rfl⟩))
  have h1 := ht _ hmem
  have hLe : (S.L : ℝ) = S.h * S.Pr := by unfold L; push_cast; ring
  have hPr : (0 : ℝ) < S.Pr := by exact_mod_cast S.Pr_pos
  have e : t * ((c * S.M * S.B * S.Pr : ℕ) : ℝ) = (s + σ) * c / S.h := by
    rw [← hτ]; push_cast; rw [hLe]; field_simp
  rw [e] at h1
  have h2 := dist1_le_add (((s : ℝ) + σ) * c / S.h) (-(σ * c / S.h))
  have e2 : ((s : ℝ) + σ) * c / S.h + -(σ * c / S.h) = ((s * c : ℤ) : ℝ) / (S.h : ℕ) := by
    push_cast; ring
  rw [e2] at h2
  have hcr : (c : ℝ) / S.h ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hhr (by norm_num)]
    have : (2 : ℝ) * c < S.h := by exact_mod_cast hc2
    linarith
  have h3 : |-(σ * c / S.h)| ≤ |σ| * (1 / 2) := by
    rw [abs_neg, show σ * c / S.h = σ * ((c : ℝ) / S.h) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c : ℝ) / S.h)]
    exact mul_le_mul_of_nonneg_left hcr (abs_nonneg _)
  have h4 : 0 < 1 / (2 * (S.C : ℝ) * S.M) := by positivity
  have h5 : 1 / ((S.C : ℝ) * S.M) = 2 * (1 / (2 * (S.C : ℝ) * S.M)) := by field_simp
  rw [h5] at h1
  have h6 : (1 / (2 * (S.C : ℝ) * S.M)) / 2 < 1 / (2 * (S.C : ℝ) * S.M) := by linarith
  nlinarith

lemma exists_zeps (h : ℕ) (hh : h.Prime) (h3 : 3 ≤ h) (s : ℤ) (hs : ¬ (h : ℤ) ∣ s) :
    ∃ z0 : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z0 ∧ 2 * z0 < h ∧ ε * z0 * s ≡ 1 [ZMOD h] := by
  have hcop : Nat.Coprime h s.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hh).2 (fun hd => hs (Int.natCast_dvd.2 hd))
  have hg : Int.gcd s (h : ℤ) = 1 := by
    have := Nat.Coprime.gcd_eq_one hcop
    simpa [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using this
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hhp : (0 : ℤ) < h := by exact_mod_cast hh.pos
  set w : ℤ := u % (h : ℤ) with hw
  have hw0 : 0 ≤ w := Int.emod_nonneg _ hhp.ne'
  have hwh : w < h := Int.emod_lt_of_pos _ hhp
  have hws : w * s ≡ 1 [ZMOD h] := by
    have h1 : w ≡ u [ZMOD h] := Int.mod_modEq u h
    have h2 : w * s ≡ u * s [ZMOD h] := h1.mul_right s
    have h3 : u * s ≡ 1 [ZMOD h] := by
      rw [Int.modEq_iff_dvd]; exact ⟨v, by linear_combination (-1 : ℤ) * huv⟩
    exact h2.trans h3
  have hw1 : w ≠ 0 := by
    intro h0
    rw [h0] at hws
    have : (h : ℤ) ∣ 1 := by
      have := Int.modEq_iff_dvd.1 hws.symm
      simpa using this
    have := Int.eq_one_of_dvd_one hhp.le this
    have := hh.one_lt
    omega
  have hne : 2 * w ≠ h := by
    intro he
    have h2 : (2 : ℕ) ∣ h := by
      have : (2 : ℤ) ∣ (h : ℤ) := ⟨w, by linarith⟩
      exact_mod_cast this
    rcases (Nat.Prime.eq_one_or_self_of_dvd hh 2 h2) with h4 | h4 <;> omega
  by_cases hc : 2 * w < h
  · refine ⟨w.toNat, 1, Or.inl rfl, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hw0]; simpa using hws
  · refine ⟨(h - w).toNat, -1, Or.inr rfl, by omega, by omega, ?_⟩
    have : (((h - w).toNat : ℕ) : ℤ) = h - w := Int.toNat_of_nonneg (by omega)
    rw [this]
    have h1 : -1 * ((h : ℤ) - w) * s = w * s - s * h := by ring
    rw [h1]
    have h2 : w * s - s * h ≡ w * s [ZMOD h] := by
      rw [Int.modEq_iff_dvd]; exact ⟨s, by ring⟩
    exact h2.trans hws

lemma dist1_yz0 (h : ℕ) (hh : 0 < h) (s ε : ℤ) (z0 : ℕ) (hε : ε = 1 ∨ ε = -1)
    (hz : ε * z0 * s ≡ 1 [ZMOD h]) (y : ℕ) :
    dist1 (((s * ((y * z0 : ℕ) : ℤ) : ℤ) : ℝ) / (h : ℕ)) ≤ (y : ℝ) / h := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : (z0 : ℤ) * s ≡ ε [ZMOD h] := by
    have := hz.mul_left ε
    have e : ε * (ε * z0 * s) = (z0 : ℤ) * s * (ε * ε) := by ring
    rw [e, hε2] at this
    simpa using this
  have h2 : s * ((y * z0 : ℕ) : ℤ) ≡ y * ε [ZMOD h] := by
    have := h1.mul_left (y : ℤ)
    have e : (y : ℤ) * ((z0 : ℤ) * s) = s * ((y * z0 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at this
    exact this
  have := dist1_le_of_mod _ _ h hh h2
  refine this.trans ?_
  have : |((y * ε : ℤ) : ℝ)| = y := by
    rcases hε with rfl | rfl <;> simp
  rw [this]

lemma z0s_mod (h : ℕ) (s ε : ℤ) (z0 : ℕ) (hε : ε = 1 ∨ ε = -1)
    (hz : ε * z0 * s ≡ 1 [ZMOD h]) : (z0 : ℤ) * s ≡ ε [ZMOD h] := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have := hz.mul_left ε
  have e : ε * (ε * z0 * s) = (z0 : ℤ) * s * (ε * ε) := by ring
  rw [e, hε2] at this
  simpa using this

lemma z0_le (t : ℝ) (ht : ∀ v ∈ S.V, 1 / ((S.C : ℝ) * S.M) ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * ((S.M * S.B * S.L : ℕ) : ℝ) = s + σ) (hσ : |σ| < 1 / (2 * (S.C : ℝ) * S.M))
    (z0 : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (h1 : 1 ≤ z0) (h2 : 2 * z0 < S.h)
    (hz : ε * z0 * s ≡ 1 [ZMOD S.h]) : z0 ≤ 2 * S.C := by
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hCr : (1 : ℝ) ≤ S.C := by exact_mod_cast S.hC
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have h2CM : 2 * S.C * S.M ≤ S.h := by
    have := S.hhb
    have h1 : 2 * S.C ≤ 4 * S.C * (2 * S.C + 1) := by nlinarith [S.hC]
    have : 2 * S.C * S.M ≤ 4 * S.C * (2 * S.C + 1) * S.M := Nat.mul_le_mul_right _ h1
    omega
  have h2CMr : (2 : ℝ) * S.C * S.M ≤ S.h := by exact_mod_cast h2CM
  have hMz : S.M * z0 < S.h := by
    by_contra hc
    push Not at hc
    have hr := S.ref_star t ht s σ hτ hσ z0 h1 h2 hc
    have hd := dist1_yz0 S.h S.hpos s ε z0 hε hz 1
    simp only [Nat.one_mul] at hd
    have : (1 : ℝ) / S.h ≤ 1 / (2 * S.C * S.M) := one_div_le_one_div_of_le (by positivity) h2CMr
    push_cast at hd hr
    linarith
  by_contra hz2
  push Not at hz2
  obtain ⟨y1, hy1, hy2, hy3, hy4⟩ := exists_y1 S.h S.M S.C z0 S.hM S.hC S.hhb (by omega) hMz
  have hr := S.ref_star t ht s σ hτ hσ (y1 * z0) (Nat.mul_pos hy1 (by omega))
    hy3 (by nlinarith)
  have hd := dist1_yz0 S.h S.hpos s ε z0 hε hz y1
  have : (y1 : ℝ) / S.h ≤ 1 / (2 * S.C * S.M) := by
    rw [div_le_div_iff₀ hhr (by positivity)]
    have : (2 * (S.C : ℝ) * S.M) * y1 ≤ S.h := by exact_mod_cast hy4
    linarith
  linarith

theorem sound_core (t : ℝ) (ht : ∀ v ∈ S.V, 1 / ((S.C : ℝ) * S.M) ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * ((S.M * S.B * S.L : ℕ) : ℝ) = s + σ) (hσ : |σ| < 1 / (2 * (S.C : ℝ) * S.M)) :
    ∃ x : ℤ, S.Solves x := by
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hCr : (1 : ℝ) ≤ S.C := by exact_mod_cast S.hC
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hPr : (0 : ℝ) < S.Pr := by exact_mod_cast S.Pr_pos
  have hLe : (S.L : ℝ) = S.h * S.Pr := by unfold L; push_cast; ring
  have hbig : 48 ≤ S.h := by
    have := S.hhb
    have h1 : 12 ≤ 4 * S.C * (2 * S.C + 1) := by nlinarith [S.hC]
    have : 12 * 4 ≤ 4 * S.C * (2 * S.C + 1) * S.M := Nat.mul_le_mul h1 S.hM
    omega
  have hCM : 0 < 1 / (2 * (S.C : ℝ) * S.M) := by positivity
  -- h does not divide s
  have hhs : ¬ (S.h : ℤ) ∣ s := by
    rintro ⟨e, he⟩
    have hc3 : S.h ≤ S.M * ((S.h - 1) / 2) := by
      have h1 : S.h ≤ 4 * ((S.h - 1) / 2) := by omega
      have h2 : 4 * ((S.h - 1) / 2) ≤ S.M * ((S.h - 1) / 2) := Nat.mul_le_mul_right _ S.hM
      omega
    have hr := S.ref_star t ht s σ hτ hσ ((S.h - 1) / 2) (by omega) (by omega) hc3
    have : ((s * (((S.h - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) / (S.h : ℕ) =
        ((e * (((S.h - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [he]; push_cast; field_simp
    rw [this, dist1_int] at hr
    linarith
  obtain ⟨z0, ε, hε, hz1, hz2, hz⟩ := exists_zeps S.h S.hh (by omega) s hhs
  have hz0 : z0 ≤ 2 * S.C := S.z0_le t ht s σ hτ hσ z0 ε hε hz1 hz2 hz
  have hz0s := z0s_mod S.h s ε z0 hε hz
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε * z0 * s, ?_, ?_⟩
  · -- the unary exclusions
    intro p hp hdvd
    have hpP := S.hZP hp
    have hpr := S.hPp p hpP
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpr
    have hp0 : 0 < p := hpr.pos
    have hpr0 : (0 : ℝ) < p := by exact_mod_cast hp0
    rcases hpi.dvd_or_dvd hdvd with h1 | h1
    · have h1' : p ∣ (ε * z0).natAbs := Int.natCast_dvd.1 h1
      have : (ε * z0).natAbs = z0 := by rcases hε with rfl | rfl <;> simp
      rw [this] at h1'
      have := Nat.le_of_dvd (by omega) h1'
      have := S.hP2C p hpP
      omega
    · obtain ⟨e0, he0⟩ := h1
      obtain ⟨f0, hf0⟩ := S.p_dvd_Pr p hpP
      have hdiv : S.Pr / p = f0 := by rw [hf0]; exact Nat.mul_div_cancel_left f0 hp0
      have hf0r : (S.Pr : ℝ) = p * f0 := by exact_mod_cast hf0
      have hmem : S.M * S.B * S.h * (S.Pr / p) ∈ S.V :=
        (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
      have h1 := ht _ hmem
      have hf0pos : (0 : ℝ) < f0 := by
        have : 0 < S.Pr := S.Pr_pos
        rw [hf0] at this
        exact_mod_cast Nat.pos_of_mul_pos_left this
      have e : t * ((S.M * S.B * S.h * (S.Pr / p) : ℕ) : ℝ) = (s + σ) / p := by
        rw [← hτ]; push_cast; rw [hdiv, hLe, hf0r]; field_simp
      rw [e] at h1
      have h2 := dist1_le_int (((s : ℝ) + σ) / p) e0
      have e2 : ((s : ℝ) + σ) / p - e0 = σ / p := by
        have : (s : ℝ) = p * e0 := by exact_mod_cast he0
        rw [this]; field_simp; ring
      rw [e2, abs_div, abs_of_pos hpr0] at h2
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
      have h3 : |σ| / p ≤ |σ| := div_le_self (abs_nonneg _) hp1
      have h5 : 1 / ((S.C : ℝ) * S.M) = 2 * (1 / (2 * (S.C : ℝ) * S.M)) := by field_simp
      linarith
  · -- the offset exclusions
    rintro ⟨r, q, j⟩ hy hxr
    have hyq := S.hY (r, q, j) hy
    have hq0 : 0 < q := S.q_pos (r, q, j) hy
    have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
    obtain ⟨f, hf⟩ := S.q_dvd_Pr (r, q, j) hy
    have hdiv : S.Pr / q = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    have hfr : (S.Pr : ℝ) = q * f := by exact_mod_cast hf
    have hcop := S.coprime_h_q (r, q, j) hy
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hyq.2.2.1
    set c0 := cfun S.h r q with hc0
    have hf0 : (0 : ℝ) < f := by
      have : 0 < S.Pr := S.Pr_pos
      rw [hf] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
    have hDr : (0 : ℝ) < ((S.h * q : ℕ) : ℝ) := by exact_mod_cast hD
    set c := coff S.h r q j z0 with hcdef
    have hmem : c * S.M * S.B * (S.Pr / q) ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inr ⟨(r, q, j), hy, z0, hz1, hz0, rfl⟩)))
    have h1 := ht _ hmem
    have e : t * ((c * S.M * S.B * (S.Pr / q) : ℕ) : ℝ) = (s + σ) * c / ((S.h * q : ℕ) : ℝ) := by
      rw [← hτ]; push_cast; rw [hdiv, hLe, hfr]; field_simp
    rw [e] at h1
    -- the congruence s c ≡ ε j
    have hc0h : (c0 : ℤ) ≡ 1 [ZMOD S.h] := by
      have : c0 ≡ 1 [MOD S.h] := by
        unfold Nat.ModEq; rw [hcmod, Nat.mod_eq_of_lt S.hh.one_lt]
      exact_mod_cast Int.natCast_modEq_iff.2 this
    have hcm := (coff_modeq S.h r q j z0).mul_left s
    have hdh : ((S.h : ℕ) : ℤ) ∣ ((S.h * q : ℕ) : ℤ) := by push_cast; exact Dvd.intro _ rfl
    have hdq : ((q : ℕ) : ℤ) ∣ ((S.h * q : ℕ) : ℤ) := by push_cast; exact Dvd.intro_left _ rfl
    have hA : s * ((z0 : ℤ) * j * c0) = ((z0 : ℤ) * s) * j * c0 := by ring
    have hmodh : s * (c : ℤ) ≡ ε * j [ZMOD S.h] := by
      have h1 : s * (c : ℤ) ≡ s * ((z0 : ℤ) * j * c0) [ZMOD S.h] := Int.ModEq.of_dvd hdh hcm
      have h2 : ((z0 : ℤ) * s) * j * c0 ≡ ε * j * 1 [ZMOD S.h] := (hz0s.mul_right _).mul hc0h
      rw [hA] at h1
      simpa using h1.trans h2
    have hxr' : ε * z0 * s ≡ r [ZMOD q] := by
      have := hxr; exact this
    have hzr : (z0 : ℤ) * s ≡ ε * r [ZMOD q] := by
      have := hxr'.mul_left ε
      have e3 : ε * (ε * z0 * s) = (z0 : ℤ) * s * (ε * ε) := by ring
      rw [e3, hε2] at this
      simpa using this
    have hmodq : s * (c : ℤ) ≡ ε * j [ZMOD q] := by
      have h1 : s * (c : ℤ) ≡ s * ((z0 : ℤ) * j * c0) [ZMOD q] := Int.ModEq.of_dvd hdq hcm
      have h2 : ((z0 : ℤ) * s) * j * c0 ≡ (ε * r) * j * c0 [ZMOD q] := (hzr.mul_right _).mul_right _
      have h3 : (ε * r) * j * c0 = ε * j * ((c0 : ℤ) * r) := by ring
      have h4 : ε * j * ((c0 : ℤ) * r) ≡ ε * j * 1 [ZMOD q] := hcr.mul_left _
      rw [hA] at h1
      rw [h3] at h2
      simpa using (h1.trans h2).trans h4
    have hcop' : (S.h : ℤ).natAbs.Coprime (q : ℤ).natAbs := by simpa using hcop
    have hmodhq : s * (c : ℤ) ≡ ε * j [ZMOD ((S.h : ℤ) * q)] :=
      (Int.modEq_and_modEq_iff_modEq_mul hcop').1 ⟨hmodh, hmodq⟩
    have hmodhq' : s * (c : ℤ) ≡ ε * j [ZMOD ((S.h * q : ℕ) : ℤ)] := by push_cast; exact hmodhq
    obtain ⟨e1, he1⟩ := Int.modEq_iff_dvd.1 hmodhq'
    have he1r : ((ε : ℝ) * j) = (s : ℝ) * c + ((S.h * q : ℕ) : ℝ) * e1 := by
      have : ε * (j : ℤ) = s * (c : ℤ) + ((S.h * q : ℕ) : ℤ) * e1 := by linarith
      exact_mod_cast this
    have h2 := dist1_le_int (((s : ℝ) + σ) * c / ((S.h * q : ℕ) : ℝ)) (-e1)
    have e4 : ((s : ℝ) + σ) * c / ((S.h * q : ℕ) : ℝ) - ((-e1 : ℤ) : ℝ) =
        (ε * j + σ * c) / ((S.h * q : ℕ) : ℝ) := by
      push_cast
      field_simp
      have : (ε : ℝ) * j = s * c + ((S.h : ℝ) * q) * e1 := by push_cast at he1r; exact he1r
      linear_combination (-1 : ℝ) * this
    rw [e4] at h2
    have hclt' : (c : ℝ) ≤ ((S.h * q : ℕ) : ℝ) := by
      exact_mod_cast (coff_lt S.h r q j z0 hD).le
    have hεj : |(ε : ℝ) * j| = j := by rcases hε with rfl | rfl <;> simp
    have hjq : (j : ℝ) / ((S.h * q : ℕ) : ℝ) < 1 / (2 * (S.C : ℝ) * S.M) := by
      rw [div_lt_div_iff₀ hDr (by positivity)]
      have : ((2 * S.C * S.M * j : ℕ) : ℝ) < ((S.h * q : ℕ) : ℝ) := by exact_mod_cast hyq.2.2.2.2
      push_cast at this ⊢
      linarith
    have h5 : |((ε : ℝ) * j + σ * c) / ((S.h * q : ℕ) : ℝ)| ≤ (j : ℝ) / ((S.h * q : ℕ) : ℝ) + |σ| := by
      rw [abs_div, abs_of_pos hDr, div_le_iff₀ hDr]
      have h6 : |(ε : ℝ) * j + σ * c| ≤ j + |σ| * c := by
        calc |(ε : ℝ) * j + σ * c| ≤ |(ε : ℝ) * j| + |σ * c| := abs_add_le _ _
          _ = j + |σ| * c := by rw [hεj, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg c)]
      have h7 : |σ| * c ≤ |σ| * ((S.h * q : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hclt' (abs_nonneg _)
      have : ((j : ℝ) / ((S.h * q : ℕ) : ℝ) + |σ|) * ((S.h * q : ℕ) : ℝ) = j + |σ| * ((S.h * q : ℕ) : ℝ) := by
        field_simp
      linarith
    have h8 : 1 / ((S.C : ℝ) * S.M) = 2 * (1 / (2 * (S.C : ℝ) * S.M)) := by field_simp
    linarith

/-- **Soundness.** If the system has no solution, no time keeps every speed at distance
`≥ 1/(C M)` from the integers. -/
theorem sound (hS : ¬ ∃ x : ℤ, S.Solves x) : ¬ Lonely S.V (1 / ((S.C : ℝ) * S.M)) := by
  rintro ⟨t, ht⟩
  have hM2 : 2 ≤ S.M := by have := S.hM; omega
  obtain ⟨s, σ, hτ, hσ⟩ := clock_decode S.M S.C S.N S.g S.k S.B hM2 S.hC S.hN S.hg S.hchain
    S.hBd S.hNB (t * S.L) (by
      intro i hi j hj1 hj2 hd
      have hmem : S.g ^ i * j * S.L ∈ S.V :=
        (S.mem_V_iff _).2 (Or.inl ⟨i, hi, j, hj1, hj2, hd, rfl⟩)
      have := ht _ hmem
      have e : t * ((S.g ^ i * j * S.L : ℕ) : ℝ) = ((S.g ^ i * j : ℕ) : ℝ) * (t * S.L) := by
        push_cast; ring
      rw [e] at this
      exact this)
  refine hS (S.sound_core t ht s σ ?_ hσ)
  have e : t * ((S.M * S.B * S.L : ℕ) : ℝ) = (S.M : ℝ) * S.B * (t * S.L) := by push_cast; ring
  rw [e]; exact hτ

lemma lonely_anti {V : Finset ℕ} {δ δ' : ℝ} (h : δ ≤ δ') (hl : Lonely V δ') : Lonely V δ := by
  obtain ⟨t, ht⟩ := hl
  exact ⟨t, fun v hv => h.trans (ht v hv)⟩

/-- **Gap, general form (offsets).**  Yes side: an admissible solution gives `ML(V) = 1/M`. -/
theorem gap_yes (x : ℤ) (hx : S.Solves x) (hadm : S.Adm x) :
    Lonely S.V (1 / (S.M : ℝ)) ∧ ∀ δ : ℝ, 1 / (S.M : ℝ) < δ → δ ≤ 1 → ¬ Lonely S.V δ :=
  ⟨S.complete x hx hadm, fun δ h1 h2 => S.not_lonely_above δ h1 h2⟩

/-- **Gap, general form (offsets).**  No side: without a solution, `ML(V) < 1/(C M)`. -/
theorem gap_no (hS : ¬ ∃ x : ℤ, S.Solves x) (δ : ℝ) (hδ : 1 / ((S.C : ℝ) * S.M) ≤ δ) :
    ¬ Lonely S.V δ := fun hl => S.sound hS (lonely_anti hδ hl)

/-! ### G2 : the plain `C`-system (all offsets `1`, all moduli `≤ M - 1`) -/

/-- A plain `C`-system: every exclusion has offset `1` and modulus `q ≤ M - 1`. -/
def Plain : Prop := ∀ y ∈ S.Y, y.2.2 = 1 ∧ y.2.1 + 1 ≤ S.M

lemma coprime_z_q (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) (z : ℕ) (hz1 : 1 ≤ z) (hz2 : z ≤ 2 * S.C) :
    Nat.Coprime z y.2.1 := by
  obtain ⟨Q, hQ, hq⟩ := (S.hY y hy).1
  rw [hq]
  apply Nat.Coprime.prod_right
  intro p hp
  have hpP := hQ hp
  have hpr := S.hPp p hpP
  have hlt := S.hP2C p hpP
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpr).2 (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)))

/-- A solution is admissible at every plain exclusion (offset `1`, modulus `≤ M - 1`). -/
lemma adm_at_plain (y : ℤ × ℕ × ℕ) (hy : y ∈ S.Y) (hp : y.2.2 = 1 ∧ y.2.1 + 1 ≤ S.M)
    (x : ℤ) (hx : S.Solves x) : S.AdmAt y x := by
  intro z hz1 hz2 u hu1 hu2
  obtain ⟨r, q, j⟩ := y
  obtain ⟨hj, hqM⟩ := hp
  have hj1 : j = 1 := hj
  subst hj1
  have hq0 : 0 < q := S.q_pos (r, q, 1) hy
  have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
  have h2CM : 2 * S.C * S.M ≤ S.h := by
    have := S.hhb
    have h1 : 2 * S.C ≤ 4 * S.C * (2 * S.C + 1) := by nlinarith [S.hC]
    have : 2 * S.C * S.M ≤ 4 * S.C * (2 * S.C + 1) * S.M := Nat.mul_le_mul_right _ h1
    omega
  have hzh : z ≤ S.h := by
    have := S.hM
    have : 2 * S.C ≤ 2 * S.C * S.M := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcz := S.coprime_z_q (r, q, 1) hy z hz1 hz2
  have key := dist1_ge_of_int ((z : ℤ) * ((1 : ℕ) : ℤ) * u) (S.h * q) hD (S.h - z) (fun k => ?_)
  · refine le_trans ?_ key
    have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
    have hDr : (0 : ℝ) < ((S.h * q : ℕ) : ℝ) := by exact_mod_cast hD
    rw [div_le_div_iff₀ hMr hDr]
    have h1 : ((S.h - z : ℕ) : ℝ) = (S.h : ℝ) - z := by rw [Nat.cast_sub hzh]
    rw [h1]
    have h2 : ((q + 1 : ℕ) : ℝ) ≤ S.M := by exact_mod_cast hqM
    have h3 : ((2 * S.C * S.M : ℕ) : ℝ) ≤ S.h := by exact_mod_cast h2CM
    have h4 : (z : ℝ) ≤ 2 * S.C := by exact_mod_cast hz2
    have hMr' : (0 : ℝ) ≤ S.M := hMr.le
    push_cast at h2 h3 ⊢
    have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
    nlinarith [mul_le_mul_of_nonneg_right h4 hMr']
  · obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hu1.symm
    have e : (z : ℤ) * ((1 : ℕ) : ℤ) * u - k * ((S.h * q : ℕ) : ℤ) =
        z + (S.h : ℤ) * (z * m - k * q) := by
      have : u = 1 + S.h * m := by linarith
      rw [this]; push_cast; ring
    rw [e]
    have hi : (z : ℤ) * m - k * q ≠ 0 := by
      intro h0
      have hdvd : (q : ℤ) ∣ (z : ℤ) * m := ⟨k, by linarith⟩
      have hcop : IsCoprime (q : ℤ) (z : ℤ) := Nat.isCoprime_iff_coprime.2 hcz.symm
      obtain ⟨m', hm'⟩ := hcop.dvd_of_dvd_mul_left hdvd
      apply hx.2 (r, q, 1) hy
      have hu : u ≡ 1 [ZMOD q] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(S.h * m'), by
          have : u = 1 + S.h * m := by linarith
          rw [this, hm']; ring⟩
      have : u * r ≡ 1 * r [ZMOD q] := hu.mul_right r
      simpa using hu2.symm.trans (by simpa using this)
    set i := (z : ℤ) * m - k * q with hi0
    have hzh' : (z : ℤ) ≤ S.h := by exact_mod_cast hzh
    have hcast : ((S.h - z : ℕ) : ℤ) = (S.h : ℤ) - z := by rw [Nat.cast_sub hzh]
    rw [hcast]
    rcases lt_or_gt_of_ne hi with h1 | h1
    · have : i ≤ -1 := by omega
      have : (z : ℤ) + S.h * i ≤ z - S.h := by nlinarith
      have h5 := neg_abs_le ((z : ℤ) + S.h * i)
      linarith
    · have : 1 ≤ i := h1
      have : (z : ℤ) + S.h * i ≥ S.h := by nlinarith
      have h5 := le_abs_self ((z : ℤ) + S.h * i)
      have : (0 : ℤ) ≤ z := by positivity
      linarith

/-- In a plain system every solution is admissible. -/
lemma adm_of_plain (hp : S.Plain) (x : ℤ) (hx : S.Solves x) : S.Adm x :=
  fun y hy => S.adm_at_plain y hy (hp y hy) x hx

/-- **G2, plain gap proposition.**  For a plain `C`-system: solvable gives `ML(V) = 1/M`,
unsolvable gives `¬ Lonely V (1/(C M))` (so `ML(V) < 1/(C M)`). -/
theorem gap_plain (hp : S.Plain) :
    ((∃ x : ℤ, S.Solves x) →
      Lonely S.V (1 / (S.M : ℝ)) ∧ ∀ δ : ℝ, 1 / (S.M : ℝ) < δ → δ ≤ 1 → ¬ Lonely S.V δ) ∧
    ((¬ ∃ x : ℤ, S.Solves x) → ∀ δ : ℝ, 1 / ((S.C : ℝ) * S.M) ≤ δ → ¬ Lonely S.V δ) := by
  refine ⟨fun ⟨x, hx⟩ => S.gap_yes x hx (S.adm_of_plain hp x hx), fun hS => S.gap_no hS⟩

/-- For a plain system, loneliness at either threshold is equivalent to solvability. -/
theorem lonely_iff_solvable (hp : S.Plain) :
    ((∃ x : ℤ, S.Solves x) ↔ Lonely S.V (1 / (S.M : ℝ))) ∧
    ((∃ x : ℤ, S.Solves x) ↔ Lonely S.V (1 / ((S.C : ℝ) * S.M))) := by
  have hM0 : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hC1 : (1 : ℝ) ≤ S.C := by exact_mod_cast S.hC
  have hle : 1 / ((S.C : ℝ) * S.M) ≤ 1 / (S.M : ℝ) :=
    one_div_le_one_div_of_le hM0 (by nlinarith)
  obtain ⟨hy, hn⟩ := S.gap_plain hp
  constructor
  · exact ⟨fun h => (hy h).1, fun hl => by
      by_contra hno; exact hn hno _ le_rfl (lonely_anti hle hl)⟩
  · exact ⟨fun h => lonely_anti hle (hy h).1, fun hl => by
      by_contra hno; exact hn hno _ le_rfl hl⟩

/-! ### G4 : the promise statement at two thresholds -/

/-- Yes instance: `ML(V) = 1/M`, i.e. lonely at `1/M` and at no `δ ∈ (1/M, 1]`. -/
def YesInst (V : Finset ℕ) (M : ℕ) : Prop :=
  Lonely V (1 / (M : ℝ)) ∧ ∀ δ : ℝ, 1 / (M : ℝ) < δ → δ ≤ 1 → ¬ Lonely V δ

/-- No instance with factor `C`: no `δ ≥ 1/(C M)` is achieved, i.e. `ML(V) < 1/(C M)`. -/
def NoInst (V : Finset ℕ) (M C : ℕ) : Prop :=
  ∀ δ : ℝ, 1 / ((C : ℝ) * M) ≤ δ → ¬ Lonely V δ

/-- Yes and no instances are disjoint (for `C ≥ 1`, `M ≥ 1`). -/
theorem yes_no_disjoint (V : Finset ℕ) (M C : ℕ) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    YesInst V M → NoInst V M C → False := by
  intro hy hn
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hle : 1 / ((C : ℝ) * M) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM0 (by nlinarith)
  exact hn _ hle hy.1

/-- **The gap reduction, plain `C`-systems.**  Solvable gives a yes instance, unsolvable a no
instance with factor `C`; hence deciding solvability reduces to distinguishing `ML(V) = 1/M` from
`ML(V) < 1/(C M)`, and solvability is equivalent to being a yes instance and to not being a no
instance. -/
theorem promise_plain (hp : S.Plain) :
    ((∃ x : ℤ, S.Solves x) → YesInst S.V S.M) ∧ ((¬ ∃ x : ℤ, S.Solves x) → NoInst S.V S.M S.C) ∧
    ((∃ x : ℤ, S.Solves x) ↔ YesInst S.V S.M) ∧ ((∃ x : ℤ, S.Solves x) ↔ ¬ NoInst S.V S.M S.C) := by
  obtain ⟨hy, hn⟩ := S.gap_plain hp
  have h1 : (∃ x : ℤ, S.Solves x) → YesInst S.V S.M := hy
  have h2 : (¬ ∃ x : ℤ, S.Solves x) → NoInst S.V S.M S.C := hn
  refine ⟨h1, h2, ⟨h1, fun hY => ?_⟩, ⟨fun h hN => yes_no_disjoint S.V S.M S.C S.hC S.M_pos (h1 h) hN,
    fun hN => ?_⟩⟩
  · by_contra hno
    exact yes_no_disjoint S.V S.M S.C S.hC S.M_pos hY (h2 hno)
  · by_contra hno
    exact hN (h2 hno)

/-- **The gap reduction with offsets.**  An admissible solution gives a yes instance; no solution at
all gives a no instance. -/
theorem promise_offset :
    ((∃ x : ℤ, S.Solves x ∧ S.Adm x) → YesInst S.V S.M) ∧
      ((¬ ∃ x : ℤ, S.Solves x) → NoInst S.V S.M S.C) :=
  ⟨fun ⟨x, hx, ha⟩ => S.gap_yes x hx ha, fun hS => S.gap_no hS⟩

end GSys


/-! ### The integer `B' = lcm(1, …, 2C - 1)` -/

/-- `B' = lcm(1, …, 2C - 1)` of the paper. -/
def Bp (C : ℕ) : ℕ := (Finset.Icc 1 (2 * C - 1)).lcm id

lemma Bp_dvd (C b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ 2 * C - 1) : b ∣ Bp C :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- `B'` is coprime to every number all of whose prime factors are `≥ 2C`. -/
lemma Bp_coprime (C n : ℕ) (hn : ∀ p : ℕ, p.Prime → p ∣ n → 2 * C ≤ p) : Nat.Coprime (Bp C) n := by
  have h1 : Bp C ∣ ∏ i ∈ Finset.Icc 1 (2 * C - 1), i := by
    unfold Bp; exact Finset.lcm_dvd_prod _ _
  refine Nat.Coprime.coprime_dvd_left h1 ?_
  apply Nat.Coprime.prod_left
  intro i hi
  rw [Finset.mem_Icc] at hi
  apply Nat.coprime_of_dvd
  intro k hk hki hkn
  have := hn k hk hkn
  have := Nat.le_of_dvd (by omega) hki
  omega

lemma Bp_coprime_hP (C h : ℕ) (hh : h.Prime) (hhC : 2 * C ≤ h) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * C < p) : Nat.Coprime (Bp C) (h * ∏ p ∈ P, p) := by
  apply Bp_coprime
  intro k hk hkd
  rcases (Nat.Prime.dvd_mul hk).1 hkd with h1 | h1
  · have := (Nat.prime_dvd_prime_iff_eq hk hh).1 h1
    omega
  · obtain ⟨p, hp, hkp⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 h1
    have := (Nat.prime_dvd_prime_iff_eq hk (hP p hp).1).1 hkp
    have := (hP p hp).2
    omega

/-! ### G3 : the numerical inequality of the offset lemma -/

/-- `3/(2C) + 8C (4/M + 1/(4C²)) < 3/4` for `C ≥ 8`, `M ≥ 128 C`. -/
lemma offset_arith (C M : ℝ) (hC : 8 ≤ C) (hM : 128 * C ≤ M) :
    3 / (2 * C) + 8 * C * (4 / M + 1 / (4 * C ^ 2)) < 3 / 4 := by
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : 3 / (2 * C) ≤ 3 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 8 * C * (4 / M) ≤ 1 / 4 := by
    rw [show 8 * C * (4 / M) = 32 * C / M by ring, div_le_div_iff₀ hM0 (by norm_num)]
    linarith
  have h3 : 8 * C * (1 / (4 * C ^ 2)) ≤ 1 / 4 := by
    rw [show 8 * C * (1 / (4 * C ^ 2)) = 2 / C by field_simp; ring,
      div_le_div_iff₀ hC0 (by norm_num)]
    linarith
  nlinarith

end LonelyNPGap

open LonelyNPGap in
#print axioms long_clock
open LonelyNPGap in
#print axioms clock_decode
open LonelyNPGap in
#print axioms GSys.complete
open LonelyNPGap in
#print axioms GSys.sound
open LonelyNPGap in
#print axioms GSys.gap_plain
open LonelyNPGap in
#print axioms GSys.gap_yes
open LonelyNPGap in
#print axioms GSys.lonely_iff_solvable
open LonelyNPGap in
#print axioms GSys.promise_plain
open LonelyNPGap in
#print axioms GSys.promise_offset
open LonelyNPGap in
#print axioms offset_arith
open LonelyNPGap in
#print axioms Bp_coprime_hP
