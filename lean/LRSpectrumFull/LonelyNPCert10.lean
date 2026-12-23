/-
# The `δ = 1/10` pinning certificate, by an exact chain of windows

The grid check `cellsCheck` of `LonelyNPCoprime` would need about `10^8` cells for the row `δ = 1/10`
(`ϖ = 11`, `r = 2`, `697` speeds, largest `10091`).  Here condition (P2) is certified without a grid.

A *window* is the open set `{t : |s t - k| < α/β}` for a natural `s`, `k`.  A list of entries
describes a chain of windows: entry `e = 0` is the *near* window (`s = ϖ`, threshold `c/d`: it lies
within `c/(d ϖ)` of `k/ϖ`), and entry `e > 0` is a speed of the set `P` (threshold `a/b`: on the
window `dist1 (t e) < a/b`).  Starting from `R = 0`, each step takes the integer `k` nearest to
`s R`, checks by exact natural-number arithmetic that the left end of the window is `< R` and its
right end is `> R`, and moves `R` to the right end.  If the final `R` exceeds `1`, every `t ∈ [0,1)`
lies in some window, hence (P2) holds.

* `interval_cert_sound`: soundness of the chain check, for arbitrary data.
* `cert_1_10`: the certificate for the row `δ = 1/10` (`ϖ = 11`, `r = 2`, `ϖ η = 1/110`), the chain
  data being in `LonelyNPCert10Data` (14695 entries, verified by `decide +kernel`).
-/
import Mathlib
import LRSpectrumFull.LonelyNPCoprime
import LRSpectrumFull.LonelyNPCert10Data

open Finset LonelyNP LonelyNPCoprime

namespace LonelyNPCert10

/-- Window parameters `(s, α, β)` of an entry. -/
def winPar (vp a b c d e : ℕ) : ℕ × ℕ × ℕ := if e = 0 then (vp, c, d) else (e, a, b)

/-- One step of the chain: from the right end `R = n/m` of the previous window to the right end of the
window of entry `e`, if that window contains `R`. -/
def step (vp a b c d : ℕ) (mem : ℕ → Bool) (R : ℕ × ℕ) (e : ℕ) : Option (ℕ × ℕ) :=
  let w := winPar vp a b c d e
  let k := (2 * w.1 * R.1 + R.2) / (2 * R.2)
  if (e = 0 ∨ mem e = true) ∧ k * w.2.2 * R.2 < R.1 * w.1 * w.2.2 + w.2.1 * R.2 ∧
      R.1 * w.1 * w.2.2 < (k * w.2.2 + w.2.1) * R.2 then
    some (k * w.2.2 + w.2.1, w.1 * w.2.2) else none

/-- Run the chain. -/
def runChain (vp a b c d : ℕ) (mem : ℕ → Bool) (L : List ℕ) (R : ℕ × ℕ) : Option (ℕ × ℕ) :=
  L.foldlM (step vp a b c d mem) R

lemma window_abs {s α β k n m : ℕ} {t : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (h1 : k * β * m < n * s * β + α * m) (_h2 : n * s * β < (k * β + α) * m)
    (ht1 : (n : ℝ) / m ≤ t) (ht2 : t < ((k * β + α : ℕ) : ℝ) / ((s * β : ℕ) : ℝ)) (hs : 0 < s) :
    |(s : ℝ) * t - k| < (α : ℝ) / β := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hbr : (0 : ℝ) < β := by exact_mod_cast hβ
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have h1r : (k : ℝ) * β * m < n * s * β + α * m := by exact_mod_cast h1
  have hn : (n : ℝ) ≤ t * m := by rwa [div_le_iff₀ hmr] at ht1
  have ht2' : t * ((s : ℝ) * β) < (k : ℝ) * β + α := by
    push_cast at ht2
    rwa [lt_div_iff₀ (by positivity)] at ht2
  rw [abs_lt]
  constructor
  · have e : -((α : ℝ) / β) = (-(α : ℝ)) / β := by ring
    rw [e, div_lt_iff₀ hbr]
    by_contra hcon
    push Not at hcon
    have h3 : (n : ℝ) * s * β ≤ t * m * s * β := by
      nlinarith [mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ s * β)]
    have h4 : ((k : ℝ) * β - t * s * β - α) * m < 0 := by nlinarith
    have h5 : (k : ℝ) * β - t * s * β - α ≥ 0 := by nlinarith
    nlinarith [mul_nonneg h5 hmr.le]
  · rw [lt_div_iff₀ hbr]
    nlinarith

lemma step_sound {P : Finset ℕ} {vp a b c d : ℕ} (mem : ℕ → Bool)
    (hmem : ∀ e, 0 < e → mem e = true → e ∈ P) (hvp : 0 < vp) (hb : 0 < b) (hd : 0 < d)
    {R R' : ℕ × ℕ} {e : ℕ} (hm : 0 < R.2) (h : step vp a b c d mem R e = some R')
    (hcov : ∀ t : ℝ, 0 ≤ t → t < (R.1 : ℝ) / R.2 →
      (∃ p ∈ P, dist1 (t * p) < (a : ℝ) / b) ∨ ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp)) :
    0 < R'.2 ∧ (R.1 : ℝ) / R.2 < (R'.1 : ℝ) / R'.2 ∧
    ∀ t : ℝ, 0 ≤ t → t < (R'.1 : ℝ) / R'.2 →
      (∃ p ∈ P, dist1 (t * p) < (a : ℝ) / b) ∨ ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp) := by
  unfold step at h
  by_cases hc : (e = 0 ∨ mem e = true) ∧
      (((2 * (winPar vp a b c d e).1 * R.1 + R.2) / (2 * R.2)) * (winPar vp a b c d e).2.2 * R.2 <
        R.1 * (winPar vp a b c d e).1 * (winPar vp a b c d e).2.2 + (winPar vp a b c d e).2.1 * R.2 ∧
      R.1 * (winPar vp a b c d e).1 * (winPar vp a b c d e).2.2 <
        (((2 * (winPar vp a b c d e).1 * R.1 + R.2) / (2 * R.2)) * (winPar vp a b c d e).2.2 +
          (winPar vp a b c d e).2.1) * R.2)
  · rw [if_pos hc] at h
    have hR' : R' = _ := (Option.some.inj h).symm
    obtain ⟨hmemE, h1, h2⟩ := hc
    generalize hw : winPar vp a b c d e = w at *
    generalize hk : (2 * w.1 * R.1 + R.2) / (2 * R.2) = k at *
    obtain ⟨s, α, β⟩ := w
    simp only at h1 h2 hR'
    have hs : 0 < s ∧ 0 < β ∧ ((e = 0 ∧ s = vp ∧ α = c ∧ β = d) ∨ (0 < e ∧ s = e ∧ α = a ∧ β = b)) := by
      unfold winPar at hw
      by_cases he : e = 0
      · rw [if_pos he] at hw
        simp only [Prod.mk.injEq] at hw
        obtain ⟨h1, h2, h3⟩ := hw
        exact ⟨h1 ▸ hvp, h3 ▸ hd, Or.inl ⟨he, h1.symm, h2.symm, h3.symm⟩⟩
      · rw [if_neg he] at hw
        simp only [Prod.mk.injEq] at hw
        obtain ⟨h1, h2, h3⟩ := hw
        exact ⟨h1 ▸ Nat.pos_of_ne_zero he, h3 ▸ hb, Or.inr ⟨Nat.pos_of_ne_zero he, h1.symm, h2.symm, h3.symm⟩⟩
    obtain ⟨hs0, hβ0, hcase⟩ := hs
    subst hR'
    simp only
    refine ⟨Nat.mul_pos hs0 hβ0, ?_, ?_⟩
    · have hmr : (0 : ℝ) < R.2 := by exact_mod_cast hm
      have hsb : (0 : ℝ) < ((s * β : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hs0 hβ0
      rw [div_lt_div_iff₀ hmr hsb]
      have h2' : R.1 * (s * β) < (k * β + α) * R.2 := by rw [← mul_assoc]; exact h2
      exact_mod_cast h2'
    · intro t ht0 htR'
      by_cases htR : t < (R.1 : ℝ) / R.2
      · exact hcov t ht0 htR
      · push Not at htR
        have hab := window_abs (n := R.1) (m := R.2) (k := k) hβ0 hm h1 h2 htR htR' hs0
        rcases hcase with ⟨he, hs', hα, hβ'⟩ | ⟨he, hs', hα, hβ'⟩
        · right
          rw [hs', hα, hβ'] at hab
          refine ⟨k, ?_⟩
          have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
          have hdr : (0 : ℝ) < d := by exact_mod_cast hd
          have e1 : t - (k : ℝ) / vp = ((vp : ℝ) * t - k) / vp := by field_simp
          push_cast
          rw [e1, abs_div, abs_of_pos hvr, div_le_div_iff₀ hvr (by positivity)]
          have h' : |(vp : ℝ) * t - k| * d ≤ c := by
            have := hab.le
            rwa [le_div_iff₀ hdr] at this
          have := mul_le_mul_of_nonneg_right h' hvr.le
          linarith
        · left
          rw [hs', hα, hβ'] at hab
          rcases hmemE with h0 | hm'
          · omega
          refine ⟨e, hmem e he hm', ?_⟩
          have := dist1_le_abs_sub (t * e) (k : ℤ)
          push_cast at this
          rw [mul_comm (e : ℝ) t] at hab
          exact lt_of_le_of_lt this hab
  · rw [if_neg hc] at h
    exact absurd h (by simp)

theorem interval_cert_sound {P : Finset ℕ} {vp a b c d : ℕ} (mem : ℕ → Bool)
    (hmem : ∀ e, 0 < e → mem e = true → e ∈ P) (hvp : 0 < vp) (hb : 0 < b) (hd : 0 < d)
    (L : List ℕ) {n m : ℕ} (h : runChain vp a b c d mem L (0, 1) = some (n, m)) (hnm : m < n) :
    ∀ t : ℝ, (∀ p ∈ P, (a : ℝ) / b ≤ dist1 (t * p)) → ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp) := by
  -- invariant along the run
  have key : ∀ (L : List ℕ) (R : ℕ × ℕ), 0 < R.2 →
      (∀ t : ℝ, 0 ≤ t → t < (R.1 : ℝ) / R.2 →
        (∃ p ∈ P, dist1 (t * p) < (a : ℝ) / b) ∨ ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp)) →
      ∀ R', runChain vp a b c d mem L R = some R' → 0 < R'.2 ∧
      ∀ t : ℝ, 0 ≤ t → t < (R'.1 : ℝ) / R'.2 →
        (∃ p ∈ P, dist1 (t * p) < (a : ℝ) / b) ∨ ∃ k : ℤ, |t - k / vp| ≤ (c : ℝ) / (d * vp) := by
    intro L
    induction L with
    | nil =>
      intro R hR hcov R' hR'
      simp [runChain] at hR'
      subst hR'
      exact ⟨hR, hcov⟩
    | cons e L ih =>
      intro R hR hcov R' hR'
      simp only [runChain, List.foldlM] at hR'
      cases hs : step vp a b c d mem R e with
      | none => rw [hs] at hR'; simp at hR'
      | some R1 =>
        rw [hs] at hR'
        simp at hR'
        obtain ⟨h1, -, h3⟩ := step_sound mem hmem hvp hb hd hR hs hcov
        exact ih R1 h1 h3 R' hR'
  obtain ⟨hm0, hcov⟩ := key L (0, 1) (by norm_num) (by intro t ht0 ht; norm_num at ht; linarith) (n, m) h
  intro t ht
  -- reduce to the fractional part
  set t' : ℝ := Int.fract t with ht'
  have ht'0 : 0 ≤ t' := Int.fract_nonneg t
  have ht'1 : t' < 1 := Int.fract_lt_one t
  have htt : t = t' + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
  have hd' : ∀ p : ℕ, dist1 (t * p) = dist1 (t' * p) := by
    intro p
    have : t * p = t' * p + ((⌊t⌋ * p : ℤ) : ℝ) := by
      push_cast; linear_combination (p : ℝ) * htt
    rw [this, dist1_add_int]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hlt : t' < (n : ℝ) / m := by
    rw [lt_div_iff₀ hmr]
    have : (m : ℝ) < n := by exact_mod_cast hnm
    nlinarith
  rcases hcov t' ht'0 hlt with ⟨p, hp, hlt'⟩ | ⟨k, hk⟩
  · exfalso
    have := ht p hp
    rw [hd'] at this
    linarith [hlt']
  · refine ⟨k + vp * ⌊t⌋, ?_⟩
    have hvr : (0 : ℝ) < vp := by exact_mod_cast hvp
    have e : t - (((k + vp * ⌊t⌋ : ℤ) : ℝ)) / vp = t' - k / vp := by
      push_cast; field_simp; linear_combination (vp : ℝ) * htt
    rw [e]; exact hk

/-! ### The row `δ = 1/10`

`ϖ = 11`, `r = 2`, `δY = δN = 1/10`, `ϖ η = 1/110`; the speed set `P10` is `Plist` (`2520` and the 696 primes
in `[2521, 10091]` passing (P1)).  Membership of an entry in `P10` is tested by `List.elem`. -/

/-- The speed set of the row. -/
def P10 : Finset ℕ := Plist.toFinset

lemma P10_mem {x : ℕ} : x ∈ P10 ↔ x ∈ Plist := List.mem_toFinset

/-- Membership test used by the chain check. -/
def memB (e : ℕ) : Bool := Plist.elem e

lemma memB_sound : ∀ e, 0 < e → memB e = true → e ∈ P10 := by
  intro e _ hm
  exact P10_mem.mpr (List.mem_of_elem_eq_true hm)

/-- The chain of windows of `chainData` covers `[0,1]`: the final right end is `1211/1210 > 1`. -/
lemma chain_run : runChain 11 1 10 1 110 memB chainData (0, 1) = some (1211, 1210) := by
  decide +kernel

/-! Arithmetic facts about `Plist`, checked on the list (not on the deduplicated `Finset`). -/

lemma plist_pos : ∀ x ∈ Plist, 0 < x := by decide +kernel
lemma plist_nd : ∀ x ∈ Plist, ¬ 11 ∣ x := by decide +kernel
lemma plist_p1 : ∀ x ∈ Plist, 1 * 11 < min ((x * 2) % 11) (11 - (x * 2) % 11) * 10 := by decide +kernel
/-- Trial division up to `100` (boolean form). -/
def sieveOK (x : ℕ) : Bool :=
  (List.range 101).all fun m => decide (m < 2) || decide (x < m * m) || (x % m != 0)

lemma plist_sieve : Plist.all (fun x => decide (x = 2520) ||
    (decide (2 ≤ x ∧ x < 10201) && sieveOK x && (Nat.gcd 2520 x == 1))) = true := by
  decide +kernel

lemma plist_prime : ∀ x ∈ Plist, x = 2520 ∨
    (2 ≤ x ∧ x < 10201 ∧ (∀ m ∈ List.range 101, 2 ≤ m → m * m ≤ x → ¬ m ∣ x) ∧ Nat.Coprime 2520 x) := by
  intro x hx
  have h := List.all_eq_true.mp plist_sieve x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨⟨h1, h3⟩, h2⟩
  · exact Or.inl h
  · right
    refine ⟨h1.1, h1.2, ?_, ?_⟩
    · intro m hm hm2 hmm
      have := List.all_eq_true.mp h3 m hm
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
      rcases this with ⟨h5 | h5⟩ | h5
      · omega
      · omega
      · intro hd; exact h5 (Nat.mod_eq_zero_of_dvd hd)
    · exact h2

lemma P10_cop : PairCop P10 := by
  intro x hx y hy hxy
  have hx' := plist_prime x (P10_mem.mp hx)
  have hy' := plist_prime y (P10_mem.mp hy)
  have pr : ∀ z, 2 ≤ z → z < 10201 → (∀ m ∈ List.range 101, 2 ≤ m → m * m ≤ z → ¬ m ∣ z) → z.Prime := by
    intro z h1 hb h2
    refine Nat.prime_def_le_sqrt.mpr ⟨h1, fun m hm2 hms => ?_⟩
    have hmm : m * m ≤ z := Nat.le_sqrt.mp hms
    exact h2 m (List.mem_range.mpr (by by_contra hc; push Not at hc; nlinarith)) hm2 hmm
  rcases hx' with rfl | ⟨hx1, hxb, hx2, hx3⟩ <;> rcases hy' with rfl | ⟨hy1, hyb, hy2, hy3⟩
  · exact absurd rfl hxy
  · exact hy3
  · exact hx3.symm
  · exact (Nat.coprime_primes (pr x hx1 hxb hx2) (pr y hy1 hyb hy2)).mpr hxy

/-- **Certificate for `δ = 1/10`.**  `ϖ = 11`, `r = 2`, `P` as above, `ϖ η = 1/110`.  (P2) is
certified by an exact chain of windows (`interval_cert_sound`), not by a uniform grid. -/
theorem cert_1_10 :
    Cert ((1 : ℕ) / (10 : ℕ) : ℝ) ((1 : ℕ) / (10 : ℕ) : ℝ) ((1 : ℕ) / ((110 : ℕ) * (11 : ℕ)) : ℝ)
      P10 11 (2 : ℕ) :=
  { prime := by norm_num
    odd := by norm_num
    pos := fun p hp => plist_pos p (P10_mem.mp hp)
    cop := P10_cop
    nd := fun p hp => plist_nd p (P10_mem.mp hp)
    P1 := p1_of_check (by norm_num) (by norm_num)
      (show P1Check P10 11 2 1 10 from fun p hp => plist_p1 p (P10_mem.mp hp))
    P2 := interval_cert_sound memB memB_sound (by norm_num) (by norm_num) (by norm_num) chainData
      chain_run (by norm_num) }

#print axioms interval_cert_sound
#print axioms cert_1_10

end LonelyNPCert10
