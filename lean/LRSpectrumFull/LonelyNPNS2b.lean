/-
# Per-state families, second part: completeness and the promise statement

Continues `LonelyNPNS2`.  Conventions: `dist1 x` is the distance to the nearest integer; `Lonely V δ`
says some time keeps every speed of `V` at distance `≥ δ`; `PSys` is the per-state system.

* `PSys.complete` : if an integer `x` satisfies the two admissibility conditions `AdmP x`, `AdmX x`
  (the offset conditions at the unary and at the clause exclusions, as in the paper's proof of the
  completeness half of the per-state reduction), then the speed set is lonely at `1/M`.
  The time is `a₀/Λ` with `a₀ ≡ 1 (M)`, `a₀ ≡ 1 (h)`, `a₀ ≡ x (P)` (Chinese remainder step).
* `PSys.not_lonely_above` : the clock gives `ML(V) ≤ 1/M`.
* `PSys.yes_of_good` : with the offset conditions `OffP`, `OffX` (the conclusions of the offset
  lemmas) every `x` with residues `1, 2` modulo the exclusion primes that avoids all exclusions
  gives a yes instance (`ML(V) = 1/M`).
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2
import LRSpectrumFull.LonelyNPNS
import LRSpectrumFull.LonelyNPNS2
import LRSpectrumFull.LonelyNPNS2c

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPNS LonelyNPNS2

namespace LonelyNPNS2

/-! ### Q4a : completeness -/

lemma ge_clock' (M : ℕ) (hM : 0 < M) (a : ℤ) (ha : a ≡ 1 [ZMOD M]) (j : ℕ) (hd : ¬ M ∣ j) :
    1 / (M : ℝ) ≤ dist1 (((a * j : ℤ) : ℝ) / (M : ℕ)) := by
  have := dist1_ge_of_int (a * (j : ℤ)) M hM 1 (fun k => ?_)
  · simpa using this
  · apply Int.one_le_abs
    intro h0
    have hMa : IsCoprime (M : ℤ) a := by
      obtain ⟨m', hm'⟩ := Int.modEq_iff_dvd.1 ha.symm
      exact ⟨-m', 1, by linear_combination hm'⟩
    have hdvd : (M : ℤ) ∣ a * (j : ℤ) := ⟨k, by linarith⟩
    have h1 := hMa.dvd_of_dvd_mul_left hdvd
    exact hd (by exact_mod_cast h1)

lemma ge_ref' (h M : ℕ) (hh : 0 < h) (hM : 0 < M) (s : ℤ) (hs : s ≡ 1 [ZMOD h]) (c : ℕ)
    (hc2 : 2 * c < h) (hc3 : h ≤ M * c) :
    1 / (M : ℝ) ≤ dist1 (((s * c : ℤ) : ℝ) / (h : ℕ)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have key := dist1_ge_of_int (s * c) h hh c (fun k => ?_)
  · refine le_trans ?_ key
    rw [div_le_div_iff₀ hMr hhr]
    have : (h : ℝ) ≤ M * c := by exact_mod_cast hc3
    linarith
  · obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 hs.symm
    have e : s * (c : ℤ) - k * (h : ℤ) = c + (h : ℤ) * ((w * c) - k) := by
      have : s = 1 + h * w := by linarith
      rw [this]; ring
    rw [e]
    exact abs_ge_of_lt c h (by positivity) (by exact_mod_cast hc2) _

namespace PSys

variable (S : PSys)

/-- Admissibility of `x` at the unary exclusions (offset condition, paper (a), part `V₀`). -/
def AdmP (x : ℤ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 2 * S.C - 1 → ∀ p ∈ S.P,
    1 / (S.M : ℝ) ≤ dist1 ((((b * S.jP b p : ℕ) : ℤ) * x : ℤ) / (p : ℝ))

/-- Admissibility of `x` at the clause exclusions (offset condition, paper (a), part `V_X`). -/
def AdmX (x : ℤ) : Prop :=
  ∀ b z1 : ℕ, ∀ r : ℤ, ∀ q : ℕ, 1 ≤ b → b ≤ 2 * S.C - 1 → 1 ≤ z1 → b * z1 ≤ 4 * S.C →
    (r, q) ∈ S.X → ∀ u : ℤ, u ≡ 1 [ZMOD S.h] → u * r ≡ x [ZMOD q] →
      1 / (S.M : ℝ) ≤
        dist1 ((((b * z1 : ℕ) : ℤ) * ((S.jX b z1 r q : ℕ) : ℤ) * u : ℤ) / ((S.h * q : ℕ) : ℝ))

lemma coprime_M_h : Nat.Coprime S.M S.h := by
  have hM := S.hM
  have h1 : ¬ S.h ∣ S.M := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := S.hhb; have := S.hC
    nlinarith
  exact ((Nat.Prime.coprime_iff_not_dvd S.hh).2 h1).symm

lemma coprime_M_Pr : Nat.Coprime S.M S.Pr := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((Nat.Prime.coprime_iff_not_dvd (S.hPp p hp)).2 (S.hPM p hp)).symm

lemma coprime_h_Pr : Nat.Coprime S.h S.Pr := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact (Nat.coprime_primes S.hh (S.hPp p hp)).2 (S.hPh p hp).symm

lemma h_odd (c : ℕ) (hc : 2 * c ≤ S.h) : 2 * c < S.h := by
  rcases Nat.lt_or_ge (2 * c) S.h with h1 | h1
  · exact h1
  · have h2 : 2 * c = S.h := by omega
    have h3 : 2 ∣ S.h := ⟨c, h2.symm⟩
    have h4 := (Nat.Prime.eq_one_or_self_of_dvd S.hh 2 h3)
    have h5 : 2 < S.h := by
      have := S.hhb; have := S.hC; have := S.hM
      nlinarith
    rcases h4 with h4 | h4 <;> omega

/-- **Completeness** (abstract form).  An integer `x` admissible at all exclusions gives a time at
which every speed is at distance `≥ 1/M` from the integers. -/
theorem complete (x : ℤ) (hP : S.AdmP x) (hX : S.AdmX x) : Lonely S.V (1 / (S.M : ℝ)) := by
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast (Nat.mul_pos S.hpos S.Pr_pos)
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hPr : (0 : ℝ) < S.Pr := by exact_mod_cast S.Pr_pos
  have hLe : (S.L : ℝ) = S.h * S.Pr := by unfold L; push_cast; ring
  have hLM : Nat.Coprime S.L S.M :=
    Nat.Coprime.mul_left S.coprime_M_h.symm S.coprime_M_Pr.symm
  obtain ⟨n1, hn1h, hn1P⟩ := crt2 S.h S.Pr S.coprime_h_Pr 1 x
  obtain ⟨a0, ha0L, ha0M⟩ := crt2 S.L S.M hLM n1 1
  have hdh : ((S.h : ℕ) : ℤ) ∣ (S.L : ℤ) := by unfold L; push_cast; exact Dvd.intro _ rfl
  have hdP : ((S.Pr : ℕ) : ℤ) ∣ (S.L : ℤ) := by unfold L; push_cast; exact Dvd.intro_left _ rfl
  have ha0h : a0 ≡ 1 [ZMOD S.h] := (Int.ModEq.of_dvd hdh ha0L).trans hn1h
  have ha0P : a0 ≡ x [ZMOD S.Pr] := (Int.ModEq.of_dvd hdP ha0L).trans hn1P
  have hML : ((S.M * S.L : ℕ) : ℝ) = S.M * S.L := by push_cast; ring
  refine ⟨(a0 : ℝ) / ((S.M * S.L : ℕ) : ℝ), fun v hv => ?_⟩
  rcases (S.mem_V_iff v).1 hv with ⟨j, hj1, hj2, hd, rfl⟩ | ⟨k, c, hk, hc1, hc2, hc3, rfl⟩ |
    ⟨b, hb1, hb2, p, hp, rfl⟩ | ⟨b, z1, r, q, hb1, hb2, hz1, hbz, hy, hpos, rfl⟩
  · have e : (a0 : ℝ) / ((S.M * S.L : ℕ) : ℝ) * ((j * S.L : ℕ) : ℝ) =
        ((a0 * (j : ℤ) : ℤ) : ℝ) / (S.M : ℕ) := by
      rw [hML]; push_cast; field_simp
    rw [e]; exact ge_clock' S.M S.M_pos a0 ha0M j hd
  · have e : (a0 : ℝ) / ((S.M * S.L : ℕ) : ℝ) * (((k * S.h + c) * (S.M * S.Pr) : ℕ) : ℝ) =
        ((a0 * (c : ℤ) : ℤ) : ℝ) / (S.h : ℕ) + ((a0 * k : ℤ) : ℝ) := by
      rw [hML, hLe]; push_cast; field_simp; ring
    rw [e, dist1_add_int]
    exact ge_ref' S.h S.M S.hpos S.M_pos a0 ha0h c (S.h_odd c hc2) hc3
  · obtain ⟨f, hf⟩ := S.p_dvd_Pr p hp
    have hp0 : 0 < p := (S.hPp p hp).pos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have hdiv : S.Pr / p = f := by rw [hf]; exact Nat.mul_div_cancel_left f hp0
    have hfr : (S.Pr : ℝ) = p * f := by exact_mod_cast hf
    have hf0 : (0 : ℝ) < f := by
      have : 0 < S.Pr := S.Pr_pos
      rw [hf] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have e : (a0 : ℝ) / ((S.M * S.L : ℕ) : ℝ) *
        ((b * S.jP b p * (S.M * S.h * (S.Pr / p)) : ℕ) : ℝ) =
        ((a0 * ((b * S.jP b p : ℕ) : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
      rw [hML, hLe, hdiv, hfr]; push_cast; field_simp
    rw [e]
    have hpd : (p : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast S.p_dvd_Pr p hp
    have hax : a0 ≡ x [ZMOD p] := Int.ModEq.of_dvd hpd ha0P
    have hcg := dist1_cong (a0 * ((b * S.jP b p : ℕ) : ℤ)) (((b * S.jP b p : ℕ) : ℤ) * x) p hp0
      (by rw [mul_comm]; exact hax.mul_left _)
    rw [hcg]
    exact hP b hb1 hb2 p hp
  · have hq0 : 0 < q := S.q_pos (r, q) hy
    obtain ⟨f, hf⟩ := S.q_dvd_Pr (r, q) hy
    have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
    have hdiv : S.Pr / q = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    have hfr : (S.Pr : ℝ) = q * f := by exact_mod_cast hf
    have hf0 : (0 : ℝ) < f := by
      have : 0 < S.Pr := S.Pr_pos
      rw [hf] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
    have hcop := S.coprime_h_q (r, q) hy
    have hrq := (S.hX (r, q) hy).2.2
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hrq
    set c0 := cfun S.h r q with hc0
    have e : (a0 : ℝ) / ((S.M * S.L : ℕ) : ℝ) *
        ((b * S.ee b z1 r q * (S.M * (S.Pr / q)) : ℕ) : ℝ) =
        ((a0 * ((b * S.ee b z1 r q : ℕ) : ℤ) : ℤ) : ℝ) / ((S.h * q : ℕ) : ℝ) := by
      rw [hML, hLe, hdiv, hfr]; push_cast; field_simp
    rw [e]
    have hc0h : (c0 : ℤ) ≡ 1 [ZMOD S.h] := by
      have : c0 ≡ 1 [MOD S.h] := by
        unfold Nat.ModEq; rw [hcmod, Nat.mod_eq_of_lt S.hh.one_lt]
      exact_mod_cast Int.natCast_modEq_iff.2 this
    set u : ℤ := (c0 : ℤ) * a0 with hu
    have hu1 : u ≡ 1 [ZMOD S.h] := by
      have := hc0h.mul ha0h
      rw [hu]; simpa using this
    have hqPr : ((q : ℕ) : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast (⟨f, hf⟩ : q ∣ S.Pr)
    have hu2 : u * r ≡ x [ZMOD q] := by
      have h1 : u * r = a0 * ((c0 : ℤ) * r) := by rw [hu]; ring
      have h2 : a0 * ((c0 : ℤ) * r) ≡ a0 * 1 [ZMOD q] := hcr.mul_left _
      rw [h1]
      exact h2.trans (by simpa using Int.ModEq.of_dvd hqPr ha0P)
    have hmod : a0 * ((b * S.ee b z1 r q : ℕ) : ℤ) ≡
        ((b * z1 : ℕ) : ℤ) * ((S.jX b z1 r q : ℕ) : ℤ) * u [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have h1 := (coff_modeq S.h r q (S.jX b z1 r q) z1).mul_left (a0 * (b : ℤ))
      have h2 : a0 * (b : ℤ) * ((z1 : ℤ) * (S.jX b z1 r q : ℕ) * c0) =
          ((b * z1 : ℕ) : ℤ) * ((S.jX b z1 r q : ℕ) : ℤ) * u := by rw [hu]; push_cast; ring
      have h3 : a0 * ((b * S.ee b z1 r q : ℕ) : ℤ) = a0 * (b : ℤ) * (coff S.h r q (S.jX b z1 r q) z1 : ℕ) := by
        unfold ee; push_cast; ring
      rw [h3]
      rw [h2] at h1
      exact h1
    rw [dist1_cong _ _ (S.h * q) hD hmod]
    exact hX b z1 r q hb1 hb2 hz1 hbz hy u hu1 hu2

/-- The clock gives `ML(V) ≤ 1/M`: no `δ ∈ (1/M, 1]` is achieved. -/
theorem not_lonely_above (δ : ℝ) (h1 : 1 / (S.M : ℝ) < δ) (h2 : δ ≤ 1) : ¬ Lonely S.V δ := by
  rintro ⟨t, ht⟩
  have hM := S.hM
  have hM0 : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hδ : 0 < δ := lt_trans (by positivity) h1
  obtain ⟨K, hK⟩ : ∃ K, S.M = K + 2 := ⟨S.M - 2, by omega⟩
  have hNM : S.M ≤ S.N := by have := S.hN; have := S.hC; nlinarith
  have key := pigeon K δ hδ h2 (t * S.L) (by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem : j * S.L ∈ S.V := (S.mem_V_iff _).2 (Or.inl ⟨j, hj.1, by omega, by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega, rfl⟩)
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

end PSys


/-! ### Q4b : the offset conditions and the yes instance -/

namespace PSys

variable (S : PSys)

/-- An integer with residues `1` or `2` modulo each exclusion prime that avoids every exclusion
(it encodes a satisfying assignment). -/
def Good (x : ℤ) : Prop :=
  (∀ p ∈ S.P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) ∧ ∀ y ∈ S.X, ¬ x ≡ y.1 [ZMOD y.2]

/-- The offset condition of the unary families: `dist1 (b j x / p) ≥ 1/M` for `x ≡ 1, 2 (mod p)`. -/
def OffP : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 2 * S.C - 1 → ∀ p ∈ S.P, ∀ x : ℤ, (x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) →
    1 / (S.M : ℝ) ≤ dist1 ((((b * S.jP b p : ℕ) : ℤ) * x : ℤ) / (p : ℝ))

/-- The offset condition of the clause families (the conclusion of the offset lemma). -/
def OffX : Prop :=
  ∀ b z1 : ℕ, ∀ r : ℤ, ∀ q : ℕ, 1 ≤ b → b ≤ 2 * S.C - 1 → 1 ≤ z1 → b * z1 ≤ 4 * S.C →
    (r, q) ∈ S.X → ∀ x : ℤ, (∀ p ∈ S.P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ¬ x ≡ r [ZMOD q] →
      ∀ u : ℤ, u ≡ 1 [ZMOD S.h] → u * r ≡ x [ZMOD q] →
        1 / (S.M : ℝ) ≤
          dist1 ((((b * z1 : ℕ) : ℤ) * ((S.jX b z1 r q : ℕ) : ℤ) * u : ℤ) / ((S.h * q : ℕ) : ℝ))

/-- **Yes instance.**  With the offset conditions, a good integer gives `ML(V) = 1/M`. -/
theorem yes_of_good (hP : S.OffP) (hX : S.OffX) (x : ℤ) (hx : S.Good x) :
    GSys.YesInst S.V S.M := by
  refine ⟨S.complete x ?_ ?_, fun δ h1 h2 => S.not_lonely_above δ h1 h2⟩
  · intro b hb1 hb2 p hp
    exact hP b hb1 hb2 p hp x (hx.1 p hp)
  · intro b z1 r q hb1 hb2 hz1 hbz hy u hu1 hu2
    exact hX b z1 r q hb1 hb2 hz1 hbz hy x hx.1 (hx.2 (r, q) hy) u hu1 hu2

/-- With the unary exclusions `(r, p)`, `3 ≤ r ≤ p - 1`, solving is the same as being good. -/
theorem solves_iff_good (hunary : ∀ p ∈ S.P, ∀ r : ℤ, 3 ≤ r → r ≤ p - 1 → (r, p) ∈ S.X) (x : ℤ) :
    S.Solves x ↔ S.Good x := by
  constructor
  · rintro ⟨hz, hX⟩
    refine ⟨fun p hp => ?_, hX⟩
    have hpz : (0 : ℤ) < p := by exact_mod_cast (S.hPp p hp).pos
    have hmm := Int.mod_modEq x p
    have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ hpz.ne'
    have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ hpz
    by_cases h2 : x % (p : ℤ) = 0
    · exfalso
      exact hz p hp (Int.dvd_of_emod_eq_zero h2)
    by_cases h3 : x % (p : ℤ) = 1
    · left; rw [h3] at hmm; exact hmm.symm
    by_cases h4 : x % (p : ℤ) = 2
    · right; rw [h4] at hmm; exact hmm.symm
    exfalso
    exact hX (x % (p : ℤ), p) (hunary p hp _ (by omega) (by omega)) hmm.symm
  · rintro ⟨hg, hX⟩
    refine ⟨fun p hp hd => ?_, hX⟩
    have hp17 : 17 ≤ p := by have := S.hPZ p hp; have := S.hC; omega
    have hx0 : x ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).2 hd
    rcases hg p hp with h1 | h1
    · have := Int.modEq_iff_dvd.1 (hx0.symm.trans h1)
      have := Int.le_of_dvd (by norm_num) this
      omega
    · have := Int.modEq_iff_dvd.1 (hx0.symm.trans h1)
      have := Int.le_of_dvd (by norm_num) this
      omega

end PSys

/-! ### Q5 : existence of offsets and the promise statement -/

/-- **Offsets exist.**  For data satisfying the hypotheses of the per-state reduction (and the
hypothesis that each exclusion `(r, q)` has an alphabet `D` of at most `8` residues containing `r`
and all pattern residues), offsets `jP`, `jX` exist for which the offset conditions hold. -/
theorem exists_offsets (C M h N : ℕ) (P : Finset ℕ) (X : Finset (ℤ × ℕ))
    (hC : 4 ≤ C) (hM : 64 ≤ M) (hh : h.Prime) (hhb : 40 * C * M ≤ h)
    (hPp : ∀ p ∈ P, p.Prime) (hPZ : ∀ p ∈ P, 4 * C < p) (hPh : ∀ p ∈ P, p ≠ h)
    (hPM : ∀ p ∈ P, ¬ p ∣ M)
    (hX : ∀ y ∈ X, (∃ Q ⊆ P, y.2 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2 ∧ IsCoprime y.1 (y.2 : ℤ))
    (hN : 4 * C * M ≤ N)
    (hD : ∀ y ∈ X, ∃ D : Finset ℤ, D.card ≤ 8 ∧ y.1 ∈ D ∧
      ∀ x : ℤ, (∀ p ∈ P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ∃ d ∈ D, x ≡ d [ZMOD y.2]) :
    ∃ S : PSys, S.C = C ∧ S.M = M ∧ S.h = h ∧ S.N = N ∧ S.P = P ∧ S.X = X ∧ S.OffP ∧ S.OffX := by
  classical
  have hjP : ∀ b p : ℕ, ∃ j : ℕ, p ∈ P → (1 ≤ j ∧ j < p) ∧
      (1 ≤ b → b ≤ 2 * C - 1 → ∀ x : ℤ, (x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) →
        1 / (M : ℝ) ≤ dist1 ((((b * j : ℕ) : ℤ) * x : ℤ) / (p : ℝ))) := by
    intro b p
    by_cases hp : p ∈ P
    · have hp4 := hPZ p hp
      by_cases hb : 1 ≤ b ∧ b ≤ 2 * C - 1
      · obtain ⟨j, hj1, hj2, hj3⟩ := LonelyNPNS2c.offsetP p b M (hPp p hp) (by omega) hb.1
          (by omega) hM
        exact ⟨j, fun _ => ⟨⟨hj1, hj2⟩, fun _ _ => hj3⟩⟩
      · exact ⟨1, fun _ => ⟨⟨le_refl _, by omega⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose jP hjP using hjP
  have hjX : ∀ b z1 : ℕ, ∀ r : ℤ, ∀ q : ℕ, ∃ j : ℕ, (r, q) ∈ X → (1 ≤ j ∧ j ≤ q) ∧
      (1 ≤ b → b ≤ 2 * C - 1 → 1 ≤ z1 → b * z1 ≤ 4 * C → ∀ x : ℤ,
        (∀ p ∈ P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ¬ x ≡ r [ZMOD q] →
        ∀ u : ℤ, u ≡ 1 [ZMOD h] → u * r ≡ x [ZMOD q] →
          1 / (M : ℝ) ≤ dist1 ((((b * z1 : ℕ) : ℤ) * (j : ℤ) * u : ℤ) / ((h * q : ℕ) : ℝ))) := by
    intro b z1 r q
    by_cases hy : (r, q) ∈ X
    · obtain ⟨⟨Q, hQ, hq⟩, hq2, hr⟩ := hX (r, q) hy
      obtain ⟨D, hD8, hrD, hDx⟩ := hD (r, q) hy
      have hcop : Nat.Coprime h q := by
        rw [show q = ∏ p ∈ Q, p from hq]
        apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes hh (hPp p (hQ hp))).2 (hPh p (hQ hp)).symm
      by_cases hb : 1 ≤ b ∧ b ≤ 2 * C - 1 ∧ 1 ≤ z1 ∧ b * z1 ≤ 4 * C
      · obtain ⟨j, hj1, hj2, hj3⟩ := LonelyNPNS2c.offset1 C M h hC hM hhb Q
          (fun p hp => hPp p (hQ hp)) (fun p hp => hPZ p (hQ hp)) q hq hq2 hcop r hr D hD8 hrD
          (b * z1) (Nat.mul_pos hb.1 hb.2.2.1) hb.2.2.2
        refine ⟨j, fun _ => ⟨⟨hj1, hj2⟩, fun _ _ _ _ x hx hxr u hu1 hu2 => ?_⟩⟩
        exact hj3 x (hDx x hx) hxr u hu1 hu2
      · exact ⟨1, fun _ => ⟨⟨le_refl _, by omega⟩, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose jX hjX using hjX
  refine ⟨⟨C, M, h, N, P, X, jP, jX, hC, hM, hh, hhb, hPp, hPZ, hPh, hPM, hX, hN,
    fun b p hp => (hjP b p hp).1, fun b z1 r q hy => (hjX b z1 r q hy).1⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro b hb1 hb2 p hp x hx
    exact (hjP b p hp).2 hb1 hb2 x hx
  · intro b z1 r q hb1 hb2 hz1 hbz hy x hx hxr u hu1 hu2
    exact (hjX b z1 r q hy).2 hb1 hb2 hz1 hbz x hx hxr u hu1 hu2

/-- **Proposition (per-state reduction), Lonely level.**  For data as in the paper (`C ≥ 4`,
`M ≥ 64`, `h` prime `≥ 40 C M`, `N ≥ 4 C M`, exclusion primes above `4 C`, the unary exclusions
`(r, p)`, `3 ≤ r ≤ p - 1`, in `X`, clause moduli products of exclusion primes, an alphabet of at most
`8` residues for each exclusion) there are offsets such that the speed set `V` satisfies:
the system is solvable iff `ML(V) = 1/M` (yes instance) iff `V` is not a no instance (`ML(V) <
1/(C M)`).  Sizes and running times are not formalised. -/
theorem perstate2 (C M h N : ℕ) (P : Finset ℕ) (X : Finset (ℤ × ℕ))
    (hC : 4 ≤ C) (hM : 64 ≤ M) (hh : h.Prime) (hhb : 40 * C * M ≤ h)
    (hPp : ∀ p ∈ P, p.Prime) (hPZ : ∀ p ∈ P, 4 * C < p) (hPh : ∀ p ∈ P, p ≠ h)
    (hPM : ∀ p ∈ P, ¬ p ∣ M)
    (hX : ∀ y ∈ X, (∃ Q ⊆ P, y.2 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2 ∧ IsCoprime y.1 (y.2 : ℤ))
    (hN : 4 * C * M ≤ N)
    (hunary : ∀ p ∈ P, ∀ r : ℤ, 3 ≤ r → r ≤ p - 1 → (r, p) ∈ X)
    (hD : ∀ y ∈ X, ∃ D : Finset ℤ, D.card ≤ 8 ∧ y.1 ∈ D ∧
      ∀ x : ℤ, (∀ p ∈ P, x ≡ 1 [ZMOD p] ∨ x ≡ 2 [ZMOD p]) → ∃ d ∈ D, x ≡ d [ZMOD y.2]) :
    ∃ S : PSys, S.C = C ∧ S.M = M ∧ S.h = h ∧ S.N = N ∧ S.P = P ∧ S.X = X ∧
      ((∃ x : ℤ, S.Solves x) → GSys.YesInst S.V S.M) ∧
      ((¬ ∃ x : ℤ, S.Solves x) → GSys.NoInst S.V S.M S.C) ∧
      ((∃ x : ℤ, S.Solves x) ↔ GSys.YesInst S.V S.M) ∧
      ((∃ x : ℤ, S.Solves x) ↔ ¬ GSys.NoInst S.V S.M S.C) := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6, hP, hXo⟩ :=
    exists_offsets C M h N P X hC hM hh hhb hPp hPZ hPh hPM hX hN hD
  have hu : ∀ p ∈ S.P, ∀ r : ℤ, 3 ≤ r → r ≤ p - 1 → (r, p) ∈ S.X := by
    rw [h5, h6]; exact hunary
  have hy : (∃ x : ℤ, S.Solves x) → GSys.YesInst S.V S.M := by
    rintro ⟨x, hx⟩
    exact S.yes_of_good hP hXo x ((S.solves_iff_good hu x).1 hx)
  have hn : (¬ ∃ x : ℤ, S.Solves x) → GSys.NoInst S.V S.M S.C := S.sound_noinst
  have hCS : 1 ≤ S.C := by have := S.hC; omega
  have hMS : 1 ≤ S.M := by have := S.hM; omega
  refine ⟨S, h1, h2, h3, h4, h5, h6, hy, hn, ⟨hy, fun hY => ?_⟩, ⟨fun hs hno => ?_, fun hN' => ?_⟩⟩
  · by_contra hno
    exact GSys.yes_no_disjoint S.V S.M S.C hCS hMS hY (hn hno)
  · exact GSys.yes_no_disjoint S.V S.M S.C hCS hMS (hy hs) hno
  · by_contra hno
    exact hN' (hn hno)

end LonelyNPNS2

#print axioms LonelyNPNS2.PSys.complete
#print axioms LonelyNPNS2.PSys.not_lonely_above
#print axioms LonelyNPNS2.PSys.yes_of_good
#print axioms LonelyNPNS2.PSys.solves_iff_good
#print axioms LonelyNPNS2.exists_offsets
#print axioms LonelyNPNS2.perstate2
