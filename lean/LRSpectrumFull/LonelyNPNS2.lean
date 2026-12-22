/-
# Per-state families, first part: the system and its soundness

Second part of the formalisation of the "per-state" construction (subsection "Per-state families:
exponent 1/2" of Paper A), on top of `LonelyNPNS` (residue collapse, generalised reference step,
natural states).  Conventions as in `LonelyNP`: `dist1 x` is the distance from `x` to the nearest
integer, `Lonely V δ` says that some real time keeps every speed of `V` at distance `≥ δ`.

Contents.

* `natst_iff` : the decidable form of naturality used in the controls of `LonelyNPNS` (`(z a) % h`
  equals `1` or `h - 1`) is equivalent to the form of the theorems (`ε z a ≡ 1 (mod h)`).
* `ns_complete_b` : the natural-state theorem with survival required only for `k < b`
  (the form used in the paper; `ns_complete` of `LonelyNPNS` asks for all `k < 2C - 1`).
* `PSys` : the per-state system.  Data `C, M, h, N`, a finite set `P` of primes (the exclusion
  primes, all above `4C`), a finite set `X` of exclusions `(r, q)` (`q` a product of elements of `P`,
  `r` a unit modulo `q`) and offsets `jP b p`, `jX b z₁ r q`.  Its speed set `PSys.V` is the union of
  the clock `{j L}`, the reference `{(k h + c) Λ / h}`, the unary exclusions
  `{b jP Λ / p}` and the clause exclusions `{b e Λ / (h q)}`, with `L = h ∏ P`, `Λ = M L`.
* `PSys.sound` : if no integer solves the system (`p ∤ x` for `p ∈ P`, `x ≢ r (mod q)` for
  `(r, q) ∈ X`) then no `δ ≥ 1/(C M)` is achieved.  The proof uses the long clock lemma with
  `N ≥ 4 C M`, the error bound `1/N` of the clock, `ns_complete_b`, and the zero classes and the
  exclusions of the paper.

Sizes and running times are not formalised.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2
import LRSpectrumFull.LonelyNPNS

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPNS

namespace LonelyNPNS2

/-! ### Q1 : the two forms of naturality -/

lemma neg_one_emod (h : ℕ) (hh : 2 ≤ h) : ((-1 : ℤ) % (h : ℤ)) = (h : ℤ) - 1 := by
  rw [show (-1 : ℤ) = ((h : ℤ) - 1) + (h : ℤ) * (-1) by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]

/-- The decidable form of naturality (`(z a) % h ∈ {1, h-1}`) is the form of the theorems
(`ε z a ≡ 1 (mod h)`, `ε = ±1`). -/
theorem natst_iff (Z h b : ℕ) (a : ℤ) (hh : 2 ≤ h) (hb : 1 ≤ b) :
    NatSt Z h b a ↔ ∃ z : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z ∧ b * z ≤ Z ∧
      ε * z * a ≡ 1 [ZMOD h] := by
  constructor
  · rintro ⟨z, hz, hz1, hbz, hmod⟩
    refine ⟨z, ?_⟩
    have h2 := Int.mod_modEq ((z : ℤ) * a) h
    rcases hmod with h1 | h1
    · rw [h1] at h2
      exact ⟨1, Or.inl rfl, hz1, hbz, by simpa using h2.symm⟩
    · rw [h1] at h2
      have h3 : (z : ℤ) * a ≡ -1 [ZMOD h] :=
        h2.symm.trans (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
      refine ⟨-1, Or.inr rfl, hz1, hbz, ?_⟩
      have := h3.mul_left (-1)
      simpa [mul_assoc] using this
  · rintro ⟨z, ε, hε, hz1, hbz, hmod⟩
    refine ⟨z, ?_, hz1, hbz, ?_⟩
    · have : z ≤ b * z := Nat.le_mul_of_pos_left z hb
      omega
    · rcases hε with rfl | rfl
      · left
        have : ((z : ℤ) * a) % (h : ℤ) = 1 % (h : ℤ) := by simpa using hmod
        rw [this]; exact Int.emod_eq_of_lt (by norm_num) (by omega)
      · right
        have h3 : (z : ℤ) * a ≡ -1 [ZMOD h] := by
          have := hmod.mul_left (-1)
          simpa [mul_assoc] using this
        have : ((z : ℤ) * a) % (h : ℤ) = (-1) % (h : ℤ) := h3
        rw [this]; exact neg_one_emod h hh

/-- The exhaustive control of `LonelyNPNS` in the form of the theorems. -/
theorem control_C2_M8_h131_zmod :
    ∀ b < 4, 1 ≤ b → ∀ a < b * 131, Nat.Coprime a b → SurvI 2 2 8 131 b (a : ℤ) →
      ∃ z : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ z ∧ b * z ≤ 8 ∧
        ε * z * (a : ℤ) ≡ 1 [ZMOD 131] := by
  intro b hb hb1 a ha hc hs
  have := (natst_iff 8 131 b (a : ℤ) (by norm_num) hb1).1
    (control_C2_M8_h131 b hb hb1 a ha hc hs)
  simpa using this

/-! ### The natural-state theorem with survival for `k < b` only -/

/-- Survival of the reference speeds `u = k h + c` with `k < b` only (the form in the paper). -/
def SurvB (C K M h b : ℕ) (a : ℤ) : Prop :=
  ∀ k c : ℕ, k < b → h ≤ M * c → 2 * c ≤ h →
    1 / ((K : ℝ) * C * M) ≤ dist1 (((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ))

/-- `ns_complete` with `SurvB`: the proof of `LonelyNPNS.ns_complete` only uses `k < b`. -/
theorem ns_complete_b (C K M h b : ℕ) (a : ℤ) (hh : h.Prime) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hM : 4 ≤ M) (hhb : 2 * K * C * M ≤ h) (hb1 : 1 ≤ b)
    (hab : IsCoprime a (b : ℤ)) (hs : SurvB C K M h b a) :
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
  have hall : ∀ c : ℕ, h ≤ M * c → 2 * c ≤ h →
      (b : ℝ) / ((K : ℝ) * C * M) ≤ dist1 (((a * c : ℤ) : ℝ) / h) := by
    intro c hc1 hc2
    set β : ℝ := (((c : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) with hβ
    obtain ⟨k, hk, hkd⟩ := residue_collapse_exists b hb0 a hab β
    have hbβ : (b : ℝ) * β = ((a * c : ℤ) : ℝ) / h := by
      rw [hβ]; push_cast; field_simp
    have hkeq : (k : ℝ) * a / b + β = ((((k * h + c : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * h : ℕ) : ℝ) := by
      rw [hβ]; push_cast; field_simp
    have h1 := hs k c hk hc1 hc2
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

/-! ### Q2 : the per-state system -/

/-- The per-state system.  `X` is the set of exclusions `(r, q)`; `jP b p` and `jX b z₁ r q` are the
offsets of the families of the state `b`. -/
structure PSys where
  C : ℕ
  M : ℕ
  h : ℕ
  N : ℕ
  P : Finset ℕ
  X : Finset (ℤ × ℕ)
  jP : ℕ → ℕ → ℕ
  jX : ℕ → ℕ → ℤ → ℕ → ℕ
  hC : 4 ≤ C
  hM : 64 ≤ M
  hh : h.Prime
  hhb : 40 * C * M ≤ h
  hPp : ∀ p ∈ P, p.Prime
  hPZ : ∀ p ∈ P, 4 * C < p
  hPh : ∀ p ∈ P, p ≠ h
  hPM : ∀ p ∈ P, ¬ p ∣ M
  hX : ∀ y ∈ X, (∃ Q ⊆ P, y.2 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2 ∧ IsCoprime y.1 (y.2 : ℤ)
  hN : 4 * C * M ≤ N
  hjP : ∀ b p, p ∈ P → 1 ≤ jP b p ∧ jP b p < p
  hjX : ∀ b z1 r q, (r, q) ∈ X → 1 ≤ jX b z1 r q ∧ jX b z1 r q ≤ q

namespace PSys

variable (S : PSys)

/-- The product of the exclusion primes. -/
def Pr : ℕ := ∏ p ∈ S.P, p

/-- `L = h P`; `Λ = M L`. -/
def L : ℕ := S.h * S.Pr

/-- `x` solves the system: `p ∤ x` for `p ∈ P`, `x ≢ r (mod q)` for `(r, q) ∈ X`. -/
def Solves (x : ℤ) : Prop :=
  (∀ p ∈ S.P, ¬ (p : ℤ) ∣ x) ∧ ∀ y ∈ S.X, ¬ x ≡ y.1 [ZMOD y.2]

/-- The clock `{j L : 1 ≤ j ≤ N, M ∤ j}`. -/
def Vclock : Finset ℕ :=
  ((Icc 1 S.N).filter (fun j => ¬ S.M ∣ j)).image (fun j => j * S.L)

/-- The reference `{(k h + c) Λ / h : k ≤ 2C-2, ⌈h/M⌉ ≤ c ≤ ⌊h/2⌋}`, with `Λ / h = M P`. -/
def Vref : Finset ℕ :=
  ((range (2 * S.C - 1)) ×ˢ ((Icc 1 (S.h / 2)).filter (fun c => S.h ≤ S.M * c))).image
    (fun kc => (kc.1 * S.h + kc.2) * (S.M * S.Pr))

/-- The unary exclusions `{b j Λ / p}`, with `Λ / p = M h (P/p)`. -/
def V0 : Finset ℕ :=
  ((Icc 1 (2 * S.C - 1)) ×ˢ S.P).image
    (fun bp => bp.1 * S.jP bp.1 bp.2 * (S.M * S.h * (S.Pr / bp.2)))

/-- The multiplier `e` of a family: `e ≡ z₁ j ŝ⁻¹ (mod h q)`. -/
noncomputable def ee (b z1 : ℕ) (r : ℤ) (q : ℕ) : ℕ := coff S.h r q (S.jX b z1 r q) z1

/-- The exclusion families `{b e Λ / (h q)}`, with `Λ / (h q) = M (P/q)`. -/
noncomputable def VX : Finset ℕ :=
  (((((Icc 1 (2 * S.C - 1)) ×ˢ (Icc 1 (4 * S.C))).filter (fun bz => bz.1 * bz.2 ≤ 4 * S.C)) ×ˢ
      S.X).filter (fun w => 0 < S.ee w.1.1 w.1.2 w.2.1 w.2.2)).image
    (fun w => w.1.1 * S.ee w.1.1 w.1.2 w.2.1 w.2.2 * (S.M * (S.Pr / w.2.2)))

/-- The speed set. -/
noncomputable def V : Finset ℕ := S.Vclock ∪ S.Vref ∪ S.V0 ∪ S.VX

lemma mem_V_iff (v : ℕ) :
    v ∈ S.V ↔
      (∃ j, 1 ≤ j ∧ j ≤ S.N ∧ ¬ S.M ∣ j ∧ v = j * S.L) ∨
      (∃ k c, k < 2 * S.C - 1 ∧ 1 ≤ c ∧ 2 * c ≤ S.h ∧ S.h ≤ S.M * c ∧
        v = (k * S.h + c) * (S.M * S.Pr)) ∨
      (∃ b, 1 ≤ b ∧ b ≤ 2 * S.C - 1 ∧ ∃ p ∈ S.P,
        v = b * S.jP b p * (S.M * S.h * (S.Pr / p))) ∨
      (∃ b z1 : ℕ, ∃ r : ℤ, ∃ q : ℕ, 1 ≤ b ∧ b ≤ 2 * S.C - 1 ∧ 1 ≤ z1 ∧ b * z1 ≤ 4 * S.C ∧
        (r, q) ∈ S.X ∧ 0 < S.ee b z1 r q ∧ v = b * S.ee b z1 r q * (S.M * (S.Pr / q))) := by
  simp only [V, Vclock, Vref, V0, VX, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro (((⟨j, ⟨⟨hj1, hj2⟩, hd⟩, rfl⟩ | ⟨⟨k, c⟩, ⟨hk, ⟨hc1, hc2⟩, hc3⟩, rfl⟩) |
      ⟨⟨b, p⟩, ⟨⟨hb1, hb2⟩, hp⟩, rfl⟩) | ⟨⟨⟨b, z1⟩, ⟨r, q⟩⟩, ⟨⟨⟨⟨⟨hb1, hb2⟩, ⟨hz1, hz2⟩⟩, hbz⟩, hX⟩, hpos⟩, rfl⟩)
    · exact Or.inl ⟨j, hj1, hj2, hd, rfl⟩
    · exact Or.inr (Or.inl ⟨k, c, hk, hc1, by omega, hc3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hb1, hb2, p, hp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨b, z1, r, q, hb1, hb2, hz1, hbz, hX, hpos, rfl⟩))
  · rintro (⟨j, hj1, hj2, hd, rfl⟩ | ⟨k, c, hk, hc1, hc2, hc3, rfl⟩ | ⟨b, hb1, hb2, p, hp, rfl⟩ |
      ⟨b, z1, r, q, hb1, hb2, hz1, hbz, hX, hpos, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨j, ⟨⟨hj1, hj2⟩, hd⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨k, c⟩, ⟨hk, ⟨hc1, by omega⟩, hc3⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨⟨b, p⟩, ⟨⟨hb1, hb2⟩, hp⟩, rfl⟩)
    · refine Or.inr ⟨⟨⟨b, z1⟩, ⟨r, q⟩⟩, ⟨⟨⟨⟨⟨hb1, hb2⟩, ⟨hz1, ?_⟩⟩, hbz⟩, hX⟩, hpos⟩, rfl⟩
      have : z1 ≤ b * z1 := Nat.le_mul_of_pos_left z1 hb1
      show z1 ≤ 4 * S.C
      omega

/-! #### Elementary facts -/

lemma Pr_pos : 0 < S.Pr :=
  Finset.prod_pos (fun p hp => (S.hPp p hp).pos)

lemma hpos : 0 < S.h := S.hh.pos

lemma M_pos : 0 < S.M := by have := S.hM; omega

lemma p_dvd_Pr (p : ℕ) (hp : p ∈ S.P) : p ∣ S.Pr := Finset.dvd_prod_of_mem _ hp

lemma q_dvd_Pr (y : ℤ × ℕ) (hy : y ∈ S.X) : y.2 ∣ S.Pr := by
  obtain ⟨⟨Q, hQ, hq⟩, -, -⟩ := S.hX y hy
  rw [hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hQ

lemma q_pos (y : ℤ × ℕ) (hy : y ∈ S.X) : 0 < y.2 := by
  have := (S.hX y hy).2.1; omega

lemma coprime_h_q (y : ℤ × ℕ) (hy : y ∈ S.X) : Nat.Coprime S.h y.2 := by
  obtain ⟨⟨Q, hQ, hq⟩, -, -⟩ := S.hX y hy
  rw [hq]
  apply Nat.Coprime.prod_right
  intro p hp
  have hpP := hQ hp
  exact (Nat.coprime_primes S.hh (S.hPp p hpP)).2 (S.hPh p hpP).symm

lemma Pr_div_mul (p : ℕ) (hp : p ∣ S.Pr) : S.Pr / p * p = S.Pr := Nat.div_mul_cancel hp

/-! #### Real-analysis lemmas for the error `1/N` -/

/-- Error of a speed `u Λ / D` at the time `T/Λ`, `T = a / b + M θ`. -/
lemma speed_close (T θ : ℝ) (a : ℤ) (b M N : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hT : T = (a : ℝ) / b + M * θ) (hθ : |θ| < 1 / ((M : ℝ) * b * N)) (u D : ℕ) (hD : 0 < D)
    (hu : u < b * D) :
    dist1 (T * u / D) < dist1 ((((u : ℤ) * a : ℤ) : ℝ) / ((b * D : ℕ) : ℝ)) + 1 / N := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hur : (u : ℝ) < b * D := by exact_mod_cast hu
  have e : (((u : ℤ) * a : ℤ) : ℝ) / ((b * D : ℕ) : ℝ) - T * u / D = -((u : ℝ) * M * θ / D) := by
    rw [hT]; push_cast; field_simp; ring
  have h1 : |T * u / D - (((u : ℤ) * a : ℤ) : ℝ) / ((b * D : ℕ) : ℝ)| < 1 / N := by
    rw [abs_sub_comm, e, abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg u),
      abs_of_nonneg hMr.le, abs_of_pos hDr]
    have h2 : (u : ℝ) * M * |θ| ≤ u / (b * N) := by
      calc (u : ℝ) * M * |θ| ≤ u * M * (1 / (M * b * N)) :=
            mul_le_mul_of_nonneg_left hθ.le (by positivity)
        _ = u / (b * N) := by field_simp
    calc (u : ℝ) * M * |θ| / D ≤ u / (b * N) / D := by gcongr
      _ < 1 / N := by
        rw [div_div, div_lt_div_iff₀ (by positivity) hNr]
        nlinarith
  have h3 := dist1_le_add (T * u / D) ((((u : ℤ) * a : ℤ) : ℝ) / ((b * D : ℕ) : ℝ) - T * u / D)
  rw [add_sub_cancel, abs_sub_comm] at h3
  linarith

/-- The common step of soundness: a speed `u W ∈ V` with `M L = W D` and `u < b D`. -/
lemma key (t : ℝ) (ht : ∀ v ∈ S.V, 1 / ((S.C : ℝ) * S.M) ≤ dist1 (t * v)) (a : ℤ) (b : ℕ)
    (hb : 1 ≤ b) (θ : ℝ) (hθ : |θ| < 1 / ((S.M : ℝ) * b * S.N))
    (hT : t * ((S.M * S.L : ℕ) : ℝ) = (a : ℝ) / b + S.M * θ) (u W D : ℕ) (hD : 0 < D)
    (hLam : S.M * S.L = W * D) (hu : u < b * D) (hv : u * W ∈ S.V) :
    1 / ((S.C : ℝ) * S.M) <
      dist1 ((((u : ℤ) * a : ℤ) : ℝ) / ((b * D : ℕ) : ℝ)) + 1 / S.N := by
  have hN1 : 1 ≤ S.N := by have := S.hN; have := S.hC; have := S.hM; nlinarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 := ht _ hv
  have e : t * ((u * W : ℕ) : ℝ) = (t * ((S.M * S.L : ℕ) : ℝ)) * u / D := by
    rw [hLam]; push_cast; field_simp
  rw [e] at h1
  have h2 := speed_close _ θ a b S.M S.N hb (by have := S.hM; omega) hN1 hT hθ u D hD hu
  linarith

end PSys

/-! ### Q3 : soundness -/

namespace PSys

variable (S : PSys)

/-- The multiplier `e` of a family is positive (so the speed is not `0`). -/
lemma ee_pos (b z1 : ℕ) (r : ℤ) (q : ℕ) (hy : (r, q) ∈ S.X) (hz1 : 1 ≤ z1)
    (hz1' : z1 ≤ 4 * S.C) : 0 < S.ee b z1 r q := by
  have hq0 : 0 < q := S.q_pos (r, q) hy
  have hcop := S.coprime_h_q (r, q) hy
  have hrq := (S.hX (r, q) hy).2.2
  obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hrq
  set c0 := cfun S.h r q with hc0
  have hj := S.hjX b z1 r q hy
  set j := S.jX b z1 r q with hjdef
  have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
  unfold ee coff
  rw [← hjdef, ← hc0]
  apply Nat.pos_of_ne_zero
  intro h0
  have hdvd : S.h * q ∣ z1 * j * c0 := Nat.dvd_of_mod_eq_zero h0
  -- c0 is a unit modulo h q
  have hc0h : IsCoprime (c0 : ℤ) (S.h : ℤ) := by
    have e : (c0 : ℤ) = S.h * ((c0 / S.h : ℕ) : ℤ) + 1 := by
      have := Nat.div_add_mod c0 S.h
      rw [hcmod] at this
      exact_mod_cast (by omega : c0 = S.h * (c0 / S.h) + 1)
    exact ⟨1, -((c0 / S.h : ℕ) : ℤ), by rw [e]; ring⟩
  have hc0q : IsCoprime (c0 : ℤ) (q : ℤ) := by
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hcr.symm
    exact ⟨r, -m, by linarith⟩
  have hcc : IsCoprime ((S.h * q : ℕ) : ℤ) (c0 : ℤ) := by
    push_cast
    exact (IsCoprime.mul_left hc0h.symm hc0q.symm)
  have hdvd' : ((S.h * q : ℕ) : ℤ) ∣ ((z1 * j : ℕ) : ℤ) * (c0 : ℤ) := by
    exact_mod_cast hdvd
  have h2 := hcc.dvd_of_dvd_mul_right hdvd'
  have h3 : S.h * q ∣ z1 * j := by exact_mod_cast h2
  have h4 : 0 < z1 * j := Nat.mul_pos hz1 (by omega)
  have h5 := Nat.le_of_dvd h4 h3
  have h6 : z1 * j ≤ (4 * S.C) * q := Nat.mul_le_mul hz1' hj.2
  have h7 : 4 * S.C < S.h := by have := S.hhb; have := S.hC; have := S.hM; nlinarith
  have h8 : (4 * S.C) * q < S.h * q := Nat.mul_lt_mul_of_pos_right h7 hq0
  omega

/-- **Soundness.**  If no integer solves the system then no `δ ≥ 1/(C M)` is achieved:
`ML(V) < 1/(C M)`. -/
theorem sound (hS : ¬ ∃ x : ℤ, S.Solves x) (δ : ℝ) (hδ : 1 / ((S.C : ℝ) * S.M) ≤ δ) :
    ¬ Lonely S.V δ := by
  rintro ⟨t, ht0⟩
  have ht : ∀ v ∈ S.V, 1 / ((S.C : ℝ) * S.M) ≤ dist1 (t * v) := fun v hv => hδ.trans (ht0 v hv)
  have hC := S.hC
  have hM := S.hM
  have hCr : (4 : ℝ) ≤ S.C := by exact_mod_cast hC
  have hMr : (64 : ℝ) ≤ S.M := by exact_mod_cast hM
  have hCMpos : (0 : ℝ) < (S.C : ℝ) * S.M := by positivity
  have hLpos : 0 < S.L := Nat.mul_pos S.hpos S.Pr_pos
  have hNr : (4 : ℝ) * S.C * S.M ≤ S.N := by exact_mod_cast S.hN
  have hN4 : 1 / (S.N : ℝ) ≤ 1 / (4 * S.C * S.M) :=
    one_div_le_one_div_of_le (by positivity) hNr
  have e4 : 1 / (4 * (S.C : ℝ) * S.M) = 1 / ((S.C : ℝ) * S.M) / 4 := by field_simp
  have e2 : 1 / (2 * (S.C : ℝ) * S.M) = 1 / ((S.C : ℝ) * S.M) / 2 := by field_simp
  have e40 : 1 / (40 * (S.C : ℝ) * S.M) = 1 / ((S.C : ℝ) * S.M) / 40 := by field_simp
  have hApos : 0 < 1 / ((S.C : ℝ) * S.M) := by positivity
  -- the clock
  obtain ⟨a, b, hb1, hb2, hgcd, θ, hx, hθ⟩ := long_clock S.M S.C S.N (by omega) (by omega)
    (by have := S.hN; nlinarith) (t * S.L) (by
      intro j hj1 hj2 hd
      have hmem : j * S.L ∈ S.V := (S.mem_V_iff _).2 (Or.inl ⟨j, hj1, hj2, hd, rfl⟩)
      have := ht _ hmem
      have e : t * ((j * S.L : ℕ) : ℝ) = (j : ℝ) * (t * S.L) := by push_cast; ring
      rw [e] at this; exact this)
  have hMb : (0 : ℝ) < S.M := by positivity
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb1
  have hT : t * ((S.M * S.L : ℕ) : ℝ) = (a : ℝ) / b + S.M * θ := by
    have e : t * ((S.M * S.L : ℕ) : ℝ) = (S.M : ℝ) * (t * S.L) := by push_cast; ring
    rw [e, hx]; field_simp
  have hcop : IsCoprime a (b : ℤ) := by
    have h1 : IsCoprime a ((S.M : ℤ) * b) := Int.isCoprime_iff_gcd_eq_one.2 hgcd
    exact h1.of_mul_right_right
  -- the reference speeds: survival for k < b
  have hsurv : SurvB S.C 2 S.M S.h b a := by
    intro k c hk hc1 hc2
    have hc0 : 1 ≤ c := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      have := S.hpos
      simp at hc1
      omega
    have hmem : (k * S.h + c) * (S.M * S.Pr) ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inl ⟨k, c, by omega, hc0, hc2, hc1, rfl⟩))
    have hu : k * S.h + c < b * S.h := by
      have : (k + 1) * S.h ≤ b * S.h := Nat.mul_le_mul_right _ hk
      nlinarith
    have hk' := S.key t ht a b hb1 θ hθ hT (k * S.h + c) (S.M * S.Pr) S.h S.hpos
      (by unfold L; ring) hu hmem
    have e2' : 1 / (((2 : ℕ) : ℝ) * S.C * S.M) = 1 / ((S.C : ℝ) * S.M) / 2 := by
      push_cast; field_simp
    rw [e2']
    linarith
  obtain ⟨hns, z1, ε, hε, hz1, hz2, hbz, hz⟩ := ns_complete_b S.C 2 S.M S.h b a S.hh (by omega)
    (by norm_num) (by omega) (by have := S.hhb; nlinarith) hb1 hcop hsurv
  have hbz' : b * z1 ≤ 4 * S.C := by omega
  have hz1C : z1 ≤ 4 * S.C := by
    have : z1 ≤ b * z1 := Nat.le_mul_of_pos_left z1 hb1
    omega
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine hS ⟨ε * z1 * a, ?_, ?_⟩
  · -- the zero classes
    intro p hp hdvd
    have hpr := S.hPp p hp
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpr
    have hp0 : 0 < p := hpr.pos
    have hp0r : (0 : ℝ) < p := by exact_mod_cast hp0
    rcases hpi.dvd_or_dvd hdvd with h1 | h1
    · have h1' : p ∣ (ε * z1).natAbs := Int.natCast_dvd.1 h1
      have : (ε * z1).natAbs = z1 := by rcases hε with rfl | rfl <;> simp
      rw [this] at h1'
      have := Nat.le_of_dvd (by omega) h1'
      have := S.hPZ p hp
      omega
    · obtain ⟨e0, he0⟩ := h1
      have hj := S.hjP b p hp
      have hmem : b * S.jP b p * (S.M * S.h * (S.Pr / p)) ∈ S.V :=
        (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inl ⟨b, hb1, hb2, p, hp, rfl⟩)))
      have hu : b * S.jP b p < b * p := Nat.mul_lt_mul_of_pos_left hj.2 hb1
      have hk' := S.key t ht a b hb1 θ hθ hT (b * S.jP b p) (S.M * S.h * (S.Pr / p)) p hp0
        (by
          unfold L
          rw [mul_assoc (S.M * S.h) (S.Pr / p) p, S.Pr_div_mul p (S.p_dvd_Pr p hp)]
          ring) hu hmem
      have hint : ((((b * S.jP b p : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * p : ℕ) : ℝ) =
          ((S.jP b p * e0 : ℤ) : ℝ) := by
        rw [he0]; push_cast; field_simp
      rw [hint, dist1_int] at hk'
      linarith
  · -- the exclusions
    rintro ⟨r, q⟩ hy hxr
    dsimp only at hxr
    have hq0 : 0 < q := S.q_pos (r, q) hy
    have hcop := S.coprime_h_q (r, q) hy
    have hrq := (S.hX (r, q) hy).2.2
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hrq
    set c0 := cfun S.h r q with hc0
    have hj := S.hjX b z1 r q hy
    have hcpos := S.ee_pos b z1 r q hy hz1 hz1C
    have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
    have hDr : (0 : ℝ) < ((S.h * q : ℕ) : ℝ) := by exact_mod_cast hD
    have hclt0 : S.ee b z1 r q < S.h * q := coff_lt S.h r q (S.jX b z1 r q) z1 hD
    have hmem : b * S.ee b z1 r q * (S.M * (S.Pr / q)) ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inr ⟨b, z1, r, q, hb1, hb2, hz1, hbz', hy, hcpos, rfl⟩)))
    have hu : b * S.ee b z1 r q < b * (S.h * q) := Nat.mul_lt_mul_of_pos_left hclt0 hb1
    have hk' := S.key t ht a b hb1 θ hθ hT (b * S.ee b z1 r q) (S.M * (S.Pr / q)) (S.h * q) hD
      (by
        unfold L
        rw [show S.M * (S.Pr / q) * (S.h * q) = S.M * S.h * (S.Pr / q * q) by ring,
          S.Pr_div_mul q (S.q_dvd_Pr (r, q) hy)]
        ring) hu hmem
    have hint : ((((b * S.ee b z1 r q : ℕ) : ℤ) * a : ℤ) : ℝ) / ((b * (S.h * q) : ℕ) : ℝ) =
        (((S.ee b z1 r q : ℤ) * a : ℤ) : ℝ) / ((S.h * q : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [hint] at hk'
    -- the congruence ε c a ≡ j (mod h q)
    set c := S.ee b z1 r q with hcdef
    set j := S.jX b z1 r q with hjdef
    have hc0h : (c0 : ℤ) ≡ 1 [ZMOD S.h] := by
      have : c0 ≡ 1 [MOD S.h] := by
        unfold Nat.ModEq; rw [hcmod, Nat.mod_eq_of_lt S.hh.one_lt]
      exact_mod_cast Int.natCast_modEq_iff.2 this
    have hcop' : (S.h : ℤ).natAbs.Coprime (q : ℤ).natAbs := by simpa using hcop
    have hcs : (c0 : ℤ) * (ε * z1 * a) ≡ 1 [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have hmh : (c0 : ℤ) * (ε * z1 * a) ≡ 1 * 1 [ZMOD S.h] := hc0h.mul hz
      have hmq : (c0 : ℤ) * (ε * z1 * a) ≡ c0 * r [ZMOD q] := hxr.mul_left _
      have hmq' : (c0 : ℤ) * (ε * z1 * a) ≡ 1 [ZMOD q] := hmq.trans hcr
      have := (Int.modEq_and_modEq_iff_modEq_mul hcop').1 ⟨by simpa using hmh, hmq'⟩
      push_cast; exact this
    have hcm : (c : ℤ) ≡ (z1 : ℤ) * j * c0 [ZMOD ((S.h * q : ℕ) : ℤ)] := coff_modeq S.h r q j z1
    have hA : (ε * c * a : ℤ) ≡ j [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have h1 : (ε * c * a : ℤ) ≡ ε * ((z1 : ℤ) * j * c0) * a [ZMOD ((S.h * q : ℕ) : ℤ)] :=
        (hcm.mul_left ε).mul_right a
      have h2 : (j : ℤ) * ((c0 : ℤ) * (ε * z1 * a)) ≡ j * 1 [ZMOD ((S.h * q : ℕ) : ℤ)] :=
        hcs.mul_left _
      have e : ε * ((z1 : ℤ) * j * c0) * a = (j : ℤ) * ((c0 : ℤ) * (ε * z1 * a)) := by ring
      rw [e] at h1
      simpa using h1.trans h2
    have hB : (c : ℤ) * a ≡ ε * j [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have := hA.mul_left ε
      have e : ε * (ε * c * a) = (c : ℤ) * a * (ε * ε) := by ring
      rw [e, hε2] at this
      simpa using this
    have hd := dist1_le_of_mod _ _ (S.h * q) hD hB
    have hεj : |((ε * j : ℤ) : ℝ)| = j := by rcases hε with rfl | rfl <;> simp
    rw [hεj] at hd
    have hjq : (j : ℝ) / ((S.h * q : ℕ) : ℝ) ≤ 1 / (S.h : ℝ) := by
      have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
      have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
      have hjq' : (j : ℝ) ≤ q := by exact_mod_cast hj.2
      push_cast
      rw [div_le_div_iff₀ (by positivity) hhr]
      nlinarith
    have hhr' : (40 : ℝ) * S.C * S.M ≤ S.h := by exact_mod_cast S.hhb
    have hh1 : 1 / (S.h : ℝ) ≤ 1 / (40 * S.C * S.M) :=
      one_div_le_one_div_of_le (by positivity) hhr'
    linarith

/-- The no-instance statement: `ML(V) < 1/(C M)`. -/
theorem sound_noinst (hS : ¬ ∃ x : ℤ, S.Solves x) : GSys.NoInst S.V S.M S.C :=
  fun δ hδ => S.sound hS δ hδ

end PSys

end LonelyNPNS2

#print axioms LonelyNPNS2.natst_iff
#print axioms LonelyNPNS2.control_C2_M8_h131_zmod
#print axioms LonelyNPNS2.ns_complete_b
#print axioms LonelyNPNS2.PSys.sound
#print axioms LonelyNPNS2.PSys.sound_noinst
