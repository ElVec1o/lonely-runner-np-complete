import Mathlib
import LonelyRunnerNP.LonelyNP
import LonelyRunnerNP.LonelyNPSharp

/-!
# Thresholds `c/(n+1)`: the clock lemma and the core proposition (Section 8 of the paper)

Conventions as in `LonelyNP`: `dist1` is the distance to the nearest integer, `Lonely V δ` means that
some real `t` has `δ ≤ dist1 (t * v)` for all `v ∈ V`.  Throughout `h = M + 1`, `K = M - 1`.

* `clock_lemma` : the clock lemma (from `block_sharp`).
* `regime_complete`, `regime_sound` : the core proposition for a system of incongruences.
* `cnf_iff_solution` : the 3-SAT passage.
-/

open Finset LonelyNP LonelyNPSharp

namespace LonelyNPRegime

/-! ### R-1 : the clock lemma -/

theorem clock_lemma (M : ℕ) (hM : 4 ≤ M) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1 / ((M : ℝ) * (M + 1))) (x : ℝ)
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ M - 1 → 1 / (M : ℝ) - ε ≤ dist1 ((j : ℝ) * x)) :
    ∃ s : ℤ, ∃ θ : ℝ, x = (s : ℝ) / M + θ ∧ Int.gcd s M = 1 ∧ |θ| ≤ ε := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  have hE : EHypS K ε := by
    refine ⟨hε0, ?_⟩
    have : ε ≤ 1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) := hε1.le
    push_cast at this
    rw [show ((K : ℝ) + 1) * ((K : ℝ) + 2) = ((K : ℝ) + 1) * ((K : ℝ) + 1 + 1) by ring]
    exact this
  have hmem : x ∈ Fset K (1 / ((K : ℝ) + 1) - ε) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have := hx j hj.1 (by omega)
    push_cast at this
    exact this
  rw [block_sharp K hK ε hE] at hmem
  rcases hmem with ⟨a, ha, n, θ, hθ, hxe⟩ | hexc
  · refine ⟨(a : ℤ) + n * (K + 1 : ℕ), θ, ?_, ?_, (Iblk_facts K a ε hε0 hK ha).1 θ hθ⟩
    · rw [hxe]; push_cast; field_simp; ring
    · have hcop : Nat.Coprime a (K + 1) := (Finset.mem_filter.1 ha).2
      have h1 : IsCoprime (a : ℤ) ((K + 1 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
      have h2 := h1.add_mul_left_left (n)
      rw [mul_comm] at h2
      exact Int.isCoprime_iff_gcd_eq_one.1 h2
  · exfalso
    have heq := hexc.1
    have : ε < 1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) := hε1
    push_cast at this
    rw [show ((K : ℝ) + 1) * ((K : ℝ) + 2) = ((K : ℝ) + 1) * ((K : ℝ) + 1 + 1) by ring] at heq
    linarith

/-! ### Real-analytic helpers -/

/-- A lower bound for `dist1 (n/D)` from a bound on all integer residues. -/
lemma dist1_ge_of_int (n : ℤ) (D : ℕ) (hD : 0 < D) (m : ℕ)
    (h : ∀ k : ℤ, (m : ℤ) ≤ |n - k * D|) : (m : ℝ) / D ≤ dist1 ((n : ℝ) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold dist1
  have hk := h (round ((n : ℝ) / D))
  have hk' : (m : ℝ) ≤ |(n : ℝ) - (round ((n : ℝ) / D) : ℤ) * D| := by exact_mod_cast hk
  have : (n : ℝ) / D - round ((n : ℝ) / D) = ((n : ℝ) - (round ((n : ℝ) / D) : ℤ) * D) / D := by
    field_simp
  rw [this, abs_div, abs_of_pos hD']
  exact div_le_div_of_nonneg_right hk' hD'.le

/-- `t * v` as a rational multiple of `τ = t M L`. -/
lemma tv_eq (τ t : ℝ) (M L v d w : ℕ) (hd : 0 < d) (hτ : τ = t * M * L)
    (hv : v * d = w * (M * L)) : t * v = τ * w / d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (v : ℝ) * d = w * (M * L) := by exact_mod_cast hv
  rw [eq_div_iff hd', hτ]
  linear_combination t * h1

/-- numerical inequalities for `M ≥ 4` -/
lemma ineq1 (M : ℝ) (hM : 4 ≤ M) : 1 / (2 * M ^ 2) < 1 / M - 1 / M ^ 3 := by
  have h0 : 0 < M := by linarith
  rw [div_sub_div _ _ h0.ne' (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, pow_pos h0 4, pow_pos h0 5]

lemma ineq2 (M : ℝ) (hM : 4 ≤ M) :
    1 / (M + 1) + 1 / (2 * M ^ 2) < 1 / M - 1 / M ^ 3 := by
  have h0 : 0 < M := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_sub_div _ _ h0.ne' (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, pow_pos h0 4, pow_pos h0 5, pow_pos h0 6,
    pow_pos h0 7]

lemma ineq3 (M : ℝ) (hM : 4 ≤ M) :
    1 / (2 * (M + 1)) + 1 / M ^ 2 < 1 / M - 1 / M ^ 3 := by
  have h0 : 0 < M := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_sub_div _ _ h0.ne' (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, pow_pos h0 4, pow_pos h0 5, pow_pos h0 6,
    pow_pos h0 7]

/-! ### Systems of incongruences and their speed sets -/

open Classical in
/-- The integer `c_{r,q}` of the paper: `1 ≤ c < h q`, `c ≡ 1 (mod h)`, `c r ≡ 1 (mod q)`. -/
noncomputable def cfun (h : ℕ) (r : ℤ) (q : ℕ) : ℕ :=
  if hex : ∃ c : ℕ, 1 ≤ c ∧ c < h * q ∧ c % h = 1 ∧ (c : ℤ) * r ≡ 1 [ZMOD q]
  then Classical.choose hex else 0

lemma cfun_spec (h : ℕ) (r : ℤ) (q : ℕ) (hh : 1 < h) (hq : 0 < q) (hhq : Nat.Coprime h q)
    (hrq : IsCoprime r (q : ℤ)) :
    1 ≤ cfun h r q ∧ cfun h r q < h * q ∧ cfun h r q % h = 1 ∧
      (cfun h r q : ℤ) * r ≡ 1 [ZMOD q] := by
  have hex : ∃ c : ℕ, 1 ≤ c ∧ c < h * q ∧ c % h = 1 ∧ (c : ℤ) * r ≡ 1 [ZMOD q] := by
    obtain ⟨u, v, huv⟩ := hrq.symm
    -- u * q + v * r = 1 ; so v is an inverse of r mod q
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
    have hr' : 0 ≤ v % (q : ℤ) := Int.emod_nonneg _ hqpos.ne'
    set r' : ℕ := (v % (q : ℤ)).toNat with hr'def
    have hr'cast : (r' : ℤ) = v % (q : ℤ) := Int.toNat_of_nonneg hr'
    let c := Nat.chineseRemainder hhq 1 r'
    have hc1 : (c : ℕ) ≡ 1 [MOD h] := c.2.1
    have hc2 : (c : ℕ) ≡ r' [MOD q] := c.2.2
    have hlt : (c : ℕ) < h * q := Nat.chineseRemainder_lt_mul hhq 1 r' (by omega) hq.ne'
    have hmod : (c : ℕ) % h = 1 := by
      have : (c : ℕ) % h = 1 % h := hc1
      rw [this]; exact Nat.mod_eq_of_lt hh
    refine ⟨c, ?_, hlt, hmod, ?_⟩
    · rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | h0
      · rw [h0] at hmod; simp at hmod
      · exact h0
    · have h3 : ((c : ℕ) : ℤ) ≡ (r' : ℤ) [ZMOD q] := Int.natCast_modEq_iff.2 hc2
      have h4 : (r' : ℤ) ≡ v [ZMOD q] := by
        rw [hr'cast]; exact (Int.mod_modEq v q)
      have h5 : ((c : ℕ) : ℤ) * r ≡ v * r [ZMOD q] := (h3.trans h4).mul_right r
      have h6 : v * r ≡ 1 [ZMOD q] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨u, by linarith⟩
      exact h5.trans h6
  unfold cfun
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- A system of incongruences, in the notation of the paper with `h = M + 1`: distinct primes `P`
not dividing `h`, a set `Z ⊆ P` of primes `≤ M` containing every `p ∈ P` dividing `M`, and a set `X`
of pairs `(r, q)`, `q` a product of distinct primes of `P` with `2 ≤ q ≤ M - 1`, `r` coprime to `q`. -/
structure RSys where
  M : ℕ
  hM : 4 ≤ M
  P : Finset ℕ
  hPp : ∀ p ∈ P, p.Prime
  hPh : ∀ p ∈ P, ¬ p ∣ M + 1
  Z : Finset ℕ
  hZP : Z ⊆ P
  hZle : ∀ p ∈ Z, p ≤ M
  hZM : ∀ p ∈ P, p ∣ M → p ∈ Z
  X : Finset (ℤ × ℕ)
  hXq : ∀ rq ∈ X, (∃ Q ⊆ P, rq.2 = ∏ p ∈ Q, p) ∧ 2 ≤ rq.2 ∧ rq.2 ≤ M - 1 ∧
    IsCoprime rq.1 (rq.2 : ℤ)

namespace RSys

variable (S : RSys)

/-- The modulus `p_1 ⋯ p_ν`. -/
def Pr : ℕ := ∏ p ∈ S.P, p

/-- `L = h p_1 ⋯ p_ν`. -/
def L : ℕ := (S.M + 1) * S.Pr

/-- `x` is a solution: `p ∤ x` for `p ∈ Z` and `x ≢ r (mod q)` for `(r,q) ∈ X`. -/
def Solves (x : ℤ) : Prop :=
  (∀ p ∈ S.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ rq ∈ S.X, ¬ x ≡ rq.1 [ZMOD rq.2])

/-- The clock speeds `jL`, `1 ≤ j ≤ K`. -/
def Vclock : Finset ℕ := (Icc 1 (S.M - 1)).image (fun j => j * S.L)

/-- The reference speeds `b M L / h` and `M L / ℓ`, written without division. -/
def Vref : Finset ℕ :=
  (((range (S.M + 1)).filter (fun b => 2 ≤ b ∧ 2 * b < S.M + 1 ∧ Nat.Coprime b (S.M + 1))).image
      (fun b => b * S.M * S.Pr)) ∪
  (((S.M + 1).divisors.filter (fun l => l.Prime ∧ l < S.M + 1)).image
      (fun l => S.M * ((S.M + 1) / l) * S.Pr))

/-- The speeds `M L / p`, `p ∈ Z`. -/
def VZ : Finset ℕ := S.Z.image (fun p => S.M * (S.M + 1) * (S.Pr / p))

/-- The speeds `c_{r,q} M L / (h q)`, `(r,q) ∈ X`. -/
noncomputable def VX : Finset ℕ := S.X.image (fun rq => cfun (S.M + 1) rq.1 rq.2 * S.M * (S.Pr / rq.2))

/-- The speed set `V(S)` of the paper. -/
noncomputable def V : Finset ℕ := S.Vclock ∪ S.Vref ∪ S.VZ ∪ S.VX

/-- The threshold `δ_* = 1/M - 1/M^3`. -/
noncomputable def dstar : ℝ := 1 / (S.M : ℝ) - 1 / (S.M : ℝ) ^ 3

/-- The formulas of the paper for the four families, with integer division, agree with the
division-free forms used above. -/
lemma div_forms (b l p q c : ℕ) (hl : l ∣ S.M + 1) (hp : p ∣ S.Pr) (hq : q ∣ S.Pr)
    (hl0 : 0 < l) (hp0 : 0 < p) (hq0 : 0 < q) :
    b * S.M * S.L / (S.M + 1) = b * S.M * S.Pr ∧
    S.M * S.L / l = S.M * ((S.M + 1) / l) * S.Pr ∧
    S.M * S.L / p = S.M * (S.M + 1) * (S.Pr / p) ∧
    c * S.M * S.L / ((S.M + 1) * q) = c * S.M * (S.Pr / q) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨e, he⟩ := hp
  obtain ⟨f, hf⟩ := hq
  have hM1 : 0 < S.M + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold L; apply Nat.div_eq_of_eq_mul_left hM1; ring
  · have h1 : (S.M + 1) / l = a := by
      rw [ha]; exact Nat.mul_div_cancel_left a hl0
    rw [h1]; unfold L
    apply Nat.div_eq_of_eq_mul_left hl0
    rw [ha]; ring
  · have h1 : S.Pr / p = e := by rw [he]; exact Nat.mul_div_cancel_left e hp0
    rw [h1]; unfold L
    apply Nat.div_eq_of_eq_mul_left hp0
    rw [he]; ring
  · have h1 : S.Pr / q = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    rw [h1]; unfold L
    apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos hM1 hq0)
    rw [hf]; ring

lemma mem_V_iff (v : ℕ) :
    v ∈ S.V ↔
      (∃ j, 1 ≤ j ∧ j ≤ S.M - 1 ∧ v = j * S.L) ∨
      (∃ b, 2 ≤ b ∧ 2 * b < S.M + 1 ∧ Nat.Coprime b (S.M + 1) ∧ v = b * S.M * S.Pr) ∨
      (∃ l, l ∣ S.M + 1 ∧ l.Prime ∧ l < S.M + 1 ∧ v = S.M * ((S.M + 1) / l) * S.Pr) ∨
      (∃ p ∈ S.Z, v = S.M * (S.M + 1) * (S.Pr / p)) ∨
      (∃ rq ∈ S.X, v = cfun (S.M + 1) rq.1 rq.2 * S.M * (S.Pr / rq.2)) := by
  simp only [V, Vclock, Vref, VZ, VX, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro (((⟨j, hj, rfl⟩ | (⟨b, ⟨hb1, hb2, hb3, hb4⟩, rfl⟩ | ⟨l, ⟨⟨hl1, _⟩, hl2, hl3⟩, rfl⟩)) | ⟨p, hp, rfl⟩) | ⟨rq, hrq, rfl⟩)
    · exact Or.inl ⟨j, hj.1, hj.2, rfl⟩
    · exact Or.inr (Or.inl ⟨b, hb2, hb3, hb4, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨l, hl1, hl2, hl3, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rq, hrq, rfl⟩)))
  · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨b, hb2, hb3, hb4, rfl⟩ | ⟨l, hl1, hl2, hl3, rfl⟩ |
      ⟨p, hp, rfl⟩ | ⟨rq, hrq, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨j, ⟨hj1, hj2⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨b, ⟨by omega, hb2, hb3, hb4⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨l, ⟨⟨hl1, by omega⟩, hl2, hl3⟩, rfl⟩)))
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨rq, hrq, rfl⟩

end RSys

/-! ### Basic facts on a system -/

namespace RSys
variable (S : RSys)

lemma Pr_pos : 0 < S.Pr := by
  unfold Pr
  exact Finset.prod_pos (fun p hp => (S.hPp p hp).pos)

lemma L_pos : 0 < S.L := by
  unfold L; exact Nat.mul_pos (by have := S.hM; omega) S.Pr_pos

lemma coprime_Pr_h : Nat.Coprime S.Pr (S.M + 1) := by
  unfold Pr
  apply Nat.Coprime.prod_left
  intro p hp
  exact (Nat.Prime.coprime_iff_not_dvd (S.hPp p hp)).2 (S.hPh p hp)

lemma q_dvd_Pr (rq : ℤ × ℕ) (h : rq ∈ S.X) : rq.2 ∣ S.Pr := by
  obtain ⟨Q, hQ, hq⟩ := (S.hXq rq h).1
  rw [hq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hQ

lemma coprime_h_q (rq : ℤ × ℕ) (h : rq ∈ S.X) : Nat.Coprime (S.M + 1) rq.2 :=
  (Nat.Coprime.coprime_dvd_right (S.q_dvd_Pr rq h) S.coprime_Pr_h.symm)

lemma p_dvd_Pr (p : ℕ) (hp : p ∈ S.P) : p ∣ S.Pr := Finset.dvd_prod_of_mem _ hp

end RSys

/-! ### R-2a : completeness -/

lemma abs_ge_of_lt (b h : ℤ) (hb : 0 ≤ b) (hbh : 2 * b < h) (i : ℤ) : b ≤ |b + h * i| := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · have : i ≤ -1 := by omega
    have : b + h * i ≤ -(b) := by nlinarith
    have := neg_abs_le (b + h * i)
    linarith
  · subst hi; simp [abs_of_nonneg hb]
  · have : 1 ≤ i := hi
    have : b ≤ b + h * i := by nlinarith
    exact this.trans (le_abs_self _)

lemma abs_ge_of_ne (h : ℤ) (hh : 1 ≤ h) (i : ℤ) (hi : i ≠ 0) : h - 1 ≤ |1 + h * i| := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · have : i ≤ -1 := by omega
    have : 1 + h * i ≤ -(h - 1) := by nlinarith
    have := neg_abs_le (1 + h * i)
    linarith
  · have : 1 ≤ i := hi
    have : h - 1 ≤ 1 + h * i := by nlinarith
    exact this.trans (le_abs_self _)

namespace RSys
variable (S : RSys)

/-- Construction of the integer `N` of the paper. -/
lemma exists_N (x : ℤ) (hx : S.Solves x) :
    ∃ N : ℤ, N ≡ x [ZMOD S.Pr] ∧ N ≡ 1 [ZMOD (S.M + 1 : ℕ)] ∧ Nat.Coprime N.natAbs S.M := by
  have hcop := S.coprime_Pr_h
  have hM := S.hM
  set x0 : ℕ := (x % (S.Pr : ℤ)).toNat with hx0
  have hPrpos : (0 : ℤ) < S.Pr := by exact_mod_cast S.Pr_pos
  have hx0cast : (x0 : ℤ) = x % (S.Pr : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hPrpos.ne')
  let N0 := Nat.chineseRemainder hcop x0 1
  have hN0a : (N0 : ℕ) ≡ x0 [MOD S.Pr] := N0.2.1
  have hN0b : (N0 : ℕ) ≡ 1 [MOD S.M + 1] := N0.2.2
  set N1 : ℕ := (N0 : ℕ) with hN1
  -- the correction factor
  set T : ℕ := ∏ l ∈ S.M.primeFactors.filter (fun l => ¬ l ∣ N1), l with hT
  set N : ℕ := N1 + S.Pr * (S.M + 1) * T with hNdef
  have hNa : (N : ℤ) ≡ x [ZMOD S.Pr] := by
    have h1 : (N1 : ℤ) ≡ (x0 : ℤ) [ZMOD S.Pr] := Int.natCast_modEq_iff.2 hN0a
    have h2 : (x0 : ℤ) ≡ x [ZMOD S.Pr] := by rw [hx0cast]; exact Int.mod_modEq x S.Pr
    have h3 : (N : ℤ) ≡ N1 [ZMOD S.Pr] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((S.M + 1) * T : ℕ), ?_⟩
      rw [hNdef]; push_cast; ring
    exact h3.trans (h1.trans h2)
  have hNb : (N : ℤ) ≡ 1 [ZMOD (S.M + 1 : ℕ)] := by
    have h1 : (N1 : ℤ) ≡ 1 [ZMOD (S.M + 1 : ℕ)] := Int.natCast_modEq_iff.2 hN0b
    have h3 : (N : ℤ) ≡ N1 [ZMOD (S.M + 1 : ℕ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(S.Pr * T : ℕ), ?_⟩
      rw [hNdef]; push_cast; ring
    exact h3.trans h1
  refine ⟨N, hNa, hNb, ?_⟩
  rw [Int.natAbs_natCast]
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro l hl hlM hlN
  have hMpos : S.M ≠ 0 := by omega
  by_cases hlN1 : l ∣ N1
  · -- l divides N1, hence not Pr, not h, not T
    have hlPr : ¬ l ∣ S.Pr := by
      intro hlPr
      unfold Pr at hlPr
      obtain ⟨p, hp, hlp⟩ := (Nat.Prime.prime hl).dvd_finsetProd_iff _ |>.1 hlPr
      have : l = p := (Nat.prime_dvd_prime_iff_eq hl (S.hPp p hp)).1 hlp
      subst this
      have hZ := S.hZM l hp hlM
      apply (hx.1 l hZ)
      have h1 : (N1 : ℤ) ≡ x [ZMOD S.Pr] := by
        have h1 : (N1 : ℤ) ≡ (x0 : ℤ) [ZMOD S.Pr] := Int.natCast_modEq_iff.2 hN0a
        have h2 : (x0 : ℤ) ≡ x [ZMOD S.Pr] := by rw [hx0cast]; exact Int.mod_modEq x S.Pr
        exact h1.trans h2
      have hd : (l : ℤ) ∣ x - N1 := by
        have := (Int.modEq_iff_dvd.1 h1)
        have hlPr' : (l : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast S.p_dvd_Pr l hp
        exact dvd_trans hlPr' this
      have : (l : ℤ) ∣ N1 := by exact_mod_cast hlN1
      have := dvd_add hd this
      simpa using this
    have hlh : ¬ l ∣ S.M + 1 := by
      intro hlh
      have : l ∣ 1 := by
        have := (Nat.dvd_add_right hlM).1 hlh
        exact this
      exact hl.one_lt.ne' (Nat.dvd_one.1 this)
    have hlT : ¬ l ∣ T := by
      intro hlT
      rw [hT] at hlT
      obtain ⟨p, hp, hlp⟩ := (Nat.Prime.prime hl).dvd_finsetProd_iff _ |>.1 hlT
      have hpp : p.Prime := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
      have : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).1 hlp
      subst this
      exact (Finset.mem_filter.1 hp).2 hlN1
    have hd : l ∣ S.Pr * (S.M + 1) * T := (Nat.dvd_add_right hlN1).1 hlN
    rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
      · exact hlPr h2
      · exact hlh h2
    · exact hlT h1
  · have hlT : l ∣ T := by
      rw [hT]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hl, hlM, hMpos⟩, hlN1⟩)
    have hd : l ∣ S.Pr * (S.M + 1) * T := Dvd.dvd.mul_left hlT _
    exact hlN1 ((Nat.dvd_add_left hd).1 hlN)

end RSys

namespace RSys
variable (S : RSys)

lemma speed_lower (N x : ℤ) (hNa : N ≡ x [ZMOD S.Pr]) (hNb : N ≡ 1 [ZMOD (S.M + 1 : ℕ)])
    (hNM : Nat.Coprime N.natAbs S.M) (hx : S.Solves x) :
    ∀ v ∈ S.V, ∃ d w : ℕ, 0 < d ∧ v * d = w * (S.M * S.L) ∧
      1 / (S.M : ℝ) ≤ dist1 (((N * w : ℤ) : ℝ) / d) := by
  intro v hv
  have hM := S.hM
  have hMr : (4 : ℝ) ≤ S.M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < S.M := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℤ, N = 1 + ((S.M : ℤ) + 1) * u := by
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.1 hNb.symm
    exact ⟨u, by push_cast at hu; linarith⟩
  have hNMint : IsCoprime (S.M : ℤ) N := by
    apply IsCoprime.symm
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Int.natAbs_natCast] using hNM
  rcases (S.mem_V_iff v).1 hv with ⟨j, hj1, hj2, rfl⟩ | ⟨b, hb2, hb3, hb4, rfl⟩ |
    ⟨l, hl1, hl2, hl3, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨rq, hrq, rfl⟩
  · -- clock
    refine ⟨S.M, j, by omega, by ring, ?_⟩
    have := dist1_ge_of_int (N * j) S.M (by omega) 1 (fun k => ?_)
    · simpa using this
    · apply Int.one_le_abs
      intro h0
      have hdvd : (S.M : ℤ) ∣ j * N := ⟨k, by linarith⟩
      have h1 : (S.M : ℤ) ∣ j := hNMint.dvd_of_dvd_mul_right hdvd
      have h2 : S.M ∣ j := by exact_mod_cast h1
      have := Nat.le_of_dvd (by omega) h2
      omega
  · -- reference b
    refine ⟨S.M + 1, b, by omega, by unfold L; ring, ?_⟩
    have := dist1_ge_of_int (N * b) (S.M + 1) (by omega) b (fun k => ?_)
    · refine le_trans ?_ this
      have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      push_cast
      rw [div_le_div_iff₀ hMpos (by linarith)]
      nlinarith
    · have e : N * (b : ℤ) - k * ((S.M + 1 : ℕ) : ℤ) = b + ((S.M : ℤ) + 1) * (u * b - k) := by
        push_cast; rw [hu]; ring
      rw [e]
      apply abs_ge_of_lt b ((S.M : ℤ) + 1) (by positivity) (by exact_mod_cast hb3)
  · -- reference prime
    obtain ⟨a, ha⟩ := hl1
    have hl0 : 0 < l := hl2.pos
    refine ⟨l, 1, hl0, ?_, ?_⟩
    · have e : S.M * ((S.M + 1) / l) * S.Pr * l = S.M * ((S.M + 1) / l * l) * S.Pr := by ring
      rw [e, Nat.div_mul_cancel ⟨a, ha⟩]; unfold L; ring
    · have := dist1_ge_of_int (N * (1 : ℕ)) l hl0 1 (fun k => ?_)
      · refine le_trans ?_ this
        have hlr : (l : ℝ) ≤ S.M := by exact_mod_cast (by omega : l ≤ S.M)
        have hl0r : (0 : ℝ) < l := by exact_mod_cast hl0
        push_cast
        rw [div_le_div_iff₀ hMpos hl0r]; linarith
      · apply Int.one_le_abs
        intro h0
        have h1 : (l : ℤ) ∣ N := ⟨k, by push_cast at h0; linarith⟩
        have h2 : (l : ℤ) ∣ ((S.M : ℤ) + 1) := by exact_mod_cast (⟨a, ha⟩ : l ∣ S.M + 1)
        have h3 : (l : ℤ) ∣ N - ((S.M : ℤ) + 1) * u := dvd_sub h1 (Dvd.dvd.mul_right h2 u)
        have h4 : N - ((S.M : ℤ) + 1) * u = 1 := by rw [hu]; ring
        rw [h4] at h3
        have : l ∣ 1 := by exact_mod_cast h3
        exact hl2.one_lt.ne' (Nat.dvd_one.1 this)
  · -- Z
    have hpP : p ∈ S.P := S.hZP hp
    have hpp := S.hPp p hpP
    obtain ⟨e, he⟩ := S.p_dvd_Pr p hpP
    have hp0 : 0 < p := hpp.pos
    refine ⟨p, 1, hp0, ?_, ?_⟩
    · have e1 : S.M * (S.M + 1) * (S.Pr / p) * p = S.M * (S.M + 1) * (S.Pr / p * p) := by ring
      rw [e1, Nat.div_mul_cancel (S.p_dvd_Pr p hpP)]; unfold L; ring
    · have := dist1_ge_of_int (N * (1 : ℕ)) p hp0 1 (fun k => ?_)
      · refine le_trans ?_ this
        have hlr : (p : ℝ) ≤ S.M := by exact_mod_cast S.hZle p hp
        have hl0r : (0 : ℝ) < p := by exact_mod_cast hp0
        push_cast
        rw [div_le_div_iff₀ hMpos hl0r]; linarith
      · apply Int.one_le_abs
        intro h0
        have h1 : (p : ℤ) ∣ N := ⟨k, by push_cast at h0; linarith⟩
        apply hx.1 p hp
        have h2 : (p : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast S.p_dvd_Pr p hpP
        have h3 : (p : ℤ) ∣ x - N := dvd_trans h2 (Int.modEq_iff_dvd.1 hNa)
        have := dvd_add h3 h1
        simpa using this
  · -- X
    have hq := S.hXq rq hrq
    have hqdvd := S.q_dvd_Pr rq hrq
    obtain ⟨f, hf⟩ := hqdvd
    have hq2 := hq.2.1
    have hqle := hq.2.2.1
    have hcop := S.coprime_h_q rq hrq
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec (S.M + 1) rq.1 rq.2 (by omega) (by omega) hcop hq.2.2.2
    set c := cfun (S.M + 1) rq.1 rq.2 with hc
    have hqpos : 0 < rq.2 := by omega
    have hdpos : 0 < (S.M + 1) * rq.2 := Nat.mul_pos (by omega) hqpos
    refine ⟨(S.M + 1) * rq.2, c, hdpos, ?_, ?_⟩
    · have e1 : c * S.M * (S.Pr / rq.2) * ((S.M + 1) * rq.2) =
          c * S.M * (S.M + 1) * (S.Pr / rq.2 * rq.2) := by ring
      rw [e1, Nat.div_mul_cancel ⟨f, hf⟩]; unfold L; ring
    · have := dist1_ge_of_int (N * c) ((S.M + 1) * rq.2) hdpos S.M (fun k => ?_)
      · refine le_trans ?_ this
        have hqr : (rq.2 : ℝ) + 1 ≤ S.M := by exact_mod_cast (by omega : rq.2 + 1 ≤ S.M)
        have hq0 : (0 : ℝ) < rq.2 := by exact_mod_cast hqpos
        push_cast
        rw [div_le_div_iff₀ hMpos (by positivity)]
        nlinarith
      · obtain ⟨c', hc'⟩ : ∃ c' : ℤ, (c : ℤ) = 1 + ((S.M : ℤ) + 1) * c' := by
          refine ⟨(c / (S.M + 1) : ℕ), ?_⟩
          have := Nat.div_add_mod c (S.M + 1)
          rw [hcmod] at this
          have : ((S.M + 1) * (c / (S.M + 1)) + 1 : ℕ) = c := this
          push_cast at this ⊢
          linarith
        set i : ℤ := (u + c' + ((S.M : ℤ) + 1) * u * c') - k * rq.2 with hi
        have e : N * (c : ℤ) - k * (((S.M + 1) * rq.2 : ℕ) : ℤ) = 1 + ((S.M : ℤ) + 1) * i := by
          push_cast; rw [hu, hc', hi]; ring
        rw [e]
        have hi0 : i ≠ 0 := by
          intro hi0
          have hNc : N * (c : ℤ) ≡ 1 [ZMOD rq.2] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-((S.M + 1 : ℤ) * k), ?_⟩
            have : N * (c : ℤ) = 1 + ((S.M : ℤ) + 1) * i + k * (((S.M + 1) * rq.2 : ℕ) : ℤ) := by
              rw [← e]; ring
            rw [this, hi0]; push_cast; ring
          have h1 : N * ((c : ℤ) * rq.1) ≡ N * 1 [ZMOD rq.2] := hcr.mul_left N
          have h2 : N * (c : ℤ) * rq.1 ≡ 1 * rq.1 [ZMOD rq.2] := hNc.mul_right rq.1
          have h3 : N ≡ rq.1 [ZMOD rq.2] := by
            have h1' : N * (c : ℤ) * rq.1 ≡ N [ZMOD rq.2] := by rw [mul_assoc]; simpa using h1
            simpa using h1'.symm.trans h2
          have h4 : N ≡ x [ZMOD rq.2] := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 ⟨f, hf⟩) hNa
          exact hx.2 rq hrq (h4.symm.trans h3)
        have := abs_ge_of_ne ((S.M : ℤ) + 1) (by omega) i hi0
        have h5 : (S.M : ℤ) = (S.M : ℤ) + 1 - 1 := by ring
        calc (S.M : ℤ) = (S.M : ℤ) + 1 - 1 := h5
          _ ≤ _ := this

end RSys

namespace RSys
variable (S : RSys)

/-- **Core proposition (a), completeness.**  If the system has a solution `x`, there is an integer
`N` coprime to `M` with `dist (t v) ≥ 1/M` for all `v ∈ V(S)` at `t = N/(M L)`. -/
theorem regime_complete_N (x : ℤ) (hx : S.Solves x) :
    ∃ N : ℤ, Nat.Coprime N.natAbs S.M ∧
      ∀ v ∈ S.V, 1 / (S.M : ℝ) ≤ dist1 (((N : ℝ) / (S.M * S.L)) * v) := by
  obtain ⟨N, hNa, hNb, hNM⟩ := S.exists_N x hx
  refine ⟨N, hNM, fun v hv => ?_⟩
  obtain ⟨d, w, hd, hvd, hdist⟩ := S.speed_lower N x hNa hNb hNM hx v hv
  have hM : (0 : ℝ) < S.M := by have := S.hM; exact_mod_cast (by omega : 0 < S.M)
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have := tv_eq (N : ℝ) ((N : ℝ) / (S.M * S.L)) S.M S.L v d w hd (by field_simp) hvd
  rw [this]
  push_cast at hdist ⊢
  exact hdist

/-- Completeness: a solvable system gives a `1/M`-lonely speed set. -/
theorem regime_complete (x : ℤ) (hx : S.Solves x) : Lonely S.V (1 / (S.M : ℝ)) := by
  obtain ⟨N, _, hN⟩ := S.regime_complete_N x hx
  exact ⟨(N : ℝ) / (S.M * S.L), hN⟩

/-! ### R-2b : soundness -/

lemma contra_of_small (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (v : ℕ) (hv : v ∈ S.V)
    (k : ℤ) (z : ℝ) (hvz : t * v = k + z) (hz : |z| < S.dstar) : False := by
  have hM := S.hM
  have hMr : (4 : ℝ) ≤ S.M := by exact_mod_cast hM
  have hd : S.dstar ≤ 1 / (S.M : ℝ) := by
    unfold dstar
    have : 0 < 1 / (S.M : ℝ) ^ 3 := by positivity
    linarith
  have h4 : 1 / (S.M : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hMr
  have hz2 : |z| ≤ 1 / 2 := by linarith
  have := ht v hv
  rw [hvz, dist1_add_int_of_abs_le k hz2] at this
  linarith

lemma dstar_facts : 0 < (S.M : ℝ) ∧ (4 : ℝ) ≤ S.M := by
  have := S.hM
  exact ⟨by exact_mod_cast (by omega : 0 < S.M), by exact_mod_cast this⟩

/-- Step 1 of (b): the clock lemma gives `t M L = s + σ`, `gcd (s, M) = 1`, `|σ| ≤ 1/M²`. -/
lemma sound_decomp (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) :
    ∃ s : ℤ, ∃ σ : ℝ, t * S.M * S.L = s + σ ∧ |σ| ≤ 1 / (S.M : ℝ) ^ 2 ∧ Int.gcd s S.M = 1 := by
  obtain ⟨hM0, hM4⟩ := S.dstar_facts
  have hε0 : (0 : ℝ) < 1 / (S.M : ℝ) ^ 3 := by positivity
  have hε1 : 1 / (S.M : ℝ) ^ 3 < 1 / ((S.M : ℝ) * (S.M + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hM0 hM0, mul_le_mul_of_nonneg_left hM4 (mul_pos hM0 hM0).le,
      mul_le_mul_of_nonneg_left hM4 hM0.le]
  obtain ⟨s, θ, hx, hg, hθ⟩ := clock_lemma S.M S.hM (1 / (S.M : ℝ) ^ 3) hε0 hε1 (t * S.L) (by
    intro j hj1 hj2
    have hmem : j * S.L ∈ S.V := (S.mem_V_iff _).2 (Or.inl ⟨j, hj1, hj2, rfl⟩)
    have := ht _ hmem
    unfold dstar at this
    push_cast at this
    rw [show t * ((j : ℝ) * S.L) = (j : ℝ) * (t * S.L) by ring] at this
    exact this)
  refine ⟨s, S.M * θ, ?_, ?_, hg⟩
  · have : t * S.L = s / S.M + θ := hx
    calc t * S.M * S.L = S.M * (t * S.L) := by ring
      _ = s + S.M * θ := by rw [this]; field_simp
  · rw [abs_mul, abs_of_pos hM0]
    calc (S.M : ℝ) * |θ| ≤ S.M * (1 / (S.M : ℝ) ^ 3) := by gcongr
      _ = 1 / (S.M : ℝ) ^ 2 := by field_simp

lemma sigma_small (σ : ℝ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2) (a : ℝ) (ha : 2 ≤ a) :
    |σ| / a < S.dstar := by
  obtain ⟨hM0, hM4⟩ := S.dstar_facts
  have h1 := ineq1 S.M hM4
  have : |σ| / a ≤ 1 / (2 * (S.M : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := abs_nonneg σ
    have h2 : |σ| * (2 * (S.M : ℝ) ^ 2) ≤ 2 := by
      have : |σ| * (S.M : ℝ) ^ 2 ≤ 1 := by
        calc |σ| * (S.M : ℝ) ^ 2 ≤ 1 / (S.M : ℝ) ^ 2 * (S.M : ℝ) ^ 2 := by gcongr
          _ = 1 := by field_simp
      nlinarith
    linarith
  unfold dstar
  linarith

/-- Step 2 of (b): `s` is a unit modulo `h`. -/
lemma sound_unit (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * S.M * S.L = s + σ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2) :
    Int.gcd s (S.M + 1 : ℕ) = 1 := by
  by_contra hne
  obtain ⟨l, hl, hls⟩ := Nat.exists_prime_and_dvd hne
  have hlh : l ∣ S.M + 1 := hls.trans (by
    have := Int.gcd_dvd_right s ((S.M + 1 : ℕ) : ℤ)
    exact_mod_cast this)
  have hlsz : (l : ℤ) ∣ s := by
    have h1 : ((Int.gcd s (S.M + 1 : ℕ) : ℕ) : ℤ) ∣ s := Int.gcd_dvd_left s _
    exact dvd_trans (by exact_mod_cast hls) h1
  obtain ⟨s', hs'⟩ := hlsz
  have hlle : l ≤ S.M + 1 := Nat.le_of_dvd (by omega) hlh
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  have hM := S.hM
  rcases Nat.lt_or_ge l (S.M + 1) with hlt | hge
  · -- a proper prime divisor of h
    have hmem : S.M * ((S.M + 1) / l) * S.Pr ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inl ⟨l, hlh, hl, hlt, rfl⟩)))
    have hvd : S.M * ((S.M + 1) / l) * S.Pr * l = 1 * (S.M * S.L) := by
      have e : S.M * ((S.M + 1) / l) * S.Pr * l = S.M * ((S.M + 1) / l * l) * S.Pr := by ring
      rw [e, Nat.div_mul_cancel hlh]; unfold L; ring
    have htv := tv_eq (s + σ) t S.M S.L _ l 1 hl.pos hτ.symm hvd
    refine S.contra_of_small t ht _ hmem s' (σ / l) ?_ ?_
    · rw [htv, hs']; push_cast
      have : (l : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < l)]
      exact S.sigma_small σ hσ l hlr
  · -- h = l is prime
    have hle : l = S.M + 1 := le_antisymm hlle hge
    have h2 : Nat.Coprime 2 (S.M + 1) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
      rw [← hle]; intro h2
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h2
      omega)
    have hmem : 2 * S.M * S.Pr ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inl ⟨2, le_refl _, by omega, h2, rfl⟩))
    have hvd : 2 * S.M * S.Pr * (S.M + 1) = 2 * (S.M * S.L) := by unfold L; ring
    have htv := tv_eq (s + σ) t S.M S.L _ (S.M + 1) 2 (by omega) hτ.symm hvd
    refine S.contra_of_small t ht _ hmem (2 * s') (2 * σ / (S.M + 1 : ℕ)) ?_ ?_
    · rw [htv, hs', hle]; push_cast
      have : ((S.M : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · have hh : (2 : ℝ) ≤ ((S.M + 1 : ℕ) : ℝ) / 2 := by
        have : (5 : ℝ) ≤ ((S.M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ S.M + 1)
        linarith
      have := S.sigma_small σ hσ (((S.M + 1 : ℕ) : ℝ) / 2) hh
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((S.M + 1 : ℕ) : ℝ)),
        abs_two]
      calc 2 * |σ| / ((S.M + 1 : ℕ) : ℝ) = |σ| / (((S.M + 1 : ℕ) : ℝ) / 2) := by
            field_simp
        _ < _ := this

end RSys

namespace RSys
variable (S : RSys)

/-- A reference speed `b M L / h` with `s b ≡ ±1 (mod h)` is impossible. -/
lemma no_ref (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * S.M * S.L = s + σ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2) (b : ℕ) (hb2 : 2 ≤ b)
    (hb3 : 2 * b < S.M + 1) (hb4 : Nat.Coprime b (S.M + 1)) (e : ℤ) (he : e = 1 ∨ e = -1)
    (k : ℤ) (hk : s * b = e + ((S.M : ℤ) + 1) * k) : False := by
  obtain ⟨hM0, hM4⟩ := S.dstar_facts
  have hmem : b * S.M * S.Pr ∈ S.V :=
    (S.mem_V_iff _).2 (Or.inr (Or.inl ⟨b, hb2, hb3, hb4, rfl⟩))
  have hvd : b * S.M * S.Pr * (S.M + 1) = b * (S.M * S.L) := by unfold L; ring
  have htv := tv_eq (s + σ) t S.M S.L _ (S.M + 1) b (by omega) hτ.symm hvd
  have hh : ((S.M : ℝ) + 1) ≠ 0 := by positivity
  have hk' : (s : ℝ) * b = e + ((S.M : ℝ) + 1) * k := by exact_mod_cast hk
  refine S.contra_of_small t ht _ hmem k ((e + σ * b) / ((S.M : ℝ) + 1)) ?_ ?_
  · rw [htv]; push_cast
    rw [eq_comm, ← sub_eq_zero]
    field_simp
    linear_combination (-1 : ℝ) * hk'
  · have hbr : 2 * (b : ℝ) < (S.M : ℝ) + 1 := by exact_mod_cast hb3
    have he1 : |(e : ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
    have h1 : |(e : ℝ) + σ * b| ≤ 1 + |σ| * b := by
      calc |(e : ℝ) + σ * b| ≤ |(e : ℝ)| + |σ * b| := abs_add_le _ _
        _ = 1 + |σ| * b := by rw [he1, abs_mul, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
    have h2 : |σ| * b ≤ 1 / (S.M : ℝ) ^ 2 * (((S.M : ℝ) + 1) / 2) := by
      apply mul_le_mul hσ (by linarith) (Nat.cast_nonneg b) (by positivity)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (S.M : ℝ) + 1)]
    have h3 := ineq2 S.M hM4
    have h4 : |(e : ℝ) + σ * b| / ((S.M : ℝ) + 1) ≤ 1 / ((S.M : ℝ) + 1) + 1 / (2 * (S.M : ℝ) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / ((S.M : ℝ) + 1) + 1 / (2 * (S.M : ℝ) ^ 2)) * ((S.M : ℝ) + 1) =
          1 + 1 / (S.M : ℝ) ^ 2 * (((S.M : ℝ) + 1) / 2) := by field_simp
      rw [this]; linarith
    unfold dstar; linarith

lemma pm_one_aux (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * S.M * S.L = s + σ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2) (b : ℕ) (hb1 : 1 ≤ b)
    (hb : 2 * b ≤ S.M + 1) (e : ℤ) (he : e = 1 ∨ e = -1) (k : ℤ)
    (hk : s * b = e + ((S.M : ℤ) + 1) * k) : b = 1 := by
  by_contra hb1'
  have hb2 : 2 ≤ b := by omega
  have hcop : Nat.Coprime b (S.M + 1) := by
    apply Nat.isCoprime_iff_coprime.1
    rcases he with rfl | rfl
    · exact ⟨s, -k, by push_cast; linarith⟩
    · exact ⟨-s, k, by push_cast; linarith⟩
  rcases Nat.lt_or_ge (2 * b) (S.M + 1) with hlt | hge
  · exact S.no_ref t ht s σ hτ hσ b hb2 hlt hcop e he k hk
  · have heq : 2 * b = S.M + 1 := le_antisymm hb hge
    have hd : b ∣ S.M + 1 := ⟨2, by omega⟩
    exact hb1' (Nat.Coprime.eq_one_of_dvd hcop hd)

/-- Step 3 of (b): `s ≡ ±1 (mod h)`. -/
lemma sound_pm1 (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * S.M * S.L = s + σ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2)
    (hg : Int.gcd s (S.M + 1 : ℕ) = 1) :
    s ≡ 1 [ZMOD (S.M + 1 : ℕ)] ∨ s ≡ -1 [ZMOD (S.M + 1 : ℕ)] := by
  have hM := S.hM
  have hcop : IsCoprime s ((S.M + 1 : ℕ) : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hg
  obtain ⟨u, v, huv⟩ := hcop
  push_cast at huv
  set h : ℤ := (S.M : ℤ) + 1 with hh
  have hh5 : 5 ≤ h := by omega
  set r : ℤ := u % h with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < h := Int.emod_lt_of_pos _ (by omega)
  have hrd : r = u - h * (u / h) := by
    have := Int.emod_add_mul_ediv u h
    linarith
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℤ, s * r = 1 + h * k0 := ⟨-v - s * (u / h), by rw [hrd]; nlinarith⟩
  rcases le_or_gt (2 * r) h with hcase | hcase
  · -- b = r
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0] at hk0
      have : h * k0 = -1 := by linarith
      rcases le_or_gt k0 (-1) with hk | hk
      · nlinarith
      · nlinarith
    have hrpos : 1 ≤ r := by omega
    have hb := S.pm_one_aux t ht s σ hτ hσ r.toNat (by omega) (by omega) 1 (Or.inl rfl) k0
      (by rw [Int.toNat_of_nonneg hr0]; exact hk0)
    have : r = 1 := by omega
    left
    rw [Int.modEq_iff_dvd]
    refine ⟨-k0, ?_⟩
    rw [this] at hk0
    push_cast; linarith
  · -- b = h - r
    have hb := S.pm_one_aux t ht s σ hτ hσ (h - r).toNat (by omega) (by omega) (-1) (Or.inr rfl)
      (s - k0) (by
        rw [Int.toNat_of_nonneg (by omega)]
        nlinarith)
    have : h - r = 1 := by omega
    right
    rw [Int.modEq_iff_dvd]
    refine ⟨-(s - k0), ?_⟩
    have e1 : s * (h - r) = -1 + h * (s - k0) := by nlinarith
    rw [this] at e1
    push_cast; linarith

end RSys

namespace RSys
variable (S : RSys)

/-- Step 4 of (b): if `s ≡ 1 (mod h)` the integer `s` solves the system. -/
lemma sound_final (t : ℝ) (ht : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v)) (s : ℤ) (σ : ℝ)
    (hτ : t * S.M * S.L = s + σ) (hσ : |σ| ≤ 1 / (S.M : ℝ) ^ 2)
    (hs : s ≡ 1 [ZMOD (S.M + 1 : ℕ)]) : S.Solves s := by
  obtain ⟨hM0, hM4⟩ := S.dstar_facts
  have hM := S.hM
  constructor
  · intro p hp hps
    have hpP : p ∈ S.P := S.hZP hp
    have hpp := S.hPp p hpP
    obtain ⟨s', hs'⟩ := hps
    have hmem : S.M * (S.M + 1) * (S.Pr / p) ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))
    have hvd : S.M * (S.M + 1) * (S.Pr / p) * p = 1 * (S.M * S.L) := by
      have e1 : S.M * (S.M + 1) * (S.Pr / p) * p = S.M * (S.M + 1) * (S.Pr / p * p) := by ring
      rw [e1, Nat.div_mul_cancel (S.p_dvd_Pr p hpP)]; unfold L; ring
    have htv := tv_eq (s + σ) t S.M S.L _ p 1 hpp.pos hτ.symm hvd
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    refine S.contra_of_small t ht _ hmem s' (σ / p) ?_ ?_
    · rw [htv, hs']; push_cast
      have : (p : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < p)]
      exact S.sigma_small σ hσ p hpr
  · intro rq hrq hmod
    have hq := S.hXq rq hrq
    have hqdvd := S.q_dvd_Pr rq hrq
    obtain ⟨f, hf⟩ := hqdvd
    have hq2 := hq.2.1
    have hcop := S.coprime_h_q rq hrq
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec (S.M + 1) rq.1 rq.2 (by omega) (by omega) hcop hq.2.2.2
    set c := cfun (S.M + 1) rq.1 rq.2 with hc
    have hqpos : 0 < rq.2 := by omega
    have hdpos : 0 < (S.M + 1) * rq.2 := Nat.mul_pos (by omega) hqpos
    -- (M+1) q divides s c - 1
    have h1 : (c : ℤ) ≡ 1 [ZMOD (S.M + 1 : ℕ)] := by
      apply Int.natCast_modEq_iff.2
      show c % (S.M + 1) = 1 % (S.M + 1)
      rw [hcmod, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (((S.M + 1 : ℕ) : ℤ)) ∣ s * c - 1 := by
      have := hs.mul h1
      rw [mul_one] at this
      exact (Int.modEq_iff_dvd.1 this.symm)
    have hd2 : ((rq.2 : ℕ) : ℤ) ∣ s * c - 1 := by
      have h2 : s * c ≡ rq.1 * c [ZMOD rq.2] := hmod.mul_right c
      have h3 : rq.1 * c ≡ 1 [ZMOD rq.2] := by rw [mul_comm]; exact hcr
      exact (Int.modEq_iff_dvd.1 (h2.trans h3).symm)
    have hcopZ : IsCoprime (((S.M + 1 : ℕ)) : ℤ) ((rq.2 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hcop
    obtain ⟨k, hk⟩ := hcopZ.mul_dvd hd1 hd2
    have hk' : (s : ℝ) * c = 1 + (((S.M + 1 : ℕ) : ℝ) * (rq.2 : ℝ)) * k := by
      have : s * (c : ℤ) = 1 + (((S.M + 1 : ℕ) : ℤ) * (rq.2 : ℤ)) * k := by linarith
      exact_mod_cast this
    have hmem : c * S.M * (S.Pr / rq.2) ∈ S.V :=
      (S.mem_V_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rq, hrq, rfl⟩))))
    have hvd : c * S.M * (S.Pr / rq.2) * ((S.M + 1) * rq.2) = c * (S.M * S.L) := by
      have e1 : c * S.M * (S.Pr / rq.2) * ((S.M + 1) * rq.2) =
          c * S.M * (S.M + 1) * (S.Pr / rq.2 * rq.2) := by ring
      rw [e1, Nat.div_mul_cancel ⟨f, hf⟩]; unfold L; ring
    have htv := tv_eq (s + σ) t S.M S.L _ ((S.M + 1) * rq.2) c hdpos hτ.symm hvd
    set D : ℝ := (((S.M + 1) * rq.2 : ℕ) : ℝ) with hD
    have hDpos : 0 < D := by rw [hD]; exact_mod_cast hdpos
    have hDeq : D = ((S.M + 1 : ℕ) : ℝ) * (rq.2 : ℝ) := by rw [hD]; push_cast; ring
    have hq2r : (2 : ℝ) ≤ rq.2 := by exact_mod_cast hq2
    have hD2 : 2 * ((S.M : ℝ) + 1) ≤ D := by
      rw [hDeq]; push_cast; nlinarith
    have hcD : (c : ℝ) ≤ D := by
      rw [hD]; exact_mod_cast hclt.le
    refine S.contra_of_small t ht _ hmem k ((1 + σ * c) / D) ?_ ?_
    · rw [htv]
      rw [eq_comm, ← sub_eq_zero]
      field_simp
      have hk'' : (s : ℝ) * c = 1 + D * k := by rw [hDeq]; exact hk'
      linear_combination (-1 : ℝ) * hk''
    · rw [abs_div, abs_of_pos hDpos]
      have h3 := ineq3 S.M hM4
      have h5 : |1 + σ * c| ≤ 1 + |σ| * c := by
        calc |1 + σ * (c : ℝ)| ≤ |(1 : ℝ)| + |σ * c| := abs_add_le _ _
          _ = 1 + |σ| * c := by
            rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ (c : ℝ))]
      have h6 : |σ| * c ≤ |σ| * D := mul_le_mul_of_nonneg_left hcD (abs_nonneg σ)
      have h7 : (1 + |σ| * c) / D ≤ 1 / (2 * ((S.M : ℝ) + 1)) + 1 / (S.M : ℝ) ^ 2 := by
        rw [div_le_iff₀ hDpos]
        have h8 : 1 / (2 * ((S.M : ℝ) + 1)) * D ≥ 1 := by
          rw [ge_iff_le, ← div_le_iff₀' (by positivity)]
          rw [one_div_div]; linarith
        have h9 : 1 / (S.M : ℝ) ^ 2 * D ≥ |σ| * D :=
          mul_le_mul_of_nonneg_right hσ hDpos.le
        nlinarith
      unfold dstar
      calc |1 + σ * (c : ℝ)| / D ≤ (1 + |σ| * c) / D := by gcongr
        _ < _ := lt_of_le_of_lt h7 h3

end RSys

namespace RSys
variable (S : RSys)

/-- **Core proposition (b), soundness.**  If the system has no solution, `V(S)` is not
`(1/M - 1/M^3)`-lonely. -/
theorem regime_sound (hS : ¬ ∃ x : ℤ, S.Solves x) :
    ¬ Lonely S.V (1 / (S.M : ℝ) - 1 / (S.M : ℝ) ^ 3) := by
  rintro ⟨t, ht⟩
  have ht' : ∀ v ∈ S.V, S.dstar ≤ dist1 (t * v) := ht
  obtain ⟨s, σ, hτ, hσ, _⟩ := S.sound_decomp t ht'
  have hg := S.sound_unit t ht' s σ hτ hσ
  rcases S.sound_pm1 t ht' s σ hτ hσ hg with h1 | h1
  · exact hS ⟨s, S.sound_final t ht' s σ hτ hσ h1⟩
  · have ht2 : ∀ v ∈ S.V, S.dstar ≤ dist1 ((-t) * v) := by
      intro v hv
      have := ht' v hv
      rw [neg_mul, dist1_neg]; exact this
    have hτ2 : (-t) * S.M * S.L = ((-s : ℤ) : ℝ) + (-σ) := by
      push_cast; linarith
    have hσ2 : |-σ| ≤ 1 / (S.M : ℝ) ^ 2 := by rwa [abs_neg]
    have h2 : (-s) ≡ 1 [ZMOD (S.M + 1 : ℕ)] := by
      have := h1.neg
      simpa using this
    exact hS ⟨-s, S.sound_final (-t) ht2 (-s) (-σ) hτ2 hσ2 h2⟩

/-- Solvability is equivalent to `1/M`-loneliness, and to `δ_*`-loneliness. -/
theorem regime_iff_dstar : (∃ x : ℤ, S.Solves x) ↔ Lonely S.V S.dstar := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hM0, hM4⟩ := S.dstar_facts
    obtain ⟨t, ht⟩ := S.regime_complete x hx
    refine ⟨t, fun v hv => le_trans ?_ (ht v hv)⟩
    unfold dstar
    have : 0 < 1 / (S.M : ℝ) ^ 3 := by positivity
    linarith
  · intro h
    by_contra hn
    exact S.regime_sound hn h

theorem regime_iff : (∃ x : ℤ, S.Solves x) ↔ Lonely S.V (1 / (S.M : ℝ)) := by
  constructor
  · rintro ⟨x, hx⟩; exact S.regime_complete x hx
  · intro h
    rw [S.regime_iff_dstar]
    obtain ⟨t, ht⟩ := h
    obtain ⟨hM0, hM4⟩ := S.dstar_facts
    refine ⟨t, fun v hv => le_trans ?_ (ht v hv)⟩
    unfold dstar
    have : 0 < 1 / (S.M : ℝ) ^ 3 := by positivity
    linarith

/-- The clock bounds `ML(V) ≤ 1/M`: no `δ ∈ (1/M, 1]` is achieved. -/
theorem not_lonely_above (δ : ℝ) (h1 : 1 / (S.M : ℝ) < δ) (h2 : δ ≤ 1) : ¬ Lonely S.V δ := by
  rintro ⟨t, ht⟩
  obtain ⟨hM0, hM4⟩ := S.dstar_facts
  have hM := S.hM
  have hδ : 0 < δ := lt_trans (by positivity) h1
  obtain ⟨K, hK⟩ : ∃ K, S.M = K + 2 := ⟨S.M - 2, by omega⟩
  have key := pigeon K δ hδ h2 (t * S.L) (by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem : j * S.L ∈ S.V := (S.mem_V_iff _).2 (Or.inl ⟨j, hj.1, by omega, rfl⟩)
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

end RSys

/-! ### R-3 : the 3-SAT passage -/

section CNF

/-- A clause is a finite set of literals `(i, b)`: variable `i`, positive iff `b = true`. -/
abbrev Clause (ν : ℕ) := Finset (Fin ν × Bool)

/-- The assignment `a` satisfies the clause `C`: some literal `(i, b)` has `a i = b`. -/
def SatClause {ν : ℕ} (a : Fin ν → Bool) (C : Clause ν) : Prop := ∃ l ∈ C, a l.1 = l.2

/-- A CNF formula is satisfiable. -/
def Sat {ν : ℕ} (Φ : Finset (Clause ν)) : Prop := ∃ a : Fin ν → Bool, ∀ C ∈ Φ, SatClause a C

lemma modeq_small (p : ℕ) (e e' : ℤ) (h0 : 0 ≤ e) (h1 : e < p) (h0' : 0 ≤ e') (h1' : e' < p)
    (h : e ≡ e' [ZMOD p]) : e = e' := by
  unfold Int.ModEq at h
  rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0' h1'] at h

/-- Data of a formula in 3-CNF (any width): distinct odd primes `π i` for the variables, clauses
with pairwise distinct variables. -/
structure CNFData (ν : ℕ) where
  π : Fin ν → ℕ
  hprime : ∀ i, (π i).Prime
  hge3 : ∀ i, 3 ≤ π i
  hinj : Function.Injective π
  Φ : Finset (Clause ν)
  hne : ∀ C ∈ Φ, C.Nonempty
  hdist : ∀ C ∈ Φ, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l'

namespace CNFData
variable {ν : ℕ} (D : CNFData ν)

/-- The residue prescribed by the clause `C` modulo `π i`: `2` for a negative literal, else `1`. -/
def eC (C : Clause ν) (i : Fin ν) : ℕ := if (i, false) ∈ C then 2 else 1

lemma eC_lt (C : Clause ν) (i : Fin ν) : eC C i < 3 := by unfold eC; split_ifs <;> omega

lemma crt (e : Fin ν → ℕ) : ∃ x : ℕ, ∀ i, x ≡ e i [MOD D.π i] := by
  have pp : Set.Pairwise (↑(Finset.univ : Finset (Fin ν))) (Function.onFun Nat.Coprime D.π) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (D.hprime i) (D.hprime j)).2 (fun h => hij (D.hinj h))
  exact ⟨(Nat.chineseRemainderOfFinset e D.π Finset.univ (fun i _ => (D.hprime i).ne_zero) pp).1,
    fun i => (Nat.chineseRemainderOfFinset e D.π Finset.univ (fun i _ => (D.hprime i).ne_zero)
      pp).2 i (Finset.mem_univ i)⟩

/-- The residue `r` of the paper for a clause. -/
noncomputable def rC (C : Clause ν) : ℕ := Classical.choose (D.crt (eC C))

lemma rC_spec (C : Clause ν) (i : Fin ν) : D.rC C ≡ eC C i [MOD D.π i] :=
  Classical.choose_spec (D.crt (eC C)) i

/-- The clause modulus: the product of the primes of its variables. -/
def qC (C : Clause ν) : ℕ := ∏ l ∈ C, D.π l.1

/-- The set `Z`: all the primes. -/
def Z : Finset ℕ := Finset.univ.image D.π

/-- The set `X`: `(r, p_i)` for `3 ≤ r ≤ p_i - 1`, and one pair per clause. -/
noncomputable def X : Finset (ℤ × ℕ) :=
  (Finset.univ.biUnion fun i => (Finset.Icc 3 (D.π i - 1)).image (fun r : ℕ => ((r : ℤ), D.π i))) ∪
    D.Φ.image (fun C => ((D.rC C : ℤ), D.qC C))

/-- The solutions of the system built from the formula. -/
def SolvesZX (x : ℤ) : Prop :=
  (∀ p ∈ D.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ rq ∈ D.X, ¬ x ≡ rq.1 [ZMOD rq.2])

lemma rC_coprime (C : Clause ν) (_hC : C ∈ D.Φ) : Nat.Coprime (D.rC C) (D.qC C) := by
  unfold qC
  apply Nat.Coprime.prod_right
  intro l hl
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (D.hprime _)]
  intro hd
  have h1 : (D.rC C : ℤ) ≡ (eC C l.1 : ℕ) [ZMOD D.π l.1] := Int.natCast_modEq_iff.2 (D.rC_spec C l.1)
  have h2 : (D.rC C : ℤ) ≡ 0 [ZMOD D.π l.1] := (Int.modEq_zero_iff_dvd).2 (by exact_mod_cast hd)
  have h3 := modeq_small (D.π l.1) (eC C l.1 : ℕ) 0 (by positivity)
    (by have := eC_lt C l.1; have := D.hge3 l.1; exact_mod_cast (by omega : eC C l.1 < D.π l.1))
    le_rfl (by have := D.hge3 l.1; exact_mod_cast (by omega : 0 < D.π l.1)) (h1.symm.trans h2)
  have : eC C l.1 = 0 := by exact_mod_cast h3
  unfold eC at this; split_ifs at this

lemma qC_ge (C : Clause ν) (hC : C ∈ D.Φ) : 3 ≤ D.qC C := by
  obtain ⟨l, hl⟩ := D.hne C hC
  have h1 : D.π l.1 ∣ D.qC C := Finset.dvd_prod_of_mem (fun l : Fin ν × Bool => D.π l.1) hl
  have hpos : 0 < D.qC C := Finset.prod_pos (fun l _ => (D.hprime l.1).pos)
  have := Nat.le_of_dvd hpos h1
  have := D.hge3 l.1
  omega

/-- Solutions give residues `1` or `2` modulo every prime. -/
lemma res12 (x : ℤ) (hx : D.SolvesZX x) (i : Fin ν) :
    x ≡ 1 [ZMOD D.π i] ∨ x ≡ 2 [ZMOD D.π i] := by
  have hp3 := D.hge3 i
  have hppos : (0 : ℤ) < D.π i := by exact_mod_cast (by omega : 0 < D.π i)
  have hρ0 : 0 ≤ x % (D.π i : ℤ) := Int.emod_nonneg _ hppos.ne'
  have hρ1 : x % (D.π i : ℤ) < D.π i := Int.emod_lt_of_pos _ hppos
  have hxρ : x ≡ x % (D.π i : ℤ) [ZMOD D.π i] := (Int.mod_modEq x _).symm
  have hρne : x % (D.π i : ℤ) ≠ 0 := by
    intro h0
    apply hx.1 (D.π i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    exact Int.dvd_of_emod_eq_zero h0
  by_cases h3 : 3 ≤ x % (D.π i : ℤ)
  · exfalso
    refine hx.2 (((x % (D.π i : ℤ)).toNat : ℤ), D.π i) ?_ ?_
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(x % (D.π i : ℤ)).toNat,
        Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩⟩
    · simp only
      rw [Int.toNat_of_nonneg hρ0]; exact hxρ
  · have : x % (D.π i : ℤ) = 1 ∨ x % (D.π i : ℤ) = 2 := by omega
    rcases this with h | h
    · left; rw [← h]; exact hxρ
    · right; rw [← h]; exact hxρ

lemma eC_false (C : Clause ν) (hC : C ∈ D.Φ) (l : Fin ν × Bool) (hl : l ∈ C) :
    eC C l.1 = if l.2 then 1 else 2 := by
  unfold eC
  rcases l with ⟨i, b⟩
  cases b
  · simp [hl]
  · have : (i, false) ∉ C := by
      intro h
      have := D.hdist C hC _ h _ hl rfl
      simp at this
    simp [this]

theorem sat_of_solves (x : ℤ) (hx : D.SolvesZX x) : Sat D.Φ := by
  classical
  refine ⟨fun i => decide (x ≡ 2 [ZMOD D.π i]), fun C hC => ?_⟩
  by_contra hns
  unfold SatClause at hns
  push Not at hns
  apply hx.2 ((D.rC C : ℤ), D.qC C)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩)
  · simp only
    unfold qC
    have hcop : Set.Pairwise (↑C) (Function.onFun IsCoprime fun l : Fin ν × Bool => ((D.π l.1 : ℕ) : ℤ)) := by
      intro l hl l' hl' hne
      apply Nat.isCoprime_iff_coprime.2
      apply (Nat.coprime_primes (D.hprime _) (D.hprime _)).2
      intro h
      exact hne (D.hdist C hC l hl l' hl' (D.hinj h))
    have hdvd := Finset.prod_dvd_of_coprime hcop (z := x - (D.rC C : ℤ)) (by
      intro l hl
      have hres := D.res12 x hx l.1
      have hr := Int.natCast_modEq_iff.2 (D.rC_spec C l.1)
      rw [eC_false D C hC l hl] at hr
      have hl2 := hns l hl
      rcases hb : l.2 with _ | _
      · -- negative literal: a l.1 = true
        rw [hb] at hl2 hr
        have ha : decide (x ≡ 2 [ZMOD D.π l.1]) = true := by simpa using hl2
        have hx2 : x ≡ 2 [ZMOD D.π l.1] := by simpa using ha
        simp only [Bool.false_eq_true, if_false] at hr
        have hr' : (D.rC C : ℤ) ≡ 2 [ZMOD D.π l.1] := by simpa using hr
        exact Int.modEq_iff_dvd.1 (hr'.trans hx2.symm)
      · rw [hb] at hl2 hr
        have ha : ¬ x ≡ 2 [ZMOD D.π l.1] := by
          intro hh; apply hl2; simpa using hh
        have hx1 : x ≡ 1 [ZMOD D.π l.1] := by
          rcases D.res12 x hx l.1 with h | h
          · exact h
          · exact absurd h ha
        simp only [if_true] at hr
        have hr' : (D.rC C : ℤ) ≡ 1 [ZMOD D.π l.1] := by simpa using hr
        exact Int.modEq_iff_dvd.1 (hr'.trans hx1.symm))
    rw [Int.modEq_iff_dvd]
    have e : (∏ l ∈ C, ((D.π l.1 : ℕ) : ℤ)) = ((∏ l ∈ C, D.π l.1 : ℕ) : ℤ) := by push_cast; rfl
    rw [← e]
    exact dvd_sub_comm.1 hdvd

theorem solves_of_sat (a : Fin ν → Bool) (ha : ∀ C ∈ D.Φ, SatClause a C) :
    ∃ x : ℤ, D.SolvesZX x := by
  obtain ⟨x, hx⟩ := D.crt (fun i => if a i then 2 else 1)
  have hxi : ∀ i, (x : ℤ) ≡ ((if a i then 2 else 1 : ℕ) : ℤ) [ZMOD D.π i] :=
    fun i => Int.natCast_modEq_iff.2 (hx i)
  have hlt : ∀ i, ((if a i then 2 else 1 : ℕ) : ℤ) < D.π i := by
    intro i
    have := D.hge3 i
    split_ifs <;> exact_mod_cast (by omega)
  have hnn : ∀ i, (0 : ℤ) ≤ ((if a i then 2 else 1 : ℕ) : ℤ) := fun i => by positivity
  refine ⟨x, ?_, ?_⟩
  · intro p hp hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have h0 : (x : ℤ) ≡ 0 [ZMOD D.π i] := (Int.modEq_zero_iff_dvd).2 hd
    have := modeq_small (D.π i) _ 0 (hnn i) (hlt i) le_rfl
      (by have := D.hge3 i; exact_mod_cast (by omega : 0 < D.π i)) ((hxi i).symm.trans h0)
    split_ifs at this <;> simp at this
  · rintro rq hrq hmod
    rcases Finset.mem_union.1 hrq with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
      rw [Finset.mem_Icc] at hr
      have hp3 := D.hge3 i
      simp only at hmod
      have h1 := (hxi i).symm.trans hmod
      have := modeq_small (D.π i) _ (r : ℤ) (hnn i) (hlt i) (by positivity)
        (by exact_mod_cast (by omega : r < D.π i)) h1
      split_ifs at this <;> omega
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
      simp only at hmod
      obtain ⟨l, hl, hl2⟩ := ha C hC
      have hdq : (D.π l.1 : ℤ) ∣ (D.qC C : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun l : Fin ν × Bool => D.π l.1) hl
      have h1 : (x : ℤ) ≡ (D.rC C : ℤ) [ZMOD D.π l.1] := Int.ModEq.of_dvd hdq hmod
      have h2 : (D.rC C : ℤ) ≡ (eC C l.1 : ℕ) [ZMOD D.π l.1] :=
        Int.natCast_modEq_iff.2 (D.rC_spec C l.1)
      have h3 := (hxi l.1).symm.trans (h1.trans h2)
      have h4 := modeq_small (D.π l.1) _ _ (hnn l.1) (hlt l.1) (by positivity)
        (by have := eC_lt C l.1; have := D.hge3 l.1; exact_mod_cast (by omega : eC C l.1 < D.π l.1)) h3
      rw [eC_false D C hC l hl] at h4
      rw [hl2] at h4
      rcases hb : l.2 <;> rw [hb] at h4 <;> simp at h4

/-- **The 3-SAT passage.**  The formula is satisfiable iff the system of incongruences is solvable. -/
theorem sat_iff_solves : Sat D.Φ ↔ ∃ x : ℤ, D.SolvesZX x := by
  constructor
  · rintro ⟨a, ha⟩; exact D.solves_of_sat a ha
  · rintro ⟨x, hx⟩; exact D.sat_of_solves x hx

/-- The system of incongruences built from the formula, for a modulus `M` large enough that all
primes and all clause moduli are at most `M - 1` and no prime divides `h = M + 1`. -/
noncomputable def toSys (M : ℕ) (hM : 4 ≤ M) (hπh : ∀ i, ¬ D.π i ∣ M + 1)
    (hπM : ∀ i, D.π i + 1 ≤ M) (hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M) : RSys where
  M := M
  hM := hM
  P := D.Z
  hPp := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact D.hprime i
  hPh := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact hπh i
  Z := D.Z
  hZP := subset_rfl
  hZle := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have := hπM i; omega
  hZM := fun p hp _ => hp
  X := D.X
  hXq := by
    intro rq hrq
    rcases Finset.mem_union.1 hrq with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
      rw [Finset.mem_Icc] at hr
      have hp3 := D.hge3 i
      have := hπM i
      refine ⟨⟨{D.π i}, ?_, by simp⟩, by simp; omega, by simp; omega, ?_⟩
      · intro p hp
        rw [Finset.mem_singleton] at hp
        subst hp
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      · simp only
        apply Nat.isCoprime_iff_coprime.2
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd (D.hprime i)]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
      have h3 := D.qC_ge C hC
      have h4 := hq C hC
      refine ⟨⟨C.image (fun l => D.π l.1), ?_, ?_⟩, by simp only; omega, by simp only; omega, ?_⟩
      · intro p hp
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩
      · simp only
        unfold qC
        rw [Finset.prod_image]
        intro l hl l' hl' h
        exact D.hdist C hC l hl l' hl' (D.hinj h)
      · exact Nat.isCoprime_iff_coprime.2 (D.rC_coprime C hC)

theorem toSys_solves (M : ℕ) (hM : 4 ≤ M) (hπh : ∀ i, ¬ D.π i ∣ M + 1)
    (hπM : ∀ i, D.π i + 1 ≤ M) (hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M) (x : ℤ) :
    (D.toSys M hM hπh hπM hq).Solves x ↔ D.SolvesZX x := Iff.rfl

/-- **Passage from 3-CNF to speeds.**  A formula is satisfiable iff `V(S)` is `1/M`-lonely, iff it
is `(1/M - 1/M^3)`-lonely. -/
theorem cnf_regime (M : ℕ) (hM : 4 ≤ M) (hπh : ∀ i, ¬ D.π i ∣ M + 1)
    (hπM : ∀ i, D.π i + 1 ≤ M) (hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M) :
    (Sat D.Φ ↔ Lonely (D.toSys M hM hπh hπM hq).V (1 / (M : ℝ))) ∧
    (Sat D.Φ ↔ Lonely (D.toSys M hM hπh hπM hq).V (1 / (M : ℝ) - 1 / (M : ℝ) ^ 3)) := by
  have h := D.sat_iff_solves
  constructor
  · exact h.trans (RSys.regime_iff (D.toSys M hM hπh hπM hq))
  · exact h.trans (RSys.regime_iff_dstar (D.toSys M hM hπh hπM hq))

end CNFData

end CNF

/-! ### R-4 : padding consistency -/

lemma lonely_mono {V W : Finset ℕ} (hVW : V ⊆ W) {δ : ℝ} (h : Lonely W δ) : Lonely V δ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => ht v (hVW hv)⟩

namespace RSys
variable (S : RSys)

/-- The padding speeds `j L`, `j ∈ J`, with `M ∤ j`. -/
def pad (J : Finset ℕ) : Finset ℕ := J.image (fun j => j * S.L)

/-- Yes side: adding speeds `j L` with `M ∤ j` keeps the set `1/M`-lonely. -/
theorem pad_complete (x : ℤ) (hx : S.Solves x) (J : Finset ℕ) (hJ : ∀ j ∈ J, ¬ S.M ∣ j) :
    Lonely (S.V ∪ S.pad J) (1 / (S.M : ℝ)) := by
  obtain ⟨N, hNM, hN⟩ := S.regime_complete_N x hx
  refine ⟨(N : ℝ) / (S.M * S.L), fun v hv => ?_⟩
  rcases Finset.mem_union.1 hv with hv | hv
  · exact hN v hv
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have hM := S.hM
    have hM0 : (0 : ℝ) < S.M := by exact_mod_cast (by omega : 0 < S.M)
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    have hvd : j * S.L * S.M = j * (S.M * S.L) := by ring
    have htv := tv_eq (N : ℝ) ((N : ℝ) / (S.M * S.L)) S.M S.L _ S.M j (by omega)
      (by field_simp) hvd
    have hNMint : IsCoprime (S.M : ℤ) N := by
      apply IsCoprime.symm
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd, Int.natAbs_natCast] using hNM
    have := dist1_ge_of_int (N * j) S.M (by omega) 1 (fun k => ?_)
    · rw [htv]
      have e : (N : ℝ) * j / S.M = ((N * j : ℤ) : ℝ) / S.M := by push_cast; ring
      rw [e]; simpa using this
    · apply Int.one_le_abs
      intro h0
      have hdvd : (S.M : ℤ) ∣ j * N := ⟨k, by linarith⟩
      have h1 : (S.M : ℤ) ∣ j := hNMint.dvd_of_dvd_mul_right hdvd
      exact hJ j hj (by exact_mod_cast h1)

/-- No side: enlarging the speed set cannot create a lonely time. -/
theorem pad_sound (J : Finset ℕ) (hS : ¬ ∃ x : ℤ, S.Solves x) :
    ¬ Lonely (S.V ∪ S.pad J) (1 / (S.M : ℝ) - 1 / (S.M : ℝ) ^ 3) :=
  fun h => S.regime_sound hS (lonely_mono Finset.subset_union_left h)

/-- Padded sets: solvable iff `1/M`-lonely. -/
theorem pad_iff (J : Finset ℕ) (hJ : ∀ j ∈ J, ¬ S.M ∣ j) :
    (∃ x : ℤ, S.Solves x) ↔ Lonely (S.V ∪ S.pad J) (1 / (S.M : ℝ)) := by
  constructor
  · rintro ⟨x, hx⟩; exact S.pad_complete x hx J hJ
  · intro h
    exact S.regime_iff.2 (lonely_mono Finset.subset_union_left h)

end RSys

/-! ### Axiom audit -/

#print axioms clock_lemma
#print axioms RSys.regime_complete_N
#print axioms RSys.regime_complete
#print axioms RSys.regime_sound
#print axioms RSys.regime_iff
#print axioms RSys.regime_iff_dstar
#print axioms RSys.not_lonely_above
#print axioms RSys.div_forms
#print axioms RSys.pad_complete
#print axioms RSys.pad_sound
#print axioms RSys.pad_iff
#print axioms CNFData.sat_iff_solves
#print axioms CNFData.cnf_regime

end LonelyNPRegime
