import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelyNPDP

/-!
# The exact value: the three cases of an extended system (stages D2 and D3)

For an extended system `E` (see `LonelyNPDP`) with speed set `V = E.V c cs`, and
`β = (2M+3) / ((M+1)(2M+1)) = 1/M - 1/(M (M+1) (2M+1))`:

* `part_a` : a solution of type A gives `IsML V (1/M)`.
* `part_b` : a solution gives `Lonely V β`.
* `part_c` : `Lonely V β` gives a solution.
* `part_d` : `Lonely V δ` for some `δ > β` gives a solution of type A.
* `three_cases` : the three cases (type A solvable / solvable, none of type A / unsolvable) give
  `IsML V (1/M)`, `IsML V β`, and `¬ Lonely V β` respectively.
* `dp_iff` : for the pair of formulas of a `DPData`, `Sat Φ₁ ∧ ¬ Sat Φ₂ ↔ IsML V β`.

The auxiliary integers `c = c_cpl` and `cs = c_*` are any integers with `CplSpec` and `StarSpec`.
-/

open Finset LonelyNP LonelyNPSharp LonelyNPRegime

namespace LonelyNPDP

/-! ### Real-analytic helpers -/

/-- If `n ≡ e (mod D)` and `2|e| ≤ D` then `n / D` is at distance `|e| / D` from `ℤ`. -/
lemma dist1_of_modeq (n e : ℤ) (D : ℕ) (hD : 0 < D) (h : n ≡ e [ZMOD D]) (he : 2 * |e| ≤ D) :
    dist1 ((n : ℝ) / D) = |(e : ℝ)| / D := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (n : ℝ) = e - D * k := by
    have : n = e - D * k := by linarith
    exact_mod_cast this
  have hz : |(e : ℝ) / D| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hD', div_le_iff₀ hD']
    have : 2 * |(e : ℝ)| ≤ D := by exact_mod_cast he
    linarith
  have : (n : ℝ) / D = ((-k : ℤ) : ℝ) + (e : ℝ) / D := by
    rw [hn]; push_cast; field_simp; ring
  rw [this, dist1_add_int_of_abs_le (-k) hz, abs_div, abs_of_pos hD']

/-- For a real `y` in `[0, 1)`, `dist1 y ≤ y`; and `dist1 (y + n) = dist1 y`. -/
lemma dist1_shift_le (y : ℝ) (n : ℤ) (h0 : 0 ≤ y) (h1 : y < 1) : dist1 (y + n) ≤ y := by
  rw [dist1_add_int]; exact dist1_le_self h0 h1

/-- The distance of `β + j/π`: it is `β` if `π ∣ j` and at least `1/M` otherwise. -/
lemma jdist (P : ℕ) (hP2 : 2 ≤ P) (Mr β : ℝ) (hMpos : 0 < Mr) (hPM : 2 * (P : ℝ) ≤ Mr)
    (hβ0 : 0 < β) (hβ1 : β < 1 / Mr) (j : ℤ) :
    ((P : ℤ) ∣ j → dist1 (β + (j : ℝ) / P) = β) ∧
    (¬ (P : ℤ) ∣ j → 1 / Mr ≤ dist1 (β + (j : ℝ) / P)) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2r : (2 : ℝ) ≤ P := by exact_mod_cast hP2
  have hM2 : (4 : ℝ) ≤ Mr := by linarith
  have hinv : 1 / Mr ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM2
  have hPint : (P : ℤ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  set q := j / (P : ℤ) with hq
  set k := j % (P : ℤ) with hk
  have hj : (P : ℤ) * q + k = j := Int.mul_ediv_add_emod j P
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hPint
  have hk1 : k < P := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < P))
  have hjr : (j : ℝ) / P = (k : ℝ) / P + (q : ℤ) := by
    have : (j : ℝ) = P * q + k := by exact_mod_cast hj.symm
    rw [this]; field_simp; ring
  have hshift : dist1 (β + (j : ℝ) / P) = dist1 (β + (k : ℝ) / P) := by
    rw [hjr, show β + ((k : ℝ) / P + (q : ℤ)) = (β + (k : ℝ) / P) + (q : ℤ) by ring, dist1_add_int]
  constructor
  · intro hd
    have hk' : k = 0 := Int.emod_eq_zero_of_dvd hd
    rw [hshift, hk']
    simp only [Int.cast_zero, zero_div, add_zero]
    rw [dist1_of_abs_le (by rw [abs_of_pos hβ0]; linarith)]
    exact abs_of_pos hβ0
  · intro hnd
    have hk' : k ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    have hk2' : (k : ℝ) ≤ P - 1 := by
      have : k ≤ (P : ℤ) - 1 := by omega
      have h2 : (k : ℝ) ≤ ((P : ℤ) - 1 : ℤ) := by exact_mod_cast this
      push_cast at h2; exact h2
    rw [hshift]
    have hlow : 1 / (P : ℝ) ≤ (k : ℝ) / P := by gcongr
    have hup : (k : ℝ) / P ≤ 1 - 1 / P := by
      rw [show (1 : ℝ) - 1 / P = (P - 1) / P by field_simp]; gcongr
    have h2P : 2 / Mr ≤ 1 / (P : ℝ) := by
      rw [div_le_div_iff₀ hMpos hPpos]; linarith
    have hy0 : 0 ≤ β + (k : ℝ) / P := by positivity
    have hy1 : β + (k : ℝ) / P < 1 := by
      have : 2 / Mr = 2 * (1 / Mr) := by ring
      linarith
    rw [le_dist1_iff, Int.fract_eq_self.2 ⟨hy0, hy1⟩]
    constructor
    · have : 2 / Mr = 2 * (1 / Mr) := by ring
      have : 0 < 1 / Mr := by positivity
      linarith
    · have : 2 / Mr = 2 * (1 / Mr) := by ring
      linarith

namespace ExtSys

variable (E : ExtSys)

/-- The threshold `β = (2M+3) / ((M+1)(2M+1))`. -/
noncomputable def beta : ℝ := (2 * (E.M : ℝ) + 3) / (((E.M : ℝ) + 1) * (2 * (E.M : ℝ) + 1))

lemma Mr4 : (4 : ℝ) ≤ E.M := by exact_mod_cast E.hM

lemma beta_eq : E.beta = 1 / (E.M : ℝ) - 1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * (E.M : ℝ) + 1)) := by
  have h := E.Mr4
  have h0 : (0 : ℝ) < E.M := by linarith
  unfold beta
  field_simp
  ring

lemma beta_pos : 0 < E.beta := by
  have h := E.Mr4
  unfold beta; positivity

lemma beta_lt : E.beta < 1 / (E.M : ℝ) := by
  rw [E.beta_eq]
  have h := E.Mr4
  have : 0 < 1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * (E.M : ℝ) + 1)) := by positivity
  linarith

lemma dstar_lt_beta : E.S0.dstar < E.beta := by
  have h := E.Mr4
  have h0 : (0 : ℝ) < E.M := by linarith
  rw [E.beta_eq]
  show 1 / (E.M : ℝ) - 1 / (E.M : ℝ) ^ 3 < _
  have : 1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * (E.M : ℝ) + 1)) < 1 / (E.M : ℝ) ^ 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, pow_pos h0 4]
  linarith

/-- `β ≤ 1/2`. -/
lemma beta_le_half : E.beta ≤ 1 / 2 := by
  have h := E.Mr4
  have h2 := E.beta_lt
  have : 1 / (E.M : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h
  linarith

/-! ### Solutions and congruences -/

lemma p0_cop_Qp : Nat.Coprime (2 * E.M + 1) E.Qp := by
  unfold Qp
  apply Nat.Coprime.prod_right
  intro p hp
  rw [Nat.coprime_primes E.hp0 (E.hPp p hp)]
  have := E.hPle p hp; omega

lemma p0_cop_piQp : Nat.Coprime (2 * E.M + 1) (E.π * E.Qp) :=
  Nat.Coprime.mul_right E.cop_p0_pi E.p0_cop_Qp

lemma Qp_dvd_of_mem {p : ℕ} (hp : p ∈ E.P) : p ∣ E.Qp := Finset.dvd_prod_of_mem _ hp

lemma Qp_pos : 0 < E.Qp := Finset.prod_pos (fun p hp => (E.hPp p hp).pos)

lemma piQp_eq : ∏ p ∈ insert E.π E.P, p = E.π * E.Qp := by
  rw [Finset.prod_insert E.hπP]; rfl

/-- Solvability only depends on `x` modulo `π p₁ ⋯ p_ν`. -/
lemma solves_of_modeq (x x' : ℤ) (h : x ≡ x' [ZMOD ((E.π * E.Qp : ℕ) : ℤ)]) (hx : E.Solves x) :
    E.Solves x' := by
  constructor
  · intro p hp hd
    have hdv : (p : ℤ) ∣ ((E.π * E.Qp : ℕ) : ℤ) := by
      exact_mod_cast Dvd.dvd.mul_left (E.Qp_dvd_of_mem (E.hZP hp)) E.π
    exact hx.1 p hp ((Int.modEq_zero_iff_dvd).1 ((Int.ModEq.of_dvd hdv h).trans
      ((Int.modEq_zero_iff_dvd).2 hd)))
  · intro rq hrq hmod
    obtain ⟨⟨Q, hQ, hq⟩, _, _, _⟩ := E.hXq rq hrq
    have hdv : (rq.2 : ℤ) ∣ ((E.π * E.Qp : ℕ) : ℤ) := by
      have : rq.2 ∣ E.π * E.Qp := by
        rw [hq, ← E.piQp_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hQ
      exact_mod_cast this
    exact hx.2 rq hrq ((Int.ModEq.of_dvd hdv h).trans hmod)

/-- A solution can be moved to one that is `≡ 1 (mod p₀)` without changing it modulo `π Q`. -/
lemma exists_shift (x : ℤ) : ∃ x' : ℤ, x ≡ x' [ZMOD ((E.π * E.Qp : ℕ) : ℤ)] ∧
    x' ≡ 1 [ZMOD ((2 * E.M + 1 : ℕ) : ℤ)] := by
  have hcop : IsCoprime ((E.π * E.Qp : ℕ) : ℤ) ((2 * E.M + 1 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 E.p0_cop_piQp.symm
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨x + ((E.π * E.Qp : ℕ) : ℤ) * ((1 - x) * u), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]; exact ⟨(1 - x) * u, by ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨(1 - x) * v, by linear_combination (x - 1) * huv⟩



lemma cop_int : ((E.M : ℤ) + 1).natAbs.Coprime (2 * (E.M : ℤ) + 1).natAbs := by
  rw [show ((E.M : ℤ) + 1).natAbs = E.M + 1 by omega, show (2 * (E.M : ℤ) + 1).natAbs = 2 * E.M + 1 by omega]
  exact E.cop_h_p0

lemma cop_int2 : (((E.M : ℤ) + 1) * (2 * (E.M : ℤ) + 1)).natAbs.Coprime (E.π : ℤ).natAbs := by
  rw [Int.natAbs_mul, show ((E.M : ℤ) + 1).natAbs = E.M + 1 by omega,
    show (2 * (E.M : ℤ) + 1).natAbs = 2 * E.M + 1 by omega, Int.natAbs_natCast]
  exact Nat.Coprime.mul_left E.cop_h_pi E.cop_p0_pi

lemma spec_cpl (c : ℕ) (hc : E.CplSpec c) :
    (c : ℤ) ≡ 1 [ZMOD ((E.M : ℤ) + 1)] ∧ (c : ℤ) ≡ -1 [ZMOD (2 * (E.M : ℤ) + 1)] := by
  constructor
  · have h1 : c ≡ 1 [MOD E.M + 1] := by
      unfold Nat.ModEq; rw [hc.2.2.1, Nat.mod_eq_of_lt (by have := E.hM; omega)]
    have := Int.natCast_modEq_iff.2 h1
    push_cast at this; exact this
  · have h1 : c ≡ 2 * E.M [MOD 2 * E.M + 1] := by
      unfold Nat.ModEq; rw [hc.2.2.2, Nat.mod_eq_of_lt (by omega)]
    have h2 := Int.natCast_modEq_iff.2 h1
    push_cast at h2
    refine h2.trans ?_
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩

lemma spec_star (cs : ℕ) (hs : E.StarSpec cs) :
    (cs : ℤ) ≡ E.π [ZMOD ((E.M : ℤ) + 1)] ∧ (cs : ℤ) ≡ 2 * E.π [ZMOD (2 * (E.M : ℤ) + 1)] ∧
      (cs : ℤ) ≡ 1 [ZMOD E.π] := by
  obtain ⟨_, _, h1, h2, h3⟩ := hs
  have a1 := Int.natCast_modEq_iff.2 h1
  have a2 := Int.natCast_modEq_iff.2 h2
  have a3 := Int.natCast_modEq_iff.2 h3
  push_cast at a1 a2 a3
  exact ⟨a1, a2, a3⟩

/-- The integer `N` of the lattice time, and the distances of all speeds of `S0`. -/
lemma lattice_N (x : ℤ) (hx : E.Solves x) :
    ∃ N : ℤ, N ≡ x [ZMOD E.π] ∧ N ≡ 1 [ZMOD ((E.M : ℤ) + 1)] ∧ N ≡ 1 [ZMOD (2 * (E.M : ℤ) + 1)] ∧
      Nat.Coprime N.natAbs E.M ∧
      ∀ v ∈ E.S0.V, 1 / (E.M : ℝ) ≤ dist1 (((N : ℝ) / (E.M * E.S0.L)) * v) := by
  obtain ⟨x', hxx', hx'1⟩ := E.exists_shift x
  have hx'S : E.S0.Solves x' := (E.S0_solves x').2 (E.solves_of_modeq x x' hxx' hx)
  obtain ⟨N, hNa, hNb, hNM⟩ := E.S0.exists_N x' hx'S
  have hPr := E.S0_Pr
  have hd1 : ((2 * E.M + 1 : ℕ) : ℤ) ∣ ((E.S0.Pr : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (by rw [hPr]; exact Dvd.intro _ rfl)
  have hd2 : ((E.π : ℕ) : ℤ) ∣ ((E.S0.Pr : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (by rw [hPr]; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _)
  have hN1 : N ≡ 1 [ZMOD ((2 * E.M + 1 : ℕ) : ℤ)] := (Int.ModEq.of_dvd hd1 hNa).trans hx'1
  have hdπ : ((E.π : ℕ) : ℤ) ∣ ((E.π * E.Qp : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)
  have hNπ : N ≡ x [ZMOD E.π] :=
    (Int.ModEq.of_dvd hd2 hNa).trans (Int.ModEq.of_dvd hdπ hxx').symm
  have hMpos : (0 : ℝ) < E.M := by have := E.Mr4; linarith
  have hLpos : (0 : ℝ) < E.S0.L := by exact_mod_cast E.S0.L_pos
  refine ⟨N, hNπ, by push_cast at hNb; exact hNb, by push_cast at hN1; exact hN1, hNM, ?_⟩
  intro v hv
  obtain ⟨d, w, hd, hvd, hdist⟩ := E.S0.speed_lower N x' hNa hNb hNM hx'S v hv
  have := tv_eq (N : ℝ) ((N : ℝ) / (E.M * E.S0.L)) E.S0.M E.S0.L v d w hd
    (by show (N : ℝ) = (N : ℝ) / (E.M * E.S0.L) * E.M * E.S0.L; field_simp) hvd
  rw [this]
  push_cast at hdist ⊢
  exact hdist


/-- The distance of `N w / d` when `N w ≡ e (mod d)`. -/
lemma dist_form (N : ℤ) (e : ℤ) (d w : ℕ) (hd : 0 < d) (h : N * w ≡ e [ZMOD d])
    (he : 2 * |e| ≤ d) : dist1 ((N : ℝ) * w / d) = |(e : ℝ)| / d := by
  have : (N : ℝ) * w / d = ((N * (w : ℤ) : ℤ) : ℝ) / d := by push_cast; ring
  rw [this]
  exact dist1_of_modeq _ e d hd h he

lemma hp0_cop_pi_int : IsCoprime (E.π : ℤ) (((E.M : ℤ) + 1) * (2 * (E.M : ℤ) + 1)) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have := E.cop_int2.symm
  simpa [Int.gcd] using this

/-- **Lattice times.** For a solution `x` there is a time at which every speed of `V(E)` is at
distance `≥ β`, and `≥ 1/M` when `π ∤ x`. -/
theorem lattice_times (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (x : ℤ) (hx : E.Solves x) :
    ∃ t : ℝ, (∀ v ∈ E.V c cs, E.beta ≤ dist1 (t * v)) ∧
      (¬ (E.π : ℤ) ∣ x → ∀ v ∈ E.V c cs, 1 / (E.M : ℝ) ≤ dist1 (t * v)) := by
  obtain ⟨N, hNπ, hNh, hNp, hNM, hS0⟩ := E.lattice_N x hx
  have hM4 := E.Mr4
  have hMpos : (0 : ℝ) < E.M := by linarith
  have hLpos : (0 : ℝ) < E.S0.L := by exact_mod_cast E.S0.L_pos
  set t : ℝ := (N : ℝ) / (E.M * E.S0.L) with ht
  have hτ : (N : ℝ) = t * E.S0.M * E.S0.L := by
    show (N : ℝ) = t * E.M * E.S0.L; rw [ht]; field_simp
  have htv : ∀ v d w : ℕ, 0 < d → v * d = w * (E.M * E.S0.L) → t * v = (N : ℝ) * w / d :=
    fun v d w hd hv => tv_eq (N : ℝ) t E.S0.M E.S0.L v d w hd hτ hv
  have hL := E.S0_L
  have hβM := E.beta_lt
  have hβ0 := E.beta_pos
  have hM1 : 1 ≤ E.M := by have := E.hM; omega
  have hNp' : N ≡ 1 [ZMOD ((2 * E.M + 1 : ℕ) : ℤ)] := by push_cast; exact hNp
  -- pinning speeds
  have hpin : ∀ b : ℕ, 3 ≤ b → b ≤ E.M →
      1 / (E.M : ℝ) ≤ dist1 (t * ((b * E.M * ((E.M + 1) * (E.π * E.Qp)) : ℕ) : ℝ)) := by
    intro b hb3 hbM
    rw [htv (b * E.M * ((E.M + 1) * (E.π * E.Qp))) (2 * E.M + 1) b (by omega) (by rw [hL]; ring)]
    have h1 : N * (b : ℤ) ≡ (b : ℤ) [ZMOD ((2 * E.M + 1 : ℕ) : ℤ)] := by
      simpa using hNp'.mul_right (b : ℤ)
    rw [dist_form N b (2 * E.M + 1) b (by omega) h1
      (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)]
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hMpos (by positivity)]
    push_cast
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    nlinarith
  -- coupling speed
  have hcpl : 1 / (E.M : ℝ) ≤ dist1 (t * ((c * E.M * (E.π * E.Qp) : ℕ) : ℝ)) := by
    obtain ⟨hc1, hc2⟩ := E.spec_cpl c hc
    rw [htv (c * E.M * (E.π * E.Qp)) ((E.M + 1) * (2 * E.M + 1)) c (by positivity) (by rw [hL]; ring)]
    have h1 : N * (c : ℤ) ≡ -(4 * (E.M : ℤ) + 3) [ZMOD ((E.M : ℤ) + 1)] := by
      refine (hNh.mul hc1).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨-4, by ring⟩
    have h2 : N * (c : ℤ) ≡ -(4 * (E.M : ℤ) + 3) [ZMOD (2 * (E.M : ℤ) + 1)] := by
      refine (hNp.mul hc2).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨-2, by ring⟩
    have h3 := (Int.modEq_and_modEq_iff_modEq_mul E.cop_int).1 ⟨h1, h2⟩
    have h4 : N * (c : ℤ) ≡ -(4 * (E.M : ℤ) + 3) [ZMOD (((E.M + 1) * (2 * E.M + 1) : ℕ) : ℤ)] := by
      push_cast; exact h3
    have hM4' : (4 : ℤ) ≤ E.M := by exact_mod_cast E.hM
    rw [dist_form N _ ((E.M + 1) * (2 * E.M + 1)) c (by positivity) h4 (by
      rw [abs_neg, abs_of_pos (by positivity)]; push_cast; nlinarith)]
    push_cast
    rw [abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ hMpos (by positivity)]
    nlinarith
  -- the pair w₊, w₋
  have hstar : ((E.π : ℤ) ∣ x → dist1 (t * (E.wplus cs : ℕ)) = E.beta ∧
        dist1 (t * (E.wminus cs : ℕ)) = E.beta) ∧
      (¬ (E.π : ℤ) ∣ x → 1 / (E.M : ℝ) ≤ dist1 (t * (E.wplus cs : ℕ)) ∧
        1 / (E.M : ℝ) ≤ dist1 (t * (E.wminus cs : ℕ))) := by
    obtain ⟨hs1, hs2, hs3⟩ := E.spec_star cs hs
    have hcs_lt := hs.2.1
    have hmpos : 0 < E.mstar := by unfold ExtSys.mstar; have := E.hπp.pos; positivity
    -- n = N * cs is congruent to ρ₀ = π (2M + 3) modulo h p₀
    have e1 : N * (cs : ℤ) ≡ (E.π : ℤ) * (2 * E.M + 3) [ZMOD ((E.M : ℤ) + 1)] := by
      refine (hNh.mul hs1).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨2 * E.π, by ring⟩
    have e2 : N * (cs : ℤ) ≡ (E.π : ℤ) * (2 * E.M + 3) [ZMOD (2 * (E.M : ℤ) + 1)] := by
      refine (hNp.mul hs2).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨E.π, by ring⟩
    have e3 := (Int.modEq_and_modEq_iff_modEq_mul E.cop_int).1 ⟨e1, e2⟩
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.1 e3.symm
    have hn : N * (cs : ℤ) = E.π * (2 * E.M + 3) + ((E.M : ℤ) + 1) * (2 * E.M + 1) * j := by
      linarith
    have hjr : (N : ℝ) * cs = E.π * (2 * E.M + 3) + ((E.M : ℝ) + 1) * (2 * E.M + 1) * j := by
      exact_mod_cast hn
    have hπpos : (0 : ℝ) < E.π := by exact_mod_cast E.hπp.pos
    have hy : (N : ℝ) * cs / (E.mstar : ℕ) = E.beta + (j : ℝ) / E.π := by
      rw [hjr]; unfold ExtSys.mstar ExtSys.beta; push_cast; field_simp
    -- t * w₊ and t * w₋
    have hwp : t * (E.wplus cs : ℕ) = E.beta + (j : ℝ) / E.π := by
      rw [htv (E.wplus cs) E.mstar cs hmpos (by unfold ExtSys.wplus ExtSys.mstar; rw [hL]; ring), hy]
    have hwm : dist1 (t * (E.wminus cs : ℕ)) = dist1 (E.beta + (j : ℝ) / E.π) := by
      rw [htv (E.wminus cs) E.mstar (E.mstar - cs) hmpos
        (by unfold ExtSys.wminus ExtSys.mstar; rw [hL]; ring)]
      have : (N : ℝ) * ((E.mstar - cs : ℕ) : ℝ) / (E.mstar : ℕ) =
          ((N : ℤ) : ℝ) - (E.beta + (j : ℝ) / E.π) := by
        rw [← hy, Nat.cast_sub hcs_lt.le]
        have : (E.mstar : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        field_simp
      rw [this, show ((N : ℤ) : ℝ) - (E.beta + (j : ℝ) / E.π) =
        -((E.beta + (j : ℝ) / E.π) - (N : ℤ)) by ring, dist1_neg, dist1_sub_int]
    -- divisibility of j versus x
    have hnx : N * (cs : ℤ) ≡ x [ZMOD E.π] := by simpa using hNπ.mul hs3
    have hjx : (E.π : ℤ) ∣ x ↔ (E.π : ℤ) ∣ j := by
      constructor
      · intro hd
        have h1 : (E.π : ℤ) ∣ N * cs :=
          (Int.modEq_zero_iff_dvd).1 (hnx.trans ((Int.modEq_zero_iff_dvd).2 hd))
        have h2 : (E.π : ℤ) ∣ (((E.M : ℤ) + 1) * (2 * E.M + 1)) * j := by
          have : (((E.M : ℤ) + 1) * (2 * E.M + 1)) * j = N * cs - E.π * (2 * E.M + 3) := by
            linarith
          rw [this]; exact dvd_sub h1 (Dvd.intro _ rfl)
        exact E.hp0_cop_pi_int.dvd_of_dvd_mul_left h2
      · intro hd
        have : (E.π : ℤ) ∣ N * cs := by
          rw [hn]; exact dvd_add (Dvd.intro _ rfl) (Dvd.dvd.mul_left hd _)
        exact (Int.modEq_zero_iff_dvd).1 (hnx.symm.trans ((Int.modEq_zero_iff_dvd).2 this))
    have hjd := jdist E.π E.hπp.two_le (E.M : ℝ) E.beta hMpos
      (by have := E.h2π; exact_mod_cast this) hβ0 hβM j
    refine ⟨fun hd => ⟨?_, ?_⟩, fun hnd => ⟨?_, ?_⟩⟩
    · rw [hwp]; exact hjd.1 (hjx.1 hd)
    · rw [hwm]; exact hjd.1 (hjx.1 hd)
    · rw [hwp]; exact hjd.2 (fun h => hnd (hjx.2 h))
    · rw [hwm]; exact hjd.2 (fun h => hnd (hjx.2 h))
  refine ⟨t, ?_, ?_⟩
  · intro v hv
    unfold ExtSys.V at hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (hv | hv) | hv | hv | hv
    · exact hβM.le.trans (hS0 v hv)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_Icc] at hb
      exact hβM.le.trans (hpin b hb.1 hb.2)
    · subst hv; exact hβM.le.trans hcpl
    · subst hv
      by_cases hd : (E.π : ℤ) ∣ x
      · exact ((hstar.1 hd).1).ge
      · exact hβM.le.trans (hstar.2 hd).1
    · subst hv
      by_cases hd : (E.π : ℤ) ∣ x
      · exact ((hstar.1 hd).2).ge
      · exact hβM.le.trans (hstar.2 hd).2
  · intro hnd v hv
    unfold ExtSys.V at hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (hv | hv) | hv | hv | hv
    · exact hS0 v hv
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_Icc] at hb
      exact hpin b hb.1 hb.2
    · subst hv; exact hcpl
    · subst hv; exact (hstar.2 hnd).1
    · subst hv; exact (hstar.2 hnd).2

lemma V_nonempty (c cs : ℕ) : (E.V c cs).Nonempty := by
  refine ⟨1 * E.S0.L, ?_⟩
  unfold ExtSys.V
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  exact (E.S0.mem_V_iff _).2 (Or.inl ⟨1, le_rfl, by have := E.hM; show 1 ≤ E.M - 1; omega, rfl⟩)

lemma S0V_sub (c cs : ℕ) : E.S0.V ⊆ E.V c cs := by
  intro v hv; unfold ExtSys.V
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)

/-- No `δ > 1/M` is attained by `V(E)`. -/
lemma not_lonely_above_V (c cs : ℕ) (δ : ℝ) (h : 1 / (E.M : ℝ) < δ) : ¬ Lonely (E.V c cs) δ := by
  intro hl
  have h2 := lonely_le_half _ (E.V_nonempty c cs) hl
  exact E.S0.not_lonely_above δ h (by linarith) (lonely_mono (E.S0V_sub c cs) hl)

/-- **(a)** A solution of type A gives `ML(V) = 1/M`. -/
theorem part_a (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (x : ℤ) (hx : E.TypeA x) :
    IsML (E.V c cs) (1 / (E.M : ℝ)) := by
  obtain ⟨t, _, ht⟩ := E.lattice_times c cs hc hs x hx.1
  exact ⟨⟨t, ht hx.2⟩, fun δ hδ => E.not_lonely_above_V c cs δ hδ⟩

/-- **(b)** A solution gives `Lonely V β`. -/
theorem part_b (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (x : ℤ) (hx : E.Solves x) :
    Lonely (E.V c cs) E.beta := by
  obtain ⟨t, ht, _⟩ := E.lattice_times c cs hc hs x hx
  exact ⟨t, ht⟩

/-- **(c)** `Lonely V β` gives a solution. -/
theorem part_c (c cs : ℕ) (h : Lonely (E.V c cs) E.beta) : ∃ x : ℤ, E.Solves x := by
  obtain ⟨t, ht⟩ := h
  have : Lonely E.S0.V E.S0.dstar := by
    refine ⟨t, fun v hv => ?_⟩
    exact (E.dstar_lt_beta.le).trans (ht v (E.S0V_sub c cs hv))
  obtain ⟨x, hx⟩ := E.S0.regime_iff_dstar.2 this
  exact ⟨x, hx⟩

end ExtSys

/-! ### Part (d): a time strictly above `β` forces a solution of type A -/

/-- numerical inequality for the pinning speeds -/
lemma num_pin (M : ℝ) (hM : 4 ≤ M) :
    (2 + M * (1 / ((M + 1) * (2 * M + 1)))) / (2 * M + 1) < (2 * M + 3) / ((M + 1) * (2 * M + 1)) := by
  have h0 : 0 < M := by linarith
  have hD : 0 < (M + 1) * (2 * M + 1) := by positivity
  have hp : 0 < 2 * M + 1 := by positivity
  have e : (2 + M * (1 / ((M + 1) * (2 * M + 1)))) / (2 * M + 1) =
      (2 * ((M + 1) * (2 * M + 1)) + M) / (((M + 1) * (2 * M + 1)) * (2 * M + 1)) := by
    field_simp
  rw [e, div_lt_div_iff₀ (by positivity) hD]
  have key : 2 * ((M + 1) * (2 * M + 1)) + M < (2 * M + 3) * (2 * M + 1) := by nlinarith
  have := mul_lt_mul_of_pos_right key hD
  nlinarith

lemma lt_abs_of_dist {β z : ℝ} (k : ℤ) (hz : |z| ≤ 1 / 2) (h : β < dist1 ((k : ℝ) + z)) :
    β < |z| := by
  rw [dist1_add_int_of_abs_le k hz] at h; exact h

/-- The analysis of the pair `w₊, w₋` when `π ∣ s`: one of the two distances is `≤ β`. -/
lemma wcase (β σ μ : ℝ) (hβ0 : 0 < β) (hβh : β ≤ 1 / 2) (hσβ : |σ| < β) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (k n : ℤ) :
    dist1 (β + σ * μ + k) ≤ β ∨ dist1 (-(β - σ * (1 - μ)) + n) ≤ β := by
  have hσ := abs_lt.1 hσβ
  rcases le_total σ 0 with hneg | hpos
  · left
    have h1 : σ ≤ σ * μ := by nlinarith
    have h2 : σ * μ ≤ 0 := by nlinarith
    have := dist1_shift_le (β + σ * μ) k (by linarith) (by linarith)
    linarith
  · right
    have h1 : σ * (1 - μ) ≤ σ := by nlinarith
    have h2 : 0 ≤ σ * (1 - μ) := by nlinarith
    have e : -(β - σ * (1 - μ)) + (n : ℝ) = -((β - σ * (1 - μ)) + ((-n : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e, dist1_neg]
    have := dist1_shift_le (β - σ * (1 - μ)) (-n) (by linarith) (by linarith)
    linarith

namespace ExtSys

variable (E : ExtSys)

/-- Either `s` is `±1` modulo `p₀`, or some pinning speed `b M L / p₀` makes `b s` small modulo
`p₀` (this includes the case `p₀ ∣ s`, with `b = 3`). -/
lemma pin_choice (s : ℤ) :
    (∃ (b : ℕ) (e m : ℤ), 3 ≤ b ∧ b ≤ E.M ∧ |e| ≤ 2 ∧
      (b : ℤ) * s = e + (2 * (E.M : ℤ) + 1) * m) ∨
    s ≡ 1 [ZMOD (2 * (E.M : ℤ) + 1)] ∨ s ≡ -1 [ZMOD (2 * (E.M : ℤ) + 1)] := by
  have hM := E.hM
  by_cases hd : (2 * (E.M : ℤ) + 1) ∣ s
  · left
    obtain ⟨s', hs'⟩ := hd
    exact ⟨3, 0, 3 * s', le_rfl, by omega, by simp, by rw [hs']; push_cast; ring⟩
  · have hcop : IsCoprime (2 * (E.M : ℤ) + 1) s := by
      have hp : Prime ((2 * E.M + 1 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 E.hp0
      have h1 : ¬ ((2 * E.M + 1 : ℕ) : ℤ) ∣ s := by push_cast; exact hd
      have := hp.irreducible.coprime_iff_not_dvd.2 h1
      push_cast at this; exact this
    obtain ⟨a, b, hab⟩ := hcop
    have hppos : (0 : ℤ) < 2 * (E.M : ℤ) + 1 := by omega
    have hmod := Int.emod_def b (2 * (E.M : ℤ) + 1)
    have hb0 := Int.emod_nonneg b hppos.ne'
    have hb1 := Int.emod_lt_of_pos b hppos
    obtain ⟨u, hu1, hu2, k, hk⟩ : ∃ u : ℤ, -(E.M : ℤ) ≤ u ∧ u ≤ E.M ∧ ∃ k : ℤ,
        u * s = 1 + (2 * (E.M : ℤ) + 1) * k := by
      by_cases hle : b % (2 * (E.M : ℤ) + 1) ≤ E.M
      · refine ⟨b % (2 * (E.M : ℤ) + 1), by omega, hle,
          -a - (b / (2 * (E.M : ℤ) + 1)) * s, ?_⟩
        rw [hmod]; linear_combination hab
      · refine ⟨b % (2 * (E.M : ℤ) + 1) - (2 * (E.M : ℤ) + 1), by omega, by omega,
          -a - (b / (2 * (E.M : ℤ) + 1)) * s - s, ?_⟩
        rw [hmod]; linear_combination hab
    have hu0 : u ≠ 0 := by
      rintro rfl
      have : (2 * (E.M : ℤ) + 1) ∣ 1 := ⟨-k, by linarith⟩
      have := Int.le_of_dvd one_pos this
      omega
    by_cases h1 : u = 1
    · right; left
      subst h1
      rw [Int.modEq_iff_dvd]; exact ⟨-k, by linarith⟩
    by_cases h2 : u = -1
    · right; right
      subst h2
      rw [Int.modEq_iff_dvd]; exact ⟨k, by linarith⟩
    by_cases h3 : u = 2
    · left
      subst h3
      exact ⟨4, 2, 2 * k, by norm_num, by omega, by norm_num, by push_cast; linarith⟩
    by_cases h4 : u = -2
    · left
      subst h4
      exact ⟨4, -2, -2 * k, by norm_num, by omega, by norm_num, by push_cast; linarith⟩
    left
    by_cases h5 : 3 ≤ u
    · refine ⟨u.toNat, 1, k, by omega, by omega, by norm_num, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact hk
    · refine ⟨(-u).toNat, -1, -k, by omega, by omega, by norm_num, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; linarith

set_option maxHeartbeats 1000000 in
/-- **The core of (d).**  If at time `t` all distances are `> β`, with `t M L = s + σ`,
`|σ| ≤ 1/(h p₀)` and `s ≡ 1 (mod h)`, then `s` is a solution of type A. -/
theorem dcore (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (t : ℝ) (s : ℤ) (σ : ℝ)
    (ht : ∀ v ∈ E.V c cs, E.beta < dist1 (t * v))
    (hτ : t * E.M * E.S0.L = s + σ)
    (hσ : |σ| ≤ 1 / (((E.M : ℝ) + 1) * (2 * E.M + 1)))
    (hs1 : s ≡ 1 [ZMOD ((E.M : ℤ) + 1)]) : E.TypeA s := by
  have hM4 := E.Mr4
  have hMpos : (0 : ℝ) < E.M := by linarith
  have hhp : (0 : ℝ) < ((E.M : ℝ) + 1) * (2 * E.M + 1) := by positivity
  have hβ0 := E.beta_pos
  have hβ : E.beta = (2 * (E.M : ℝ) + 3) / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := rfl
  have hβh := E.beta_le_half
  have hσ0 := abs_nonneg σ
  have hτ' : t * E.S0.M * E.S0.L = (s : ℝ) + σ := hτ
  have hL := E.S0_L
  have htv : ∀ v d w : ℕ, 0 < d → v * d = w * (E.M * E.S0.L) → t * v = ((s : ℝ) + σ) * w / d :=
    fun v d w hd hv => tv_eq ((s : ℝ) + σ) t E.S0.M E.S0.L v d w hd hτ'.symm hv
  have ht' : ∀ v ∈ E.S0.V, E.S0.dstar ≤ dist1 (t * v) :=
    fun v hv => E.dstar_lt_beta.le.trans (ht v (E.S0V_sub c cs hv)).le
  have hσ' : |σ| ≤ 1 / (E.S0.M : ℝ) ^ 2 := by
    refine hσ.trans ?_
    show _ ≤ 1 / (E.M : ℝ) ^ 2
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hs1' : s ≡ 1 [ZMOD ((E.S0.M + 1 : ℕ) : ℤ)] := by push_cast; exact hs1
  have hsol : E.Solves s := E.S0.sound_final t ht' s σ hτ' hσ' hs1'
  refine ⟨hsol, ?_⟩
  have hp0pos : (0 : ℝ) < 2 * E.M + 1 := by positivity
  -- pinning speeds are excluded
  have pinbound : ∀ (b : ℕ) (e m : ℤ), 3 ≤ b → b ≤ E.M → |e| ≤ 2 →
      (b : ℤ) * s = e + (2 * (E.M : ℤ) + 1) * m → False := by
    intro b e m hb3 hbM he hbs
    have hmem : ((b * E.M * ((E.M + 1) * (E.π * E.Qp)) : ℕ) : ℕ) ∈ E.V c cs := by
      unfold ExtSys.V
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      unfold ExtSys.Vpin
      exact Finset.mem_image.2 ⟨b, Finset.mem_Icc.2 ⟨hb3, hbM⟩, rfl⟩
    have hform := htv (b * E.M * ((E.M + 1) * (E.π * E.Qp))) (2 * E.M + 1) b (by omega) (by rw [hL]; ring)
    have hbsr : (b : ℝ) * s = e + (2 * (E.M : ℝ) + 1) * m := by exact_mod_cast hbs
    have hz : t * ((b * E.M * ((E.M + 1) * (E.π * E.Qp)) : ℕ) : ℝ) =
        ((m : ℤ) : ℝ) + ((e : ℝ) + b * σ) / (2 * E.M + 1) := by
      rw [hform]; push_cast; field_simp; linear_combination hbsr
    have hbr : (b : ℝ) ≤ E.M := by exact_mod_cast hbM
    have her : |(e : ℝ)| ≤ 2 := by exact_mod_cast he
    have hbσ : |(b : ℝ) * σ| ≤ E.M * (1 / (((E.M : ℝ) + 1) * (2 * E.M + 1))) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hbr hσ hσ0 hMpos.le
    have hzb : |((e : ℝ) + b * σ) / (2 * E.M + 1)| <
        (2 * (E.M : ℝ) + 3) / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := by
      rw [abs_div, abs_of_pos hp0pos]
      refine lt_of_le_of_lt ?_ (num_pin E.M hM4)
      apply div_le_div_of_nonneg_right _ hp0pos.le
      calc |(e : ℝ) + b * σ| ≤ |(e : ℝ)| + |(b : ℝ) * σ| := abs_add_le _ _
        _ ≤ 2 + E.M * (1 / (((E.M : ℝ) + 1) * (2 * E.M + 1))) := by linarith
    have hz2 : |((e : ℝ) + b * σ) / (2 * E.M + 1)| ≤ 1 / 2 := by
      rw [← hβ] at hzb; linarith
    have := lt_abs_of_dist m hz2 (by rw [← hz]; exact ht _ hmem)
    rw [← hβ] at hzb; linarith
  -- s ≡ 1 modulo p₀
  have hsp0 : s ≡ 1 [ZMOD (2 * (E.M : ℤ) + 1)] := by
    rcases E.pin_choice s with ⟨b, e, m, hb3, hbM, he, hbs⟩ | h | h
    · exact (pinbound b e m hb3 hbM he hbs).elim
    · exact h
    · exfalso
      -- the coupling speed
      obtain ⟨hc1, hc2⟩ := E.spec_cpl c hc
      have hmem : (c * E.M * (E.π * E.Qp) : ℕ) ∈ E.V c cs := by
        unfold ExtSys.V ExtSys.wcpl
        simp
      have e1 : (c : ℤ) * s ≡ 1 [ZMOD ((E.M : ℤ) + 1)] := by simpa using hc1.mul hs1
      have e2 : (c : ℤ) * s ≡ 1 [ZMOD (2 * (E.M : ℤ) + 1)] := by
        have := hc2.mul h; simpa using this
      have e3 := (Int.modEq_and_modEq_iff_modEq_mul E.cop_int).1 ⟨e1, e2⟩
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 e3.symm
      have hksr : (c : ℝ) * s = 1 + ((E.M : ℝ) + 1) * (2 * E.M + 1) * k := by
        have : (c : ℤ) * s = 1 + ((E.M : ℤ) + 1) * (2 * E.M + 1) * k := by linarith
        exact_mod_cast this
      have hform := htv (c * E.M * (E.π * E.Qp)) ((E.M + 1) * (2 * E.M + 1)) c (by positivity) (by rw [hL]; ring)
      have hz : t * ((c * E.M * (E.π * E.Qp) : ℕ) : ℝ) =
          (k : ℝ) + (1 + c * σ) / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := by
        rw [hform]; push_cast; field_simp; linear_combination hksr
      have hclt : (c : ℝ) < ((E.M : ℝ) + 1) * (2 * E.M + 1) := by
        have := hc.2.1; exact_mod_cast this
      have hcσ : |(c : ℝ) * σ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (c : ℝ) * |σ| ≤ (((E.M : ℝ) + 1) * (2 * E.M + 1)) * (1 / (((E.M : ℝ) + 1) * (2 * E.M + 1))) :=
              mul_le_mul hclt.le hσ hσ0 hhp.le
          _ = 1 := by field_simp
      have hzb : |(1 + (c : ℝ) * σ) / (((E.M : ℝ) + 1) * (2 * E.M + 1))| <
          (2 * (E.M : ℝ) + 3) / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := by
        rw [abs_div, abs_of_pos hhp]
        apply div_lt_div_of_pos_right _ hhp
        calc |1 + (c : ℝ) * σ| ≤ |(1 : ℝ)| + |(c : ℝ) * σ| := abs_add_le _ _
          _ ≤ 2 := by rw [abs_one]; linarith
          _ < 2 * E.M + 3 := by linarith
      have hz2 : |(1 + (c : ℝ) * σ) / (((E.M : ℝ) + 1) * (2 * E.M + 1))| ≤ 1 / 2 := by
        rw [← hβ] at hzb; linarith
      have := lt_abs_of_dist k hz2 (by rw [← hz]; exact ht _ hmem)
      rw [← hβ] at hzb; linarith
  -- π ∤ s
  intro hπs
  obtain ⟨hs1', hs2', hs3'⟩ := E.spec_star cs hs
  have hmpos : 0 < E.mstar := by unfold ExtSys.mstar; have := E.hπp.pos; positivity
  have hcs1 := hs.1
  have hcs_lt := hs.2.1
  have e1 : (cs : ℤ) * s ≡ (E.π : ℤ) * (2 * E.M + 3) [ZMOD ((E.M : ℤ) + 1)] := by
    refine (hs1'.mul hs1).trans ?_
    rw [Int.modEq_iff_dvd]; exact ⟨2 * E.π, by ring⟩
  have e2 : (cs : ℤ) * s ≡ (E.π : ℤ) * (2 * E.M + 3) [ZMOD (2 * (E.M : ℤ) + 1)] := by
    refine (hs2'.mul hsp0).trans ?_
    rw [Int.modEq_iff_dvd]; exact ⟨E.π, by ring⟩
  have e3 := (Int.modEq_and_modEq_iff_modEq_mul E.cop_int).1 ⟨e1, e2⟩
  have e4 : (cs : ℤ) * s ≡ (E.π : ℤ) * (2 * E.M + 3) [ZMOD (E.π : ℤ)] := by
    have h0 : (cs : ℤ) * s ≡ 1 * 0 [ZMOD (E.π : ℤ)] :=
      hs3'.mul ((Int.modEq_zero_iff_dvd).2 hπs)
    refine h0.trans ?_
    rw [Int.modEq_iff_dvd]; exact ⟨2 * E.M + 3, by ring⟩
  have e5 := (Int.modEq_and_modEq_iff_modEq_mul E.cop_int2).1 ⟨e3, e4⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 e5.symm
  have hksr : (cs : ℝ) * s = E.π * (2 * E.M + 3) +
      ((E.M : ℝ) + 1) * (2 * E.M + 1) * E.π * k := by
    have : (cs : ℤ) * s = E.π * (2 * E.M + 3) + ((E.M : ℤ) + 1) * (2 * E.M + 1) * E.π * k := by
      linarith
    exact_mod_cast this
  have hπpos : (0 : ℝ) < E.π := by exact_mod_cast E.hπp.pos
  have hmr : (E.mstar : ℝ) = ((E.M : ℝ) + 1) * (2 * E.M + 1) * E.π := by
    unfold ExtSys.mstar; push_cast; ring
  have hmrpos : (0 : ℝ) < E.mstar := by exact_mod_cast hmpos
  have hμ0 : 0 < (cs : ℝ) / E.mstar := by
    have : (0 : ℝ) < cs := by exact_mod_cast hcs1
    positivity
  have hμ1 : (cs : ℝ) / E.mstar < 1 := by
    rw [div_lt_one hmrpos]; exact_mod_cast hcs_lt
  have hβm : E.beta = (E.π : ℝ) * (2 * E.M + 3) / E.mstar := by
    rw [hmr]; unfold ExtSys.beta; field_simp
  have hwp : t * (E.wplus cs : ℕ) = E.beta + σ * ((cs : ℝ) / E.mstar) + (k : ℤ) := by
    rw [htv (E.wplus cs) E.mstar cs hmpos (by unfold ExtSys.wplus ExtSys.mstar; rw [hL]; ring)]
    rw [hβm, hmr]
    field_simp
    linear_combination hksr
  have hwm : t * (E.wminus cs : ℕ) = -(E.beta - σ * (1 - (cs : ℝ) / E.mstar)) + ((s - k : ℤ) : ℝ) := by
    rw [htv (E.wminus cs) E.mstar (E.mstar - cs) hmpos
      (by unfold ExtSys.wminus ExtSys.mstar; rw [hL]; ring)]
    rw [hβm, Nat.cast_sub hcs_lt.le, hmr]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hksr
  have hσβ : |σ| < E.beta := by
    refine lt_of_le_of_lt hσ ?_
    rw [hβ]
    apply div_lt_div_of_pos_right _ hhp
    linarith
  have hmem1 : (E.wplus cs) ∈ E.V c cs := by unfold ExtSys.V; simp
  have hmem2 : (E.wminus cs) ∈ E.V c cs := by unfold ExtSys.V; simp
  rcases wcase E.beta σ ((cs : ℝ) / E.mstar) hβ0 hβh hσβ hμ0 hμ1 (k : ℤ) (s - k) with h | h
  · have := ht _ hmem1
    rw [hwp] at this
    linarith
  · have := ht _ hmem2
    rw [hwm] at this
    linarith

set_option maxHeartbeats 1000000 in
/-- **(d)** If `Lonely V δ` with `δ > β`, then `E` has a solution of type A. -/
theorem part_d (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (δ : ℝ) (hδ : E.beta < δ)
    (h : Lonely (E.V c cs) δ) : ∃ x : ℤ, E.TypeA x := by
  obtain ⟨t, ht0⟩ := h
  have ht : ∀ v ∈ E.V c cs, E.beta < dist1 (t * v) := fun v hv => lt_of_lt_of_le hδ (ht0 v hv)
  have hM4 := E.Mr4
  have hMpos : (0 : ℝ) < E.M := by linarith
  have hhp : (0 : ℝ) < ((E.M : ℝ) + 1) * (2 * E.M + 1) := by positivity
  have hLpos : (0 : ℝ) < E.S0.L := by exact_mod_cast E.S0.L_pos
  have ht' : ∀ v ∈ E.S0.V, E.S0.dstar ≤ dist1 (t * v) :=
    fun v hv => E.dstar_lt_beta.le.trans (ht v (E.S0V_sub c cs hv)).le
  -- the clock lemma with the sharper error ε = 1/(M h p₀)
  have hε0 : (0 : ℝ) < 1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * E.M + 1)) := by positivity
  have hε1 : 1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * E.M + 1)) < 1 / ((E.M : ℝ) * (E.M + 1)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [mul_pos hMpos hMpos]
  obtain ⟨s, θ, hx, hg, hθ⟩ := clock_lemma E.M E.hM _ hε0 hε1 (t * E.S0.L) (by
    intro j hj1 hj2
    have hmem : (j * E.S0.L : ℕ) ∈ E.V c cs := by
      refine E.S0V_sub c cs ((E.S0.mem_V_iff _).2 (Or.inl ⟨j, hj1, hj2, rfl⟩))
    have := ht _ hmem
    push_cast at this
    rw [show t * ((j : ℝ) * E.S0.L) = (j : ℝ) * (t * E.S0.L) by ring] at this
    rw [← E.beta_eq]
    exact this.le)
  set σ : ℝ := E.M * θ with hσdef
  have hτ : t * E.M * E.S0.L = s + σ := by
    have : t * E.S0.L = s / E.M + θ := hx
    calc t * E.M * E.S0.L = E.M * (t * E.S0.L) := by ring
      _ = s + E.M * θ := by rw [this]; field_simp
  have hσ : |σ| ≤ 1 / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := by
    rw [hσdef, abs_mul, abs_of_pos hMpos]
    calc (E.M : ℝ) * |θ| ≤ E.M * (1 / ((E.M : ℝ) * ((E.M : ℝ) + 1) * (2 * E.M + 1))) := by gcongr
      _ = 1 / (((E.M : ℝ) + 1) * (2 * E.M + 1)) := by field_simp
  have hσ' : |σ| ≤ 1 / (E.S0.M : ℝ) ^ 2 := by
    refine hσ.trans ?_
    show _ ≤ 1 / (E.M : ℝ) ^ 2
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hτ' : t * E.S0.M * E.S0.L = (s : ℝ) + σ := hτ
  have hg1 := E.S0.sound_unit t ht' s σ hτ' hσ'
  rcases E.S0.sound_pm1 t ht' s σ hτ' hσ' hg1 with h1 | h1
  · have h1' : s ≡ 1 [ZMOD ((E.M : ℤ) + 1)] := by push_cast at h1; exact h1
    exact ⟨s, E.dcore c cs hc hs t s σ ht hτ hσ h1'⟩
  · have h1' : -s ≡ 1 [ZMOD ((E.M : ℤ) + 1)] := by
      have := h1.neg
      push_cast at this; simpa using this
    have ht2 : ∀ v ∈ E.V c cs, E.beta < dist1 ((-t) * v) := by
      intro v hv; rw [neg_mul, dist1_neg]; exact ht v hv
    have hτ2 : (-t) * E.M * E.S0.L = ((-s : ℤ) : ℝ) + (-σ) := by
      push_cast; linarith
    exact ⟨-s, E.dcore c cs hc hs (-t) (-s) (-σ) ht2 hτ2 (by rwa [abs_neg]) h1'⟩

/-- **Proposition (three cases)**, in the form needed for the reduction. -/
theorem three_cases (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) :
    ((∃ x, E.TypeA x) → IsML (E.V c cs) (1 / (E.M : ℝ))) ∧
    ((∃ x, E.Solves x) → (¬ ∃ x, E.TypeA x) → IsML (E.V c cs) E.beta) ∧
    ((¬ ∃ x, E.Solves x) → ¬ Lonely (E.V c cs) E.beta) ∧
    (Lonely (E.V c cs) E.beta ↔ ∃ x, E.Solves x) ∧
    ((∃ δ : ℝ, E.beta < δ ∧ Lonely (E.V c cs) δ) ↔ ∃ x, E.TypeA x) := by
  refine ⟨fun ⟨x, hx⟩ => E.part_a c cs hc hs x hx, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hnA
    refine ⟨E.part_b c cs hc hs x hx, fun δ hδ hl => hnA (E.part_d c cs hc hs δ hδ hl)⟩
  · intro hn hl; exact hn (E.part_c c cs hl)
  · exact ⟨E.part_c c cs, fun ⟨x, hx⟩ => E.part_b c cs hc hs x hx⟩
  · constructor
    · rintro ⟨δ, hδ, hl⟩; exact E.part_d c cs hc hs δ hδ hl
    · rintro ⟨x, hx⟩
      have := E.part_a c cs hc hs x hx
      exact ⟨1 / (E.M : ℝ), E.beta_lt, this.1⟩

end ExtSys

/-! ### Positivity of the speeds -/

namespace ExtSys

variable (E : ExtSys)

lemma S0V_pos (v : ℕ) (hv : v ∈ E.S0.V) : 0 < v := by
  have hM := E.S0.hM
  rcases (E.S0.mem_V_iff v).1 hv with ⟨j, hj1, _, rfl⟩ | ⟨b, hb2, _, _, rfl⟩ |
    ⟨l, hl1, hl2, hl3, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨rq, hrq, rfl⟩
  · exact Nat.mul_pos (by omega) E.S0.L_pos
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) E.S0.Pr_pos
  · exact Nat.mul_pos (Nat.mul_pos (by omega)
      (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hl1) hl2.pos)) E.S0.Pr_pos
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.div_pos (Nat.le_of_dvd E.S0.Pr_pos (E.S0.p_dvd_Pr p (E.S0.hZP hp)))
        (E.S0.hPp p (E.S0.hZP hp)).pos)
  · have hq := E.S0.hXq rq hrq
    obtain ⟨hc1, _, _, _⟩ := cfun_spec (E.S0.M + 1) rq.1 rq.2 (by omega) (by omega)
      (E.S0.coprime_h_q rq hrq) hq.2.2.2
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.div_pos (Nat.le_of_dvd E.S0.Pr_pos (E.S0.q_dvd_Pr rq hrq)) (by have := hq.2.1; omega))

/-- All speeds of `V(E)` are positive integers. -/
lemma V_pos (c cs : ℕ) (hc : E.CplSpec c) (hs : E.StarSpec cs) (v : ℕ) (hv : v ∈ E.V c cs) : 0 < v := by
  have hπ := E.hπp.pos
  have hQ := E.Qp_pos
  have hM := E.hM
  unfold ExtSys.V at hv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with (hv | hv) | hv | hv | hv
  · exact E.S0V_pos v hv
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_Icc] at hb
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (Nat.mul_pos hπ hQ))
  · subst hv
    exact Nat.mul_pos (Nat.mul_pos (by have := hc.1; omega) (by omega)) (Nat.mul_pos hπ hQ)
  · subst hv
    exact Nat.mul_pos (Nat.mul_pos (by have := hs.1; omega) (by omega)) hQ
  · subst hv
    have := hs.2.1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQ

end ExtSys

/-! ### D3: the reduction statement for a pair of formulas -/

lemma isML_unique {V : Finset ℕ} {a b : ℝ} (ha : IsML V a) (hb : IsML V b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact ha.2 b h hb.1
  · exact hb.2 a h ha.1

lemma lonely_of_le {V : Finset ℕ} {a b : ℝ} (h : Lonely V a) (hab : b ≤ a) : Lonely V b := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => hab.trans (ht v hv)⟩

/-- For the maximal value `m` of `V`: `β ≤ m` iff `V` is `β`-lonely. -/
lemma ml_ge_iff {V : Finset ℕ} {m β : ℝ} (hm : IsML V m) : β ≤ m ↔ Lonely V β := by
  constructor
  · intro h; exact lonely_of_le hm.1 h
  · intro h
    by_contra hlt
    push Not at hlt
    exact hm.2 β hlt h

/-- The threshold `β = (2M+3) / ((M+1)(2M+1)) = 1/M - 1/(M(M+1)(2M+1))`. -/
noncomputable def dpBeta (M : ℕ) : ℝ := (2 * (M : ℝ) + 3) / (((M : ℝ) + 1) * (2 * (M : ℝ) + 1))

lemma dpBeta_eq (M : ℕ) (hM : 4 ≤ M) :
    dpBeta M = 1 / (M : ℝ) - 1 / ((M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1)) := by
  have h : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : (0 : ℝ) < M := by linarith
  unfold dpBeta
  field_simp
  ring

lemma dpBeta_lt (M : ℕ) (hM : 4 ≤ M) : dpBeta M < 1 / (M : ℝ) := by
  rw [dpBeta_eq M hM]
  have h : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have : 0 < 1 / ((M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1)) := by positivity
  linarith

namespace DPData

variable {ν₁ ν₂ : ℕ} (D : DPData ν₁ ν₂) {M : ℕ} (hP : D.Params M)

/-- The speed set built from a pair of formulas. -/
noncomputable def speeds (c cs : ℕ) : Finset ℕ := (D.toExt M hP).V c cs

/-- **The three cases for a pair of formulas.**  `c` and `cs` are any integers with the
constraints `CplSpec`, `StarSpec` (such integers exist: `ExtSys.exists_cpl`, `ExtSys.exists_star`). -/
theorem dp_cases (c cs : ℕ) (hc : (D.toExt M hP).CplSpec c) (hs : (D.toExt M hP).StarSpec cs) :
    (Sat D.D1.Φ ∧ Sat D.D2.Φ → IsML (D.speeds hP c cs) (1 / (M : ℝ))) ∧
    (Sat D.D1.Φ → ¬ Sat D.D2.Φ → IsML (D.speeds hP c cs) (dpBeta M)) ∧
    (¬ Sat D.D1.Φ → ∀ m, IsML (D.speeds hP c cs) m → m < dpBeta M) ∧
    (∀ m, IsML (D.speeds hP c cs) m → (dpBeta M ≤ m ↔ Sat D.D1.Φ)) ∧
    (∀ m, IsML (D.speeds hP c cs) m → (dpBeta M < m ↔ Sat D.D1.Φ ∧ Sat D.D2.Φ)) := by
  have hE := (D.toExt M hP).three_cases c cs hc hs
  obtain ⟨hA, hB, hC, hD, hF⟩ := hE
  have hsol := D.toExt_solvable_iff M hP
  have hA' := D.toExt_typeA_iff M hP
  refine ⟨fun ⟨h1, h2⟩ => hA (hA'.2 ⟨h1, h2⟩), fun h1 h2 => hB (hsol.2 h1) (fun h => h2 (hA'.1 h).2),
    ?_, ?_, ?_⟩
  · intro h1 m hm
    by_contra hge
    push Not at hge
    exact h1 (hsol.1 (hD.1 ((ml_ge_iff hm).1 hge)))
  · intro m hm
    exact (ml_ge_iff hm).trans (hD.trans hsol)
  · intro m hm
    constructor
    · intro hlt
      exact hA'.1 (hF.1 ⟨_, hlt, hm.1⟩)
    · intro h
      obtain ⟨x, hx⟩ := hA'.2 h
      have := hA ⟨x, hx⟩
      rw [isML_unique hm this]
      exact (dpBeta_lt M hP.hM)

/-- **The reduction (D3).**  For a pair of formulas `(Φ₁, Φ₂)` over disjoint variables, with
parameters `M` satisfying the size requirements, the speed set `V` and the threshold `β`
satisfy: `(Φ₁, Φ₂)` is in SAT–UNSAT iff `β` is the maximal loneliness value of `V`. -/
theorem dp_iff (c cs : ℕ) (hc : (D.toExt M hP).CplSpec c) (hs : (D.toExt M hP).StarSpec cs) :
    (Sat D.D1.Φ ∧ ¬ Sat D.D2.Φ) ↔ IsML (D.speeds hP c cs) (dpBeta M) := by
  obtain ⟨hA, hB, hC, hD, hF⟩ := D.dp_cases hP c cs hc hs
  constructor
  · rintro ⟨h1, h2⟩; exact hB h1 h2
  · intro hml
    have h1 : Sat D.D1.Φ := (hD _ hml).1 le_rfl
    refine ⟨h1, fun h2 => ?_⟩
    have := isML_unique hml (hA ⟨h1, h2⟩)
    have := dpBeta_lt M hP.hM
    linarith

/-- The speed sets consist of positive integers. -/
theorem speeds_pos (c cs : ℕ) (hc : (D.toExt M hP).CplSpec c) (hs : (D.toExt M hP).StarSpec cs) :
    ∀ v ∈ D.speeds hP c cs, 0 < v :=
  fun v hv => (D.toExt M hP).V_pos c cs hc hs v hv

/-- The integers `c_cpl`, `c_*` exist. -/
theorem exists_params : ∃ c cs : ℕ, (D.toExt M hP).CplSpec c ∧ (D.toExt M hP).StarSpec cs := by
  obtain ⟨c, hc⟩ := (D.toExt M hP).exists_cpl
  obtain ⟨cs, hs⟩ := (D.toExt M hP).exists_star
  exact ⟨c, cs, hc, hs⟩

end DPData

end LonelyNPDP

