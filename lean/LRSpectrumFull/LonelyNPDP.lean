import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPWindow

/-!
# The exact value: the three-valued speed sets and the pair-of-formulas system (stage D1)

This file formalises the first half of the construction of the section on the exact value in the
paper on the lonely runner decision problem.  Nothing here is about complexity classes.

* `ExtSys` : an *extended system* `(M; π; p₁..p_ν; Z; X)` of the paper (with `h = M + 1`,
  `p₀ = 2M + 1` prime).  `ExtSys.Solves x` is "x is a solution", `ExtSys.TypeA x` is "x is a
  solution with `π ∤ x`".
* `ExtSys.S0` : the base system of the earlier core proposition (an `RSys`) with the prime list
  enlarged by `p₀` and `π`; it has the same modulus `L = h p₀ π p₁ ⋯ p_ν`.
* `ExtSys.V c cs` : the speed set `V(E)`: clock, reference, `Z`- and `X`-speeds of `S0`, the
  pinning speeds `b M L / p₀` (`3 ≤ b ≤ M`), the coupling speed `w_cpl` and the pair `w₊, w₋`.
  The integers `c_cpl`, `c_*` are parameters constrained by `CplSpec`, `StarSpec`; their
  existence is `exists_cpl`, `exists_star`.
* `DPData ν₁ ν₂` : a pair of CNF formulas with disjoint variable sets (variables of index types
  `Fin ν₁`, `Fin ν₂`), each variable carrying its own prime, together with the coupling prime `π`.
  `DPData.Esolves` is the solvability relation of the combined system `E` (range exclusions for all
  variables and for `π`, clause exclusions for the first formula, coupled clause exclusions
  modulo `π q` for the second formula).
* `DPData.exists_solution_iff` : `E` has a solution iff the first formula is satisfiable.
* `DPData.exists_typeA_iff` : `E` has a solution with `π ∤ x` iff both formulas are satisfiable.
* `DPData.toExt` : the combined system as an `ExtSys`, under explicit size hypotheses.
-/

open Finset LonelyNP LonelyNPSharp LonelyNPRegime

namespace LonelyNPDP

/-! ### Extended systems -/

/-- An extended system of the paper: `h = M + 1`, `p₀ = 2M + 1` prime, a coupling prime `π`,
primes `P = {p₁,…,p_ν}` (all distinct from `π`, none dividing `M` or `M+1`), `2π ≤ M`,
`p_i ≤ M`, `Z ⊆ P`, and the exclusion pairs `X`. -/
structure ExtSys where
  M : ℕ
  hM : 4 ≤ M
  hp0 : (2 * M + 1).Prime
  π : ℕ
  hπp : π.Prime
  P : Finset ℕ
  hPp : ∀ p ∈ P, p.Prime
  hπP : π ∉ P
  hπh : ¬ π ∣ M + 1
  hπM : ¬ π ∣ M
  hPh : ∀ p ∈ P, ¬ p ∣ M + 1
  hPM : ∀ p ∈ P, ¬ p ∣ M
  h2π : 2 * π ≤ M
  hPle : ∀ p ∈ P, p ≤ M
  Z : Finset ℕ
  hZP : Z ⊆ P
  X : Finset (ℤ × ℕ)
  hXq : ∀ rq ∈ X, (∃ Q ⊆ insert π P, rq.2 = ∏ p ∈ Q, p) ∧ 2 ≤ rq.2 ∧ rq.2 ≤ M - 1 ∧
    IsCoprime rq.1 (rq.2 : ℤ)

namespace ExtSys

variable (E : ExtSys)

/-- The product `p₁ ⋯ p_ν`. -/
def Qp : ℕ := ∏ p ∈ E.P, p

/-- `x` is a solution: `p ∤ x` for `p ∈ Z` and `x ≢ r (mod q)` for `(r,q) ∈ X`. -/
def Solves (x : ℤ) : Prop :=
  (∀ p ∈ E.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ rq ∈ E.X, ¬ x ≡ rq.1 [ZMOD rq.2])

/-- A solution of type A: a solution with `π ∤ x`. -/
def TypeA (x : ℤ) : Prop := E.Solves x ∧ ¬ (E.π : ℤ) ∣ x

lemma pi_lt_p0 : E.π < 2 * E.M + 1 := by have := E.h2π; omega

lemma p0_not_mem : 2 * E.M + 1 ∉ insert E.π E.P := by
  intro h
  rcases Finset.mem_insert.1 h with h | h
  · have := E.h2π; omega
  · have := E.hPle _ h; omega

/-- The base system: an `RSys` with prime list `{p₀, π, p₁, …, p_ν}`, the same `Z` and `X`. -/
def S0 : RSys where
  M := E.M
  hM := E.hM
  P := insert (2 * E.M + 1) (insert E.π E.P)
  hPp := fun p hp => by
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact E.hp0
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact E.hπp
      · exact E.hPp p h
  hPh := fun p hp => by
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; intro hd; change 2 * E.M + 1 ∣ E.M + 1 at hd; have := Nat.le_of_dvd (Nat.succ_pos _) hd; have := E.hM; omega
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact E.hπh
      · exact E.hPh p h
  Z := E.Z
  hZP := E.hZP.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  hZle := fun p hp => E.hPle p (E.hZP hp)
  hZM := fun p hp hpM => by
    exfalso
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h] at hpM; have := Nat.le_of_dvd (by have := E.hM; omega) hpM; omega
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h] at hpM; exact E.hπM hpM
      · exact E.hPM p h hpM
  X := E.X
  hXq := fun rq hrq => by
    obtain ⟨⟨Q', hQ, hq⟩, h2, h3, h4⟩ := E.hXq rq hrq
    exact ⟨⟨Q', hQ.trans (Finset.subset_insert _ _), hq⟩, h2, h3, h4⟩

lemma S0_M : E.S0.M = E.M := rfl

lemma S0_Pr : E.S0.Pr = (2 * E.M + 1) * (E.π * E.Qp) := by
  unfold RSys.Pr S0 Qp
  simp only
  rw [Finset.prod_insert E.p0_not_mem, Finset.prod_insert E.hπP]

lemma S0_L : E.S0.L = (E.M + 1) * ((2 * E.M + 1) * (E.π * E.Qp)) := by
  unfold RSys.L
  rw [E.S0_Pr]; rfl

lemma S0_solves (x : ℤ) : E.S0.Solves x ↔ E.Solves x := Iff.rfl

/-- The modulus `m_* = h p₀ π`. -/
def mstar : ℕ := (E.M + 1) * (2 * E.M + 1) * E.π

/-- The pinning speeds `b M L / p₀`, `3 ≤ b ≤ M`. -/
def Vpin : Finset ℕ := (Icc 3 E.M).image (fun b => b * E.M * ((E.M + 1) * (E.π * E.Qp)))

/-- The coupling speed `c_cpl M L / (h p₀)`. -/
def wcpl (c : ℕ) : ℕ := c * E.M * (E.π * E.Qp)

/-- The speed `w₊ = c_* M L / m_*`. -/
def wplus (c : ℕ) : ℕ := c * E.M * E.Qp

/-- The speed `w₋ = (m_* - c_*) M L / m_*`. -/
def wminus (c : ℕ) : ℕ := (E.mstar - c) * E.M * E.Qp

/-- The speed set `V(E)`; `c` stands for `c_cpl` and `cs` for `c_*`. -/
noncomputable def V (c cs : ℕ) : Finset ℕ := E.S0.V ∪ E.Vpin ∪ {E.wcpl c, E.wplus cs, E.wminus cs}

/-- The constraints on `c_cpl`: `1 ≤ c < h p₀`, `c ≡ 1 (mod h)`, `c ≡ -1 (mod p₀)`. -/
def CplSpec (c : ℕ) : Prop :=
  1 ≤ c ∧ c < (E.M + 1) * (2 * E.M + 1) ∧ c % (E.M + 1) = 1 ∧ c % (2 * E.M + 1) = 2 * E.M

/-- The constraints on `c_*`: `1 ≤ c < m_*`, `c ≡ π (mod h)`, `c ≡ 2π (mod p₀)`, `c ≡ 1 (mod π)`. -/
def StarSpec (c : ℕ) : Prop :=
  1 ≤ c ∧ c < E.mstar ∧ c ≡ E.π [MOD E.M + 1] ∧ c ≡ 2 * E.π [MOD 2 * E.M + 1] ∧ c ≡ 1 [MOD E.π]

lemma cop_h_p0 : Nat.Coprime (E.M + 1) (2 * E.M + 1) := by
  have h1 := Nat.gcd_dvd_left (E.M + 1) (2 * E.M + 1)
  have h2 := Nat.gcd_dvd_right (E.M + 1) (2 * E.M + 1)
  have h3 : Nat.gcd (E.M + 1) (2 * E.M + 1) ∣ (2 * E.M + 1) + 1 := by
    have : (2 * E.M + 1) + 1 = 2 * (E.M + 1) := by ring
    rw [this]; exact Dvd.dvd.mul_left h1 2
  have h4 := (Nat.dvd_add_right h2).1 h3
  exact Nat.dvd_one.1 h4

lemma cop_p0_pi : Nat.Coprime (2 * E.M + 1) E.π := by
  rw [Nat.coprime_primes E.hp0 E.hπp]; have := E.h2π; omega

lemma cop_h_pi : Nat.Coprime (E.M + 1) E.π := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd E.hπp]; exact E.hπh

lemma exists_cpl : ∃ c, E.CplSpec c := by
  have hco := E.cop_h_p0
  let c := Nat.chineseRemainder hco 1 (2 * E.M)
  have hc1 : (c : ℕ) ≡ 1 [MOD E.M + 1] := c.2.1
  have hc2 : (c : ℕ) ≡ 2 * E.M [MOD 2 * E.M + 1] := c.2.2
  have hlt : (c : ℕ) < (E.M + 1) * (2 * E.M + 1) :=
    Nat.chineseRemainder_lt_mul hco 1 (2 * E.M) (by omega) (by omega)
  have hm1 : (c : ℕ) % (E.M + 1) = 1 := by
    have : (c : ℕ) % (E.M + 1) = 1 % (E.M + 1) := hc1
    rw [this]; exact Nat.mod_eq_of_lt (by have := E.hM; omega)
  have hm2 : (c : ℕ) % (2 * E.M + 1) = 2 * E.M := by
    have : (c : ℕ) % (2 * E.M + 1) = 2 * E.M % (2 * E.M + 1) := hc2
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨c, ?_, hlt, hm1, hm2⟩
  rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | h0
  · rw [h0] at hm1; simp at hm1
  · exact h0

lemma exists_star : ∃ c, E.StarSpec c := by
  have hco := E.cop_h_p0
  have hpi := E.hπp.two_le
  let c1 := Nat.chineseRemainder hco E.π (2 * E.π)
  have hco2 : Nat.Coprime ((E.M + 1) * (2 * E.M + 1)) E.π :=
    Nat.Coprime.mul_left E.cop_h_pi E.cop_p0_pi
  let c := Nat.chineseRemainder hco2 (c1 : ℕ) 1
  have hc1 : (c : ℕ) ≡ (c1 : ℕ) [MOD (E.M + 1) * (2 * E.M + 1)] := c.2.1
  have hc2 : (c : ℕ) ≡ 1 [MOD E.π] := c.2.2
  have hlt : (c : ℕ) < E.mstar :=
    Nat.chineseRemainder_lt_mul hco2 (c1 : ℕ) 1 (by have := E.hM; positivity) (by omega)
  refine ⟨c, ?_, hlt, ?_, ?_, hc2⟩
  · rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | h0
    · rw [h0] at hc2
      have : (1 : ℕ) % E.π = 0 := by
        have := hc2; unfold Nat.ModEq at this; simpa using this.symm
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · exact h0
  · exact (hc1.of_mul_right _).trans c1.2.1
  · exact (hc1.of_mul_left _).trans c1.2.2

end ExtSys

/-! ### Two formulas with disjoint variables, and the combined system -/

/-- Two CNF formulas, over disjoint variable sets `Fin ν₁` and `Fin ν₂`, each variable with its own
odd prime (all these primes distinct), and the coupling prime `π`, distinct from all of them. -/
structure DPData (ν₁ ν₂ : ℕ) where
  D1 : CNFData ν₁
  D2 : CNFData ν₂
  π : ℕ
  hπp : π.Prime
  hπ1 : ∀ i, π ≠ D1.π i
  hπ2 : ∀ j, π ≠ D2.π j
  hdisj : ∀ i j, D1.π i ≠ D2.π j

/-- The range exclusions `(r, p_i)`, `3 ≤ r ≤ p_i - 1`, of a formula. -/
def XR {ν : ℕ} (D : CNFData ν) : Finset (ℤ × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.Icc 3 (D.π i - 1)).image (fun r : ℕ => ((r : ℤ), D.π i))

/-- The clause exclusions `(r_C, q_C)` of a formula. -/
noncomputable def XCl {ν : ℕ} (D : CNFData ν) : Finset (ℤ × ℕ) :=
  D.Φ.image (fun C => ((D.rC C : ℤ), D.qC C))

lemma X_eq {ν : ℕ} (D : CNFData ν) : D.X = XR D ∪ XCl D := rfl

/-- The range part of the system of a formula: every residue modulo `p_i` lies in `{1, 2}`. -/
def RangeS {ν : ℕ} (D : CNFData ν) (x : ℤ) : Prop :=
  (∀ p ∈ D.Z, ¬ (p : ℤ) ∣ x) ∧ ∀ rq ∈ XR D, ¬ x ≡ rq.1 [ZMOD rq.2]

/-- The clause part of the system of a formula. -/
def ClauseS {ν : ℕ} (D : CNFData ν) (x : ℤ) : Prop := ∀ rq ∈ XCl D, ¬ x ≡ rq.1 [ZMOD rq.2]

lemma solves_iff_range_clause {ν : ℕ} (D : CNFData ν) (x : ℤ) :
    D.SolvesZX x ↔ RangeS D x ∧ ClauseS D x := by
  unfold CNFData.SolvesZX RangeS ClauseS
  rw [X_eq]
  constructor
  · rintro ⟨hz, hx⟩
    exact ⟨⟨hz, fun rq h => hx rq (Finset.mem_union_left _ h)⟩,
      fun rq h => hx rq (Finset.mem_union_right _ h)⟩
  · rintro ⟨⟨hz, hr⟩, hc⟩
    refine ⟨hz, fun rq h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact hr rq h
    · exact hc rq h

lemma rangeS_of_res {ν : ℕ} (D : CNFData ν) (x : ℤ) (hx : ∀ i, x ≡ 1 [ZMOD D.π i]) :
    RangeS D x := by
  constructor
  · intro p hp hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have h0 : x ≡ 0 [ZMOD D.π i] := (Int.modEq_zero_iff_dvd).2 hd
    have hp3 := D.hge3 i
    have := modeq_small (D.π i) 1 0 (by norm_num) (by exact_mod_cast (by omega : 1 < D.π i))
      le_rfl (by exact_mod_cast (by omega : 0 < D.π i)) ((hx i).symm.trans h0)
    exact absurd this (by norm_num)
  · intro rq hrq hmod
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hrq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at hr
    have hp3 := D.hge3 i
    simp only at hmod
    have := modeq_small (D.π i) 1 (r : ℤ) (by norm_num) (by exact_mod_cast (by omega : 1 < D.π i))
      (by positivity) (by exact_mod_cast (by omega : r < D.π i)) ((hx i).symm.trans hmod)
    omega

lemma modeq_qC {ν : ℕ} (D : CNFData ν) (C : Clause ν) (hC : C ∈ D.Φ) {x x' : ℤ}
    (h : ∀ i, x ≡ x' [ZMOD D.π i]) : x ≡ x' [ZMOD D.qC C] := by
  have hcop : Set.Pairwise (↑C) (Function.onFun IsCoprime fun l : Fin ν × Bool => ((D.π l.1 : ℕ) : ℤ)) := by
    intro l hl l' hl' hne
    apply Nat.isCoprime_iff_coprime.2
    apply (Nat.coprime_primes (D.hprime _) (D.hprime _)).2
    intro h
    exact hne (D.hdist C hC l hl l' hl' (D.hinj h))
  have hdvd := Finset.prod_dvd_of_coprime hcop (z := x' - x) (by
    intro l _
    exact Int.modEq_iff_dvd.1 (h l.1))
  rw [Int.modEq_iff_dvd]
  have e : (∏ l ∈ C, ((D.π l.1 : ℕ) : ℤ)) = ((∏ l ∈ C, D.π l.1 : ℕ) : ℤ) := by push_cast; rfl
  unfold CNFData.qC
  rw [← e]
  exact hdvd

lemma solves_congr {ν : ℕ} (D : CNFData ν) {x x' : ℤ} (h : ∀ i, x ≡ x' [ZMOD D.π i])
    (hx : D.SolvesZX x) : D.SolvesZX x' := by
  constructor
  · intro p hp hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact hx.1 _ hp ((Int.modEq_zero_iff_dvd).1 ((h i).trans ((Int.modEq_zero_iff_dvd).2 hd)))
  · intro rq hrq hmod
    rw [X_eq] at hrq
    rcases Finset.mem_union.1 hrq with hr | hr
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hr
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hi
      simp only at hmod
      exact hx.2 _ (by rw [X_eq]; exact Finset.mem_union_left _ hr) ((h i).trans hmod)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hr
      simp only at hmod
      exact hx.2 _ (by rw [X_eq]; exact Finset.mem_union_right _ hr)
        ((modeq_qC D C hC h).trans hmod)

namespace DPData

variable {ν₁ ν₂ : ℕ} (D : DPData ν₁ ν₂)

/-- The primes of all variables. -/
def Zs : Finset ℕ := D.D1.Z ∪ D.D2.Z

/-- The exclusions `(r, π)`, `2 ≤ r ≤ π - 1`: the residue modulo `π` is `0` or `1`. -/
def Xpi : Finset (ℤ × ℕ) := (Finset.Icc 2 (D.π - 1)).image (fun r : ℕ => ((r : ℤ), D.π))

lemma cop_qC (C : Clause ν₂) : Nat.Coprime D.π (D.D2.qC C) := by
  unfold CNFData.qC
  apply Nat.Coprime.prod_right
  intro l _
  exact (Nat.coprime_primes D.hπp (D.D2.hprime _)).2 (D.hπ2 _)

/-- The residue `r` of a clause of the second formula, coupled with `π`: `r ≡ 1 (mod π)`,
`r ≡ r_C (mod q_C)`. -/
noncomputable def rcoup (C : Clause ν₂) : ℕ :=
  (Nat.chineseRemainder (D.cop_qC C) 1 (D.D2.rC C) : ℕ)

/-- The coupled clause exclusions `(r, π q_C)` of the second formula. -/
noncomputable def Xc : Finset (ℤ × ℕ) :=
  D.D2.Φ.image (fun C => ((D.rcoup C : ℤ), D.π * D.D2.qC C))

/-- The pairs of the combined system `E`. -/
noncomputable def Xs : Finset (ℤ × ℕ) := D.D1.X ∪ XR D.D2 ∪ D.Xpi ∪ D.Xc

/-- `x` is a solution of the combined system `E`. -/
def Esolves (x : ℤ) : Prop :=
  (∀ p ∈ D.Zs, ¬ (p : ℤ) ∣ x) ∧ ∀ rq ∈ D.Xs, ¬ x ≡ rq.1 [ZMOD rq.2]

lemma coup_iff (C : Clause ν₂) (x : ℤ) :
    x ≡ (D.rcoup C : ℤ) [ZMOD ((D.π * D.D2.qC C : ℕ) : ℤ)] ↔
      x ≡ 1 [ZMOD D.π] ∧ x ≡ (D.D2.rC C : ℤ) [ZMOD D.D2.qC C] := by
  have hspec := (Nat.chineseRemainder (D.cop_qC C) 1 (D.D2.rC C)).2
  have h1 : (D.rcoup C : ℤ) ≡ 1 [ZMOD D.π] := by
    have := Int.natCast_modEq_iff.2 hspec.1
    simpa using this
  have h2 : (D.rcoup C : ℤ) ≡ (D.D2.rC C : ℤ) [ZMOD D.D2.qC C] := Int.natCast_modEq_iff.2 hspec.2
  have hcop : ((D.π : ℤ)).natAbs.Coprime ((D.D2.qC C : ℕ) : ℤ).natAbs := by
    simpa using D.cop_qC C
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a.trans h1, b.trans h2⟩
  · rintro ⟨a, b⟩; exact ⟨a.trans h1.symm, b.trans h2.symm⟩

lemma mem_Xs_1 {rq : ℤ × ℕ} (h : rq ∈ D.D1.X) : rq ∈ D.Xs := by unfold Xs; simp [h]
lemma mem_Xs_R2 {rq : ℤ × ℕ} (h : rq ∈ XR D.D2) : rq ∈ D.Xs := by unfold Xs; simp [h]
lemma mem_Xs_pi {rq : ℤ × ℕ} (h : rq ∈ D.Xpi) : rq ∈ D.Xs := by unfold Xs; simp [h]
lemma mem_Xs_c {rq : ℤ × ℕ} (h : rq ∈ D.Xc) : rq ∈ D.Xs := by unfold Xs; simp [h]

/-- **Solutions of the combined system** (D1).  `x` solves `E` iff it solves the first formula's
system, has residues in `{1,2}` modulo the primes of the second formula's variables, has residue
`0` or `1` modulo `π`, and, when the residue modulo `π` is `1`, solves the clause part of the
second formula. -/
theorem esolves_iff (x : ℤ) :
    D.Esolves x ↔ D.D1.SolvesZX x ∧ RangeS D.D2 x ∧ (x ≡ 0 [ZMOD D.π] ∨ x ≡ 1 [ZMOD D.π]) ∧
      (x ≡ 1 [ZMOD D.π] → ClauseS D.D2 x) := by
  have hπ2 : 2 ≤ D.π := D.hπp.two_le
  constructor
  · rintro ⟨hz, hx⟩
    refine ⟨⟨fun p hp => hz p (by unfold Zs; simp [hp]), fun rq hrq => hx rq (D.mem_Xs_1 hrq)⟩,
      ⟨fun p hp => hz p (by unfold Zs; simp [hp]), fun rq hrq => hx rq (D.mem_Xs_R2 hrq)⟩, ?_, ?_⟩
    · have hppos : (0 : ℤ) < D.π := by exact_mod_cast (by omega : 0 < D.π)
      have hρ0 : 0 ≤ x % (D.π : ℤ) := Int.emod_nonneg _ hppos.ne'
      have hρ1 : x % (D.π : ℤ) < D.π := Int.emod_lt_of_pos _ hppos
      have hxρ : x ≡ x % (D.π : ℤ) [ZMOD D.π] := (Int.mod_modEq x _).symm
      by_cases h2 : 2 ≤ x % (D.π : ℤ)
      · exfalso
        refine hx (((x % (D.π : ℤ)).toNat : ℤ), D.π) (D.mem_Xs_pi ?_) ?_
        · exact Finset.mem_image.2 ⟨(x % (D.π : ℤ)).toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
        · simp only
          rw [Int.toNat_of_nonneg hρ0]; exact hxρ
      · have : x % (D.π : ℤ) = 0 ∨ x % (D.π : ℤ) = 1 := by omega
        rcases this with h | h
        · left; rw [← h]; exact hxρ
        · right; rw [← h]; exact hxρ
    · intro h1 rq hrq hmod
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hrq
      simp only at hmod
      exact hx _ (D.mem_Xs_c (Finset.mem_image.2 ⟨C, hC, rfl⟩)) ((D.coup_iff C x).2 ⟨h1, hmod⟩)
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact h1.1 p h
      · exact h2.1 p h
    · intro rq hrq hmod
      unfold Xs at hrq
      rcases Finset.mem_union.1 hrq with h | h
      · rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact h1.2 rq h hmod
          · exact h2.2 rq h hmod
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
          rw [Finset.mem_Icc] at hr
          simp only at hmod
          rcases h3 with h3 | h3
          · have := modeq_small D.π r 0 (by positivity) (by exact_mod_cast (by omega : r < D.π))
              le_rfl (by exact_mod_cast (by omega : 0 < D.π)) (hmod.symm.trans h3)
            omega
          · have := modeq_small D.π r 1 (by positivity) (by exact_mod_cast (by omega : r < D.π))
              (by norm_num) (by exact_mod_cast (by omega : 1 < D.π)) (hmod.symm.trans h3)
            omega
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
        simp only at hmod
        obtain ⟨hm1, hm2⟩ := (D.coup_iff C x).1 hmod
        exact h4 hm1 _ (Finset.mem_image.2 ⟨C, hC, rfl⟩) hm2

/-! #### Chinese remainder over all the primes -/

/-- The index type for the primes: `π`, the primes of the first and of the second formula. -/
abbrev Idx (ν₁ ν₂ : ℕ) := Option (Fin ν₁ ⊕ Fin ν₂)

/-- The prime attached to an index. -/
def idxP : Idx ν₁ ν₂ → ℕ
  | none => D.π
  | some (Sum.inl i) => D.D1.π i
  | some (Sum.inr j) => D.D2.π j

lemma idxP_prime (i : Idx ν₁ ν₂) : (D.idxP i).Prime := by
  rcases i with _ | i | i
  · exact D.hπp
  · exact D.D1.hprime i
  · exact D.D2.hprime i

lemma idxP_inj {i j : Idx ν₁ ν₂} (h : D.idxP i = D.idxP j) : i = j := by
  rcases i with _ | i | i <;> rcases j with _ | j | j <;> simp only [idxP] at h
  · rfl
  · exact absurd h (D.hπ1 j)
  · exact absurd h (D.hπ2 j)
  · exact absurd h.symm (D.hπ1 i)
  · rw [D.D1.hinj h]
  · exact absurd h (D.hdisj i j)
  · exact absurd h.symm (D.hπ2 i)
  · exact absurd h.symm (D.hdisj j i)
  · rw [D.D2.hinj h]

lemma crt_all (e1 : Fin ν₁ → ℕ) (e2 : Fin ν₂ → ℕ) (e0 : ℕ) :
    ∃ x : ℕ, (∀ i, x ≡ e1 i [MOD D.D1.π i]) ∧ (∀ j, x ≡ e2 j [MOD D.D2.π j]) ∧ x ≡ e0 [MOD D.π] := by
  let a : Idx ν₁ ν₂ → ℕ := fun
    | none => e0
    | some (Sum.inl i) => e1 i
    | some (Sum.inr j) => e2 j
  have pp : Set.Pairwise (↑(Finset.univ : Finset (Idx ν₁ ν₂))) (Function.onFun Nat.Coprime D.idxP) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (D.idxP_prime i) (D.idxP_prime j)).2 (fun h => hij (D.idxP_inj h))
  have hk := (Nat.chineseRemainderOfFinset a D.idxP Finset.univ
    (fun i _ => (D.idxP_prime i).ne_zero) pp).2
  exact ⟨_, fun i => hk (some (Sum.inl i)) (Finset.mem_univ _),
    fun j => hk (some (Sum.inr j)) (Finset.mem_univ _), hk none (Finset.mem_univ _)⟩

/-- An integer congruent to `x₁` modulo all primes of the first formula, to `x₂` modulo all primes
of the second, and to `e` modulo `π`. -/
lemma crt_int (x₁ x₂ : ℤ) (e : ℕ) :
    ∃ x : ℤ, (∀ i, x ≡ x₁ [ZMOD D.D1.π i]) ∧ (∀ j, x ≡ x₂ [ZMOD D.D2.π j]) ∧ x ≡ e [ZMOD D.π] := by
  obtain ⟨x, h1, h2, h0⟩ := D.crt_all (fun i => (x₁ % (D.D1.π i : ℤ)).toNat)
    (fun j => (x₂ % (D.D2.π j : ℤ)).toNat) e
  refine ⟨(x : ℤ), fun i => ?_, fun j => ?_, Int.natCast_modEq_iff.2 h0⟩
  · have hpos : (0 : ℤ) < D.D1.π i := by exact_mod_cast (D.D1.hprime i).pos
    have := Int.natCast_modEq_iff.2 (h1 i)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at this
    exact this.trans (Int.mod_modEq x₁ _)
  · have hpos : (0 : ℤ) < D.D2.π j := by exact_mod_cast (D.D2.hprime j).pos
    have := Int.natCast_modEq_iff.2 (h2 j)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at this
    exact this.trans (Int.mod_modEq x₂ _)

lemma not_modeq_zero_one (x : ℤ) (h0 : x ≡ 0 [ZMOD D.π]) (h1 : x ≡ 1 [ZMOD D.π]) : False := by
  have hπ2 := D.hπp.two_le
  have := modeq_small D.π 0 1 le_rfl (by exact_mod_cast (by omega : 0 < D.π)) (by norm_num)
    (by exact_mod_cast (by omega : 1 < D.π)) (h0.symm.trans h1)
  omega

/-- **`E` has a solution iff the first formula is satisfiable.** -/
theorem exists_solution_iff : (∃ x : ℤ, D.Esolves x) ↔ Sat D.D1.Φ := by
  constructor
  · rintro ⟨x, hx⟩
    exact D.D1.sat_of_solves x ((D.esolves_iff x).1 hx).1
  · intro hs
    obtain ⟨x₁, hx₁⟩ := D.D1.sat_iff_solves.1 hs
    obtain ⟨x, hxa, hxb, hxc⟩ := D.crt_int x₁ 1 0
    refine ⟨x, (D.esolves_iff x).2 ⟨solves_congr D.D1 (fun i => (hxa i).symm) hx₁, rangeS_of_res D.D2 x hxb,
      Or.inl (by simpa using hxc), fun h1 => ?_⟩⟩
    exact absurd (by simpa using hxc) (fun h0 => D.not_modeq_zero_one x h0 h1)

/-- **`E` has a solution of type A iff both formulas are satisfiable.** -/
theorem exists_typeA_iff : (∃ x : ℤ, D.Esolves x ∧ ¬ (D.π : ℤ) ∣ x) ↔ Sat D.D1.Φ ∧ Sat D.D2.Φ := by
  constructor
  · rintro ⟨x, hx, hπx⟩
    obtain ⟨h1, h2, h3, h4⟩ := (D.esolves_iff x).1 hx
    have hx1 : x ≡ 1 [ZMOD D.π] := by
      rcases h3 with h | h
      · exact absurd ((Int.modEq_zero_iff_dvd).1 h) hπx
      · exact h
    exact ⟨D.D1.sat_of_solves x h1,
      D.D2.sat_of_solves x ((solves_iff_range_clause D.D2 x).2 ⟨h2, h4 hx1⟩)⟩
  · rintro ⟨hs1, hs2⟩
    obtain ⟨x₁, hx₁⟩ := D.D1.sat_iff_solves.1 hs1
    obtain ⟨x₂, hx₂⟩ := D.D2.sat_iff_solves.1 hs2
    obtain ⟨x, hxa, hxb, hxc⟩ := D.crt_int x₁ x₂ 1
    have hxc' : x ≡ 1 [ZMOD D.π] := by simpa using hxc
    have hs2' := (solves_iff_range_clause D.D2 x).1 (solves_congr D.D2 (fun i => (hxb i).symm) hx₂)
    refine ⟨x, (D.esolves_iff x).2 ⟨solves_congr D.D1 (fun i => (hxa i).symm) hx₁, hs2'.1, Or.inr hxc',
      fun _ => hs2'.2⟩, fun hd => ?_⟩
    exact D.not_modeq_zero_one x ((Int.modEq_zero_iff_dvd).2 hd) hxc'

lemma rcoup_spec (C : Clause ν₂) :
    D.rcoup C ≡ 1 [MOD D.π] ∧ D.rcoup C ≡ D.D2.rC C [MOD D.D2.qC C] :=
  (Nat.chineseRemainder (D.cop_qC C) 1 (D.D2.rC C)).2

/-- The size and divisibility requirements (the requirements (R) of the paper, in explicit form):
`M ≥ 4`, `2M + 1` prime, `2π ≤ M`, all primes `≤ M - 1` and prime to `M(M+1)`, all clause moduli
(including the coupled moduli `π q_C` of the second formula) `≤ M - 1`. -/
structure Params (M : ℕ) : Prop where
  hM : 4 ≤ M
  hp0 : (2 * M + 1).Prime
  h2π : 2 * D.π ≤ M
  hπh : ¬ D.π ∣ M + 1
  hπM : ¬ D.π ∣ M
  h1le : ∀ i, D.D1.π i + 1 ≤ M
  h1h : ∀ i, ¬ D.D1.π i ∣ M + 1
  h1M : ∀ i, ¬ D.D1.π i ∣ M
  h2le : ∀ j, D.D2.π j + 1 ≤ M
  h2h : ∀ j, ¬ D.D2.π j ∣ M + 1
  h2M : ∀ j, ¬ D.D2.π j ∣ M
  hq1 : ∀ C ∈ D.D1.Φ, D.D1.qC C + 1 ≤ M
  hq2 : ∀ C ∈ D.D2.Φ, D.π * D.D2.qC C + 1 ≤ M

lemma mem_Zs {p : ℕ} (hp : p ∈ D.Zs) :
    (∃ i, p = D.D1.π i) ∨ (∃ j, p = D.D2.π j) := by
  rcases Finset.mem_union.1 hp with h | h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h; exact Or.inl ⟨i, rfl⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h; exact Or.inr ⟨j, rfl⟩

/-- The combined system `E` of the paper, as an extended system. -/
noncomputable def toExt (M : ℕ) (hP : D.Params M) : ExtSys where
  M := M
  hM := hP.hM
  hp0 := hP.hp0
  π := D.π
  hπp := D.hπp
  P := D.Zs
  hPp := fun p hp => by
    rcases D.mem_Zs hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact D.D1.hprime i
    · exact D.D2.hprime j
  hπP := fun h => by
    rcases D.mem_Zs h with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact D.hπ1 i hi
    · exact D.hπ2 j hj
  hπh := hP.hπh
  hπM := hP.hπM
  hPh := fun p hp => by
    rcases D.mem_Zs hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hP.h1h i
    · exact hP.h2h j
  hPM := fun p hp => by
    rcases D.mem_Zs hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hP.h1M i
    · exact hP.h2M j
  h2π := hP.h2π
  hPle := fun p hp => by
    rcases D.mem_Zs hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have := hP.h1le i; omega
    · have := hP.h2le j; omega
  Z := D.Zs
  hZP := subset_rfl
  X := D.Xs
  hXq := by
    intro rq hrq
    have hsub1 : D.D1.Z ⊆ insert D.π D.Zs :=
      (Finset.subset_union_left).trans (Finset.subset_insert _ _)
    have hsub2 : D.D2.Z ⊆ insert D.π D.Zs :=
      (Finset.subset_union_right).trans (Finset.subset_insert _ _)
    have hπ2 := D.hπp.two_le
    unfold Xs at hrq
    rcases Finset.mem_union.1 hrq with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨⟨Q', hQ, hq⟩, h2, h3, h4⟩ :=
            (D.D1.toSys M hP.hM hP.h1h hP.h1le hP.hq1).hXq rq h
          exact ⟨⟨Q', Finset.Subset.trans hQ hsub1, hq⟩, h2, h3, h4⟩
        · have hq2' : ∀ C ∈ D.D2.Φ, D.D2.qC C + 1 ≤ M := fun C hC => by
            have := hP.hq2 C hC
            have : D.D2.qC C ≤ D.π * D.D2.qC C := Nat.le_mul_of_pos_left _ (by omega)
            omega
          obtain ⟨⟨Q', hQ, hq⟩, h2, h3, h4⟩ :=
            (D.D2.toSys M hP.hM hP.h2h hP.h2le hq2').hXq rq
              (by show rq ∈ D.D2.X; rw [X_eq]; exact Finset.mem_union_left _ h)
          exact ⟨⟨Q', Finset.Subset.trans hQ hsub2, hq⟩, h2, h3, h4⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_Icc] at hr
        refine ⟨⟨{D.π}, ?_, by simp⟩, by simp only; omega, by simp only; have := hP.h2π; omega, ?_⟩
        · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact Finset.mem_insert_self _ _
        · simp only
          apply Nat.isCoprime_iff_coprime.2
          apply Nat.Coprime.symm
          rw [Nat.Prime.coprime_iff_not_dvd D.hπp]
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
      have h3 := D.D2.qC_ge C hC
      have h4 := hP.hq2 C hC
      have hnot : D.π ∉ C.image (fun l => D.D2.π l.1) := by
        intro hm
        obtain ⟨l, _, hl⟩ := Finset.mem_image.1 hm
        exact D.hπ2 _ hl.symm
      refine ⟨⟨insert D.π (C.image (fun l => D.D2.π l.1)), ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]; exact Finset.mem_insert_self _ _
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 h
          exact Finset.mem_insert_of_mem (by
            unfold Zs; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩))
      · simp only
        rw [Finset.prod_insert hnot, Finset.prod_image]
        · rfl
        · intro l hl l' hl' h
          exact D.D2.hdist C hC l hl l' hl' (D.D2.hinj h)
      · simp only
        nlinarith
      · simp only; omega
      · simp only
        apply Nat.isCoprime_iff_coprime.2
        have hs := D.rcoup_spec C
        apply Nat.Coprime.mul_right
        · rw [Nat.Coprime]; simpa using hs.1.gcd_eq
        · rw [Nat.Coprime, hs.2.gcd_eq]; exact D.D2.rC_coprime C hC

/-- The solutions of the extended system `toExt` are exactly the solutions of `E`. -/
theorem toExt_solves (M : ℕ) (hP : D.Params M) (x : ℤ) : (D.toExt M hP).Solves x ↔ D.Esolves x :=
  Iff.rfl

theorem toExt_typeA_iff (M : ℕ) (hP : D.Params M) :
    (∃ x, (D.toExt M hP).TypeA x) ↔ Sat D.D1.Φ ∧ Sat D.D2.Φ :=
  D.exists_typeA_iff

theorem toExt_solvable_iff (M : ℕ) (hP : D.Params M) :
    (∃ x, (D.toExt M hP).Solves x) ↔ Sat D.D1.Φ :=
  D.exists_solution_iff

end DPData

end LonelyNPDP

