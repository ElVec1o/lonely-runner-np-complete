/-
# The reduction `red3` computes the speed set of the gap construction, and the complexity statement
(Stage Z3 end and Stage Z4)

Imports Mathlib, `CxGap5c` (hence `CxGap5b`, `CxGap5`, `CxGap4`, `CxGap3`, `CxGap2`, `CxGap`, ...).

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time* (see `CxCore.lean`): that every
`PT` function is polynomial-time on a Turing machine is NOT formalised.  `ptime_red3` and
`gap3_red` are statements in that stand-in algebra.

What this file does, in plain terms.

* `Ysl_mem`: the list of exclusions computed by `red3` is exactly the exclusion set `Yset` of the
  system built from the formula (with the canonical offsets `Jstar` and `c0 = cfun h r q`);
* `famV_red3`: the list of speeds computed by `red3` is exactly the speed set `V` of the system
  `toGk` (`CxGap`), so by `LonelyNPGap2.cnf_gap` a satisfiable formula gives `ML(V) = 1/M` and an
  unsatisfiable one `ML(V) < 1/(C M)`;
* `red3_correct`: the promise statement together with `|V| ≤ 5000 C^3 (size C + 1)^2`;
* `LonelyGapRed Dom A`: a promise reduction with an instance-dependent threshold (the yes side is
  "lonely at `1/M`", the no side "not lonely at `1/(C M)`", where `M, C` are part of the output);
  `gap3_red : LonelyGapRed (WF …) SatL` is the exponent-1/3 statement: a `PTime` map from
  3-CNF formulas (with a unary padding string for `C`) to `(V, M, C)` with `|V| = O(C^3 log^2 C)`.
-/
import Mathlib
import LRSpectrumFull.CxGap5c

namespace LonelyCxGap

open LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The exclusion list is the exclusion set -/

lemma pr_le_Nlim (C v : ℕ) (hv : v < C) : pr C v ≤ Nlim C + 1 := by
  have h1 : pr C v ≤ pr C C := pr_le_pr C hv.le
  have h2 : pr C C ≤ Nlim C + 1 := by
    have : pr C C = Nat.nth Nat.Prime (3 * C) := by unfold pr; rw [show 2 * C + C = 3 * C by ring]
    rw [this]; exact nth_le_Nlim C
  exact h1.trans h2

lemma pr_le_QB (C v : ℕ) (hv : v < C) : pr C v ≤ QB C := by
  have h1 := pr_le_bN C v hv
  unfold QB
  have h2 : bN C + 2 ≤ (bN C + 2) * (bN C + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (bN C + 2) * (bN C + 2) ≤ (bN C + 2) * (bN C + 2) * (bN C + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma mem_Yset_iff {ν : ℕ} (D : CNFData ν) (J : Clause ν → ℕ) (y : ℤ × ℕ × ℕ) :
    y ∈ Yset D J ↔
      (∃ i : Fin ν, ∃ r : ℕ, 3 ≤ r ∧ r < D.π i ∧ y = ((r : ℤ), D.π i, 1)) ∨
      ∃ Cl ∈ D.Φ, y = ((D.rC Cl : ℤ), D.qC Cl, J Cl) := by
  unfold Yset
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (⟨i, _, hy⟩ | ⟨Cl, hCl, rfl⟩)
    · rw [Finset.mem_image] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      rw [Finset.mem_Icc] at hr
      have := D.hge3 i
      exact Or.inl ⟨i, r, hr.1, by omega, rfl⟩
    · exact Or.inr ⟨Cl, hCl, rfl⟩
  · rintro (⟨i, r, hr3, hrp, rfl⟩ | ⟨Cl, hCl, rfl⟩)
    · refine Or.inl ⟨i, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      exact ⟨r, Finset.mem_Icc.2 ⟨hr3, by omega⟩, rfl⟩
    · exact Or.inr ⟨Cl, hCl, rfl⟩

lemma mem_yUn_iff (C : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ yUn (Nlim C) C (hcC C * QB C) (hcC C) ↔
      ∃ v, v < C ∧ ∃ r, 3 ≤ r ∧ r < pr C v ∧
        t = (cfunC (hcC C * QB C) (hcC C) r (pr C v), pr C v, 1) := by
  unfold yUn
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨v, hv, rfl⟩ := (mem_varPrimes (Nlim C) C (nth_le_Nlim C) p).1 hp
    rw [List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    rw [List.mem_filter] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact ⟨v, hv, r, hr.2.1, hr.2.2, rfl⟩
  · rintro ⟨v, hv, r, hr3, hrp, rfl⟩
    refine ⟨pr C v, (mem_varPrimes (Nlim C) C (nth_le_Nlim C) _).2 ⟨v, hv, rfl⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨r, ?_, rfl⟩
    rw [List.mem_filter]
    have := pr_le_Nlim C v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
    exact ⟨by omega, hr3, hrp⟩

section Ys
variable {C : ℕ} {φ : Form}

lemma mem_Yset_Dof (hC : 8 ≤ C) (hwf : WF C φ) (J : Clause C → ℕ) (y : ℤ × ℕ × ℕ) :
    y ∈ Yset (Dof C hC φ hwf) J ↔
      (∃ v, v < C ∧ ∃ r : ℕ, 3 ≤ r ∧ r < pr C v ∧ y = ((r : ℤ), pr C v, 1)) ∨
      ∃ Cl ∈ formSet C φ, y = (((Dof C hC φ hwf).rC Cl : ℤ), (Dof C hC φ hwf).qC Cl, J Cl) := by
  rw [mem_Yset_iff]
  constructor
  · rintro (⟨i, r, hr3, hrp, hy⟩ | h)
    · refine Or.inl ⟨i.val, i.2, r, hr3, ?_, ?_⟩
      · rw [← Dof_π hC hwf i]; exact hrp
      · rw [hy, Dof_π hC hwf i]
    · exact Or.inr h
  · rintro (⟨v, hv, r, hr3, hrp, hy⟩ | h)
    · refine Or.inl ⟨⟨v, hv⟩, r, hr3, ?_, ?_⟩
      · rw [Dof_π hC hwf ⟨v, hv⟩]; exact hrp
      · rw [hy, Dof_π hC hwf ⟨v, hv⟩]
    · exact Or.inr h

lemma cfunC_unary (hC : 8 ≤ C) (hwf : WF C φ) (v : ℕ) (hv : v < C) (r : ℕ) (hr3 : 3 ≤ r)
    (hrp : r < pr C v) :
    cfunC (hcC C * QB C) (hcC C) r (pr C v) = cfun (Aof C hC φ hwf).h (r : ℤ) (pr C v) := by
  have hh := Aof_h hC hwf
  have hprime := (Aof C hC φ hwf).hh
  have hcop' := h_coprime_pr hC hwf v hv
  rw [hh] at hprime hcop' ⊢
  have hrq : Nat.Coprime r (pr C v) := by
    have : Nat.Coprime (pr C v) r := (Nat.Prime.coprime_iff_not_dvd (pr_prime C v)).2
      (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    exact this.symm
  exact cfunC_eq (hcC C * QB C) (hcC C) r r (pr C v) (Nat.mul_le_mul_left _ (pr_le_QB C v hv))
    hprime.one_lt (pr_prime C v).pos hcop' hrq rfl

lemma c0L_eq (hC : 8 ≤ C) (hwf : WF C φ) {cl : List Lit} (hcl : cl ∈ φ) :
    c0L (Nlim C) C (QB C) (hcC C * QB C) (hcC C) cl =
      cfun (Aof C hC φ hwf).h ((Dof C hC φ hwf).rC (clauseOf C cl) : ℤ) (qL (Nlim C) C cl) := by
  obtain ⟨hne, hlen, hnd, hlt⟩ := hwf.2 cl hcl
  have hCl : clauseOf C cl ∈ (Dof C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
  have hh := Aof_h hC hwf
  have hprime := (Aof C hC φ hwf).hh
  rw [hh] at hprime ⊢
  have hqB := qL_le_QB hlt hlen
  have hqpos := qL_pos hlt
  have hrr := rrL_eq (QB C) hnd hlt hqB _ (rC_mod hC hwf hcl)
  have hcopq : Nat.Coprime (hcC C) (qL (Nlim C) C cl) := by
    rw [qL_eq hlt]
    refine Nat.coprime_list_prod_right_iff.2 (fun n hn => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    have := h_coprime_pr hC hwf l.1 (hlt l hl)
    rwa [hh] at this
  have hrcop : Nat.Coprime ((Dof C hC φ hwf).rC (clauseOf C cl)) (qL (Nlim C) C cl) := by
    rw [← qC_eq hC hwf hcl]
    exact (Dof C hC φ hwf).rC_coprime _ hCl
  unfold c0L
  exact cfunC_eq (hcC C * QB C) (hcC C) _ _ (qL (Nlim C) C cl) (Nat.mul_le_mul_left _ hqB)
    hprime.one_lt hqpos hcopq hrcop (by rw [hrr, Nat.mod_mod])

lemma yCl_eq (hC : 8 ≤ C) (hwf : WF C φ) {cl : List Lit} (hcl : cl ∈ φ) :
    yCl (Nlim C) C (QB C) (hcC C * QB C) (Mc C) (hcC C) cl =
      (cfun (Aof C hC φ hwf).h ((Dof C hC φ hwf).rC (clauseOf C cl) : ℤ)
          ((Dof C hC φ hwf).qC (clauseOf C cl)),
        (Dof C hC φ hwf).qC (clauseOf C cl), Jstar (Aof C hC φ hwf) (clauseOf C cl)) := by
  have hq := qC_eq hC hwf hcl
  unfold yCl
  rw [hq, jjL_eq hC hwf hcl, c0L_eq hC hwf hcl]

/-- **The exclusion list of `red3` is the exclusion set** of the system. -/
theorem Ysl_mem (hC : 8 ≤ C) (hwf : WF C φ) (t : ℕ × ℕ × ℕ) :
    t ∈ Ysl (Nlim C) C (QB C) (hcC C * QB C) (Mc C) (hcC C) φ ↔
      ∃ y ∈ Yset (Dof C hC φ hwf) (Jstar (Aof C hC φ hwf)),
        t = (cfun (Aof C hC φ hwf).h y.1 y.2.1, y.2.1, y.2.2) := by
  unfold Ysl
  rw [List.mem_append, mem_yUn_iff, List.mem_map]
  constructor
  · rintro (⟨v, hv, r, hr3, hrp, rfl⟩ | ⟨cl, hcl, rfl⟩)
    · refine ⟨((r : ℤ), pr C v, 1), (mem_Yset_Dof hC hwf _ _).2 (Or.inl ⟨v, hv, r, hr3, hrp, rfl⟩), ?_⟩
      dsimp only
      rw [cfunC_unary hC hwf v hv r hr3 hrp]
    · refine ⟨(((Dof C hC φ hwf).rC (clauseOf C cl) : ℤ), (Dof C hC φ hwf).qC (clauseOf C cl),
        Jstar (Aof C hC φ hwf) (clauseOf C cl)),
        (mem_Yset_Dof hC hwf _ _).2 (Or.inr ⟨clauseOf C cl, mem_formSet.2 ⟨cl, hcl, rfl⟩, rfl⟩), ?_⟩
      exact yCl_eq hC hwf hcl
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_Yset_Dof hC hwf _ _).1 hy with ⟨v, hv, r, hr3, hrp, rfl⟩ | ⟨Cl, hCl, rfl⟩
    · left
      refine ⟨v, hv, r, hr3, hrp, ?_⟩
      dsimp only
      rw [cfunC_unary hC hwf v hv r hr3 hrp]
    · right
      obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
      exact ⟨cl, hcl, yCl_eq hC hwf hcl⟩

end Ys

/-! ## 2. The speed list is the speed set -/

section Speeds

/-- The input of `famV` computed from `(C, φ)`. -/
def xInp (C : ℕ) (φ : Form) : Inp :=
  (unaryL C, unaryL (Mc C), unaryL (hcC C), Bc C, varPrimes (Nlim C) C,
    Ysl (Nlim C) C (QB C) (hcC C * QB C) (Mc C) (hcC C) φ)

/-- The list of speeds of `red3` as a function of `C` and `φ`. -/
def redV (C : ℕ) (φ : Form) : List ℕ := dedupL (Inp.famV (xInp C φ))

/-- The output of `red3` as a function of `C` and `φ`. -/
def redC (C : ℕ) (φ : Form) : List ℕ × ℕ × ℕ := (redV C φ, Mc C, C)

lemma red3_eq (a : List Unit × Form) : red3 a = redC (aC a) a.2 := rfl

lemma redC_fst (C : ℕ) (φ : Form) : (redC C φ).1 = redV C φ := by simp [redC]
lemma redC_snd1 (C : ℕ) (φ : Form) : (redC C φ).2.1 = Mc C := by simp [redC]
lemma redC_snd2 (C : ℕ) (φ : Form) : (redC C φ).2.2 = C := by simp [redC]

/-- **The list of speeds computed by `red3` is the speed set** of the system `toGk` built from the
formula (with the canonical offsets). -/
theorem famV_gen (C : ℕ) (hC : 8 ≤ C) (φ : Form) (hwf : WF C φ) (v : ℕ) :
    v ∈ Inp.famV (xInp C φ) ↔
      v ∈ ((Aof C hC φ hwf).toGk (Jstar (Aof C hC φ hwf)) (Jstar_off (Aof C hC φ hwf))).V := by
  have hAM := Aof_M hC hwf
  have hAh := Aof_h hC hwf
  have hAC := Aof_C hC hwf
  refine toGk_famV_eq (Aof C hC φ hwf) (Jstar (Aof C hC φ hwf)) (Jstar_off (Aof C hC φ hwf))
    (xInp C φ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · rw [hAC]; exact length_unaryL _
  · rw [hAM]; exact length_unaryL _
  · rw [hAh]; exact length_unaryL _
  · rw [hAC]; exact Bc_eq _
  · exact varPrimes_nodup _ _
  · ext p
    rw [List.mem_toFinset]
    show p ∈ (varPrimes (Nlim C) C) ↔ p ∈ Finset.univ.image (Dof C hC φ hwf).π
    rw [mem_varPrimes (Nlim C) C (nth_le_Nlim _) p, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, Finset.mem_univ _, (Dof_π hC hwf ⟨i, hi⟩).symm⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨i.val, i.2, (Dof_π hC hwf i).symm⟩
  · intro t
    exact Ysl_mem hC hwf t

theorem redC_toFinset (C : ℕ) (hC : 8 ≤ C) (φ : Form) (hwf : WF C φ) :
    (redV C φ).toFinset =
      ((Aof C hC φ hwf).toGk (Jstar (Aof C hC φ hwf)) (Jstar_off (Aof C hC φ hwf))).V := by
  ext v
  rw [List.mem_toFinset]
  unfold redV
  rw [dedupL_mem]
  exact famV_gen C hC φ hwf v

end Speeds

/-! ## 3. Satisfiability of the list formula -/

/-- The list formula is satisfiable: some assignment of the variables makes a literal of every
clause true. -/
def SatL (φ : Form) : Prop := ∃ f : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, f l.1 = l.2

theorem satL_iff {C : ℕ} {φ : Form} (hwf : WF C φ) : Sat (formSet C φ) ↔ SatL φ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun n => if h : n < C then f ⟨n, h⟩ else false, fun cl hcl => ?_⟩
    obtain ⟨_, _, _, hlt⟩ := hwf.2 cl hcl
    obtain ⟨l, hl, hfl⟩ := hf (clauseOf C cl) (mem_formSet.2 ⟨cl, hcl, rfl⟩)
    refine ⟨(l.1.val, l.2), (mem_clauseOf C cl l).1 hl, ?_⟩
    show (if h : l.1.val < C then f ⟨l.1.val, h⟩ else false) = l.2
    rw [dif_pos l.1.2]
    exact hfl
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f i.val, fun Cl hCl => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    obtain ⟨_, _, _, hlt⟩ := hwf.2 cl hcl
    obtain ⟨l, hl, hfl⟩ := hf cl hcl
    exact ⟨(⟨l.1, hlt l hl⟩, l.2), (mem_clauseOf C cl _).2 hl, hfl⟩

/-! ## 4. The promise statement and the size bound -/

section Card

lemma card_toGk_le {C : ℕ} {φ : Form} (hC : 8 ≤ C) (hwf : WF C φ) :
    ((Aof C hC φ hwf).toGk (Jstar (Aof C hC φ hwf)) (Jstar_off (Aof C hC φ hwf))).V.card ≤
      5000 * C ^ 3 * (Nat.size C + 1) ^ 2 := by
  set A := Aof C hC φ hwf with hAdef
  set J := Jstar A with hJdef
  have hJ := Jstar_off A
  have hs := size_C_ge C hC
  set σ := Nat.size C + 1 with hσ
  have hPm : ∀ i : Fin C, (Dof C hC φ hwf).π i ≤ 24 * C * σ :=
    fun i => (pr_le_pr C (le_of_lt i.2)).trans (pr_le_24 C C hC le_rfl)
  have hcard : (A.toGk J hJ).V.card ≤ (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) + (A.h - 1) / 2 + C +
      2 * C * (C * (24 * C * σ) + (formSet C φ).card) := A.card_V_toGk_le J hJ (24 * C * σ) hPm
  have hk : Nat.clog 3 (Bp C) ≤ 2 * C * σ := clog_Bp_le C hC
  have hM : A.M ≤ 256 * C * σ := Mp_le_256 C C hC le_rfl
  have hh : A.h ≤ 6144 * C ^ 3 * σ := hp_le_6144 C C hC le_rfl
  have hm := wf_hm hwf
  have hσ5 : 5 ≤ σ := by omega
  have hC1 : 1 ≤ C * σ := Nat.mul_pos (by omega) (by omega)
  set E := C ^ 3 * σ with hE
  have hCE : C ≤ E := by
    have : C ≤ C ^ 3 := Nat.le_self_pow (by norm_num) C
    nlinarith
  have hC2 : C ^ 2 ≤ E := by
    have : C ^ 2 ≤ C ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hk3 : Nat.clog 3 (Bp C) + 1 ≤ 3 * C * σ := by
    have : 2 * C * σ + C * σ = 3 * C * σ := by ring
    omega
  have hT1 : (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) ≤ 1536 * (E * σ) := by
    calc (Nat.clog 3 (Bp C) + 1) * (2 * C * A.M) ≤ (3 * C * σ) * (2 * C * (256 * C * σ)) :=
          Nat.mul_le_mul hk3 (Nat.mul_le_mul_left _ hM)
      _ = 1536 * (E * σ) := by rw [hE]; ring
  have hT2 : (A.h - 1) / 2 ≤ 3072 * E := by
    have : A.h ≤ 6144 * E := by rw [hE]; calc A.h ≤ 6144 * C ^ 3 * σ := hh
        _ = 6144 * (C ^ 3 * σ) := by ring
    omega
  have hT4 : 2 * C * (C * (24 * C * σ) + (formSet C φ).card) ≤ 50 * E := by
    have h2 : 2 * C * (C * (24 * C * σ) + (formSet C φ).card) ≤ 2 * C * (C * (24 * C * σ) + C) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * C * (C * (24 * C * σ) + C) = 48 * E + 2 * C ^ 2 := by rw [hE]; ring
    omega
  have hEσ : E ≤ E * σ := Nat.le_mul_of_pos_right _ (by omega)
  have hfin : 5000 * C ^ 3 * σ ^ 2 = 5000 * (E * σ) := by rw [hE]; ring
  have hsum : (A.toGk J hJ).V.card ≤ 1536 * (E * σ) + 3072 * E + C + 50 * E :=
    hcard.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) le_rfl) hT4)
  rw [hfin]
  exact hsum.trans (by omega)

/-- **Z4 content** (as a function of `C` and `φ`). -/
theorem redC_correct (C : ℕ) (hC : 8 ≤ C) (φ : Form) (hwf : WF C φ) :
    (SatL φ → GSys.YesInst (redV C φ).toFinset (Mc C)) ∧
    (¬ SatL φ → GSys.NoInst (redV C φ).toFinset (Mc C) C) ∧
    (redV C φ).Nodup ∧
    (redV C φ).toFinset.card ≤ 5000 * C ^ 3 * (Nat.size C + 1) ^ 2 ∧
    8 ≤ C := by
  have hJ := Jstar_off (Aof C hC φ hwf)
  have hfin := redC_toFinset C hC φ hwf
  have hM : Mc C = (Aof C hC φ hwf).M := (Aof_M hC hwf).symm
  have hsat := satL_iff hwf
  have hD := (Dof C hC φ hwf).sat_iff_solves
  refine ⟨fun hs => ?_, fun hns => ?_, dedupL_nodup _, ?_, hC⟩
  · rw [hfin, hM]
    have hS : Sat (Dof C hC φ hwf).Φ := hsat.2 hs
    obtain ⟨x, hx⟩ := hD.1 hS
    exact ((Aof C hC φ hwf).toGk (Jstar (Aof C hC φ hwf)) hJ).promise_offset.1
      ⟨x, ((Aof C hC φ hwf).toGk_solves _ hJ x).2 hx, (Aof C hC φ hwf).toGk_adm _ hJ x hx⟩
  · rw [hfin, hM]
    apply ((Aof C hC φ hwf).toGk (Jstar (Aof C hC φ hwf)) hJ).promise_offset.2
    rintro ⟨x, hx⟩
    exact hns (hsat.1 (hD.2 ⟨x, ((Aof C hC φ hwf).toGk_solves _ hJ x).1 hx⟩))
  · rw [hfin]
    exact card_toGk_le hC hwf

theorem red3_correct (a : List Unit × Form) (hwf : WF (aC a) a.2) :
    (SatL a.2 → GSys.YesInst (red3 a).1.toFinset (red3 a).2.1) ∧
    (¬ SatL a.2 → GSys.NoInst (red3 a).1.toFinset (red3 a).2.1 (red3 a).2.2) ∧
    (red3 a).1.Nodup ∧
    (red3 a).1.toFinset.card ≤ 5000 * (red3 a).2.2 ^ 3 * (Nat.size (red3 a).2.2 + 1) ^ 2 ∧
    8 ≤ (red3 a).2.2 := by
  rw [red3_eq, redC_fst, redC_snd1, redC_snd2]
  exact redC_correct (aC a) (aC_ge a) a.2 hwf

end Card

/-! ## 5. The complexity-level statement -/

/-- **A promise reduction with an instance-dependent threshold.**  `Dom` is the domain of the source
problem and `A` its yes set.  The map `f` is `PTime` and sends `a ∈ Dom` to a triple `(V, M, C)`
(a list of distinct speeds, a denominator `M` and a factor `C ≥ 8`) such that
a yes instance gives `ML(V) = 1/M` (`GSys.YesInst`), a no instance gives `ML(V) < 1/(C M)`
(`GSys.NoInst`), and `|V| ≤ 5000 C^3 (size C + 1)^2`.  (The classical `GapRed` of `CxRed` has fixed
yes and no sets; here the threshold is read from the output.) -/
def LonelyGapRed {α : Type} [Enc α] (Dom : α → Prop) (A : α → Prop) : Prop :=
  ∃ f : α → List ℕ × ℕ × ℕ, PTime f ∧ ∀ a, Dom a →
    (A a → GSys.YesInst (f a).1.toFinset (f a).2.1) ∧
    (¬ A a → GSys.NoInst (f a).1.toFinset (f a).2.1 (f a).2.2) ∧
    (f a).1.Nodup ∧
    (f a).1.toFinset.card ≤ 5000 * (f a).2.2 ^ 3 * (Nat.size (f a).2.2 + 1) ^ 2 ∧
    8 ≤ (f a).2.2

/-- **Z4: the exponent-1/3 gap reduction is a `PTime` map** (in the stand-in algebra; soundness on
Turing machines not formalised).  From a 3-CNF formula `φ` (a list of clauses of at most three
literals on distinct variables below `C`, at most `C` clauses) and the unary padding string `u`
with `C = |u| + 8`, it computes `(V, M, C)` with `φ` satisfiable ⇒ `ML(V) = 1/M`, `φ`
unsatisfiable ⇒ `ML(V) < 1/(C M)`, and `|V| ≤ 5000 C^3 (size C + 1)^2`; the speeds have
`O(C log C)` bits (`CxGap.gap_bits`), and `red3_psize` bounds the output size. -/
theorem gap3_red : LonelyGapRed (fun a : List Unit × Form => WF (aC a) a.2)
    (fun a : List Unit × Form => SatL a.2) :=
  ⟨red3, ptime_red3, fun a hwf => red3_correct a hwf⟩


/-! ## 6. Complements: the domain is not vacuous, and the size bound as a power of `C` -/

/-- Enlarging `C` keeps a formula in the domain. -/
lemma wf_of_le {n C : ℕ} {φ : Form} (hnC : n ≤ C) (h : WF n φ) : WF C φ :=
  ⟨h.1.trans hnC, fun cl hcl =>
    ⟨(h.2 cl hcl).1, (h.2 cl hcl).2.1, (h.2 cl hcl).2.2.1,
      fun l hl => ((h.2 cl hcl).2.2.2 l hl).trans_le hnC⟩⟩

/-- Every formula whose clauses are non-empty, of at most three literals on distinct variables, with
`n` variables and `n` clauses, is in the domain for every padding string of length `≥ n - 8`. -/
lemma wf_pad (u : List Unit) (φ : Form) (n : ℕ) (hn : n ≤ u.length + 8) (h : WF n φ) :
    WF (aC (u, φ)) φ := wf_of_le hn h

lemma two_pow_dom (s : ℕ) (hs : 24 ≤ s) : 5000 * (s + 1) ^ 2 ≤ 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h1 : 2 ^ (s + 1 - 1) = 2 * 2 ^ (s - 1) := by
      rw [show s + 1 - 1 = (s - 1) + 1 by omega, pow_succ]; ring
    rw [h1]
    nlinarith

/-- For `C ≥ 2^23` the polylogarithmic factor is absorbed: `5000 (size C + 1)^2 ≤ C`. -/
lemma polylog_le (C : ℕ) (hC : 2 ^ 23 ≤ C) : 5000 * (Nat.size C + 1) ^ 2 ≤ C := by
  have h1 : 24 ≤ Nat.size C := by
    by_contra h
    have : Nat.size C ≤ 23 := by omega
    have := Nat.size_le.1 this
    omega
  have h2 : 2 ^ (Nat.size C - 1) ≤ C := (Nat.lt_size).1 (by omega)
  exact (two_pow_dom _ h1).trans h2

/-- For `C ≥ 2^23`: `|V| ≤ C^4`, i.e. `C ≥ |V|^(1/4)` (the exponent `1/3` up to the factor `5000 σ^2`
of `red3_correct`). -/
theorem card_le_C4 (a : List Unit × Form) (hwf : WF (aC a) a.2) (h : 2 ^ 23 ≤ aC a) :
    (red3 a).1.toFinset.card ≤ (red3 a).2.2 ^ 4 := by
  have h1 := (red3_correct a hwf).2.2.2.1
  have h2 : (red3 a).2.2 = aC a := rfl
  rw [h2] at h1 ⊢
  have h3 := polylog_le (aC a) h
  calc _ ≤ 5000 * aC a ^ 3 * (Nat.size (aC a) + 1) ^ 2 := h1
    _ = aC a ^ 3 * (5000 * (Nat.size (aC a) + 1) ^ 2) := by ring
    _ ≤ aC a ^ 3 * aC a := Nat.mul_le_mul_left _ h3
    _ = aC a ^ 4 := by ring

#print axioms Ysl_mem
#print axioms famV_gen
#print axioms redC_correct
#print axioms red3_correct
#print axioms gap3_red
#print axioms card_le_C4
#print axioms wf_pad

end LonelyCxGap
