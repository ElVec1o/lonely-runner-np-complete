/-
# Karp track K2: completeness of the tableau instance, part 1 (the assignment `fAss` read off the real run, generic constraint families); part of the proof of `lonely_np_complete` (NPComplete.lean)

Part 1 of the proof of `ClCompleteStmt` (`CLInst.lean`): the assignment `fAss` read off the real run `cf c0 t = stepT^[t] c0`
(cell variables = codes of cells, view variables = codes of views, everything else 0) and the proof that it satisfies the
families F1, F2, F6, F7, F8, F9, F10 (generic in the initial configuration `c0`, under the hypotheses bundled in `RunOK`).
Part 2 (`CLComplete2.lean`): the families F3, F4, F5 for the initial configuration on `P :: L ++ bits w ++ [N]`, and the theorem.
-/
import LRSpectrumFull.CLSound2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

section Complete

variable {A : TM2ComputableAux Sym Sym} [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ] {C : Codes A}

/-- The run `stepT^[t] c0`. -/
def cf (c0 : A.tm.Cfg) (t : ℕ) : A.tm.Cfg := (stepT A.tm.m)^[t] c0

theorem cf_succ (c0 : A.tm.Cfg) (t : ℕ) : cf c0 (t + 1) = stepT A.tm.m (cf c0 t) :=
  Function.iterate_succ_apply' _ _ _

/-- Left inverse of `kidx` (classical). -/
noncomputable def kinv (C : Codes A) (kk : ℕ) : A.tm.K :=
  haveI : Nonempty A.tm.K := ⟨A.tm.k₀⟩
  Function.invFun C.kidx kk

theorem kinv_kidx (hC : C.Good) (k : A.tm.K) : kinv C (C.kidx k) = k := by
  haveI : Nonempty A.tm.K := ⟨A.tm.k₀⟩
  exact Function.leftInverse_invFun hC.kidx_inj k

/-- THE ASSIGNMENT read off the run: variables `3 * pair t (pair kk i)` are cells, `3t+1` views, the rest 0. -/
noncomputable def fAss (C : Codes A) (c0 : A.tm.Cfg) (n : ℕ) : ℕ :=
  if n % 3 = 0 then
    C.ccode (kinv C (Nat.unpair (Nat.unpair (n / 3)).2).1)
      (cell (cf c0 (Nat.unpair (n / 3)).1).stk (kinv C (Nat.unpair (Nat.unpair (n / 3)).2).1)
        (Nat.unpair (Nat.unpair (n / 3)).2).2)
  else if n % 3 = 1 then C.ucode (view (dA A) (cf c0 (n / 3))) else 0

theorem fAss_cvar (hC : C.Good) (c0 : A.tm.Cfg) (t : ℕ) (k : A.tm.K) (i : ℕ) :
    fAss C c0 (cvar t (C.kidx k) i) = C.ccode k (cell (cf c0 t).stk k i) := by
  have h1 : cvar t (C.kidx k) i % 3 = 0 := by unfold cvar; omega
  have h2 : cvar t (C.kidx k) i / 3 = Nat.pair t (Nat.pair (C.kidx k) i) := by unfold cvar; omega
  have e1 : Nat.unpair (cvar t (C.kidx k) i / 3) = (t, Nat.pair (C.kidx k) i) := by rw [h2, Nat.unpair_pair]
  have e2 : Nat.unpair (Nat.pair (C.kidx k) i) = (C.kidx k, i) := Nat.unpair_pair _ _
  have hk : kinv C (Nat.unpair (Nat.unpair (cvar t (C.kidx k) i / 3)).2).1 = k := by
    simp only [e1, e2, kinv_kidx hC]
  have hi : (Nat.unpair (Nat.unpair (cvar t (C.kidx k) i / 3)).2).2 = i := by simp only [e1, e2]
  have ht : (Nat.unpair (cvar t (C.kidx k) i / 3)).1 = t := by simp only [e1]
  unfold fAss
  rw [if_pos h1, hk, hi, ht]

theorem fAss_uvar (c0 : A.tm.Cfg) (t : ℕ) : fAss C c0 (uvar t) = C.ucode (view (dA A) (cf c0 t)) := by
  have h1 : uvar t % 3 = 1 := by unfold uvar; omega
  have h2 : uvar t / 3 = t := by unfold uvar; omega
  unfold fAss
  rw [if_neg (by omega), if_pos h1, h2]

theorem fAss_zvar (c0 : A.tm.Cfg) : fAss C c0 zvar = 0 := by
  unfold fAss zvar
  simp

theorem cf_height {c0 : A.tm.Cfg} {h0 : ℕ} (hh0 : ∀ k, (c0.stk k).length ≤ h0) (t : ℕ) (k : A.tm.K) :
    ((cf c0 t).stk k).length ≤ h0 + t * dA A := by
  induction t generalizing k with
  | zero => simpa [cf] using hh0 k
  | succ t ih =>
    rw [cf_succ]
    have := height_step_depthOf A.tm.m (cf c0 t) k
    have := ih k
    have h3 : dA A = depthOf A.tm.m := rfl
    rw [Nat.succ_mul]; omega

/-- The hypotheses under which the run's assignment satisfies the generic families. -/
structure RunOK (C : Codes A) (ac : List ℕ) (B m : ℕ) (c0 : A.tm.Cfg) : Prop where
  good : C.Good
  hh0 : ∀ k, (c0.stk k).length ≤ ac.length + B + 2
  l0 : c0.l = some A.tm.main
  v0 : c0.var = A.tm.initialState
  fin : cf c0 m = haltList A.tm [A.outputAlphabet.invFun .b1, A.outputAlphabet.invFun .N]

variable {ac : List ℕ} {B m : ℕ} {c0 : A.tm.Cfg}

theorem RunOK.cref (R : RunOK C ac B m c0) {t : ℕ} (ht : t ≤ m) (k : A.tm.K) (j : ℕ) :
    fAss C c0 (cref (hgt A ac.length B m) t (C.kidx k) j) = C.ccode k (cell (cf c0 t).stk k j) := by
  by_cases hj : j < hgt A ac.length B m
  · rw [_root_.LonelyCx.cref, if_pos hj]; exact fAss_cvar R.good c0 t k j
  · rw [_root_.LonelyCx.cref, if_neg hj, fAss_zvar]
    have h1 := cf_height R.hh0 t k
    have h2 : t * dA A ≤ m * dA A := Nat.mul_le_mul_right _ ht
    have h3 : ac.length + B + 2 + m * dA A ≤ hgt A ac.length B m := by unfold hgt; exact le_rfl
    rw [cell, List.getElem?_eq_none (by omega), R.good.ccode_none]

/-! ## F1, F2 -/

theorem RunOK.famZ (_ : RunOK C ac B m c0) : ∀ c ∈ C.famZ, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  simp only [Codes.famZ, List.mem_singleton] at hc
  subst hc
  simp [fAss_zvar]

theorem RunOK.famInitView (R : RunOK C ac B m c0) : ∀ c ∈ C.famInitView, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  simp only [Codes.famInitView, List.mem_singleton] at hc
  subst hc
  simp only [List.map_cons, List.map_nil, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨view (dA A) c0, ⟨R.good.views_all _, R.l0, R.v0⟩, ?_⟩
  rw [fAss_uvar]; rfl

/-! ## F6, F7, F8 -/

theorem RunOK.famView (R : RunOK C ac B m c0) :
    ∀ c ∈ C.famView (hgt A ac.length B m) m, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  simp only [Codes.famView, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨t, ht, k, _, i, hi, rfl⟩ := hc
  simp only [Codes.viewTab, List.map_cons, List.map_nil, List.mem_map]
  refine ⟨view (dA A) (cf c0 t), R.good.views_all _, ?_⟩
  rw [fAss_uvar, R.cref (by omega), view_cell _ _ _ _ hi]

theorem RunOK.famCtl (R : RunOK C ac B m c0) : ∀ c ∈ C.famCtl m, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  simp only [Codes.famCtl, List.mem_map, List.mem_range] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  simp only [Codes.ctlTab, List.map_cons, List.map_nil, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨view (dA A) (cf c0 t), R.good.views_all _, view (dA A) (cf c0 (t + 1)),
    ⟨R.good.views_all _, ?_, ?_⟩, ?_⟩
  · rw [cf_succ]; exact (stepT_l _ _ (depth_le_depthOf A.tm.m) _)
  · rw [cf_succ]; exact (stepT_var _ _ (depth_le_depthOf A.tm.m) _)
  · rw [fAss_uvar, fAss_uvar]

theorem RunOK.famStep (R : RunOK C ac B m c0) :
    ∀ c ∈ C.famStep (hgt A ac.length B m) m, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  simp only [Codes.famStep, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨k, _, t, ht, i', hi, rfl⟩ := hc
  simp only [Codes.tabs_getD, Codes.stepTab, List.mem_flatMap, List.mem_map, mem_listsOfLen]
  set xs : List (Option (A.tm.Γ k)) :=
    (List.range (2 * dA A + 1)).map fun q => cell (cf c0 t).stk k (i' - dA A + q) with hxs
  refine ⟨view (dA A) (cf c0 t), R.good.views_all _, xs, ⟨by simp [hxs], fun x _ => R.good.opts_all k x⟩, ?_⟩
  have hnew : fAss C c0 (cvar (t + 1) (C.kidx k) i') = C.ccode k (stepVal A.tm.m (view (dA A) (cf c0 t)) k
      (min i' (2 * dA A)) xs) := by
    rw [fAss_cvar R.good, cf_succ, hxs,
      stepVal_window A.tm.m _ (cf c0 t).stk k i' (nlen_le _ _ (depth_le_depthOf A.tm.m) k),
      cell_step_depthOf]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.cons_append, List.cons.injEq]
  refine ⟨(fAss_uvar _ _).symm, ?_⟩
  rw [← hnew]
  congr 1
  rw [hxs, List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp, hxs]
  exact (R.cref (by omega) k _).symm

/-! ## F9, F10 -/

theorem RunOK.famFinal (R : RunOK C ac B m c0) :
    ∀ c ∈ C.famFinal (hgt A ac.length B m) m, c.1.map (fAss C c0) ∈ c.2 := by
  intro c hc
  have hC := R.good
  simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap] at hc
  have hfin := R.fin
  rcases hc with rfl | ⟨k, _, hk⟩
  · simp only [List.map_cons, List.map_nil, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨view (dA A) (cf c0 m), ⟨hC.views_all _, ?_, ?_⟩, ?_⟩
    · rw [hfin]; rfl
    · rw [hfin]; rfl
    · rw [fAss_uvar]
  · by_cases hk1 : k = A.tm.k₁
    · subst hk1
      simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rw [R.cref le_rfl, hfin, cell, haltList_k1]; rfl
      · simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rw [R.cref le_rfl, hfin, cell, haltList_k1]; rfl
      · simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rw [R.cref le_rfl, hfin, cell, haltList_k1]
        simp [hC.ccode_none]
    · simp only [if_neg hk1, List.mem_singleton] at hk
      subst hk
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rw [R.cref le_rfl, hfin, cell, haltList_ne _ _ hk1]
      simp [hC.ccode_none]

end Complete

end LonelyCx

#print axioms LonelyCx.RunOK.famStep
#print axioms LonelyCx.RunOK.famFinal
