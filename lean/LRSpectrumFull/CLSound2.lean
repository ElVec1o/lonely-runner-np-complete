/-
# Karp track K2: soundness of the tableau instance, part 2 (initial and final configuration, theorem `clSound`); part of the proof of `lonely_np_complete` (NPComplete.lean)

Part 2 of the proof of `ClSoundStmt` (`CLInst.lean`): the time-0 layer of a satisfying assignment is the initial configuration of
the machine on `(a, w)` for the witness `w` decoded from the witness region (`init_inv`); the time-`m` layer is the halting
configuration with output `[b1, N]` (`final_cfg`); `clSound` closes the proof using `outputsFun` of the machine.
-/
import LRSpectrumFull.CLSound

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

section Sound2

variable {A : TM2ComputableAux Sym Sym} [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ] {C : Codes A}

/-! ## 1. Input symbol codes -/

theorem inC_inj (hC : C.Good) {s s' : Sym} (h : C.inC (symCode s) = C.inC (symCode s')) : s = s' := by
  rw [C.inC_symCode, C.inC_symCode] at h
  have := hC.ccode_inj _ h
  simpa using this

theorem inC_ne_zero (hC : C.Good) (s : Sym) : C.inC (symCode s) ≠ 0 := by
  rw [C.inC_symCode]
  intro h
  have := hC.ccode_inj A.tm.k₀ (h.trans (hC.ccode_none _).symm)
  simp at this

theorem inC_facts (hC : C.Good) : C.inC 2 ≠ C.inC 3 ∧ C.inC 2 ≠ C.inC 1 ∧ C.inC 3 ≠ C.inC 1 ∧
    C.inC 2 ≠ 0 ∧ C.inC 3 ≠ 0 ∧ C.inC 1 ≠ 0 :=
  ⟨fun h => (nomatch (inC_inj hC (s := .b0) (s' := .b1) h)), fun h => (nomatch (inC_inj hC (s := .b0) (s' := .N) h)),
    fun h => (nomatch (inC_inj hC (s := .b1) (s' := .N) h)), inC_ne_zero hC .b0, inC_ne_zero hC .b1,
    inC_ne_zero hC .N⟩

/-- The code of cell `i` of a list on the input stack. -/
theorem ccode_inputCell (hC : C.Good) (Ys : List Sym) (i : ℕ) :
    C.ccode A.tm.k₀ ((Ys.map A.inputAlphabet.invFun)[i]?) = ((Ys.map symCode).map C.inC).getD i 0 := by
  by_cases h : i < Ys.length
  · have h1 : (Ys.map A.inputAlphabet.invFun)[i]? = some (A.inputAlphabet.invFun Ys[i]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem h]; rfl
    have h2 : ((Ys.map symCode).map C.inC).getD i 0 = C.inC (symCode Ys[i]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
    rw [h1, h2, C.inC_symCode]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), hC.ccode_none, List.getD_eq_default _ _ (by simpa using h)]

theorem initList_k0 (tm : FinTM2) (l : List (tm.Γ tm.k₀)) : (initList tm l).stk tm.k₀ = l := by
  simp [initList]

theorem initList_ne (tm : FinTM2) (l : List (tm.Γ tm.k₀)) {k : tm.K} (hk : k ≠ tm.k₀) :
    (initList tm l).stk k = [] := by
  simp [initList, hk]

theorem haltList_k1 (tm : FinTM2) (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by
  simp [haltList]

theorem haltList_ne (tm : FinTM2) (l : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm l).stk k = [] := by
  simp [haltList, hk]

/-! ## 2. The time-0 layer -/

/-- THE WITNESS REGION AND THE INITIAL CONFIGURATION: a satisfying assignment has a witness `w` (at most `B` bits) such that
its time-0 layer is the coded initial configuration on `P :: L ++ bits w ++ [N]`, where `ac = L.map symCode`. -/
theorem init_inv (hC : C.Good) {L : List Sym} {ac : List ℕ} (hac : ac = L.map symCode) {B m : ℕ} {f : ℕ → ℕ}
    (hf : Sat C ac B m f) :
    ∃ w : ℕ, Nat.size w ≤ B ∧ Inv C (hgt A ac.length B m) (ac.length + B + 2) f 0
      (initList A.tm ((Sym.P :: (L ++ (w.bits.map bitSym ++ [Sym.N]))).map A.inputAlphabet.invFun)) := by
  have hlen : ac.length = L.length := by simp [hac]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inC_facts hC
  obtain ⟨w, hw, hdec⟩ := witRegion_decode n1 n2 n3 n4 n5 n6 B
    (fun j => f (cvar 0 (C.kidx A.tm.k₀) (ac.length + 1 + j))) (sat_wit0 hf)
    (fun j hj => by
      have e : ac.length + 1 + (j + 1) = ac.length + 2 + j := by omega
      have := sat_witPair hf hj
      rw [← e] at this
      exact this) (sat_witLast hf)
  refine ⟨w, by simpa using hw, ?_⟩
  have hbl : w.bits.length ≤ B := by rw [Nat.size_eq_bits_len]; exact hw
  have hR : ((w.bits.map bitSym).map symCode).map C.inC = w.bits.map fun b => if b then C.inC 3 else C.inC 2 := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  set R' : List ℕ := (w.bits.map fun b => if b then C.inC 3 else C.inC 2) ++ [C.inC 1] with hR'
  set G : List ℕ := C.inC 0 :: (ac.map C.inC ++ R') with hG
  have hGlen : G.length ≤ ac.length + B + 2 := by simp [hG, hR']; omega
  have hX : ((Sym.P :: (L ++ (w.bits.map bitSym ++ [Sym.N]))).map symCode).map C.inC = G := by
    rw [hG, hR', ← hR, hac]
    simp [symCode, List.map_map]
  have hGeq : ∀ i, C.ccode A.tm.k₀ (((Sym.P :: (L ++ (w.bits.map bitSym ++ [Sym.N]))).map
      A.inputAlphabet.invFun)[i]?) = G.getD i 0 := fun i => by rw [ccode_inputCell hC, hX]
  have hGR : ∀ q, G.getD (ac.length + 1 + q) 0 = R'.getD q 0 := fun q => by
    rw [hG, show ac.length + 1 + q = (ac.length + q) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left]
  have hmain : ∀ j, f (cref (hgt A ac.length B m) 0 (C.kidx A.tm.k₀) j) = G.getD j 0 := by
    intro j
    by_cases hj : j < hgt A ac.length B m
    · rw [cref, if_pos hj]
      rcases Nat.lt_or_ge j (ac.length + 1) with h1 | h1
      · rcases j with _ | i
        · simpa [hG] using sat_input0 hf
        · have hi : i < ac.length := by omega
          rw [sat_inputI hf hi]
          simp [hG, List.getD_eq_getElem?_getD, hi, List.getElem?_append_left]
      · obtain ⟨q, rfl⟩ : ∃ q, j = ac.length + 1 + q := ⟨j - (ac.length + 1), by omega⟩
        by_cases hq : q ≤ B
        · have := hdec q hq
          simp only at this
          rw [this]
          rw [hGR]
        · rw [sat_blank hC hf _ hj (Or.inr (by omega))]
          exact (List.getD_eq_default _ _ (by omega)).symm
    · rw [cref, if_neg hj, sat_Z hf]
      exact (List.getD_eq_default _ _ (by simp only [hgt] at hj; omega)).symm
  have hcells : ∀ k j, f (cref (hgt A ac.length B m) 0 (C.kidx k) j) =
      C.ccode k (cell (initList A.tm ((Sym.P :: (L ++ (w.bits.map bitSym ++ [Sym.N]))).map
        A.inputAlphabet.invFun)).stk k j) := by
    intro k j
    by_cases hk : k = A.tm.k₀
    · subst hk
      rw [cell, initList_k0, hGeq, hmain]
    · rw [cell, initList_ne _ _ hk, List.getElem?_nil, hC.ccode_none]
      by_cases hj : j < hgt A ac.length B m
      · rw [cref, if_pos hj]; exact sat_blank hC hf k hj (Or.inl hk)
      · rw [cref, if_neg hj]; exact sat_Z hf
  refine ⟨hcells, ?_, ?_⟩
  · obtain ⟨u, h1, h2, h3⟩ := sat_initView hf
    exact pin_view hC hf (Nat.zero_le _) hcells h3 h1 h2
  · intro k
    simp only [Nat.zero_mul, Nat.add_zero]
    by_cases hk : k = A.tm.k₀
    · subst hk
      rw [initList_k0]
      simp
      omega
    · rw [initList_ne _ _ hk]; simp

/-! ## 3. The final layer -/

theorem list_of_cells {α : Type} (l : List α) {a b : α} (h0 : l[0]? = some a) (h1 : l[1]? = some b)
    (h2 : l[2]? = none) : l = [a, b] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp_all

/-- At time `m` the assignment codes the halting configuration with output `[b1, N]`. -/
theorem final_cfg (hC : C.Good) {ac : List ℕ} {B m : ℕ} {f : ℕ → ℕ} (hf : Sat C ac B m f) {h0 : ℕ} {c : A.tm.Cfg}
    (hI : Inv C (hgt A ac.length B m) h0 f m c) :
    c = haltList A.tm [A.outputAlphabet.invFun .b1, A.outputAlphabet.invFun .N] := by
  obtain ⟨u, hl, hv, hu⟩ := sat_finalView hf
  have hu' : u = view (dA A) c := hC.ucode_inj (hu.trans hI.hv)
  subst hu'
  obtain ⟨o0, o1, o2⟩ := sat_finalOut hC hf
  have c0 : cell c.stk A.tm.k₁ 0 = some (A.outputAlphabet.symm .b1) := by
    have := hC.ccode_inj A.tm.k₁ ((hI.hc A.tm.k₁ 0).symm.trans o0)
    exact this
  have c1 : cell c.stk A.tm.k₁ 1 = some (A.outputAlphabet.symm .N) := by
    exact hC.ccode_inj A.tm.k₁ ((hI.hc A.tm.k₁ 1).symm.trans o1)
  have c2 : cell c.stk A.tm.k₁ 2 = none := by
    exact hC.ccode_inj A.tm.k₁ ((hI.hc A.tm.k₁ 2).symm.trans (o2.trans (hC.ccode_none _).symm))
  have hs : c.stk = (haltList A.tm [A.outputAlphabet.invFun .b1, A.outputAlphabet.invFun .N]).stk := by
    funext k
    by_cases hk : k = A.tm.k₁
    · subst hk
      rw [haltList_k1]
      exact list_of_cells _ c0 c1 c2
    · rw [haltList_ne _ _ hk]
      have := hC.ccode_inj k ((hI.hc k 0).symm.trans ((sat_finalOther hC hf hk).trans (hC.ccode_none _).symm))
      cases hst : c.stk k with
      | nil => rfl
      | cons x l => simp [cell, hst] at this
  obtain ⟨cl, cv, cs⟩ := c
  have hl' : cl = none := hl
  have hv' : cv = A.tm.initialState := hv
  simp only at hs
  subst hl' hv' hs
  rfl

end Sound2

/-! ## 4. The theorem -/

section Main

variable {α : Type} [Enc α] {R : α × ℕ → Bool}
  (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R)
  [DecidableEq T.toTM2ComputableAux.tm.Λ] [DecidableEq T.toTM2ComputableAux.tm.σ]

/-- SOUNDNESS OF THE TABLEAU INSTANCE: a satisfiable `tabInst` gives a witness of at most `B` bits accepted by `R`. -/
theorem clSound (C : Codes T.toTM2ComputableAux) (a : α) (B m : ℕ) : ClSoundStmt T C a B m := by
  intro hC hmem
  obtain ⟨f, hf⟩ := hmem
  obtain ⟨w, hw, hI⟩ := init_inv hC (L := ser (enc a)) (ac := serCodes a) rfl (B := B) (m := m) hf
  refine ⟨w, hw, ?_⟩
  have hXs : ser (enc (a, w)) = Sym.P :: (ser (enc a) ++ (w.bits.map bitSym ++ [Sym.N])) := rfl
  rw [← hXs] at hI
  have hIm := iter_inv hC hf (by unfold hgt; exact le_rfl) hI m le_rfl
  have hfin := final_cfg hC hf hIm
  have hrun := T.outputsFun (a, w)
  have hh : (haltList T.tm (List.map T.outputAlphabet.invFun (ser (enc (R (a, w)))))).l = none := rfl
  have key := stepT_iter_halt (M := T.tm.m) hh hrun
    (max m (T.time.eval (ser (enc (a, w))).length)) (le_max_right _ _)
  have h2 : (stepT T.tm.m)^[max m (T.time.eval (ser (enc (a, w))).length)]
      (initList T.tm (List.map T.inputAlphabet.invFun (ser (enc (a, w))))) =
      haltList T.tm [T.outputAlphabet.invFun .b1, T.outputAlphabet.invFun .N] := by
    obtain ⟨k, hk⟩ : ∃ k, max m (T.time.eval (ser (enc (a, w))).length) = k + m :=
      ⟨max m (T.time.eval (ser (enc (a, w))).length) - m, by omega⟩
    rw [hk, Function.iterate_add_apply, hfin]
    exact Function.iterate_fixed (stepT_halt _ _ rfl) k
  have hXY := congrArg (fun c => c.stk T.tm.k₁) (h2.symm.trans key)
  simp only [haltList_k1] at hXY
  cases hR : R (a, w)
  · rw [hR] at hXY
    simp [ser] at hXY
  · rfl

end Main

end LonelyCx

#print axioms LonelyCx.init_inv
#print axioms LonelyCx.final_cfg
#print axioms LonelyCx.clSound
