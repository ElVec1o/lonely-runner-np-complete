/-
# Karp track K2: completeness of the tableau instance, part 2 (families F3, F4, F5, assembly, theorem `clComplete`); part of the proof of `lonely_np_complete` (NPComplete.lean)

Part 2 of the proof of `ClCompleteStmt` (`CLInst.lean`): the families F3, F4, F5 (input block, witness region `bits* N blank*`,
blank rest) for the initial configuration on `P :: L ++ bits w ++ [N]` (the last bit of `w.bits` is `true`), the assembly of
all families, and the theorem `clComplete`.  Part 1 (`CLComplete.lean`): the assignment `fAss` and the generic families.
-/
import LRSpectrumFull.CLComplete

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

/-- The last bit of a numeral is `true`. -/
theorem lastbit (w : ℕ) : ∀ b, w.bits.getLast? = some b → b = true := by
  induction w using Nat.binaryRec with
  | zero => intro b h; simp at h
  | bit c w ih =>
    intro b h
    by_cases hn : w = 0 → c = true
    · rw [Nat.bits_append_bit w c hn] at h
      cases hw : w.bits.getLast? with
      | none =>
        have h0 : w.bits = [] := List.getLast?_eq_none_iff.1 hw
        have hw0 : w = 0 := by
          have := Nat.size_eq_bits_len w
          rw [h0] at this
          exact Nat.size_eq_zero.1 this.symm
        rw [List.getLast?_cons, hw] at h
        simp at h
        subst h
        exact hn hw0
      | some x =>
        rw [List.getLast?_cons, hw] at h
        simp at h
        subst h
        exact ih x hw
    · push_neg at hn
      obtain ⟨rfl, hc⟩ := hn
      have hc' : c = false := by simpa using hc
      subst hc'
      have h0 : Nat.bit false 0 = 0 := by simp [Nat.bit]
      rw [h0] at h
      simp at h

section Complete2

variable {A : TM2ComputableAux Sym Sym} [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ] {C : Codes A}

/-- The full input word `P :: L ++ bits w ++ [N]`. -/
def X0 (L : List Sym) (w : ℕ) : List Sym := Sym.P :: (L ++ (w.bits.map bitSym ++ [Sym.N]))

/-- The initial configuration. -/
def c0of (A : TM2ComputableAux Sym Sym) (L : List Sym) (w : ℕ) : A.tm.Cfg :=
  initList A.tm ((X0 L w).map A.inputAlphabet.invFun)

/-- Codes of the witness region and of the whole input stack. -/
def Rr (C : Codes A) (w : ℕ) : List ℕ := (w.bits.map fun b => if b then C.inC 3 else C.inC 2) ++ [C.inC 1]
def Gg (C : Codes A) (L : List Sym) (w : ℕ) : List ℕ := C.inC 0 :: ((L.map symCode).map C.inC ++ Rr C w)

theorem Gg_cell (hC : C.Good) (L : List Sym) (w i : ℕ) :
    C.ccode A.tm.k₀ (((X0 L w).map A.inputAlphabet.invFun)[i]?) = (Gg C L w).getD i 0 := by
  have hR : ((w.bits.map bitSym).map symCode).map C.inC = w.bits.map fun b => if b then C.inC 3 else C.inC 2 := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  have hX : ((X0 L w).map symCode).map C.inC = Gg C L w := by
    unfold X0 Gg Rr
    rw [← hR]
    simp [symCode, List.map_map]
  rw [ccode_inputCell hC, hX]

theorem f_k0 (hC : C.Good) (L : List Sym) (w i : ℕ) :
    fAss C (c0of A L w) (cvar 0 (C.kidx A.tm.k₀) i) = (Gg C L w).getD i 0 := by
  rw [fAss_cvar hC]
  have : cf (c0of A L w) 0 = c0of A L w := rfl
  rw [this, c0of, cell, initList_k0, Gg_cell hC]

theorem Gg_R (L : List Sym) (w : ℕ) (C : Codes A) (q : ℕ) :
    (Gg C L w).getD ((L.map symCode).length + 1 + q) 0 = (Rr C w).getD q 0 := by
  rw [Gg, show (L.map symCode).length + 1 + q = ((L.map symCode).length + q) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]

theorem Rr_lt (C : Codes A) (w : ℕ) {j : ℕ} (hj : j < w.bits.length) :
    ∃ b, w.bits[j]? = some b ∧ (Rr C w).getD j 0 = if b then C.inC 3 else C.inC 2 := by
  refine ⟨w.bits[j], List.getElem?_eq_getElem hj, ?_⟩
  simp [Rr, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]

theorem Rr_eq (C : Codes A) (w : ℕ) : (Rr C w).getD w.bits.length 0 = C.inC 1 := by
  simp [Rr, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem Rr_gt (C : Codes A) (w : ℕ) {j : ℕ} (hj : w.bits.length < j) : (Rr C w).getD j 0 = 0 := by
  rw [List.getD_eq_default _ _ (by simp [Rr]; omega)]

theorem Rr_pair (hC : C.Good) (w : ℕ) {j : ℕ} :
    [(Rr C w).getD j 0, (Rr C w).getD (j + 1) 0] ∈ C.pairTab := by
  rcases lt_trichotomy (j + 1) w.bits.length with h | h | h
  · obtain ⟨b1, _, e1⟩ := Rr_lt C w (by omega : j < w.bits.length)
    obtain ⟨b2, _, e2⟩ := Rr_lt C w h
    rw [e1, e2]
    cases b1 <;> cases b2 <;> simp [Codes.pairTab]
  · obtain ⟨b1, hb1, e1⟩ := Rr_lt C w (by omega : j < w.bits.length)
    have e2 : (Rr C w).getD (j + 1) 0 = C.inC 1 := by rw [h]; exact Rr_eq C w
    have hl : w.bits.getLast? = some b1 := by
      rw [List.getLast?_eq_getElem?, show w.bits.length - 1 = j by omega]; exact hb1
    have := lastbit w b1 hl
    subst this
    rw [e1, e2]
    simp [Codes.pairTab]
  · rcases Nat.lt_or_ge w.bits.length j with h' | h'
    · rw [Rr_gt C w h', Rr_gt C w (by omega)]; simp [Codes.pairTab]
    · have : j = w.bits.length := by omega
      subst this
      rw [Rr_eq, Rr_gt C w (by omega)]; simp [Codes.pairTab]

/-! ## F3, F4, F5 for the initial configuration -/

variable {L : List Sym} {w B m : ℕ}

theorem famInput_ok (hC : C.Good) : ∀ c ∈ C.famInput (L.map symCode),
    c.1.map (fAss C (c0of A L w)) ∈ c.2 := by
  intro c hc
  simp only [Codes.famInput, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | ⟨i, hi, rfl⟩
  · simp [f_k0 hC, Gg]
  · simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rw [f_k0 hC]
    have hi' : i < L.length := by simpa using hi
    have e : (L.map symCode).getD i 0 = symCode L[i] := by simp [List.getD_eq_getElem?_getD, hi']
    rw [e]
    simp [Gg, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi']

theorem famWit_ok (hC : C.Good) (hw : Nat.size w ≤ B) : ∀ c ∈ C.famWit (L.map symCode).length B,
    c.1.map (fAss C (c0of A L w)) ∈ c.2 := by
  have hn : w.bits.length ≤ B := by rw [Nat.size_eq_bits_len]; exact hw
  intro c hc
  simp only [Codes.famWit, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_singleton,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | ⟨j, hj, rfl⟩) | rfl
  · simp only [List.map_cons, List.map_nil]
    rw [f_k0 hC, show (L.map symCode).length + 1 = (L.map symCode).length + 1 + 0 by rfl, Gg_R]
    by_cases h0 : w.bits.length = 0
    · have := Rr_eq C w
      rw [h0] at this
      rw [this]; simp
    · obtain ⟨b, _, e⟩ := Rr_lt C w (by omega : 0 < w.bits.length)
      rw [e]; cases b <;> simp
  · simp only [List.map_cons, List.map_nil]
    have e : (L.map symCode).length + 2 + j = (L.map symCode).length + 1 + (j + 1) := by omega
    rw [e, f_k0 hC, f_k0 hC, Gg_R, Gg_R]
    exact Rr_pair hC w
  · simp only [List.map_cons, List.map_nil]
    rw [f_k0 hC, Gg_R]
    rcases Nat.lt_or_ge w.bits.length B with h | h
    · rw [Rr_gt C w h]; simp
    · have : B = w.bits.length := by omega
      subst this; rw [Rr_eq C w]; simp

theorem famBlank_ok (hC : C.Good) (hw : Nat.size w ≤ B) :
    ∀ c ∈ C.famBlank (hgt A (L.map symCode).length B m) (L.map symCode).length B,
      c.1.map (fAss C (c0of A L w)) ∈ c.2 := by
  have hn : w.bits.length ≤ B := by rw [Nat.size_eq_bits_len]; exact hw
  intro c hc
  simp only [Codes.famBlank, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨k, _, i, ⟨hi, hk⟩, rfl⟩ := hc
  simp only [List.map_cons, List.map_nil, List.mem_singleton]
  rw [fAss_cvar hC]
  have : cf (c0of A L w) 0 = c0of A L w := rfl
  rw [this, c0of, cell]
  by_cases hk0 : k = A.tm.k₀
  · subst hk0
    rw [initList_k0, List.getElem?_eq_none, hC.ccode_none]
    have := hk.resolve_left (by simp)
    simp only [List.length_map] at this
    simp [X0]
    omega
  · rw [initList_ne _ _ hk0, List.getElem?_nil, hC.ccode_none]

theorem hh0_ok (hw : Nat.size w ≤ B) (k : A.tm.K) :
    ((c0of A L w).stk k).length ≤ (L.map symCode).length + B + 2 := by
  have hn : w.bits.length ≤ B := by rw [Nat.size_eq_bits_len]; exact hw
  by_cases hk : k = A.tm.k₀
  · subst hk
    rw [c0of, initList_k0]
    simp [X0]
    omega
  · rw [c0of, initList_ne _ _ hk]; simp

/-- Assembly: all nine families. -/
theorem sat_of_fams {ac : List ℕ} {B m : ℕ} {c0 : A.tm.Cfg}
    (R : RunOK C ac B m c0) (h3 : ∀ c ∈ C.famInput ac, c.1.map (fAss C c0) ∈ c.2)
    (h4 : ∀ c ∈ C.famWit ac.length B, c.1.map (fAss C c0) ∈ c.2)
    (h5 : ∀ c ∈ C.famBlank (hgt A ac.length B m) ac.length B, c.1.map (fAss C c0) ∈ c.2) :
    tabInst C ac B m ∈ TCSP := by
  refine ⟨fAss C c0, fun c hc => ?_⟩
  simp only [tabInst, List.mem_append] at hc
  rcases hc with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  exacts [R.famZ c h, R.famInitView c h, h3 c h, h4 c h, h5 c h, R.famView c h, R.famCtl c h, R.famStep c h,
    R.famFinal c h]

end Complete2

/-! ## The theorem -/

section Main2

variable {α : Type} [Enc α] {R : α × ℕ → Bool}
  (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R)
  [DecidableEq T.toTM2ComputableAux.tm.Λ] [DecidableEq T.toTM2ComputableAux.tm.σ]

/-- COMPLETENESS OF THE TABLEAU INSTANCE: a witness of at most `B` bits accepted by `R`, and `m` at least the running time on every
admissible input, make `tabInst` satisfiable. -/
theorem clComplete (C : Codes T.toTM2ComputableAux) (a : α) (B m : ℕ) : ClCompleteStmt T C a B m := by
  intro hC htime ⟨w, hw, hR⟩
  have hXs : ser (enc (a, w)) = X0 (ser (enc a)) w := rfl
  have hfin : cf (c0of T.toTM2ComputableAux (ser (enc a)) w) m =
      haltList T.tm [T.outputAlphabet.invFun .b1, T.outputAlphabet.invFun .N] := by
    have hrun := T.outputsFun (a, w)
    have hh : (haltList T.tm (List.map T.outputAlphabet.invFun (ser (enc (R (a, w)))))).l = none := rfl
    have key := stepT_iter_halt (M := T.tm.m) hh hrun m (htime w hw)
    rw [hR] at key
    exact key
  have RR : RunOK C (serCodes a) B m (c0of T.toTM2ComputableAux (ser (enc a)) w) :=
    { good := hC
      hh0 := hh0_ok hw
      l0 := rfl
      v0 := rfl
      fin := hfin }
  exact sat_of_fams RR (famInput_ok hC) (famWit_ok hC hw) (famBlank_ok hC hw)

end Main2

end LonelyCx

#print axioms LonelyCx.lastbit
#print axioms LonelyCx.famWit_ok
#print axioms LonelyCx.clComplete
