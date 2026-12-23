/-
# Packaging: every `PT` function is `TM2ComputableInPolyTime` (Stage III block 5)

STATUS: Stage III final module.  HONEST WORDING: Mathlib's `TM2ComputableInPolyTime` (a multi-stack
TM2 machine with a `Polynomial ℕ` step bound on the serialised input length) is taken as the meaning of
polynomial time here.  The textbook multi-stack-to-single-tape simulation and Karp's NP-hardness of
PARTITION are NOT formalised in this module.

Main statements.

* `bsmTM P : FinTM2`: five stacks, alphabet `Sym`, labels `Lam P`, program `tmOf P`, input and output stack 0.
* `initList_eq`, `haltList_eq`: Mathlib's initial and halting configurations are `cfgS l` with the
  label `lab P 0` resp. `none`, state `none`.
* `PT.tm2`: every `PT` function `F : D → D` is `TM2ComputableInPolyTime ser ser F`.
* `PTime.tm2`: the transport to encoded functions.
* `InNP.tm2`: the verifier of an `InNP` language is polynomial-time computable.  `InNP` allows arbitrary witness
  types, so this is not claimed to be NP membership in general; see `TM2V` (`lonely_np_tm2`) for LONELY.
-/
import LRSpectrumFull.TM2T
import LRSpectrumFull.CxBSM9
import LRSpectrumFull.CxNP

namespace LonelyCx
namespace TM2U

open Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2T LonelyCx.BSM

/-- The bundled machine of a BSM program. -/
def bsmTM (P : List Instr) : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Sym
  Λ := Lam P
  main := lab P 0
  σ := Option Sym
  initialState := none
  m := tmOf P

theorem initList_eq (P : List Instr) (l : List Sym) :
    initList (bsmTM P) l = ⟨some (lab P 0), none, cfgS l⟩ := by
  unfold initList
  congr 1

theorem haltList_eq (P : List Instr) (l : List Sym) :
    haltList (bsmTM P) l = ⟨none, none, cfgS l⟩ := by
  unfold haltList
  congr 1

/-- Steps of a prim-free polynomially bounded BSM program give a TM2 computation. -/
noncomputable def ofSteps {F : D → D} (P : List Instr) (c : ℕ) (n : D → ℕ)
    (hn : ∀ x, n x ≤ 11 * (x.size + c) ^ c + 1)
    (hs : ∀ x, StepsTo (tmOf P) (n x) ⟨some (lab P 0), none, cfgS (serL [x])⟩
      ⟨none, none, cfgS (serL [F x])⟩) :
    TM2ComputableInPolyTime ser ser F where
  tm := bsmTM P
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := 11 * (Polynomial.X + Polynomial.C c) ^ c + 1
  outputsFun := fun x => by
    have ev : (11 * (Polynomial.X + Polynomial.C c) ^ c + 1 : Polynomial ℕ).eval (ser x).length
        = 11 * (x.size + c) ^ c + 1 := by
      simp [ser_length]
    rw [ev]
    refine ⟨⟨n x, ?_⟩, hn x⟩
    have e1 : ∀ l : List Sym, List.map (Equiv.refl Sym).invFun l = l := by intro l; simp
    have key : (flip Option.bind (TM2.step (tmOf P)))^[n x]
        (some (initList (bsmTM P) (ser x))) = some (haltList (bsmTM P) (ser (F x))) := by
      rw [initList_eq, haltList_eq]
      simpa using hs x
    convert key using 3
    · exact congrArg (initList (bsmTM P)) (List.map_id _)
    · exact congrArg some (congrArg (haltList (bsmTM P)) (List.map_id _))

end TM2U

open Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

/-- **Every `PT` function is polynomial-time computable on a `FinTM2`.** -/
theorem PT.tm2 {F : D → D} (hF : PT F) : Nonempty (TM2ComputableInPolyTime ser ser F) := by
  obtain ⟨e, rfl⟩ := hF.exists_code
  obtain ⟨c, hc⟩ := compile_spec_noprim e
  have key : ∀ x : D, ∃ n ≤ 11 * (x.size + c) ^ c + 1, StepsTo (tmOf (compile''' e)) n
      ⟨some (lab (compile''' e) 0), none, cfgS (serL [x])⟩
      ⟨none, none, cfgS (serL [e.eval x])⟩ := by
    intro x
    obtain ⟨w, hw, hr⟩ := hc x []
    obtain ⟨n, hn, hs⟩ := sim_runsW (compile'''_no_prim e) hr
    exact ⟨n, by omega, hs⟩
  choose n hn hs using key
  exact ⟨ofSteps (compile''' e) c n hn hs⟩

theorem PTime.tm2 {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PTime f) :
    Nonempty (TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨T⟩ := PT.tm2 hF
  exact ⟨{ tm := T.tm, inputAlphabet := T.inputAlphabet, outputAlphabet := T.outputAlphabet
           time := T.time
           outputsFun := fun a => by
             have := T.outputsFun (enc a)
             rw [hFe a] at this
             exact this }⟩

/-- NP: the verifier is `TM2ComputableInPolyTime` on encoded pairs, with the polynomial witness bound. -/
theorem InNP.tm2 {α : Type} [Enc α] {L : Set α} (h : InNP L) :
    ∃ (ω : Type) (_ : Enc ω) (R : α × ω → Bool),
      Nonempty (TM2ComputableInPolyTime (fun p => ser (enc p)) (fun b => ser (enc b)) R) ∧
      ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : ω, psize w ≤ (psize a + c) ^ c ∧ R (a, w) = true := by
  obtain ⟨ω, inst, R, hR, hc⟩ := h
  exact ⟨ω, inst, R, PTime.tm2 hR, hc⟩

end LonelyCx

#print axioms LonelyCx.PT.tm2
#print axioms LonelyCx.PTime.tm2
#print axioms LonelyCx.InNP.tm2
