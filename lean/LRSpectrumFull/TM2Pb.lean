/-
# TM2 pilot, part 2: the counted loops, the move theorem, the packaged machine (Stage III pilot)

STATUS: pilot of Stage III; stack machine over binary trees compiles to TM2 only partially; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Main statements.

* `back_loop`: from label `back`, the scratch stack `c` is emptied onto `b` (reversed) in exactly
  `|c| + 1` steps, the local state ends as `none`.
* `read_loop`: from label `test`, with the pending list `ws` serialised on top of `a` and the unary
  counter `|ws|` on `d`, the routine reads exactly the symbols of `serL ws` (two steps per symbol, one
  final test), writes them reversed onto `c`, and arrives at label `back` with the counter empty.
* `move_steps` (the pilot theorem): from label `init`, with `ser v ++ R` on `a`, `B` on `b` and `c`, `d`
  empty, after EXACTLY `3 * |ser v| + 3` TM2 steps the machine has halted (label `none`) with local state
  `none` (the initial state), `R` on `a`, `ser v ++ B` on `b`, `c` and `d` empty and every other stack
  untouched.
* `pilotComputable`: the same routine as a bundled `FinTM2` (four stacks) is a
  `TM2ComputableInPolyTime ser ser id` with time polynomial `3 X + 3`, which includes the halting
  convention of Mathlib (`haltList`: output on `k₁`, every other stack empty, state reset).
-/
import LRSpectrumFull.TM2P

namespace LonelyCx
namespace TM2P

open Turing

section
variable {K : Type} [DecidableEq K] {a b c d : K}

theorem back_loop (h : Distinct a b c d) (S : K → List Sym) (A E : List Sym) :
    ∀ (C B : List Sym) (σ : Option Sym),
      StepsTo (moveM a b c d) (C.length + 1) ⟨some .back, σ, mk a b c d S A B C E⟩
        ⟨none, none, mk a b c d S A (C.reverse ++ B) [] E⟩ := by
  intro C
  induction C with
  | nil => intro B σ; simpa using StepsTo.one (s_back_none h σ S A B E)
  | cons x C ih =>
    intro B σ
    have h1 := StepsTo.one (s_back_some h σ S A B E x C)
    have h2 := ih (x :: B) (some x)
    have e : (x :: C).length + 1 = 1 + (C.length + 1) := by simp; omega
    rw [e]
    simpa using h1.trans h2

theorem read_loop (h : Distinct a b c d) (S : K → List Sym) (B : List Sym) :
    ∀ (n : ℕ) (ws : List D) (R C : List Sym) (σ : Option Sym), (serL ws).length = n →
      StepsTo (moveM a b c d) (2 * n + 1)
        ⟨some .test, σ, mk a b c d S (serL ws ++ R) B C (List.replicate ws.length Sym.P)⟩
        ⟨some .back, none, mk a b c d S R B ((serL ws).reverse ++ C) []⟩ := by
  intro n
  induction n with
  | zero =>
    intro ws R C σ hn
    cases ws with
    | nil => simpa using StepsTo.one (s_test_none h σ S R B C)
    | cons v ws => rw [serL_adv] at hn; simp at hn
  | succ m ih =>
    intro ws R C σ hn
    cases ws with
    | nil => simp at hn
    | cons v ws =>
      have hE := adv_E v ws
      have hs := serL_adv v ws
      generalize adv v ws = p at hE hs
      obtain ⟨s, ws2⟩ := p
      simp only at hE hs
      rw [hs] at hn
      have hlen : (serL ws2).length = m := by simpa using hn
      have hE' : dE s (Sym.P :: List.replicate ws.length Sym.P) = List.replicate ws2.length Sym.P := by
        rw [← List.replicate_succ]; exact hE
      simp only [List.length_cons, List.replicate_succ, hs, List.cons_append]
      have h1 := StepsTo.one
        (s_test_some h σ S (s :: (serL ws2 ++ R)) B C Sym.P (List.replicate ws.length Sym.P))
      have h2 := StepsTo.one
        (s_read h (some Sym.P) S B C (Sym.P :: List.replicate ws.length Sym.P) s (serL ws2 ++ R))
      rw [hE'] at h2
      have h3 := ih ws2 R (s :: C) (some s) hlen
      have e : 2 * (m + 1) + 1 = (1 + 1) + (2 * m + 1) := by omega
      rw [e]
      simpa using (h1.trans h2).trans h3

/-- The pilot theorem: moving one encoded value costs exactly `3 |ser v| + 3` steps. -/
theorem move_steps (h : Distinct a b c d) (v : D) (R B : List Sym) (S : K → List Sym)
    (σ : Option Sym) :
    StepsTo (moveM a b c d) (3 * (ser v).length + 3)
      ⟨some .init, σ, mk a b c d S (ser v ++ R) B [] []⟩
      ⟨none, none, mk a b c d S R (ser v ++ B) [] []⟩ := by
  have h1 := StepsTo.one (s_init h σ S (ser v ++ R) B [] [])
  have h2 := read_loop h S B (ser v).length [v] R [] σ (by simp)
  have h3 := back_loop h S R [] ((serL [v]).reverse ++ []) B none
  simp only [serL_cons, serL_nil, List.append_nil, List.length_singleton, List.replicate_one,
    List.length_reverse, List.reverse_reverse] at h1 h2 h3 ⊢
  have e : 3 * (ser v).length + 3 = 1 + ((2 * (ser v).length + 1) + ((ser v).length + 1)) := by
    omega
  rw [e]
  exact h1.trans (h2.trans h3)

end

/-! ## The bundled machine -/

theorem distinct4 : Distinct (0 : Fin 4) 1 2 3 := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide⟩

/-- The routine as a bundled `FinTM2`: input stack 0, output stack 1, scratch 2 and 3. -/
abbrev pilotTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Sym
  Λ := Lab
  main := .init
  σ := Option Sym
  initialState := none
  m := moveM (0 : Fin 4) 1 2 3

theorem initList_eq (l : List Sym) :
    initList pilotTM l = ⟨some .init, none, mk (0 : Fin 4) 1 2 3 (fun _ => []) l [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  fin_cases k <;> simp [mk, pilotTM]

theorem haltList_eq (l : List Sym) :
    haltList pilotTM l = ⟨none, none, mk (0 : Fin 4) 1 2 3 (fun _ => []) [] l [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  fin_cases k <;> simp [mk, pilotTM]

/-- The pilot as an honest polynomial-time TM2 computation of the identity on serialised trees. -/
noncomputable def pilotComputable : TM2ComputableInPolyTime ser ser (id : D → D) where
  tm := pilotTM
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := 3 * Polynomial.X + 3
  outputsFun := fun v => by
    have key := move_steps distinct4 v [] [] (fun _ => []) none
    have ev : (3 * Polynomial.X + 3 : Polynomial ℕ).eval (ser v).length = 3 * (ser v).length + 3 := by
      simp
    rw [ev]
    refine ⟨⟨3 * (ser v).length + 3, ?_⟩, le_refl _⟩
    have e1 : ∀ l : List Sym, List.map (Equiv.refl Sym).invFun l = l := by intro l; simp
    simp only [e1, id]
    show (flip Option.bind (TM2.step (moveM (0 : Fin 4) 1 2 3)))^[3 * (ser v).length + 3]
      (some (initList pilotTM (ser v))) = some (haltList pilotTM (ser v))
    rw [initList_eq, haltList_eq]
    simpa using key

end TM2P
end LonelyCx

open LonelyCx.TM2P in
#print axioms move_steps
open LonelyCx.TM2P in
#print axioms pilotComputable
open LonelyCx.TM2P in
#print axioms ser_length
