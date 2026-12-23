/-
# TM2 pilot, part 1: the serialisation, the move routine, the one-step lemmas (Stage III pilot)

STATUS: pilot of Stage III; stack machine over binary trees compiles to TM2 only partially; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Machine model (decided before proving; see `programme/private/competitor_sweeps/LEAN_TM1/PROGRESS.md`).

* Mathlib's `Turing.TM2`: statements `push/peek/pop/load/branch/goto/halt`, one `TM2.step` runs one
  label body.  Every stack carries the one alphabet `Sym = {P, N, b0, b1}`.
* A tree `v : D` is written `ser v : List Sym` in prefix (Polish) order, leaves least significant bit
  first: `ser (n a) = bits a ++ [N]`, `ser (p a b) = P :: ser a ++ ser b`.  `ser_length`: its length is
  `D.size`.  The BSM stack `S : List D` is the TM2 stack `serL S = (S.map ser).flatten`, top value first,
  top symbol = list head.
* `moveM a b c d` is a label graph (labels `init/test/read/back`, `σ = Option Sym`) over four pairwise
  distinct stack indices.  It moves ONE encoded value from stack `a` to stack `b`, order preserved:
  `a` is popped symbol by symbol onto the scratch `c` (reversing), while a unary counter on `d` counts the
  pending subtrees (`P` +1, `N` -1, bit 0); when the counter is empty, `c` is emptied onto `b`
  (second reversal).
-/
import LRSpectrumFull.CxCore
import Mathlib.Computability.TuringMachine.Computable

namespace LonelyCx
namespace TM2P

open Turing

/-- The one stack alphabet. -/
inductive Sym | P | N | b0 | b1
  deriving DecidableEq, Fintype

def bitSym (b : Bool) : Sym := if b then .b1 else .b0

/-- Prefix serialisation of a tree. -/
def ser : D → List Sym
  | .n a => (a.bits.map bitSym) ++ [Sym.N]
  | .p a b => Sym.P :: (ser a ++ ser b)

/-- Serialisation of a list of values, top value first. -/
def serL (ws : List D) : List Sym := (ws.map ser).flatten

@[simp] theorem serL_nil : serL [] = [] := rfl
@[simp] theorem serL_cons (v : D) (ws : List D) : serL (v :: ws) = ser v ++ serL ws := by
  simp [serL]

theorem ser_length : ∀ v : D, (ser v).length = v.size
  | .n a => by simp [ser, D.size, Nat.size_eq_bits_len]
  | .p a b => by simp [ser, D.size, ser_length a, ser_length b]

/-- One symbol of a leaf with nonzero value. -/
theorem ser_n_pos (y : ℕ) (hy : y ≠ 0) :
    ser (.n y) = (if y % 2 = 1 then Sym.b1 else Sym.b0) :: ser (.n (y / 2)) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, y = 2 * m ∨ y = 2 * m + 1 := ⟨y / 2, by omega⟩
  · have hm : m ≠ 0 := by omega
    have h1 : 2 * m / 2 = m := by omega
    have h2 : ¬ (2 * m % 2 = 1) := by omega
    simp [ser, Nat.bit0_bits m hm, h1, bitSym]
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    simp [ser, h1, h2, bitSym]

/-- First symbol of the pending list `v :: ws`, and the pending list after consuming it. -/
def adv : D → List D → Sym × List D
  | .p a b, ws => (.P, a :: b :: ws)
  | .n 0, ws => (.N, ws)
  | .n (x + 1), ws => (if (x + 1) % 2 = 1 then .b1 else .b0, .n ((x + 1) / 2) :: ws)

theorem serL_adv (v : D) (ws : List D) :
    serL (v :: ws) = (adv v ws).1 :: serL (adv v ws).2 := by
  cases v with
  | p a b => simp [adv, ser, List.append_assoc]
  | n x =>
    cases x with
    | zero => simp [adv, ser]
    | succ x => simp [adv, ser_n_pos (x + 1) (by omega)]

/-- Effect of a read symbol on the unary counter. -/
def dE : Sym → List Sym → List Sym
  | .P, E => .P :: E
  | .N, E => E.tail
  | _, E => E

theorem adv_E (v : D) (ws : List D) :
    dE (adv v ws).1 (List.replicate (ws.length + 1) Sym.P) = List.replicate (adv v ws).2.length Sym.P := by
  cases v with
  | p a b => simp [adv, dE, List.replicate_succ]
  | n x =>
    cases x with
    | zero => simp [adv, dE, List.replicate_succ]
    | succ x => by_cases h : (x + 1) % 2 = 1 <;> simp [adv, dE, h]

/-! ## The label graph -/

inductive Lab | init | test | read | back
  deriving DecidableEq, Fintype

section
variable {K : Type} [DecidableEq K]

/-- The move routine: value on `a` goes to `b`, scratch `c`, counter `d`. -/
def moveM (a b c d : K) : Lab → TM2.Stmt (fun _ : K => Sym) Lab (Option Sym)
  | .init => .push d (fun _ => .P) (.goto fun _ => .test)
  | .test => .peek d (fun _ h => h)
      (.branch (fun s => s.isSome) (.goto fun _ => .read) (.goto fun _ => .back))
  | .read => .pop a (fun _ h => h) (.push c (fun s => s.getD .N)
      (.branch (fun s => decide (s = some .P)) (.push d (fun _ => .P) (.goto fun _ => .test))
        (.branch (fun s => decide (s = some .N)) (.pop d (fun s _ => s) (.goto fun _ => .test))
          (.goto fun _ => .test))))
  | .back => .pop c (fun _ h => h)
      (.branch (fun s => s.isSome) (.push b (fun s => s.getD .N) (.goto fun _ => .back)) .halt)

/-- Stack function: the four named stacks, every other stack from `S`. -/
def mk (a b c d : K) (S : K → List Sym) (A B C E : List Sym) : K → List Sym :=
  fun k => if k = a then A else if k = b then B else if k = c then C else if k = d then E else S k

structure Distinct (a b c d : K) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {a b c d : K}

theorem mk_a (S : K → List Sym) (A B C E : List Sym) : mk a b c d S A B C E a = A := by simp [mk]
theorem mk_b (h : Distinct a b c d) (S : K → List Sym) (A B C E : List Sym) : mk a b c d S A B C E b = B := by
  simp [mk, h.ab.symm]
theorem mk_c (h : Distinct a b c d) (S : K → List Sym) (A B C E : List Sym) : mk a b c d S A B C E c = C := by
  simp [mk, h.ac.symm, h.bc.symm]
theorem mk_d (h : Distinct a b c d) (S : K → List Sym) (A B C E : List Sym) : mk a b c d S A B C E d = E := by
  simp [mk, h.ad.symm, h.bd.symm, h.cd.symm]

theorem upd_a (S : K → List Sym) (A B C E X : List Sym) :
    Function.update (mk a b c d S A B C E) a X = mk a b c d S X B C E := by
  funext k
  by_cases hk : k = a
  · rw [hk]; simp [mk]
  · simp [mk, hk]

theorem upd_b (h : Distinct a b c d) (S : K → List Sym) (A B C E X : List Sym) :
    Function.update (mk a b c d S A B C E) b X = mk a b c d S A X C E := by
  funext k
  by_cases hk : k = b
  · rw [hk]; simp [mk, h.ab.symm]
  · simp [mk, hk]

theorem upd_c (h : Distinct a b c d) (S : K → List Sym) (A B C E X : List Sym) :
    Function.update (mk a b c d S A B C E) c X = mk a b c d S A B X E := by
  funext k
  by_cases hk : k = c
  · rw [hk]; simp [mk, h.ac.symm, h.bc.symm]
  · simp [mk, hk]

theorem upd_d (h : Distinct a b c d) (S : K → List Sym) (A B C E X : List Sym) :
    Function.update (mk a b c d S A B C E) d X = mk a b c d S A B C X := by
  funext k
  by_cases hk : k = d
  · rw [hk]; simp [mk, h.ad.symm, h.bd.symm, h.cd.symm]
  · simp [mk, hk]

/-! ## One-step lemmas, one per label -/

theorem s_init (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (A B C E : List Sym) :
    TM2.step (moveM a b c d) ⟨some .init, σ, mk a b c d S A B C E⟩
      = some ⟨some .test, σ, mk a b c d S A B C (.P :: E)⟩ := by
  simp [TM2.step, TM2.stepAux, moveM, mk_d h, upd_d h]

theorem s_test_none (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (A B C : List Sym) :
    TM2.step (moveM a b c d) ⟨some .test, σ, mk a b c d S A B C []⟩
      = some ⟨some .back, none, mk a b c d S A B C []⟩ := by
  simp [TM2.step, TM2.stepAux, moveM, mk_d h]

theorem s_test_some (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (A B C : List Sym) (e : Sym) (E : List Sym) :
    TM2.step (moveM a b c d) ⟨some .test, σ, mk a b c d S A B C (e :: E)⟩
      = some ⟨some .read, some e, mk a b c d S A B C (e :: E)⟩ := by
  simp [TM2.step, TM2.stepAux, moveM, mk_d h]

theorem s_read (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (B C E : List Sym) (s : Sym) (A' : List Sym) :
    TM2.step (moveM a b c d) ⟨some .read, σ, mk a b c d S (s :: A') B C E⟩
      = some ⟨some .test, some s, mk a b c d S A' B (s :: C) (dE s E)⟩ := by
  cases s <;>
    simp [TM2.step, TM2.stepAux, moveM, dE, mk_a, mk_c h, mk_d h, upd_a, upd_c h, upd_d h]

theorem s_back_some (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (A B E : List Sym) (x : Sym) (C' : List Sym) :
    TM2.step (moveM a b c d) ⟨some .back, σ, mk a b c d S A B (x :: C') E⟩
      = some ⟨some .back, some x, mk a b c d S A (x :: B) C' E⟩ := by
  simp [TM2.step, TM2.stepAux, moveM, mk_b h, mk_c h, upd_b h, upd_c h]

theorem s_back_none (h : Distinct a b c d) (σ : Option Sym) (S : K → List Sym) (A B E : List Sym) :
    TM2.step (moveM a b c d) ⟨some .back, σ, mk a b c d S A B [] E⟩
      = some ⟨none, none, mk a b c d S A B [] E⟩ := by
  simp [TM2.step, TM2.stepAux, moveM, mk_c h, upd_c h]

end

/-! ## Counted steps -/

/-- `StepsTo M k c c'`: exactly `k` applications of the TM2 step function lead from `c` to `c'`. -/
def StepsTo {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (k : ℕ) (c c' : TM2.Cfg Γ Λ σ) : Prop :=
  (flip Option.bind (TM2.step M))^[k] (some c) = some c'

theorem StepsTo.refl {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : StepsTo M 0 c c := rfl

theorem StepsTo.one {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') :
    StepsTo M 1 c c' := by
  simp [StepsTo, flip, h]

theorem StepsTo.trans {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {k₁ k₂ : ℕ} {c c' c'' : TM2.Cfg Γ Λ σ}
    (h₁ : StepsTo M k₁ c c') (h₂ : StepsTo M k₂ c' c'') : StepsTo M (k₁ + k₂) c c'' := by
  unfold StepsTo at *
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

end TM2P
end LonelyCx
