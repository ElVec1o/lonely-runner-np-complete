/-
# TM2 routine library, part 3: the generic data fragment for `roll k`, `dup k`, `drop` (Stage III block 2)

STATUS: Stage III block 2; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Five stacks `Fin 5`: stack 0 holds the BSM stack serialised as `serL S` (top value first), stacks 1, 2, 3
are scratch, stack 4 is the counter.  The canonical configuration `cfgS X` has `X` on stack 0 and all
other stacks empty (any local state).

`dataFrag k L1 L2 u1 u2 u3` = mark (one step: push `k` copies of `P` on the counter) ; loop (read the top
`k` values of stack 0 onto the stacks `L1`) ; read (one more value onto `L2`) ; three unloads.  The three
BSM data instructions are three instances; their exact TM2 step counts are
`roll k`: `3 |serL A| + 3 |ser v| + 7`, `dup k`: `3 |serL A| + 4 |ser v| + 7`, `drop`: `2 |ser v| + 7`,
all `<= 11 *` the BSM weight.
-/
import LRSpectrumFull.TM2Qb
import LRSpectrumFull.CxBSM

namespace LonelyCx
namespace TM2Q

open Turing LonelyCx.TM2P

/-! ## Serialised stacks and the canonical configuration -/

theorem serL_append (A B : List D) : serL (A ++ B) = serL A ++ serL B := by simp [serL]

theorem serL_take_drop (A t : List D) (v : D) :
    serL (A ++ v :: t) = serL A ++ ser v ++ serL t := by
  simp [serL_append, List.append_assoc]

theorem serL_length (ws : List D) : (serL ws).length = (ws.map D.size).sum := by
  induction ws with
  | nil => simp
  | cons v ws ih => simp [ih, ser_length]

/-- Canonical configuration: `X` on stack 0, every other stack empty. -/
def cfgS (X : List Sym) : Fin 5 → List Sym := fun k => if k = 0 then X else []

/-! ## The mark fragment: one step pushes `k` copies of `P` -/

section
variable {K : Type} [DecidableEq K]

theorem replicate_append_cons (n : ℕ) (l : List Sym) :
    List.replicate n Sym.P ++ Sym.P :: l = Sym.P :: (List.replicate n Sym.P ++ l) := by
  induction n with
  | zero => simp
  | succ m ihm => simp [List.replicate_succ, ihm]

def pushN {Λ : Type} (d : K) : ℕ → St K Λ → St K Λ
  | 0, t => t
  | n + 1, t => TM2.Stmt.push d (fun _ => Sym.P) (pushN d n t)

theorem stepAux_pushN {Λ : Type} (d : K) (n : ℕ) (t : St K Λ) (v : Option Sym) (S : K → List Sym) :
    TM2.stepAux (pushN d n t) v S
      = TM2.stepAux t v (Function.update S d (List.replicate n Sym.P ++ S d)) := by
  induction n generalizing S with
  | zero => simp [pushN]
  | succ n ih =>
    simp only [pushN, TM2.stepAux]
    rw [ih]
    simp [List.replicate_succ, replicate_append_cons]

def markFrag (d : K) (k : ℕ) : Frag K where
  L := Unit
  entry := ()
  body := fun {_} _ exit _ => pushN d k (TM2.Stmt.goto fun _ => exit)

theorem mark_reach (d : K) (k : ℕ) (σ : Option Sym) (S : K → List Sym) :
    Reach (markFrag d k) 1 σ S σ (Function.update S d (List.replicate k Sym.P ++ S d)) := by
  intro Λ M emb exit hI
  exact one_at (hI ()) (by simp [markFrag, stepAux_pushN, TM2.stepAux])

/-! ## The loop fragment: the read loop started at its test label -/

def loopFrag (a d : K) (ds : List K) : Frag K := { readFrag a d ds with entry := RL.test }

theorem loop_reach {a d : K} {ds : List K} (hn : ds.Nodup) (ha : a ∉ ds) (hd : d ∉ ds) (had : a ≠ d)
    (ws : List D) (R : List Sym) (σ : Option Sym) (S : K → List Sym)
    (hSa : S a = serL ws ++ R) (hSd : S d = List.replicate ws.length Sym.P) :
    Reach (loopFrag a d ds) (2 * (serL ws).length + 1) σ S none (rdFin a d ds R (serL ws) S) := by
  intro Λ M emb exit hI
  exact read_loop (emb := emb) hI hn ha hd had _ ws R σ S rfl hSa hSd

end

/-! ## The generic data fragment (explicit post-state first) -/

abbrev K5 := Fin 5

def dataFrag (k : ℕ) (L1 L2 : List K5) (u1 u2 u3 : K5 × List K5) : Frag K5 :=
  seqFrag (markFrag 4 k) (seqFrag (loopFrag 0 4 L1) (seqFrag (readFrag 0 4 L2)
    (seqFrag (unloadFrag u1.1 u1.2) (seqFrag (unloadFrag u2.1 u2.2) (unloadFrag u3.1 u3.2)))))

/-- Stacks after the loop: `A` read onto `L1`. -/
def dR1 (A : List D) (v : D) (R : List Sym) (L1 : List K5) (S : K5 → List Sym) : K5 → List Sym :=
  rdFin 0 4 L1 (ser v ++ R) (serL A) S
/-- Stacks after reading `v` onto `L2`. -/
def dR2 (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (S : K5 → List Sym) : K5 → List Sym :=
  rdFin 0 4 L2 R (ser v) (dR1 A v R L1 S)
def dU1 (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (u1 : K5 × List K5)
    (S : K5 → List Sym) : K5 → List Sym :=
  unFin u1.1 u1.2 (dR2 A v R L1 L2 S u1.1) (dR2 A v R L1 L2 S)
def dU2 (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (u1 u2 : K5 × List K5)
    (S : K5 → List Sym) : K5 → List Sym :=
  unFin u2.1 u2.2 (dU1 A v R L1 L2 u1 S u2.1) (dU1 A v R L1 L2 u1 S)
def dU3 (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (u1 u2 u3 : K5 × List K5)
    (S : K5 → List Sym) : K5 → List Sym :=
  unFin u3.1 u3.2 (dU2 A v R L1 L2 u1 u2 S u3.1) (dU2 A v R L1 L2 u1 u2 S)

/-- Exact step count. -/
def dCount (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (u1 u2 u3 : K5 × List K5)
    (S : K5 → List Sym) : ℕ :=
  1 + ((2 * (serL A).length + 1) + ((2 * (ser v).length + 2)
    + (((dR2 A v R L1 L2 S u1.1).length + 1) + (((dU1 A v R L1 L2 u1 S u2.1).length + 1)
    + ((dU2 A v R L1 L2 u1 u2 S u3.1).length + 1)))))

theorem data_reach (A : List D) (v : D) (R : List Sym) (L1 L2 : List K5) (u1 u2 u3 : K5 × List K5)
    (hL1 : L1.Nodup) (h01 : (0 : K5) ∉ L1) (h41 : (4 : K5) ∉ L1)
    (hL2 : L2.Nodup) (h02 : (0 : K5) ∉ L2) (h42 : (4 : K5) ∉ L2)
    (hu1 : u1.2.Nodup) (hs1 : u1.1 ∉ u1.2) (hu2 : u2.2.Nodup) (hs2 : u2.1 ∉ u2.2)
    (hu3 : u3.2.Nodup) (hs3 : u3.1 ∉ u3.2)
    (σ : Option Sym) (S : K5 → List Sym) (hS0 : S 0 = serL A ++ (ser v ++ R)) (hS4 : S 4 = []) :
    Reach (dataFrag A.length L1 L2 u1 u2 u3) (dCount A v R L1 L2 u1 u2 u3 S) σ S none
      (dU3 A v R L1 L2 u1 u2 u3 S) := by
  have h1 := mark_reach (4 : K5) A.length σ S
  rw [hS4, List.append_nil] at h1
  have h2 := loop_reach (a := (0 : K5)) (d := 4) hL1 h01 h41 (by decide) A (ser v ++ R) σ
    (Function.update S 4 (List.replicate A.length Sym.P))
    (by simpa [Function.update_of_ne (show (0 : K5) ≠ 4 by decide)] using hS0) (by simp)
  rw [rdFin_upd h41] at h2
  have h3 := read_reach (a := (0 : K5)) (d := 4) hL2 h02 h42 (by decide) v R none
    (dR1 A v R L1 S) (by simp [dR1, rdFin]) (by simp [dR1, rdFin])
  have h4 := unload_reach hu1 hs1 none (dR2 A v R L1 L2 S) _ rfl
  have h5 := unload_reach hu2 hs2 none (dU1 A v R L1 L2 u1 S) _ rfl
  have h6 := unload_reach hu3 hs3 none (dU2 A v R L1 L2 u1 u2 S) _ rfl
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).cast (by simp [dCount])

/-! ## The three instances -/

def rollFrag (k : ℕ) : Frag K5 := dataFrag k [1] [2] (1, [0]) (2, [0]) (3, [])
def dupkFrag (k : ℕ) : Frag K5 := dataFrag k [1] [2, 3] (2, [0]) (1, [0]) (3, [0])
def dropkFrag : Frag K5 := dataFrag 0 [1] [] (1, [0]) (2, [0]) (3, [])

/-- `roll k`: `A ++ v :: t` becomes `v :: (A ++ t)`; exactly `3|serL A| + 3|ser v| + 7` steps. -/
theorem roll_reach (A t : List D) (v : D) (σ : Option Sym) :
    Reach (rollFrag A.length) (3 * (serL A).length + 3 * (ser v).length + 7) σ
      (cfgS (serL (A ++ v :: t))) none (cfgS (serL (v :: (A ++ t)))) := by
  have h := data_reach A v (serL t) [1] [2] (1, [0]) (2, [0]) (3, []) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) σ (cfgS (serL (A ++ v :: t))) (by simp [cfgS, serL_take_drop])
    (by simp [cfgS])
  have e : dU3 A v (serL t) [1] [2] (1, [0]) (2, [0]) (3, []) (cfgS (serL (A ++ v :: t)))
      = cfgS (serL (v :: (A ++ t))) := by
    funext k
    fin_cases k <;> simp [dU3, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS, serL_append]
  rw [e] at h
  exact h.cast (by simp [dCount, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS]; omega)

/-- `dup k`: `A ++ v :: t` becomes `v :: (A ++ v :: t)`; exactly `3|serL A| + 4|ser v| + 7` steps. -/
theorem dupk_reach (A t : List D) (v : D) (σ : Option Sym) :
    Reach (dupkFrag A.length) (3 * (serL A).length + 4 * (ser v).length + 7) σ
      (cfgS (serL (A ++ v :: t))) none (cfgS (serL (v :: (A ++ v :: t)))) := by
  have h := data_reach A v (serL t) [1] [2, 3] (2, [0]) (1, [0]) (3, [0]) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) σ (cfgS (serL (A ++ v :: t))) (by simp [cfgS, serL_take_drop])
    (by simp [cfgS])
  have e : dU3 A v (serL t) [1] [2, 3] (2, [0]) (1, [0]) (3, [0]) (cfgS (serL (A ++ v :: t)))
      = cfgS (serL (v :: (A ++ v :: t))) := by
    funext k
    fin_cases k <;> simp [dU3, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS, serL_append]
  rw [e] at h
  exact h.cast (by simp [dCount, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS]; omega)

/-- `drop` (= `k = 0`, the value is discarded): `v :: t` becomes `t`; exactly `2|ser v| + 7` steps. -/
theorem drop_reach' (t : List D) (v : D) (σ : Option Sym) :
    Reach dropkFrag (2 * (ser v).length + 7) σ (cfgS (serL (v :: t))) none (cfgS (serL t)) := by
  have h := data_reach [] v (serL t) [1] [] (1, [0]) (2, [0]) (3, []) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) σ (cfgS (serL (v :: t))) (by simp [cfgS]) (by simp [cfgS])
  have e : dU3 [] v (serL t) [1] [] (1, [0]) (2, [0]) (3, []) (cfgS (serL (v :: t)))
      = cfgS (serL t) := by
    funext k
    fin_cases k <;> simp [dU3, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS]
  rw [e] at h
  exact h.cast (by simp [dCount, dU2, dU1, dR2, dR1, unFin, rdFin, cfgS]; omega)

/-! ## Against the BSM semantics (`Instr.eff`), with the bound `n <= 11 * weight` -/

theorem drop_split {k : ℕ} {S t : List D} {v : D} (hd : S.drop k = v :: t) :
    ∃ A, S = A ++ v :: t ∧ A.length = k := by
  refine ⟨S.take k, ?_, ?_⟩
  · have := List.take_append_drop k S
    rw [hd] at this; exact this.symm
  · have hl := congrArg List.length hd
    simp at hl
    simp [List.length_take]; omega

theorem topw_eq (A t : List D) (v : D) :
    BSM.topw A.length (A ++ v :: t) = 1 + (serL A).length + v.size := by
  have ht : (A ++ v :: t).take (A.length + 1) = A ++ [v] := by
    rw [List.take_append, List.take_of_length_le (by omega)]; simp
  simp [BSM.topw, ht, serL_length, add_assoc]

theorem roll_eff {k : ℕ} {S T : List D} {w : ℕ} {o : ℤ}
    (h : BSM.Instr.eff (.roll k) S = some (T, w, o)) (σ : Option Sym) :
    ∃ n ≤ 11 * w, Reach (rollFrag k) n σ (cfgS (serL S)) none (cfgS (serL T)) := by
  cases hd : S.drop k with
  | nil => simp [BSM.Instr.eff, hd] at h
  | cons v t =>
    simp only [BSM.Instr.eff, hd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨A, hA, hlen⟩ := drop_split hd
    subst hlen; subst hA
    have ht : (A ++ v :: t).take A.length = A := List.take_left
    rw [ht]
    refine ⟨_, ?_, roll_reach A t v σ⟩
    rw [topw_eq, ser_length]; omega

theorem dupk_eff {k : ℕ} {S T : List D} {w : ℕ} {o : ℤ}
    (h : BSM.Instr.eff (.dup k) S = some (T, w, o)) (σ : Option Sym) :
    ∃ n ≤ 11 * w, Reach (dupkFrag k) n σ (cfgS (serL S)) none (cfgS (serL T)) := by
  cases hd : S.drop k with
  | nil => simp [BSM.Instr.eff, hd] at h
  | cons v t =>
    simp only [BSM.Instr.eff, hd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨A, hA, hlen⟩ := drop_split hd
    subst hlen; subst hA
    refine ⟨_, ?_, dupk_reach A t v σ⟩
    rw [topw_eq, ser_length]; omega

theorem drop_eff {S T : List D} {w : ℕ} {o : ℤ}
    (h : BSM.Instr.eff .drop S = some (T, w, o)) (σ : Option Sym) :
    ∃ n ≤ 11 * w, Reach dropkFrag n σ (cfgS (serL S)) none (cfgS (serL T)) := by
  cases S with
  | nil => simp [BSM.Instr.eff] at h
  | cons v t =>
    simp only [BSM.Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, drop_reach' t v σ⟩
    rw [ser_length]; omega

end TM2Q
end LonelyCx

open LonelyCx.TM2Q in
#print axioms data_reach
open LonelyCx.TM2Q in
#print axioms roll_reach
open LonelyCx.TM2Q in
#print axioms dupk_reach
open LonelyCx.TM2Q in
#print axioms drop_reach'
open LonelyCx.TM2Q in
#print axioms roll_eff
open LonelyCx.TM2Q in
#print axioms dupk_eff
open LonelyCx.TM2Q in
#print axioms drop_eff
