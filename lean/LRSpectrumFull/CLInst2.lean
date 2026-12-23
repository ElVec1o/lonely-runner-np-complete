/-
# Karp track K2: test module for `tabInst` (module `CLInst`) on a tiny two-stack machine (`#guard` controls); not imported by NPComplete; part of the proof of `lonely_np_complete` (NPComplete.lean)

Test of `tabInst` (module `CLInst`) on a tiny two-stack machine: the assignment read off the real run satisfies every
constraint (positive case); flipping one cell breaks it (negative controls).
-/
import LRSpectrumFull.CLInst

set_option linter.unusedSectionVars false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

/-! ## 6. Test on a tiny machine: instance vs the real run -/

namespace Test

open Turing.TM2.Stmt

abbrev G : Fin 2 → Type := fun _ => Sym

/-- Label 0: pop stack 0 (state := "was nonempty"), loop while nonempty; label 1: push `N` on stack 1; label 2: push `b1`, halt. -/
def M : Fin 3 → Stmt G (Fin 3) Bool
  | 0 => pop 0 (fun _ x => x.isSome) (branch (fun v => v) (goto fun _ => 0) (goto fun _ => 1))
  | 1 => push 1 (fun _ => Sym.N) (goto fun _ => 2)
  | 2 => push 1 (fun _ => Sym.b1) halt

abbrev tm : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ := G
  Λ := Fin 3
  main := 0
  σ := Bool
  initialState := false
  m := M

abbrev Aux : TM2ComputableAux Sym Sym := ⟨tm, Equiv.refl _, Equiv.refl _⟩

def syms : List Sym := [.P, .N, .b0, .b1]
def wins (d : ℕ) : List {w : List Sym // w.length ≤ d} :=
  ((List.range (d + 1)).flatMap fun n => listsOfLen syms n).filterMap fun w =>
    if h : w.length ≤ d then some ⟨w, h⟩ else none

def allViews : List (V Aux) :=
  ([none, some 0, some 1, some 2] : List (Option (Fin 3))).flatMap fun l => [false, true].flatMap fun v =>
    (wins (dA Aux)).flatMap fun w0 => (wins (dA Aux)).map fun w1 =>
      ⟨l, v, fun k => if k = 0 then w0 else w1⟩

def key (u : V Aux) : Option (Fin 3) × Bool × List Sym × List Sym := (u.l, u.var, (u.win 0).1, (u.win 1).1)

def CC : Codes Aux where
  ks := [0, 1]
  kidx := fun k => (k : Fin 2).val
  views := allViews
  ucode := fun u => allViews.findIdx fun u' => decide (key u' = key u)
  opts := fun _ => [none, some Sym.P, some Sym.N, some Sym.b0, some Sym.b1]
  ccode := fun _ (x : Option Sym) => match x with
    | none => 0 | some Sym.P => 1 | some Sym.N => 2 | some Sym.b0 => 3 | some Sym.b1 => 4

def inp : List Sym := [.P, .b1, .N, .b1, .N]
def acT : List ℕ := [3, 1]
def BT : ℕ := 1
def mT : ℕ := 8

def cfgAt (t : ℕ) : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ := (stepT tm.m)^[t] (initList tm inp)

/-- The assignment read off the real run. -/
def asg : List (ℕ × ℕ) :=
  (List.range (mT + 1)).flatMap fun t =>
    (uvar t, CC.ucode (view (dA Aux) (cfgAt t))) ::
      CC.ks.flatMap fun k => (List.range (hgt Aux acT.length BT mT)).map fun i =>
        (cvar t (CC.kidx k) i, CC.ccode k (cell (cfgAt t).stk k i))

def asgF (n : ℕ) : ℕ := (asg.lookup n).getD 0
def bad (I : TInst) (f : ℕ → ℕ) : ℕ := (I.filter fun c => !(c.2.contains (c.1.map f))).length

def inst : TInst := tabInst CC acT BT mT

#eval (dA Aux, hgt Aux acT.length BT mT, inst.length)
#eval (cfgAt 8).l.isNone && (cfgAt 8).var == false && decide ((cfgAt 8).stk 1 = [Sym.b1, Sym.N]) && decide ((cfgAt 8).stk 0 = [])
#guard (inst.all fun c => c.2.all fun t => t.length == c.1.length)
-- positive case: the run's assignment satisfies every constraint
#guard bad inst asgF == 0
-- negative controls: flip one stack cell (time 3, stack 0, cell 2), one witness cell, one view
#guard bad inst (fun n => if n = cvar 3 0 2 then asgF n + 1 else asgF n) > 0
#guard bad inst (fun n => if n = cvar 0 0 3 then CC.ccode 0 (some Sym.b0) else asgF n) > 0
#guard bad inst (fun n => if n = uvar 5 then asgF n + 1 else asgF n) > 0
#eval (bad inst asgF, bad inst (fun n => if n = cvar 3 0 2 then asgF n + 1 else asgF n),
  bad inst (fun n => if n = cvar 0 0 3 then CC.ccode 0 (some Sym.b0) else asgF n),
  bad inst (fun n => if n = uvar 5 then asgF n + 1 else asgF n))

end Test

end LonelyCx
