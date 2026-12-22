/-
# The clause data, the exclusion list and the whole map as `PT` functions (Stage Z3, part 3)

Imports Mathlib, `CxGap4` (hence `CxGap3`, `CxGap2`, `CxGap`, ... and `LonelyNP*`).

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time* (see `CxCore.lean`).  Every
`PTime` statement below is a statement in that stand-in algebra; soundness on Turing machines is
not formalised.

What this file does, in plain terms.  A 3-CNF formula is a list of clauses, a clause is a list of
literals `(v, s)` (variable `v`, `s = true` for a positive literal).  Given the unary string `u`
(the number `C = |u| + 8` of the paper) and a formula `φ`, the map `red3 (u, φ)` computes in the
stand-in algebra

* the variable primes (the `PT` sieve of `CxGap3`), `M`, `h`, `B'`;
* for every clause the list of its primes, its modulus `q`, its residue `rr` (a bounded search),
  the integer `c0 = c_{r,q}` (`cfunC`) and its offset `jj` (`jjSel`);
* the list `Ys` of exclusions (the unary ones and one per clause), then the list of speeds
  `famV` of `CxGap2`, with duplicates removed.

`ptime_red3` states that `red3` is a `PT` function.  The correctness of the output is proved in
`CxGap5b`/`CxGap5c`.
-/
import Mathlib
import LRSpectrumFull.CxGap4

namespace LonelyCxGap

open LonelyCx LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-- A literal `(v, s)`: variable `v`, positive iff `s = true`. -/
abbrev Lit := ℕ × Bool
/-- A formula in CNF: a list of clauses. -/
abbrev Form := List (List Lit)

/-! ## 1. Clause data at list level -/

/-- The (prime, residue) pairs of the literals of a clause: the prime of variable `v` is the
sieve prime of index `2C + v`, the residue is `1` for a positive literal and `2` for a negative one. -/
def peL (N C : ℕ) (cl : List Lit) : List (ℕ × ℕ) :=
  cl.map fun l => (primeAtIdx N (2 * C + l.1), if l.2 then 1 else 2)

def psL (N C : ℕ) (cl : List Lit) : List ℕ := (peL N C cl).map Prod.fst

/-- The modulus `q` of a clause: the product of the primes of its variables. -/
def qL (N C : ℕ) (cl : List Lit) : ℕ := (psL N C cl).prod

/-- The residue of a clause modulo `q`: the least `x < q` with the prescribed residue at every prime. -/
def rrL (N C Qm : ℕ) (cl : List Lit) : ℕ :=
  selMin (List.range Qm) fun x =>
    decide (x < qL N C cl) && (peL N C cl).all fun t => decide (x % t.1 = t.2)

/-- `c0 = c_{r,q}` of the clause. -/
def c0L (N C Qm Rh h : ℕ) (cl : List Lit) : ℕ :=
  cfunC Rh h (rrL N C Qm cl) (qL N C cl)

/-- The offset of the clause (the least one passing the integer test). -/
def jjL (N C Qm Rh M h : ℕ) (cl : List Lit) : ℕ :=
  jjSel C M h (qL N C cl) (rrL N C Qm cl) Qm Rh (psL N C cl)

/-- The exclusion `(c0, q, j)` of a clause. -/
def yCl (N C Qm Rh M h : ℕ) (cl : List Lit) : ℕ × ℕ × ℕ :=
  (c0L N C Qm Rh h cl, qL N C cl, jjL N C Qm Rh M h cl)

/-- The unary exclusions: for every variable prime `p` and `3 ≤ r < p` the triple `(c_{r,p}, p, 1)`. -/
def yUn (N C Rh h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (varPrimes N C).flatMap fun p =>
    ((List.range (N + 2)).filter fun r => decide (3 ≤ r) && decide (r < p)).map
      fun r => (cfunC Rh h r p, p, 1)

/-- All exclusions. -/
def Ysl (N C Qm Rh M h : ℕ) (φ : Form) : List (ℕ × ℕ × ℕ) :=
  yUn N C Rh h ++ φ.map (yCl N C Qm Rh M h)

/-- The number `n` in unary. -/
def unaryL (n : ℕ) : List Unit := (List.range n).map fun _ => ()

lemma length_unaryL (n : ℕ) : (unaryL n).length = n := by simp [unaryL]

/-! ## 2. The polynomial ranges -/

/-- A bound for the modulus `q` of a clause of at most three literals. -/
def QB (C : ℕ) : ℕ := (bN C + 2) * (bN C + 2) * (bN C + 2)

lemma pb_QB : PolyBdd (fun C : ℕ => C) QB :=
  (((pb_bN.add (PolyBdd.const 2)).mul (pb_bN.add (PolyBdd.const 2))).mul
    (pb_bN.add (PolyBdd.const 2)))

/-! ## 3. `PT` realisation of the clause maps -/

section PTclause
variable {α : Type} [Enc α]

theorem ptime_peL {N C : α → ℕ} {cl : α → List Lit} (hN : PTime N) (hNb : PolyBdd psize N)
    (hC : PTime C) (hcl : PTime cl) : PTime fun a => peL (N a) (C a) (cl a) := by
  have h1 : PTime fun y : α × Lit => primeAtIdx (N y.1) (2 * C y.1 + y.2.1) :=
    ptime_primeAtIdx (N := fun y : α × Lit => N y.1) (n := fun y => 2 * C y.1 + y.2.1)
      (hN.comp' PTime.fst') (pb_fst hNb)
      (((PTime.const' 2).mul' (hC.comp' PTime.fst')).add' (PTime.fst'.comp' PTime.snd'))
  have h2 : PTime fun y : α × Lit => (if y.2.2 then 1 else 2 : ℕ) :=
    PTime.ite' (PTime.snd'.comp' PTime.snd') (PTime.const' 1) (PTime.const' 2)
  exact (PTime.map' (h1.pair' h2) hcl).of_eq fun a => rfl

theorem ptime_psL {N C : α → ℕ} {cl : α → List Lit} (hN : PTime N) (hNb : PolyBdd psize N)
    (hC : PTime C) (hcl : PTime cl) : PTime fun a => psL (N a) (C a) (cl a) :=
  ((PTime.list_map1 PTime.fst').comp' (ptime_peL hN hNb hC hcl)).of_eq fun a => rfl

theorem ptime_qL {N C : α → ℕ} {cl : α → List Lit} (hN : PTime N) (hNb : PolyBdd psize N)
    (hC : PTime C) (hcl : PTime cl) : PTime fun a => qL (N a) (C a) (cl a) :=
  (PTime.list_prod.comp' (ptime_psL hN hNb hC hcl)).of_eq fun a => rfl

theorem ptime_rrL {N C Qm : α → ℕ} {cl : α → List Lit} (hN : PTime N) (hNb : PolyBdd psize N)
    (hC : PTime C) (hQm : PTime Qm) (hQb : PolyBdd psize Qm) (hcl : PTime cl) :
    PTime fun a => rrL (N a) (C a) (Qm a) (cl a) := by
  have hq : PTime fun y : α × ℕ => qL (N y.1) (C y.1) (cl y.1) :=
    ptime_qL (N := fun y : α × ℕ => N y.1) (C := fun y : α × ℕ => C y.1)
      (cl := fun y : α × ℕ => cl y.1) (hN.comp' PTime.fst') (pb_fst hNb) (hC.comp' PTime.fst')
      (hcl.comp' PTime.fst')
  have hpe : PTime fun y : α × ℕ => peL (N y.1) (C y.1) (cl y.1) :=
    ptime_peL (N := fun y : α × ℕ => N y.1) (C := fun y : α × ℕ => C y.1)
      (cl := fun y : α × ℕ => cl y.1) (hN.comp' PTime.fst') (pb_fst hNb) (hC.comp' PTime.fst')
      (hcl.comp' PTime.fst')
  have hall : PTime fun y : α × ℕ =>
      (peL (N y.1) (C y.1) (cl y.1)).all fun t => decide (y.2 % t.1 = t.2) := by
    have hc : PTime fun z : (α × ℕ) × (ℕ × ℕ) => decide (z.1.2 % z.2.1 = z.2.2) :=
      ((PTime.snd'.comp' PTime.fst').mod' (PTime.fst'.comp' PTime.snd')).beq'
        (PTime.snd'.comp' PTime.snd')
    exact PTime.all' hc hpe
  have hP : PTime fun y : α × ℕ => decide (y.2 < qL (N y.1) (C y.1) (cl y.1)) &&
      (peL (N y.1) (C y.1) (cl y.1)).all fun t => decide (y.2 % t.1 = t.2) :=
    ((PTime.snd'.add' (PTime.const' 1)).ble' hq).and' hall
  exact (ptime_selMin (PTime.list_range hQm hQb) hP).of_eq fun a => rfl

theorem ptime_c0L {N C Qm Rh h : α → ℕ} {cl : α → List Lit} (hN : PTime N) (hNb : PolyBdd psize N)
    (hC : PTime C) (hQm : PTime Qm) (hQb : PolyBdd psize Qm) (hRh : PTime Rh)
    (hRb : PolyBdd psize Rh) (hh : PTime h) (hcl : PTime cl) :
    PTime fun a => c0L (N a) (C a) (Qm a) (Rh a) (h a) (cl a) :=
  (ptime_cfunC hRh hRb hh (ptime_rrL hN hNb hC hQm hQb hcl) (ptime_qL hN hNb hC hcl)).of_eq
    fun a => rfl

theorem ptime_jjL {N C Qm Rh M h : α → ℕ} {cl : α → List Lit} (hN : PTime N)
    (hNb : PolyBdd psize N) (hC : PTime C) (hCb : PolyBdd psize C) (hQm : PTime Qm)
    (hQb : PolyBdd psize Qm) (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hM : PTime M)
    (hh : PTime h) (hcl : PTime cl) :
    PTime fun a => jjL (N a) (C a) (Qm a) (Rh a) (M a) (h a) (cl a) :=
  (ptime_jjSel hC hCb hM hh (ptime_qL hN hNb hC hcl) (ptime_rrL hN hNb hC hQm hQb hcl) hQm hQb
    hRh hRb (ptime_psL hN hNb hC hcl)).of_eq fun a => rfl

theorem ptime_yCl {N C Qm Rh M h : α → ℕ} {cl : α → List Lit} (hN : PTime N)
    (hNb : PolyBdd psize N) (hC : PTime C) (hCb : PolyBdd psize C) (hQm : PTime Qm)
    (hQb : PolyBdd psize Qm) (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hM : PTime M)
    (hh : PTime h) (hcl : PTime cl) :
    PTime fun a => yCl (N a) (C a) (Qm a) (Rh a) (M a) (h a) (cl a) :=
  ((ptime_c0L hN hNb hC hQm hQb hRh hRb hh hcl).pair'
    ((ptime_qL hN hNb hC hcl).pair' (ptime_jjL hN hNb hC hCb hQm hQb hRh hRb hM hh hcl))).of_eq
    fun a => rfl

theorem ptime_yUn {N C Rh h : α → ℕ} (hN : PTime N) (hNb : PolyBdd psize N) (hC : PTime C)
    (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hh : PTime h) :
    PTime fun a => yUn (N a) (C a) (Rh a) (h a) := by
  have hRange : PTime fun y : α × ℕ => List.range (N y.1 + 2) :=
    PTime.list_range (n := fun y : α × ℕ => N y.1 + 2) ((hN.comp' PTime.fst').add' (PTime.const' 2))
      (pb_fst (hNb.add (PolyBdd.const 2)))
  have hcond : PTime fun z : (α × ℕ) × ℕ => decide (3 ≤ z.2) && decide (z.2 < z.1.2) :=
    ((PTime.const' 3).ble' PTime.snd').and'
      ((PTime.snd'.add' (PTime.const' 1)).ble' (PTime.snd'.comp' PTime.fst'))
  have hL : PTime fun y : α × ℕ =>
      (List.range (N y.1 + 2)).filter fun r => decide (3 ≤ r) && decide (r < y.2) :=
    (PTime.list_filter hcond).comp' (PTime.id'.pair' hRange)
  have hg : PTime fun z : (α × ℕ) × ℕ => (cfunC (Rh z.1.1) (h z.1.1) z.2 z.1.2, z.1.2, 1) := by
    have hc : PTime fun z : (α × ℕ) × ℕ => cfunC (Rh z.1.1) (h z.1.1) z.2 z.1.2 :=
      ptime_cfunC (R := fun z : (α × ℕ) × ℕ => Rh z.1.1) (h := fun z => h z.1.1)
        (r := fun z => z.2) (q := fun z => z.1.2)
        (hRh.comp' (PTime.fst'.comp' PTime.fst')) (pb_fst (pb_fst hRb))
        (hh.comp' (PTime.fst'.comp' PTime.fst')) PTime.snd' (PTime.snd'.comp' PTime.fst')
    exact hc.pair' ((PTime.snd'.comp' PTime.fst').pair' (PTime.const' 1))
  have hf : PTime fun y : α × ℕ =>
      ((List.range (N y.1 + 2)).filter fun r => decide (3 ≤ r) && decide (r < y.2)).map
        fun r => (cfunC (Rh y.1) (h y.1) r y.2, y.2, 1) := PTime.map' hg hL
  exact (PTime.flatMap' hf (ptime_varPrimes hN hNb hC)).of_eq fun a => rfl

theorem ptime_Ysl {N C Qm Rh M h : α → ℕ} {φ : α → Form} (hN : PTime N)
    (hNb : PolyBdd psize N) (hC : PTime C) (hCb : PolyBdd psize C) (hQm : PTime Qm)
    (hQb : PolyBdd psize Qm) (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hM : PTime M)
    (hh : PTime h) (hφ : PTime φ) :
    PTime fun a => Ysl (N a) (C a) (Qm a) (Rh a) (M a) (h a) (φ a) := by
  have hy : PTime fun y : α × List Lit => yCl (N y.1) (C y.1) (Qm y.1) (Rh y.1) (M y.1) (h y.1) y.2 :=
    ptime_yCl (N := fun y : α × List Lit => N y.1) (C := fun y => C y.1) (Qm := fun y => Qm y.1)
      (Rh := fun y => Rh y.1) (M := fun y => M y.1) (h := fun y => h y.1) (cl := fun y => y.2)
      (hN.comp' PTime.fst') (pb_fst hNb) (hC.comp' PTime.fst') (pb_fst hCb)
      (hQm.comp' PTime.fst') (pb_fst hQb) (hRh.comp' PTime.fst') (pb_fst hRb)
      (hM.comp' PTime.fst') (hh.comp' PTime.fst') PTime.snd'
  exact (PTime.list_append.comp' ((ptime_yUn hN hNb hC hRh hRb hh).pair'
    (PTime.map' hy hφ))).of_eq fun a => rfl

theorem ptime_unaryL {n : α → ℕ} (hn : PTime n) (hb : PolyBdd psize n) :
    PTime fun a => unaryL (n a) :=
  ((PTime.list_map1 (PTime.const' ())).comp' (PTime.list_range hn hb)).of_eq fun a => rfl

end PTclause

/-! ## 4. The whole map -/

section Whole

/-- `C = |u| + 8`. -/
def aC (a : List Unit × Form) : ℕ := a.1.length + 8

theorem ptime_aC : PTime aC := (PTime.list_length.comp' PTime.fst').add' (PTime.const' 8)

theorem pb_aC : PolyBdd psize aC := (pb_len_of (f := fun a : List Unit × Form => a.1) PTime.fst').add
  (PolyBdd.const 8)

lemma aC_ge (a : List Unit × Form) : 8 ≤ aC a := Nat.le_add_left _ _

def aN (a : List Unit × Form) : ℕ := Nlim (aC a)
def aM (a : List Unit × Form) : ℕ := Mc (aC a)
def aH (a : List Unit × Form) : ℕ := hcC (aC a)
def aB (a : List Unit × Form) : ℕ := Bc (aC a)
def aQm (a : List Unit × Form) : ℕ := QB (aC a)
def aRh (a : List Unit × Form) : ℕ := hcC (aC a) * QB (aC a)
def aPs (a : List Unit × Form) : List ℕ := varPrimes (aN a) (aC a)
def aYs (a : List Unit × Form) : List (ℕ × ℕ × ℕ) :=
  Ysl (aN a) (aC a) (aQm a) (aRh a) (aM a) (aH a) a.2

theorem ptime_aN : PTime aN := ptime_Nlim ptime_aC pb_aC
theorem pb_aN : PolyBdd psize aN := pb_Nlim ptime_aC pb_aC
theorem ptime_aM : PTime aM := ptime_Mc ptime_aC pb_aC
theorem pb_aM : PolyBdd psize aM := pb_Mc ptime_aC pb_aC (fun a => by have := aC_ge a; omega)
theorem ptime_aH : PTime aH := ptime_hcC ptime_aC pb_aC (fun a => by have := aC_ge a; omega)
theorem pb_aH : PolyBdd psize aH := pb_hcC ptime_aC pb_aC (fun a => by have := aC_ge a; omega)
theorem ptime_aB : PTime aB := ptime_Bc ptime_aC pb_aC
theorem ptime_aQm : PTime aQm := by
  have hb : PTime fun a : List Unit × Form => bN (aC a) :=
    (((PTime.const' 2).mul' (((PTime.const' 3).mul' ptime_aC).add' (PTime.const' 2))).mul'
      (((PTime.const' 6).mul' ptime_aC).add' (PTime.const' 3))).of_eq fun a => rfl
  have h2 : PTime fun a : List Unit × Form => bN (aC a) + 2 := hb.add' (PTime.const' 2)
  exact ((h2.mul' h2).mul' h2).of_eq fun a => rfl
theorem pb_aQm : PolyBdd psize aQm := pbn pb_QB pb_aC
theorem ptime_aRh : PTime aRh := ptime_aH.mul' ptime_aQm
theorem pb_aRh : PolyBdd psize aRh := pb_aH.mul pb_aQm
theorem ptime_aPs : PTime aPs := ptime_varPrimes ptime_aN pb_aN ptime_aC
theorem ptime_aYs : PTime aYs :=
  ptime_Ysl ptime_aN pb_aN ptime_aC pb_aC ptime_aQm pb_aQm ptime_aRh pb_aRh ptime_aM ptime_aH
    PTime.snd'

/-- The instance of `CxGap2.famV` computed from `(u, φ)`. -/
def xInpOf (a : List Unit × Form) : Inp :=
  (unaryL (aC a), unaryL (aM a), unaryL (aH a), aB a, aPs a, aYs a)

theorem ptime_xInpOf : PTime xInpOf :=
  ((ptime_unaryL ptime_aC pb_aC).pair' ((ptime_unaryL ptime_aM pb_aM).pair'
    ((ptime_unaryL ptime_aH pb_aH).pair' (ptime_aB.pair' (ptime_aPs.pair' ptime_aYs))))).of_eq
    fun a => rfl

/-- **The map of the exponent-1/3 gap reduction**, as a map `(u, φ) ↦ (V, M, C)` (list of speeds
without duplicates, the parameter `M`, and the factor `C = |u| + 8`). -/
def red3 (a : List Unit × Form) : List ℕ × ℕ × ℕ :=
  (dedupL (Inp.famV (xInpOf a)), aM a, aC a)

/-- **`red3` is a `PT` function** (in the stand-in algebra; soundness on Turing machines is not
formalised). -/
theorem ptime_red3 : PTime red3 :=
  ((PTime.dedupL.comp' (ptime_famV.comp' ptime_xInpOf)).pair' (ptime_aM.pair' ptime_aC)).of_eq
    fun a => rfl

/-- The output size of `red3` is polynomial in the input size. -/
theorem red3_psize : ∃ c : ℕ, ∀ a : List Unit × Form, psize (red3 a) ≤ (psize a + c) ^ c :=
  ptime_red3.psize_le

end Whole

#print axioms ptime_rrL
#print axioms ptime_yCl
#print axioms ptime_yUn
#print axioms ptime_xInpOf
#print axioms ptime_red3

end LonelyCxGap
