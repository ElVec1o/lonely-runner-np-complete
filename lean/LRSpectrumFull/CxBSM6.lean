/-
# BSM bit programs, part 6: the compiler with `add` and `sub` replaced by bit programs
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM5e` (and through it the machine, the loop combinators and `compile'`).

What this file does.
* `isPrim`, `noArith P`: the five weighted arithmetic instructions `add`, `sub`, `mul`, `div`,
  `sz`; `noArith P = true` says the instruction list `P` contains none of them.
* `noArith_addProg`, `noArith_subProg`: the two bit programs of this block use none of them.
* `compileBody''`, `compile''`: the compiler of `CxBSM4b` (`compileBody'`, `compile'`) with the two
  leaf cases `Code.add` and `Code.sub` compiled to `addProg` and `subProg`.
* `bs_all''`, `compile_spec_all''`: the compilation theorem for every term, with polynomial weight,
  for the new compiler.
* `Code.NoPrim e`: `e` is built from `id`, `const`, `fst`, `snd`, `isPair`, `add`, `sub`, `pair`,
  `comp`, `cond`, `joinL` (none of `mul`, `div`, `sz`, `sumL`, `prodL`, `enumL`, `mapP`, `iter`).
* `compileBody''_noArith`, `compile_spec_noarith_addsub`: for such `e` the compiled program contains
  no weighted arithmetic instruction at all, and still computes `e.eval` with polynomial weight.

What is not done.  The programs for `mul`, `div`, `sz`, `sumL`, `prodL`, `enumL`, `iter` (and the
clock terms inside `iter`) still use primitives; those are the later blocks of Stage II-b.  Nothing
here mentions a Turing machine.
-/
import LRSpectrumFull.CxBSM5e

namespace LonelyCx
namespace BSM

/-! ## 1. Instruction lists without weighted arithmetic -/

def isPrim : Instr → Bool
  | .add => true
  | .sub => true
  | .mul => true
  | .div => true
  | .sz => true
  | _ => false

/-- The list has none of the five weighted arithmetic instructions. -/
def noArith (P : List Instr) : Bool := P.all fun i => !isPrim i

theorem noArith_append (P Q : List Instr) : noArith (P ++ Q) = (noArith P && noArith Q) := by
  simp [noArith, List.all_append]

theorem noArith_cons (i : Instr) (P : List Instr) :
    noArith (i :: P) = (!isPrim i && noArith P) := by
  simp [noArith]

theorem noArith_addProg : noArith addProg = true := by decide +kernel

theorem noArith_subProg : noArith subProg = true := by decide +kernel

/-! ## 2. The compiler with bit programs for `add` and `sub` -/

def compileBody'' : Code → List Instr
  | .id => []
  | .const d => Instr.drop :: constD d
  | .fst => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.roll 1, Instr.drop]
  | .snd => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.drop]
  | .pair f g => pairBody (compileBody'' f) (compileBody'' g)
  | .comp f g => compileBody'' g ++ compileBody'' f
  | .add => addProg
  | .sub => subProg
  | .mul => [Instr.mul]
  | .div => [Instr.div]
  | .sz => [Instr.sz]
  | .isPair => caseLP [Instr.drop, Instr.zero] [Instr.drop, Instr.zero, Instr.bit true]
  | .cond c f g => condBody (compileBody'' c) (compileBody'' f) (compileBody'' g)
  | .mapP f => mapProg (compileBody'' f)
  | .sumL => sumProg
  | .prodL => prodProg
  | .joinL => joinProg
  | .enumL => enumProg
  | .iter c g h cnt => iterProg c (compileBody'' g) (compileBody'' h) (compileBody'' cnt)

def compile'' (e : Code) : List Instr := compileBody'' e ++ [Instr.halt]

theorem polyBdd_120 : PolyBdd D.size fun x : D => 120 * (x.size + 1) ^ 2 :=
  PolyBdd.of_le (fun x => le_of_eq (by ring)) ((PolyBdd.const 120).mul (hs_poly.mul hs_poly))

theorem bs_addProg : BS addProg Code.add.eval :=
  ⟨fun x => 120 * (x.size + 1) ^ 2, polyBdd_120, fun x r => addProg_spec x r⟩

theorem bs_subProg : BS subProg Code.sub.eval :=
  ⟨fun x => 120 * (x.size + 1) ^ 2, polyBdd_120, fun x r => subProg_spec x r⟩

/-- Block-level correctness and polynomial weight for every term, new compiler. -/
theorem bs_all'' : ∀ e : Code, BS (compileBody'' e) e.eval
  | .id => BS.of_sp sp_id
  | .const d => BS.of_sp (sp_const d)
  | .fst => BS.of_sp sp_fst
  | .snd => BS.of_sp sp_snd
  | .pair f g => BS.pair (bs_all'' f) (bs_all'' g) (Code.pt g).size_le
  | .comp f g => BS.comp (f := f.eval) (g := g.eval) (bs_all'' f) (bs_all'' g) (Code.pt g).size_le
  | .add => bs_addProg
  | .sub => bs_subProg
  | .mul => BS.of_sp sp_mul
  | .div => BS.of_sp sp_div
  | .sz => BS.of_sp sp_sz
  | .isPair => BS.of_sp sp_isPair
  | .cond c f g => BS.cond (bs_all'' c) (bs_all'' f) (bs_all'' g) (Code.pt c).size_le
  | .mapP f => bs_mapP (bs_all'' f) (Code.pt f)
  | .sumL => bs_sumL
  | .prodL => bs_prodL
  | .joinL => bs_joinL
  | .enumL => bs_enumL
  | .iter c g h cnt =>
      bs_iter (bs_all'' g) (bs_all'' h) (bs_all'' cnt) (Code.pt g) (Code.pt h) (Code.pt cnt)

/-- **Compilation theorem, bit programs for `add` and `sub`.**  Same statement as
`compile_spec_all`, for the program `compile'' e`. -/
theorem compile_spec_all'' (e : Code) : ∃ c : ℕ, ∀ (x : D) (r : List D),
    ∃ w ≤ (x.size + c) ^ c, RunsW (compile'' e) (x :: r) (e.eval x :: r) w := by
  obtain ⟨W, ⟨c, hc⟩, h⟩ := bs_all'' e
  refine ⟨c, fun x r => ?_⟩
  obtain ⟨w, hw, hb⟩ := h x r
  exact ⟨w, hw.trans (hc x), hb.runsW⟩

/-! ## 3. Terms whose program has no weighted arithmetic instruction -/

/-- Terms built from constructors whose compiled program is free of the five primitives. -/
def _root_.LonelyCx.Code.NoPrim : Code → Prop
  | .id => True
  | .const _ => True
  | .fst => True
  | .snd => True
  | .pair f g => f.NoPrim ∧ g.NoPrim
  | .comp f g => f.NoPrim ∧ g.NoPrim
  | .add => True
  | .sub => True
  | .mul => False
  | .div => False
  | .sz => False
  | .isPair => True
  | .cond c f g => c.NoPrim ∧ f.NoPrim ∧ g.NoPrim
  | .mapP _ => False
  | .sumL => False
  | .prodL => False
  | .joinL => True
  | .enumL => False
  | .iter _ _ _ _ => False

theorem noArith_constNat (a : ℕ) : noArith (constNat a) = true := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    unfold constNat
    by_cases h : a = 0
    · simp [h, noArith, isPrim]
    · rw [dif_neg h, noArith_append]
      have := ih a.div2 (by rw [Nat.div2_val]; omega)
      rw [this]
      simp [noArith, isPrim]

theorem noArith_constD : ∀ d : D, noArith (constD d) = true := by
  intro d
  induction d with
  | n a =>
    simp only [constD]
    exact noArith_constNat a
  | p a b iha ihb =>
    simp only [constD, noArith_append, iha, ihb]
    simp [noArith, isPrim]

theorem noArith_caseLP (L P : List Instr) :
    noArith (caseLP L P) = (noArith L && noArith P) := by
  simp [caseLP, branch, noArith, isPrim, List.all_append]

theorem noArith_caseZ (Z F : List Instr) :
    noArith (caseZ Z F) = (noArith Z && noArith F) := by
  simp [caseZ, branch, noArith, isPrim, List.all_append]

theorem noArith_joinProg : noArith joinProg = true := by decide +kernel

theorem compileBody''_noArith : ∀ e : Code, e.NoPrim → noArith (compileBody'' e) = true
  | .id, _ => by simp [compileBody'', noArith]
  | .const d, _ => by
      simp only [compileBody'']
      rw [noArith_cons, noArith_constD]; simp [isPrim]
  | .fst, _ => by
      simp only [compileBody'']
      rw [noArith_caseLP]
      try simp [noArith, isPrim]
  | .snd, _ => by
      simp only [compileBody'']
      rw [noArith_caseLP]
      try simp [noArith, isPrim]
  | .pair f g, ⟨hf, hg⟩ => by
      simp only [compileBody'', pairBody, noArith_cons, noArith_append]
      rw [compileBody''_noArith f hf, compileBody''_noArith g hg]
      simp [isPrim, noArith]
  | .comp f g, ⟨hf, hg⟩ => by
      simp only [compileBody'', noArith_append]
      rw [compileBody''_noArith f hf, compileBody''_noArith g hg]; rfl
  | .add, _ => noArith_addProg
  | .sub, _ => noArith_subProg
  | .isPair, _ => by
      simp only [compileBody'']
      rw [noArith_caseLP]
      try simp [noArith, isPrim]
  | .cond c f g, ⟨hc, hf, hg⟩ => by
      simp only [compileBody'', condBody, noArith_cons, noArith_append, noArith_caseZ]
      rw [compileBody''_noArith c hc, compileBody''_noArith f hf, compileBody''_noArith g hg]
      simp [isPrim, noArith]
  | .joinL, _ => noArith_joinProg
  | .mul, h => h.elim
  | .div, h => h.elim
  | .sz, h => h.elim
  | .mapP _, h => h.elim
  | .sumL, h => h.elim
  | .prodL, h => h.elim
  | .enumL, h => h.elim
  | .iter _ _ _ _, h => h.elim

/-- **Block 1 deliverable.**  For a term built from the constructors in `Code.NoPrim`, the compiled
program contains none of the weighted arithmetic instructions `add`, `sub`, `mul`, `div`, `sz`
(plus `halt` at the end), and it computes `e.eval` with polynomial weight. -/
theorem compile_spec_noarith_addsub (e : Code) (he : e.NoPrim) :
    noArith (compile'' e) = true ∧ ∃ c : ℕ, ∀ (x : D) (r : List D),
      ∃ w ≤ (x.size + c) ^ c, RunsW (compile'' e) (x :: r) (e.eval x :: r) w := by
  refine ⟨?_, compile_spec_all'' e⟩
  simp only [compile'', noArith_append, compileBody''_noArith e he]
  simp [noArith, isPrim]

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.noArith_addProg
#print axioms LonelyCx.BSM.noArith_subProg
#print axioms LonelyCx.BSM.bs_all''
#print axioms LonelyCx.BSM.compile_spec_all''
#print axioms LonelyCx.BSM.compile_spec_noarith_addsub
