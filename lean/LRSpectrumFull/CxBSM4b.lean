/-
# BSM: the full compiler and `compile_spec_all` (Stage II-a, block 2, part 5)

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM4` (so every earlier part of block 2).

What this file does.  `compileBody'` compiles every one of the 19 constructors of `Code`.  On the
terms of `Code.Simple` (no loop constructor) it agrees with the compiler `compileBody` of block 1
(`compileBody'_eq_of_simple`), so nothing proved there is bypassed.  For the loop constructors it uses
the programs of the earlier parts of block 2:

* `mapP f`: `mapProg` of the compiled body of `f`;
* `sumL`, `prodL`, `joinL`, `enumL`: `sumProg`, `prodProg`, `joinProg`, `enumProg`;
* `iter c g h cnt`: `iterProg c` of the compiled bodies of `g`, `h`, `cnt`.

* `bs_all`: for every term, `BS (compileBody' e) e.eval` (the program, run on `x :: r`, leaves
  `e.eval x :: r`, with a weight bounded by a polynomial in `x.size`).
* `compile_spec_all`: the statement of block 1 for ALL of `Code`.
* `PT_compile`: every function of the class `PT` is computed by a BSM program in polynomially many
  weighted steps.

What is not done.  The weights are those of `Instr.eff`: the arithmetic instructions `add`, `sub`,
`mul`, `div`, `sz` are still weighted primitives (to be replaced by bit programs), and nothing here
mentions a Turing machine.
-/
import LRSpectrumFull.CxBSM4

namespace LonelyCx
namespace BSM

/-! ## 1. The compiler for all of `Code` -/

/-- Compiler for every constructor of `Code`.  The first thirteen cases are those of `compileBody`
(the structural cases phrased through `pairBody` and `condBody`). -/
def compileBody' : Code → List Instr
  | .id => []
  | .const d => Instr.drop :: constD d
  | .fst => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.roll 1, Instr.drop]
  | .snd => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.drop]
  | .pair f g => pairBody (compileBody' f) (compileBody' g)
  | .comp f g => compileBody' g ++ compileBody' f
  | .add => [Instr.add]
  | .sub => [Instr.sub]
  | .mul => [Instr.mul]
  | .div => [Instr.div]
  | .sz => [Instr.sz]
  | .isPair => caseLP [Instr.drop, Instr.zero] [Instr.drop, Instr.zero, Instr.bit true]
  | .cond c f g => condBody (compileBody' c) (compileBody' f) (compileBody' g)
  | .mapP f => mapProg (compileBody' f)
  | .sumL => sumProg
  | .prodL => prodProg
  | .joinL => joinProg
  | .enumL => enumProg
  | .iter c g h cnt => iterProg c (compileBody' g) (compileBody' h) (compileBody' cnt)

/-- The flat program for all of `Code`: body followed by `halt`. -/
def compile' (e : Code) : List Instr := compileBody' e ++ [Instr.halt]

/-- On loop-free terms the new compiler is the one of block 1. -/
theorem compileBody'_eq_of_simple : ∀ e : Code, e.Simple → compileBody' e = compileBody e
  | .id, _ => rfl
  | .const _, _ => rfl
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .pair f g, ⟨hf, hg⟩ => by
    simp only [compileBody', compileBody, pairBody, compileBody'_eq_of_simple f hf,
      compileBody'_eq_of_simple g hg]
  | .comp f g, ⟨hf, hg⟩ => by
    simp only [compileBody', compileBody, compileBody'_eq_of_simple f hf,
      compileBody'_eq_of_simple g hg]
  | .add, _ => rfl
  | .sub, _ => rfl
  | .mul, _ => rfl
  | .div, _ => rfl
  | .sz, _ => rfl
  | .isPair, _ => rfl
  | .cond c f g, ⟨hc, hf, hg⟩ => by
    simp only [compileBody', compileBody, condBody, compileBody'_eq_of_simple c hc,
      compileBody'_eq_of_simple f hf, compileBody'_eq_of_simple g hg]
  | .mapP _, h => h.elim
  | .sumL, h => h.elim
  | .prodL, h => h.elim
  | .joinL, h => h.elim
  | .enumL, h => h.elim
  | .iter _ _ _ _, h => h.elim

theorem compile'_eq_of_simple (e : Code) (he : e.Simple) : compile' e = compile e := by
  simp only [compile', compile, compileBody'_eq_of_simple e he]

/-! ## 2. Specification of every constructor -/

/-- Block-level correctness and polynomial weight for EVERY term. -/
theorem bs_all : ∀ e : Code, BS (compileBody' e) e.eval
  | .id => BS.of_sp sp_id
  | .const d => BS.of_sp (sp_const d)
  | .fst => BS.of_sp sp_fst
  | .snd => BS.of_sp sp_snd
  | .pair f g => BS.pair (bs_all f) (bs_all g) (Code.pt g).size_le
  | .comp f g => BS.comp (f := f.eval) (g := g.eval) (bs_all f) (bs_all g) (Code.pt g).size_le
  | .add => BS.of_sp sp_add
  | .sub => BS.of_sp sp_sub
  | .mul => BS.of_sp sp_mul
  | .div => BS.of_sp sp_div
  | .sz => BS.of_sp sp_sz
  | .isPair => BS.of_sp sp_isPair
  | .cond c f g => BS.cond (bs_all c) (bs_all f) (bs_all g) (Code.pt c).size_le
  | .mapP f => bs_mapP (bs_all f) (Code.pt f)
  | .sumL => bs_sumL
  | .prodL => bs_prodL
  | .joinL => bs_joinL
  | .enumL => bs_enumL
  | .iter c g h cnt =>
      bs_iter (bs_all g) (bs_all h) (bs_all cnt) (Code.pt g) (Code.pt h) (Code.pt cnt)

/-- **Compilation theorem for all of `Code`.**  For every term `e` there is a constant `c` such that
for every argument `x` and every rest of stack `r`, the flat program `compile' e` runs from `x :: r`
to `e.eval x :: r` and halts, with total weight at most `(x.size + c)^c`.  The weights are those of
`Instr.eff`; this is a statement about the stack machine, not about Turing machines. -/
theorem compile_spec_all (e : Code) : ∃ c : ℕ, ∀ (x : D) (r : List D),
    ∃ w ≤ (x.size + c) ^ c, RunsW (compile' e) (x :: r) (e.eval x :: r) w := by
  obtain ⟨W, ⟨c, hc⟩, h⟩ := bs_all e
  refine ⟨c, fun x r => ?_⟩
  obtain ⟨w, hw, hb⟩ := h x r
  exact ⟨w, hw.trans (hc x), hb.runsW⟩

/-- Every function of the class `PT` is computed by a BSM program with polynomial weight. -/
theorem PT_compile {f : D → D} (hf : PT f) : ∃ (P : List Instr) (c : ℕ), ∀ (x : D) (r : List D),
    ∃ w ≤ (x.size + c) ^ c, RunsW P (x :: r) (f x :: r) w := by
  obtain ⟨e, rfl⟩ := hf.exists_code
  obtain ⟨c, hc⟩ := compile_spec_all e
  exact ⟨compile' e, c, hc⟩

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.compileBody'_eq_of_simple
#print axioms LonelyCx.BSM.bs_all
#print axioms LonelyCx.BSM.compile_spec_all
#print axioms LonelyCx.BSM.PT_compile
