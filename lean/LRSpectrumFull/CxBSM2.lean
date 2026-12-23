/-
# Compiling the first constructors of `Code` to the stack machine BSM (Stage II-a, block 1)

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxBSM` (machine, composition and frame lemmas) and `CxCost` (`Code`, `Code.eval`).

What this file does.  `compileBody : Code → List Instr` translates a term into BSM code that expects
the argument `x` on top of the stack and leaves `e.eval x` in its place.  This block handles the
constructors `id, const, fst, snd, isPair, pair, comp, cond` and the five arithmetic constructors
`add, sub, mul, div, sz` (the latter as single weighted primitive instructions, to be replaced by bit
programs in a later block).  The loop constructors `mapP, sumL, prodL, joinL, enumL, iter` compile to
the placeholder `[halt]` and are excluded by the predicate `Code.Simple`.

* `constNat`, `constD`: building a constant tree, `Block (constD d) S (d :: S) d.size`.
* `compile_blocks`: for a `Simple` term, running the body on `[x]` yields `[e.eval x]` with a weight
  bounded by a polynomial in `x.size` (`PolyBdd D.size`); the frame lemma lifts this to `x :: r`.
* `compile_spec`: the final statement, for the flat program `compile e = compileBody e ++ [halt]`:
  there is `c` such that for all `x`, `r` some `w ≤ (x.size + c)^c` has
  `RunsW (compile e) (x :: r) (e.eval x :: r) w`.

What is not done.  Loops (`mapP, sumL, prodL, joinL, enumL, iter`); arithmetic as bit programs; any
Turing machine.  The weights are those of `Instr.eff`; they are a definition, not a machine.
-/
import LRSpectrumFull.CxBSM
import LRSpectrumFull.CxCost

namespace LonelyCx
namespace BSM

/-! ## 1. Prepending an instruction; constants -/

theorem Block.cons {i : Instr} {P : List Instr} {S S1 T : List D} {w1 w2 : ℕ}
    (hi : i.eff S = some (S1, w1, 1)) (h : Block P S1 T w2) : Block (i :: P) S T (w1 + w2) :=
  Block.append (Block.single hi) h

/-- Instructions building the leaf `n a` on top of the stack: `zero`, then one `bit` per binary digit
from the most significant one. -/
def constNat (a : ℕ) : List Instr :=
  if _h : a = 0 then [Instr.zero] else constNat a.div2 ++ [Instr.bit a.bodd]
termination_by a
decreasing_by rw [Nat.div2_val]; omega

theorem constNat_block (a : ℕ) : ∀ S : List D, Block (constNat a) S (D.n a :: S) (Nat.size a + 1) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro S
    have e : constNat a = if _h : a = 0 then [Instr.zero] else constNat a.div2 ++ [Instr.bit a.bodd] := by
      rw [constNat]
    by_cases h : a = 0
    · subst h
      rw [e, dif_pos rfl]
      exact Block.single (by simp [Instr.eff, Nat.size_zero])
    · rw [e, dif_neg h]
      have hlt : a.div2 < a := by rw [Nat.div2_val]; omega
      have h1 := ih a.div2 hlt S
      have h2 : Block [Instr.bit a.bodd] (D.n a.div2 :: S) (D.n a :: S) 1 :=
        Block.single (by simp [Instr.eff, Nat.bit_bodd_div2])
      have hsz : Nat.size a = Nat.size a.div2 + 1 := by
        have hne : Nat.bit a.bodd a.div2 ≠ 0 := by rw [Nat.bit_bodd_div2]; exact h
        have := Nat.size_bit hne
        rw [Nat.bit_bodd_div2] at this
        omega
      have := Block.append h1 h2
      rw [hsz]
      exact this

/-- Instructions building the tree `d` on top of the stack. -/
def constD : D → List Instr
  | D.n a => constNat a
  | D.p a b => constD b ++ (constD a ++ [Instr.pair])

theorem constD_block (d : D) : ∀ S : List D, Block (constD d) S (d :: S) d.size := by
  induction d with
  | n a => intro S; simpa [constD, D.size] using constNat_block a S
  | p a b iha ihb =>
    intro S
    have h := Block.append (ihb S) (Block.append (iha (b :: S))
      (Block.single (i := Instr.pair) (S := a :: b :: S) (T := D.p a b :: S) (w := 1) rfl))
    have e : (D.p a b).size = b.size + (a.size + 1) := by simp [D.size]; omega
    have e2 : constD (D.p a b) = constD b ++ (constD a ++ [Instr.pair]) := rfl
    rw [e, e2]
    exact h

/-! ## 2. The compiler -/

/-- The fragment compiled in this block: no loop constructor. -/
def _root_.LonelyCx.Code.Simple : Code → Prop
  | .id => True
  | .const _ => True
  | .fst => True
  | .snd => True
  | .pair f g => f.Simple ∧ g.Simple
  | .comp f g => f.Simple ∧ g.Simple
  | .add => True
  | .sub => True
  | .mul => True
  | .div => True
  | .sz => True
  | .isPair => True
  | .cond c f g => c.Simple ∧ f.Simple ∧ g.Simple
  | .mapP _ => False
  | .sumL => False
  | .prodL => False
  | .joinL => False
  | .enumL => False
  | .iter _ _ _ _ => False

/-- Straight-line (with forward jumps) BSM code for a term; the argument is on top of the stack and
is replaced by the value.  Loop constructors compile to the placeholder `[halt]` (excluded by
`Code.Simple`). -/
def compileBody : Code → List Instr
  | .id => []
  | .const d => Instr.drop :: constD d
  | .fst => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.roll 1, Instr.drop]
  | .snd => caseLP [Instr.drop, Instr.zero] [Instr.unpair, Instr.drop]
  | .pair f g =>
      Instr.dup 0 :: (compileBody g ++ (Instr.roll 1 :: (compileBody f ++ [Instr.pair])))
  | .comp f g => compileBody g ++ compileBody f
  | .add => [Instr.add]
  | .sub => [Instr.sub]
  | .mul => [Instr.mul]
  | .div => [Instr.div]
  | .sz => [Instr.sz]
  | .isPair => caseLP [Instr.drop, Instr.zero] [Instr.drop, Instr.zero, Instr.bit true]
  | .cond c f g =>
      Instr.dup 0 :: (compileBody c ++
        caseZ (Instr.drop :: compileBody g) (Instr.drop :: compileBody f))
  | .mapP _ => [Instr.halt]
  | .sumL => [Instr.halt]
  | .prodL => [Instr.halt]
  | .joinL => [Instr.halt]
  | .enumL => [Instr.halt]
  | .iter _ _ _ _ => [Instr.halt]

/-- The flat program: body followed by `halt`. -/
def compile (e : Code) : List Instr := compileBody e ++ [Instr.halt]

/-- The block-level statement for a term: running the body on `[x]` leaves `[e.eval x]`, at a weight
bounded by a polynomial in `x.size`. -/
def Sp (e : Code) : Prop :=
  ∃ W : D → ℕ, PolyBdd D.size W ∧
    ∀ x : D, ∃ w ≤ W x, Block (compileBody e) [x] [e.eval x] w

theorem Sp.lift {e : Code} (h : Sp e) :
    ∃ W : D → ℕ, PolyBdd D.size W ∧
      ∀ (x : D) (r : List D), ∃ w ≤ W x, Block (compileBody e) (x :: r) (e.eval x :: r) w := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W, hW, fun x r => ?_⟩
  obtain ⟨w, hw, hb⟩ := h x
  exact ⟨w, hw, hb.frame r⟩

/-! ## 3. The constructors -/

theorem hs_poly : PolyBdd D.size fun x : D => x.size + 1 :=
  PolyBdd.self.add (PolyBdd.const 1)

theorem sp_id : Sp Code.id :=
  ⟨fun _ => 0, PolyBdd.const 0, fun _ => ⟨0, le_rfl, Block.nil _⟩⟩

theorem sp_const (d : D) : Sp (Code.const d) := by
  refine ⟨fun x => (1 + x.size) + d.size, ?_, fun x => ?_⟩
  · exact ((PolyBdd.const 1).add PolyBdd.self).add (PolyBdd.const d.size)
  · refine ⟨(1 + x.size) + d.size, le_rfl, ?_⟩
    have h1 : Block [Instr.drop] [x] [] (1 + x.size) := Block.single rfl
    have := Block.append h1 (constD_block d [])
    exact this

theorem sp_fst : Sp Code.fst := by
  refine ⟨fun x => 2 * x.size + 6, ?_, fun x => ?_⟩
  · exact ((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 6)
  · cases x with
    | n a =>
      have hL : Block [Instr.drop, Instr.zero] [D.n a] [D.n 0] (1 + (D.n a).size + 1) :=
        Block.cons (S1 := []) rfl (Block.single rfl)
      refine ⟨1 + (1 + (D.n a).size + 1) + 1, ?_, caseLP_leaf hL⟩
      simp [D.size]; omega
    | p a b =>
      have hP : Block [Instr.unpair, Instr.roll 1, Instr.drop] [D.p a b] [a]
          (1 + ((1 + (a.size + b.size)) + (1 + b.size))) := by
        refine Block.cons (S1 := [a, b]) rfl (Block.cons (S1 := [b, a]) ?_ (Block.single rfl))
        simp [Instr.eff, topw]
      refine ⟨1 + (1 + ((1 + (a.size + b.size)) + (1 + b.size))), ?_, caseLP_pair hP⟩
      simp [D.size]; omega

theorem sp_snd : Sp Code.snd := by
  refine ⟨fun x => 2 * x.size + 6, ?_, fun x => ?_⟩
  · exact ((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 6)
  · cases x with
    | n a =>
      have hL : Block [Instr.drop, Instr.zero] [D.n a] [D.n 0] (1 + (D.n a).size + 1) :=
        Block.cons (S1 := []) rfl (Block.single rfl)
      refine ⟨1 + (1 + (D.n a).size + 1) + 1, ?_, caseLP_leaf hL⟩
      simp [D.size]; omega
    | p a b =>
      have hP : Block [Instr.unpair, Instr.drop] [D.p a b] [b] (1 + (1 + a.size)) :=
        Block.cons (S1 := [a, b]) rfl (Block.single rfl)
      refine ⟨1 + (1 + (1 + a.size)), ?_, caseLP_pair hP⟩
      simp [D.size]; omega

theorem sp_isPair : Sp Code.isPair := by
  refine ⟨fun x => 2 * x.size + 6, ?_, fun x => ?_⟩
  · exact ((PolyBdd.const 2).mul PolyBdd.self).add (PolyBdd.const 6)
  · cases x with
    | n a =>
      have hL : Block [Instr.drop, Instr.zero] [D.n a] [D.n 0] (1 + (D.n a).size + 1) :=
        Block.cons (S1 := []) rfl (Block.single rfl)
      refine ⟨1 + (1 + (D.n a).size + 1) + 1, ?_, caseLP_leaf hL⟩
      simp [D.size]; omega
    | p a b =>
      have hP : Block [Instr.drop, Instr.zero, Instr.bit true] [D.p a b] [D.n 1]
          (1 + (D.p a b).size + (1 + 1)) :=
        Block.cons (S1 := []) rfl (Block.cons (S1 := [D.n 0]) rfl (Block.single (by
          simp [Instr.eff, Nat.bit])))
      refine ⟨1 + (1 + (D.p a b).size + (1 + 1)), ?_, caseLP_pair hP⟩
      simp [D.size]; omega

theorem sp_pair {f g : Code} (hf : Sp f) (hg : Sp g) : Sp (Code.pair f g) := by
  obtain ⟨Wf, hWf, hf⟩ := hf.lift
  obtain ⟨Wg, hWg, hg⟩ := hg.lift
  have hgs : PolyBdd D.size fun x : D => (g.eval x).size := (Code.pt g).size_le
  refine ⟨fun x => (1 + x.size) + (Wg x + ((1 + ((g.eval x).size + x.size)) + (Wf x + 1))), ?_,
    fun x => ?_⟩
  · exact ((PolyBdd.const 1).add PolyBdd.self).add
      (hWg.add (((PolyBdd.const 1).add (hgs.add PolyBdd.self)).add (hWf.add (PolyBdd.const 1))))
  · obtain ⟨w1, hw1, b1⟩ := hg x [x]
    obtain ⟨w2, hw2, b2⟩ := hf x [g.eval x]
    have i1 : (Instr.dup 0).eff [x] = some ([x, x], 1 + x.size, 1) := by simp [Instr.eff, topw]
    have i2 : (Instr.roll 1).eff [g.eval x, x] =
        some ([x, g.eval x], 1 + ((g.eval x).size + x.size), 1) := by simp [Instr.eff, topw]
    have i3 : Instr.pair.eff [f.eval x, g.eval x] =
        some ([D.p (f.eval x) (g.eval x)], 1, 1) := rfl
    have chain := Block.cons i1 (Block.append b1 (Block.cons i2 (Block.append b2 (Block.single i3))))
    refine ⟨_, ?_, chain⟩
    dsimp only
    omega

theorem sp_comp {f g : Code} (hf : Sp f) (hg : Sp g) : Sp (Code.comp f g) := by
  obtain ⟨Wf, hWf, hf⟩ := hf
  obtain ⟨Wg, hWg, hg⟩ := hg
  have hgs : PolyBdd D.size fun x : D => D.size (g.eval x) := (Code.pt g).size_le
  refine ⟨fun x => Wg x + Wf (g.eval x), hWg.add (hWf.comp hgs), fun x => ?_⟩
  obtain ⟨w1, hw1, b1⟩ := hg x
  obtain ⟨w2, hw2, b2⟩ := hf (g.eval x)
  exact ⟨w1 + w2, by dsimp only; omega, Block.append b1 b2⟩

theorem sp_cond {c f g : Code} (hc : Sp c) (hf : Sp f) (hg : Sp g) : Sp (Code.cond c f g) := by
  obtain ⟨Wc, hWc, hc⟩ := hc.lift
  obtain ⟨Wf, hWf, hf⟩ := hf.lift
  obtain ⟨Wg, hWg, hg⟩ := hg.lift
  have hcs : PolyBdd D.size fun x : D => (c.eval x).size := (Code.pt c).size_le
  refine ⟨fun x => (1 + x.size) + (Wc x + (((c.eval x).size + 6) + (Wg x + Wf x))), ?_, fun x => ?_⟩
  · exact ((PolyBdd.const 1).add PolyBdd.self).add
      (hWc.add ((hcs.add (PolyBdd.const 6)).add (hWg.add hWf)))
  · obtain ⟨w0, hw0, b0⟩ := hc x [x]
    have i1 : (Instr.dup 0).eff [x] = some ([x, x], 1 + x.size, 1) := by simp [Instr.eff, topw]
    have h0 : (D.n 0).size = 1 := by simp [D.size]
    by_cases hcx : c.eval x = D.n 0
    · obtain ⟨w1, hw1, b1⟩ := hg x []
      have ev : (Code.cond c f g).eval x = g.eval x := by simp [Code.eval, hcx]
      have j1 : Instr.drop.eff (D.n 0 :: [x]) = some ([x], 1 + (D.n 0).size, 1) := rfl
      have bz : Block (Instr.drop :: compileBody g) (D.n 0 :: [x]) [g.eval x] _ :=
        Block.cons j1 b1
      rw [hcx] at b0
      have chain := Block.cons i1 (Block.append b0
        (caseZ_zero (F := Instr.drop :: compileBody f) bz))
      rw [ev]
      refine ⟨_, ?_, chain⟩
      dsimp only
      omega
    · obtain ⟨w1, hw1, b1⟩ := hf x []
      have ev : (Code.cond c f g).eval x = f.eval x := by simp [Code.eval, hcx]
      have j1 : Instr.drop.eff (c.eval x :: [x]) = some ([x], 1 + (c.eval x).size, 1) := rfl
      have bz : Block (Instr.drop :: compileBody f) (c.eval x :: [x]) [f.eval x] _ :=
        Block.cons j1 b1
      have chain := Block.cons i1 (Block.append b0
        (caseZ_ne (Z := Instr.drop :: compileBody g) hcx bz))
      rw [ev]
      refine ⟨_, ?_, chain⟩
      dsimp only
      omega

theorem sp_add : Sp Code.add :=
  ⟨fun x => x.size + 1, hs_poly, fun x => ⟨x.size + 1, le_rfl, Block.single rfl⟩⟩

theorem sp_sub : Sp Code.sub :=
  ⟨fun x => x.size + 1, hs_poly, fun x => ⟨x.size + 1, le_rfl, Block.single rfl⟩⟩

theorem sp_mul : Sp Code.mul :=
  ⟨fun x => (x.size + 1) * (x.size + 1), hs_poly.mul hs_poly,
    fun x => ⟨(x.size + 1) * (x.size + 1), le_rfl, Block.single rfl⟩⟩

theorem sp_div : Sp Code.div :=
  ⟨fun x => (x.size + 1) * (x.size + 1), hs_poly.mul hs_poly,
    fun x => ⟨(x.size + 1) * (x.size + 1), le_rfl, Block.single rfl⟩⟩

theorem sp_sz : Sp Code.sz :=
  ⟨fun x => (x.size + 1) * (x.size + 1), hs_poly.mul hs_poly,
    fun x => ⟨(x.size + 1) * (x.size + 1), le_rfl, Block.single rfl⟩⟩

/-! ## 4. The compilation theorem -/

/-- Block-level correctness and polynomial weight for every term of the first-block fragment. -/
theorem compile_blocks : ∀ e : Code, e.Simple → Sp e
  | .id, _ => sp_id
  | .const d, _ => sp_const d
  | .fst, _ => sp_fst
  | .snd, _ => sp_snd
  | .pair f g, ⟨hf, hg⟩ => sp_pair (compile_blocks f hf) (compile_blocks g hg)
  | .comp f g, ⟨hf, hg⟩ => sp_comp (compile_blocks f hf) (compile_blocks g hg)
  | .add, _ => sp_add
  | .sub, _ => sp_sub
  | .mul, _ => sp_mul
  | .div, _ => sp_div
  | .sz, _ => sp_sz
  | .isPair, _ => sp_isPair
  | .cond c f g, ⟨hc, hf, hg⟩ =>
      sp_cond (compile_blocks c hc) (compile_blocks f hf) (compile_blocks g hg)
  | .mapP _, h => h.elim
  | .sumL, h => h.elim
  | .prodL, h => h.elim
  | .joinL, h => h.elim
  | .enumL, h => h.elim
  | .iter _ _ _ _, h => h.elim

/-- **Compilation theorem** (first block).  For a term `e` without loop constructors there is a
constant `c` such that for every argument `x` and every rest of stack `r`, the flat program
`compile e` runs from `x :: r` to `e.eval x :: r` and halts, with total weight at most
`(x.size + c)^c`.  The stack below the argument is untouched (frame property). -/
theorem compile_spec (e : Code) (he : e.Simple) : ∃ c : ℕ, ∀ (x : D) (r : List D),
    ∃ w ≤ (x.size + c) ^ c, RunsW (compile e) (x :: r) (e.eval x :: r) w := by
  obtain ⟨W, ⟨c, hc⟩, h⟩ := (compile_blocks e he).lift
  refine ⟨c, fun x r => ?_⟩
  obtain ⟨w, hw, hb⟩ := h x r
  exact ⟨w, hw.trans (hc x), hb.runsW⟩

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.Reach.frame
#print axioms LonelyCx.BSM.Reach.embed
#print axioms LonelyCx.BSM.Block.append
#print axioms LonelyCx.BSM.constD_block
#print axioms LonelyCx.BSM.compile_blocks
#print axioms LonelyCx.BSM.compile_spec
