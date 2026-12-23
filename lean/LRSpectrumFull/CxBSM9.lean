/-
# BSM: the compiler without weighted arithmetic, for ALL constructors (Stage II-b, block 2, part 4)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM8c` (`divProg`), `CxBSM7c` (`szProg`), `CxBSM7b` (`mulProg`), `CxBSM7` (the expansion
`Rep.ex`), `CxBSM4b` (the compiler `compile'` of all 19 constructors of `Code`), `CxBSM6` (`addProg`,
`subProg`, `noArith`).

What this file does.  `R0` collects the five bit programs `addProg`, `subProg`, `mulProg`, `divProg`,
`szProg`.  `compile''' e = R0.ex (compile' e)` is the compiled program of block 2 with every weighted
arithmetic instruction (`add`, `sub`, `mul`, `div`, `sz`) replaced by its bit program and every
jump offset rewritten (`CxBSM7`).  Since the expansion is a statement about arbitrary programs, it
covers the loop constructors (`mapP`, `sumL`, `prodL`, `joinL`, `enumL`, `iter`) and the clock and clip
terms of `iter` without re-proving their bodies.

* `R0_good`: the five replacement lemmas hold with the common constant `75000` and exponent `2`.
* `compile_spec_noprim e`: there is `c` such that for every `x` and `r` the program `compile''' e`
  runs from `x :: r` to `e.eval x :: r` and halts with weight at most `(x.size + c)^c`.
* `compile'''_noArith e`: `compile''' e` contains none of the five weighted arithmetic instructions.
* `PT_compile_noprim`: every function of class `PT` is computed by a prim-free BSM program with
  polynomial weight.

Scope.  Nothing in this file mentions a Turing machine; the weights are those of `Instr.eff`.  The
simulation by a multi-stack Turing machine is `TM2T` (`sim_runsW`) and the packaging is `TM2U` (`PT.tm2`).
-/
import LRSpectrumFull.CxBSM8c
import LRSpectrumFull.CxBSM7c

namespace LonelyCx
namespace BSM

/-- The five bit programs. -/
def R0 : Rep := ⟨addProg, subProg, mulProg, divProg, szProg⟩

theorem R0_good : R0.Good 75000 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S T w h
    obtain ⟨w', hw', hb⟩ := add_replace h
    exact ⟨w', hw'.trans (Nat.mul_le_mul_right _ (by norm_num)), hb⟩
  · intro S T w h
    obtain ⟨w', hw', hb⟩ := sub_replace h
    exact ⟨w', hw'.trans (Nat.mul_le_mul_right _ (by norm_num)), hb⟩
  · intro S T w h
    obtain ⟨w', hw', hb⟩ := mul_replace h
    exact ⟨w', hw'.trans (Nat.mul_le_mul_right _ (by norm_num)), hb⟩
  · intro S T w h
    exact div_replace h
  · intro S T w h
    obtain ⟨w', hw', hb⟩ := sz_replace h
    exact ⟨w', hw'.trans (Nat.mul_le_mul_right _ (by norm_num)), hb⟩

/-- The compiled program with all weighted arithmetic replaced by bit programs. -/
def compile''' (e : Code) : List Instr := R0.ex (compile' e)

theorem R0_noArith : noArith R0.add = true ∧ noArith R0.sub = true ∧ noArith R0.mul = true ∧
    noArith R0.div = true ∧ noArith R0.sz = true :=
  ⟨noArith_addProg, noArith_subProg, noArith_mulProg, noArith_divProg, noArith_szProg⟩

/-- **No weighted arithmetic instruction is left**, for every term of `Code`. -/
theorem compile'''_noArith (e : Code) : noArith (compile''' e) = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R0_noArith
  exact R0.noArith_ex h1 h2 h3 h4 h5 (compile' e)

/-- The same statement, instruction by instruction. -/
theorem compile'''_no_prim (e : Code) : ∀ i ∈ compile''' e, isPrim i = false := by
  intro i hi
  have h := compile'''_noArith e
  simp only [noArith, List.all_eq_true] at h
  have := h i hi
  simpa using this

/-- **Compilation theorem without weighted arithmetic.**  For every term `e` there is `c` such that
for every `x` and `r`, `compile''' e` runs from `x :: r` to `e.eval x :: r`, halts, and has total
weight at most `(x.size + c)^c`.  Weights are those of `Instr.eff`: this is a statement about the
stack machine, not about Turing machines. -/
theorem compile_spec_noprim (e : Code) : ∃ c : ℕ, ∀ (x : D) (r : List D),
    ∃ w ≤ (x.size + c) ^ c, RunsW (compile''' e) (x :: r) (e.eval x :: r) w := by
  obtain ⟨c0, h0⟩ := compile_spec_all e
  refine ⟨75000 + c0 + 2 * c0 + 1, fun x r => ?_⟩
  obtain ⟨w, hw, hr⟩ := h0 x r
  obtain ⟨w', hw', hr'⟩ := R0.sim_runsW R0_good (by norm_num) (by norm_num) hr
  refine ⟨w', ?_, hr'⟩
  set s := x.size with hs
  set c := 75000 + c0 + 2 * c0 + 1 with hc
  have h1 : w ^ 2 ≤ ((s + c0) ^ c0) ^ 2 := Nat.pow_le_pow_left hw 2
  have h2 : ((s + c0) ^ c0) ^ 2 = (s + c0) ^ (2 * c0) := by rw [← pow_mul]; ring_nf
  have h3 : (s + c0) ^ (2 * c0) ≤ (s + c) ^ (2 * c0) := Nat.pow_le_pow_left (by omega) _
  have h4 : 75000 ≤ s + c := by omega
  have h5 : (s + c) ^ (2 * c0 + 1) ≤ (s + c) ^ c :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc w' ≤ 75000 * w ^ 2 := hw'
    _ ≤ 75000 * (s + c) ^ (2 * c0) := by
        apply Nat.mul_le_mul_left
        exact h1.trans (h2 ▸ h3)
    _ ≤ (s + c) * (s + c) ^ (2 * c0) := Nat.mul_le_mul_right _ h4
    _ = (s + c) ^ (2 * c0 + 1) := by ring
    _ ≤ (s + c) ^ c := h5

/-- Both statements together: the program is prim-free and polynomially bounded. -/
theorem compile_spec_noprim_full (e : Code) :
    noArith (compile''' e) = true ∧ ∃ c : ℕ, ∀ (x : D) (r : List D),
      ∃ w ≤ (x.size + c) ^ c, RunsW (compile''' e) (x :: r) (e.eval x :: r) w :=
  ⟨compile'''_noArith e, compile_spec_noprim e⟩

/-- Every function of the class `PT` is computed by a BSM program without weighted arithmetic
instructions, in polynomially many weighted steps. -/
theorem PT_compile_noprim {f : D → D} (hf : PT f) :
    ∃ (P : List Instr) (c : ℕ), noArith P = true ∧ ∀ (x : D) (r : List D),
      ∃ w ≤ (x.size + c) ^ c, RunsW P (x :: r) (f x :: r) w := by
  obtain ⟨e, rfl⟩ := hf.exists_code
  obtain ⟨c, hc⟩ := compile_spec_noprim e
  exact ⟨compile''' e, c, compile'''_noArith e, hc⟩

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.R0_good
#print axioms LonelyCx.BSM.compile'''_noArith
#print axioms LonelyCx.BSM.compile_spec_noprim
#print axioms LonelyCx.BSM.PT_compile_noprim
