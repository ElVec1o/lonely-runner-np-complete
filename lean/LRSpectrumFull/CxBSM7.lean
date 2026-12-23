/-
# BSM: expanding the weighted arithmetic primitives inside ANY program (Stage II-b, block 2, part 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM6` (machine, loops, compiler with `add`/`sub` bit programs, `noArith`).

What this file does.  A program is a list of instructions with relative jumps.  `R : Rep` supplies five
blocks of instructions, one for each of the weighted primitives `add`, `sub`, `mul`, `div`, `sz`.
`R.ex P` is the program obtained from `P` by replacing every primitive instruction by its block and
rewriting every relative offset of `case` and `jmp` by the position map `R.pos P`
(the new position of old instruction number `k`).

* `Rep.Good C K`: each block replaces its primitive: any run of the primitive of weight `w` is
  matched by a run of the block of weight at most `C * w ^ K`.
* `Rep.sim`: a weighted run of `P` from pc `pc` to pc `pc'` is matched by a weighted run of `R.ex P`
  from `R.pos P pc` to `R.pos P pc'`, with the same stacks and weight at most `C * w ^ K`
  (the weights add along a run and `x ^ K` is superadditive).
* `Rep.sim_runsW`: halting runs are matched by halting runs.
* `Rep.noArith_ex`: if the five blocks contain no weighted arithmetic instruction, neither does `R.ex P`.

Nothing here depends on the shape of `P`, so the loop constructors and the clock terms of `iter` are
covered at once.  What is not done: nothing here mentions a Turing machine; weights are those of
`Instr.eff`.
-/
import LRSpectrumFull.CxBSM6

namespace LonelyCx
namespace BSM

/-! ## 1. The expansion -/

/-- Five blocks, one for each weighted primitive. -/
structure Rep where
  add : List Instr
  sub : List Instr
  mul : List Instr
  div : List Instr
  sz : List Instr

/-- The expansion of one instruction before offsets are rewritten. -/
def Rep.e (R : Rep) : Instr → List Instr
  | .add => R.add
  | .sub => R.sub
  | .mul => R.mul
  | .div => R.div
  | .sz => R.sz
  | i => [i]

def Rep.lenE (R : Rep) (i : Instr) : ℕ := (R.e i).length

/-- New position of old instruction number `k` (beyond the end the map continues with slope one). -/
def Rep.pos (R : Rep) (P : List Instr) (k : ℕ) : ℕ :=
  ((P.take k).map R.lenE).sum + (k - P.length)

/-- New offset for an old offset `o` at old position `k`. -/
def Rep.dlt (R : Rep) (P : List Instr) (k : ℕ) (o : ℤ) : ℤ :=
  (R.pos P ((k : ℤ) + o).toNat : ℤ) - (R.pos P k : ℤ)

/-- The single instruction that replaces a non-primitive instruction at old position `k`. -/
def Rep.adjI (R : Rep) (P : List Instr) (k : ℕ) : Instr → Instr
  | .case lz l0 l1 lp => .case (R.dlt P k lz) (R.dlt P k l0) (R.dlt P k l1) (R.dlt P k lp)
  | .jmp l => .jmp (R.dlt P k l)
  | i => i

/-- Expansion of the instruction at old position `k`. -/
def Rep.adj (R : Rep) (P : List Instr) (k : ℕ) (i : Instr) : List Instr :=
  if isPrim i then R.e i else [R.adjI P k i]

def Rep.exAux (R : Rep) (P : List Instr) : ℕ → List Instr → List Instr
  | _, [] => []
  | k, i :: t => R.adj P k i ++ R.exAux P (k + 1) t

/-- The expanded program. -/
def Rep.ex (R : Rep) (P : List Instr) : List Instr := R.exAux P 0 P

theorem Rep.lenE_nonprim (R : Rep) (i : Instr) (h : isPrim i = false) : R.lenE i = 1 := by
  cases i <;> simp_all [Rep.lenE, Rep.e, isPrim]

theorem Rep.adj_length (R : Rep) (P : List Instr) (k : ℕ) (i : Instr) :
    (R.adj P k i).length = R.lenE i := by
  unfold Rep.adj
  by_cases h : isPrim i = true
  · simp [h, Rep.lenE]
  · have h' : isPrim i = false := by simpa using h
    simp [h', R.lenE_nonprim i h']

theorem Rep.exAux_append (R : Rep) (P : List Instr) (A B : List Instr) :
    ∀ k, R.exAux P k (A ++ B) = R.exAux P k A ++ R.exAux P (k + A.length) B := by
  induction A with
  | nil => intro k; simp [Rep.exAux]
  | cons a A ih =>
    intro k
    have e : k + (a :: A).length = (k + 1) + A.length := by simp; omega
    simp only [List.cons_append, Rep.exAux, ih, List.append_assoc, e]

theorem Rep.exAux_length (R : Rep) (P : List Instr) (L : List Instr) :
    ∀ k, (R.exAux P k L).length = (L.map R.lenE).sum := by
  induction L with
  | nil => intro k; simp [Rep.exAux]
  | cons a L ih => intro k; simp [Rep.exAux, R.adj_length, ih]

theorem Rep.split (R : Rep) (P : List Instr) (pc : ℕ) (i : Instr) (h : P[pc]? = some i) :
    ∃ pre post, R.ex P = pre ++ R.adj P pc i ++ post ∧ pre.length = R.pos P pc := by
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 h).1
  have hget : P[pc] = i := (List.getElem?_eq_some_iff.1 h).2
  have hsplit : P = P.take pc ++ (i :: P.drop (pc + 1)) := by
    have := List.take_append_drop pc P
    rw [List.drop_eq_getElem_cons hlt, hget] at this
    exact this.symm
  have hl : (P.take pc).length = pc := by simp [List.length_take]; omega
  have key : ∀ L, L = P.take pc ++ (i :: P.drop (pc + 1)) →
      R.exAux P 0 L = R.exAux P 0 (P.take pc) ++ R.adj P pc i ++ R.exAux P (pc + 1) (P.drop (pc + 1)) := by
    intro L hL
    subst hL
    rw [R.exAux_append, hl]
    simp [Rep.exAux]
  refine ⟨R.exAux P 0 (P.take pc), R.exAux P (pc + 1) (P.drop (pc + 1)), key P hsplit, ?_⟩
  rw [R.exAux_length]
  have h0 : pc - P.length = 0 := by omega
  simp [Rep.pos, h0]

theorem Rep.pos_succ (R : Rep) (P : List Instr) (pc : ℕ) (i : Instr) (h : P[pc]? = some i) :
    R.pos P (pc + 1) = R.pos P pc + R.lenE i := by
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 h).1
  have h1 : pc + 1 - P.length = 0 := by omega
  have h2 : pc - P.length = 0 := by omega
  simp [Rep.pos, List.take_add_one, h, h1, h2]

/-! ## 2. Offsets -/

theorem eff_off_one (i : Instr) (hc : ∀ lz l0 l1 lp, i ≠ Instr.case lz l0 l1 lp)
    (hj : ∀ l, i ≠ Instr.jmp l) (S T : List D) (w : ℕ) (o : ℤ)
    (h : i.eff S = some (T, w, o)) : o = 1 := by
  cases i with
  | case lz l0 l1 lp => exact absurd rfl (hc lz l0 l1 lp)
  | jmp l => exact absurd rfl (hj l)
  | zero => simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
  | halt => simp [Instr.eff] at h
  | bit b =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h
      exact h.2.2.symm
  | unbit =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h
      exact h.2.2.symm
  | pair =>
    rcases S with _ | ⟨x, _ | ⟨y, S⟩⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | unpair =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h
      exact h.2.2.symm
  | dup k =>
    simp only [Instr.eff] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
    · simp at h
  | roll k =>
    simp only [Instr.eff] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
    · simp at h
  | drop =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | add =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | sub =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | mul =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | div =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm
  | sz =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm

theorem case_eff_map (lz l0 l1 lp : ℤ) (f : ℤ → ℤ) (S T : List D) (w : ℕ) (o : ℤ)
    (h : (Instr.case lz l0 l1 lp).eff S = some (T, w, o)) :
    (Instr.case (f lz) (f l0) (f l1) (f lp)).eff S = some (T, w, f o) := by
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at h
  · cases x with
    | n a =>
      simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, rfl, ?_⟩
      split_ifs <;> rfl
    | p a b =>
      simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩

/-- The adjusted single instruction behaves like the original, with the offset mapped to the new
positions. -/
theorem Rep.adjI_eff (R : Rep) (P : List Instr) (pc pc1 : ℕ) (i : Instr) (hi : P[pc]? = some i)
    (hp : isPrim i = false) (S T : List D) (w : ℕ) (o : ℤ) (he : i.eff S = some (T, w, o))
    (hpc : (pc1 : ℤ) = (pc : ℤ) + o) :
    ∃ o', (R.adjI P pc i).eff S = some (T, w, o') ∧ (R.pos P pc : ℤ) + o' = (R.pos P pc1 : ℤ) := by
  have hc1 : pc1 = ((pc : ℤ) + o).toNat := by omega
  cases i with
  | case lz l0 l1 lp =>
    refine ⟨R.dlt P pc o, case_eff_map lz l0 l1 lp (R.dlt P pc) S T w o he, ?_⟩
    simp only [Rep.dlt]; rw [← hc1]; ring
  | jmp l =>
    simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨R.dlt P pc l, ?_, ?_⟩
    · simp [Rep.adjI, Instr.eff]
    · simp only [Rep.dlt]; rw [← hc1]; ring
  | zero | bit _ | unbit | pair | unpair | dup _ | roll _ | drop | halt | add | sub | mul | div | sz =>
    all_goals first
      | (simp [isPrim] at hp; done)
      | skip
    all_goals
      have ho : o = 1 := eff_off_one _ (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) S T w o he
      subst ho
      have hp1 : pc1 = pc + 1 := by omega
      subst hp1
      have hpos := R.pos_succ P pc _ hi
      refine ⟨1, ?_, ?_⟩
      · simpa [Rep.adjI] using he
      · rw [hpos]
        have := R.lenE_nonprim _ hp
        omega

/-! ## 3. Simulation -/

/-- The five blocks replace the five primitives with the weight bound `C * w ^ K`. -/
def Rep.Good (R : Rep) (C K : ℕ) : Prop :=
  (∀ S T w, Block [Instr.add] S T w → ∃ w' ≤ C * w ^ K, Block R.add S T w') ∧
  (∀ S T w, Block [Instr.sub] S T w → ∃ w' ≤ C * w ^ K, Block R.sub S T w') ∧
  (∀ S T w, Block [Instr.mul] S T w → ∃ w' ≤ C * w ^ K, Block R.mul S T w') ∧
  (∀ S T w, Block [Instr.div] S T w → ∃ w' ≤ C * w ^ K, Block R.div S T w') ∧
  (∀ S T w, Block [Instr.sz] S T w → ∃ w' ≤ C * w ^ K, Block R.sz S T w')

theorem eff_prim_off (i : Instr) (hp : isPrim i = true) (S T : List D) (w : ℕ) (o : ℤ)
    (h : i.eff S = some (T, w, o)) : o = 1 := by
  cases i <;> simp [isPrim] at hp <;>
  · rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
      exact h.2.2.symm

theorem Rep.prim_rep {R : Rep} {C K : ℕ} (hg : R.Good C K) (i : Instr) (hp : isPrim i = true)
    (S T : List D) (w : ℕ) (h : Block [i] S T w) : ∃ w' ≤ C * w ^ K, Block (R.e i) S T w' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  cases i <;> simp [isPrim] at hp
  · exact g1 S T w h
  · exact g2 S T w h
  · exact g3 S T w h
  · exact g4 S T w h
  · exact g5 S T w h

theorem Rep.step_sim {R : Rep} {C K : ℕ} (hg : R.Good C K) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {P : List Instr} {pc pc1 : ℕ} {S S1 : List D} {w : ℕ} (hs : Step P pc S pc1 S1 w) :
    ∃ w' ≤ C * w ^ K, Reach (R.ex P) (R.pos P pc) S (R.pos P pc1) S1 w' := by
  obtain ⟨i, o, hi, he, hp⟩ := hs
  obtain ⟨pre, post, hex, hpre⟩ := R.split P pc i hi
  by_cases hprim : isPrim i = true
  · have ho := eff_prim_off i hprim S S1 w o he
    subst ho
    have hblock : Block [i] S S1 w := Block.single he
    obtain ⟨w', hw', hb⟩ := R.prim_rep hg i hprim S S1 w hblock
    have hadj : R.adj P pc i = R.e i := by simp [Rep.adj, hprim]
    rw [hadj] at hex
    have hr := Reach.embed (Q := R.ex P) pre post hex hb
    refine ⟨w', hw', ?_⟩
    have hp1 : pc1 = pc + 1 := by omega
    subst hp1
    rw [R.pos_succ P pc i hi, ← hpre]
    simpa [Rep.lenE] using hr
  · have hnp : isPrim i = false := by simpa using hprim
    obtain ⟨o', he', hpos⟩ := R.adjI_eff P pc pc1 i hi hnp S S1 w o he hp
    have hadj : R.adj P pc i = [R.adjI P pc i] := by simp [Rep.adj, hnp]
    rw [hadj] at hex
    have hget : (R.ex P)[R.pos P pc]? = some (R.adjI P pc i) := by
      rw [hex, ← hpre]
      simpa using fetch_mid pre post (R.adjI P pc i)
    refine ⟨w, ?_, Reach.single ⟨R.adjI P pc i, o', hget, he', by omega⟩⟩
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp
    · calc w ≤ w ^ K := Nat.le_self_pow (by omega) w
        _ ≤ C * w ^ K := Nat.le_mul_of_pos_left _ hC

/-- **Simulation.**  A weighted run of `P` is matched by a weighted run of the expanded program. -/
theorem Rep.sim {R : Rep} {C K : ℕ} (hg : R.Good C K) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {P : List Instr} {pc pc' : ℕ} {S T : List D} {w : ℕ} (h : Reach P pc S pc' T w) :
    ∃ w' ≤ C * w ^ K, Reach (R.ex P) (R.pos P pc) S (R.pos P pc') T w' := by
  induction h with
  | refl => exact ⟨0, by simp, Reach.refl _ _⟩
  | @step pc pc1 pc2 S S1 S2 w1 w2 hs _ ih =>
    obtain ⟨a, ha, ra⟩ := R.step_sim hg hC hK hs
    obtain ⟨b, hb, rb⟩ := ih
    refine ⟨a + b, ?_, ra.trans rb⟩
    have hp := pow_add_pow_le (Nat.zero_le w1) (Nat.zero_le w2) (by omega : K ≠ 0)
    have := Nat.mul_le_mul_left C hp
    rw [Nat.mul_add] at this
    omega

theorem Rep.sim_runsW {R : Rep} {C K : ℕ} (hg : R.Good C K) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {P : List Instr} {S T : List D} {w : ℕ} (h : RunsW P S T w) :
    ∃ w' ≤ C * w ^ K, RunsW (R.ex P) S T w' := by
  obtain ⟨pc, hr, hh⟩ := h
  obtain ⟨w', hw', hr'⟩ := R.sim hg hC hK hr
  obtain ⟨pre, post, hex, hpre⟩ := R.split P pc _ hh
  have hadj : R.adj P pc Instr.halt = [Instr.halt] := by simp [Rep.adj, Rep.adjI, isPrim]
  rw [hadj] at hex
  refine ⟨w', hw', R.pos P pc, ?_, ?_⟩
  · have h0 : R.pos P 0 = 0 := by simp [Rep.pos]
    rw [h0] at hr'
    exact hr'
  · rw [hex, ← hpre]
    simpa using fetch_mid pre post Instr.halt

/-! ## 4. No weighted arithmetic left -/

theorem Rep.noArith_adj {R : Rep} (h1 : noArith R.add = true) (h2 : noArith R.sub = true)
    (h3 : noArith R.mul = true) (h4 : noArith R.div = true) (h5 : noArith R.sz = true)
    (P : List Instr) (k : ℕ) (i : Instr) : noArith (R.adj P k i) = true := by
  unfold Rep.adj
  by_cases hp : isPrim i = true
  · simp only [hp, if_true]
    cases i <;> simp [isPrim] at hp <;> simpa [Rep.e] using ‹_›
  · have hp' : isPrim i = false := by simpa using hp
    simp only [hp, if_false]
    cases i <;> simp_all [isPrim, Rep.adjI, noArith]

theorem Rep.noArith_exAux {R : Rep} (h1 : noArith R.add = true) (h2 : noArith R.sub = true)
    (h3 : noArith R.mul = true) (h4 : noArith R.div = true) (h5 : noArith R.sz = true)
    (P L : List Instr) : ∀ k, noArith (R.exAux P k L) = true := by
  induction L with
  | nil => intro k; simp [Rep.exAux, noArith]
  | cons a L ih =>
    intro k
    simp only [Rep.exAux, noArith_append, R.noArith_adj h1 h2 h3 h4 h5, ih, Bool.and_self]

theorem Rep.noArith_ex {R : Rep} (h1 : noArith R.add = true) (h2 : noArith R.sub = true)
    (h3 : noArith R.mul = true) (h4 : noArith R.div = true) (h5 : noArith R.sz = true)
    (P : List Instr) : noArith (R.ex P) = true :=
  R.noArith_exAux h1 h2 h3 h4 h5 P P 0

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.Rep.sim
#print axioms LonelyCx.BSM.Rep.sim_runsW
#print axioms LonelyCx.BSM.Rep.noArith_ex
