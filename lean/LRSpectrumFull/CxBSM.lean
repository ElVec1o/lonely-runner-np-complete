/-
# A stack machine over binary trees (BSM): syntax, weighted semantics, composition and frame lemmas

STATUS: stack machine over binary trees; not Turing machines; Turing-machine soundness not formalised.

Imports `CxCore` (and through it Mathlib).

What this file does.  `BSM` is a small first-order machine whose configuration is a program counter
and a stack of trees `List D`.  An instruction rewrites the top of the stack, copies or moves a value
inside the stack, or jumps.  Every step has a weight (a natural number): the plain instructions cost
one, the copy, move and drop instructions are charged the size of the values they touch, and five
arithmetic instructions (`add`, `sub`, `mul`, `div`, `sz`) are, in this first layer, weighted
primitives with their schoolbook bit cost.  Jumps are relative, so a program does not depend on
where it sits inside a larger program.

* `Instr`, `Instr.eff`: the instruction set and its effect (new stack, weight, pc offset).
* `Step`, `Reach`: one step and weighted reachability (weights add along a run).
* `Block P S T w`: running `P` from its first instruction until the pc leaves the end of `P`.
* `RunsW P S T w`: from pc 0 reach a `halt` instruction with total weight `w`.
* `Reach.frame`, `Block.frame`: a run on `S` is a run on `S ++ r` with the same weight (frame property).
* `Reach.embed`, `Block.append`, `Block.runsW`: position independence and sequential composition.
* `caseZ`, `caseLP`: two branching programs with their `Block` lemmas.

What is not done.  Nothing here mentions a Turing machine.  The weights are a definition; a Turing
machine simulation of one instruction within a constant times its weight is not proved.
-/
import LRSpectrumFull.CxCore

namespace LonelyCx
namespace BSM

/-! ## 1. Instructions and their effect -/

/-- The instruction set: nine data-movement instructions, `jmp`, `halt`, and five arithmetic
instructions that are weighted primitives in this layer.  Jump offsets are relative to the pc of the
jumping instruction. -/
inductive Instr : Type
  | zero : Instr
  | bit (b : Bool) : Instr
  | unbit : Instr
  | pair : Instr
  | unpair : Instr
  | case (lz l0 l1 lp : ℤ) : Instr
  | dup (k : ℕ) : Instr
  | roll (k : ℕ) : Instr
  | drop : Instr
  | jmp (l : ℤ) : Instr
  | halt : Instr
  | add : Instr
  | sub : Instr
  | mul : Instr
  | div : Instr
  | sz : Instr

/-- Weight of `dup k` and `roll k`: one plus the sizes of the first `k+1` values. -/
def topw (k : ℕ) (S : List D) : ℕ := 1 + ((S.take (k + 1)).map D.size).sum

/-- Effect of an instruction on a stack: `some (new stack, weight, pc offset)`, or `none` when the
instruction does not apply (wrong shape of the stack, or `halt`). -/
def Instr.eff : Instr → List D → Option (List D × ℕ × ℤ)
  | .zero, S => some (D.n 0 :: S, 1, 1)
  | .bit b, D.n a :: r => some (D.n (Nat.bit b a) :: r, 1, 1)
  | .unbit, D.n a :: r => some (D.n (a / 2) :: r, 1, 1)
  | .pair, a :: b :: r => some (D.p a b :: r, 1, 1)
  | .unpair, D.p a b :: r => some (a :: b :: r, 1, 1)
  | .case lz l0 l1 _, D.n a :: r =>
      some (D.n a :: r, 1, if a = 0 then lz else if a % 2 = 0 then l0 else l1)
  | .case _ _ _ lp, D.p a b :: r => some (D.p a b :: r, 1, lp)
  | .dup k, S =>
      match S.drop k with
      | v :: _ => some (v :: S, topw k S, 1)
      | [] => none
  | .roll k, S =>
      match S.drop k with
      | v :: t => some (v :: (S.take k ++ t), topw k S, 1)
      | [] => none
  | .drop, a :: r => some (r, 1 + a.size, 1)
  | .jmp l, S => some (S, 1, l)
  | .add, x :: r => some (D.n (x.fst.toNat + x.snd.toNat) :: r, x.size + 1, 1)
  | .sub, x :: r => some (D.n (x.fst.toNat - x.snd.toNat) :: r, x.size + 1, 1)
  | .mul, x :: r => some (D.n (x.fst.toNat * x.snd.toNat) :: r, (x.size + 1) * (x.size + 1), 1)
  | .div, x :: r => some (D.n (x.fst.toNat / x.snd.toNat) :: r, (x.size + 1) * (x.size + 1), 1)
  | .sz, x :: r => some (D.n x.size :: r, (x.size + 1) * (x.size + 1), 1)
  | _, _ => none

theorem Instr.eff_frame (i : Instr) (S T : List D) (w : ℕ) (o : ℤ) (r : List D)
    (h : i.eff S = some (T, w, o)) : i.eff (S ++ r) = some (T ++ r, w, o) := by
  cases i with
  | zero => simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | bit b =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | unbit =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | pair =>
    rcases S with _ | ⟨x, _ | ⟨y, S⟩⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | unpair =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | case lz l0 l1 lp =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · cases x <;> simp [Instr.eff] at h ⊢ <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> simp
  | dup k =>
    cases hd : S.drop k with
    | nil => simp [Instr.eff, hd] at h
    | cons v t =>
      simp only [Instr.eff, hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hk : k ≤ S.length := by
        by_contra hlt
        have := List.drop_eq_nil_of_le (by omega : S.length ≤ k)
        rw [this] at hd; simp at hd
      have h1 : (S ++ r).drop k = S.drop k ++ r := List.drop_append_of_le_length hk
      have hk1 : k + 1 ≤ S.length := by
        have := List.length_drop (l := S) (i := k)
        rw [hd] at this; simp at this; omega
      have h2 : (S ++ r).take (k + 1) = S.take (k + 1) := List.take_append_of_le_length hk1
      simp [Instr.eff, h1, hd, topw, h2]
  | roll k =>
    cases hd : S.drop k with
    | nil => simp [Instr.eff, hd] at h
    | cons v t =>
      simp only [Instr.eff, hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hk : k ≤ S.length := by
        by_contra hlt
        have := List.drop_eq_nil_of_le (by omega : S.length ≤ k)
        rw [this] at hd; simp at hd
      have h1 : (S ++ r).drop k = S.drop k ++ r := List.drop_append_of_le_length hk
      have hk1 : k + 1 ≤ S.length := by
        have := List.length_drop (l := S) (i := k)
        rw [hd] at this; simp at this; omega
      have h2 : (S ++ r).take (k + 1) = S.take (k + 1) := List.take_append_of_le_length hk1
      have h3 : (S ++ r).take k = S.take k := List.take_append_of_le_length hk
      simp [Instr.eff, h1, hd, topw, h2, h3]
  | drop =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | jmp l => simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | halt => simp [Instr.eff] at h
  | add =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | sub =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | mul =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | div =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | sz =>
    rcases S with _ | ⟨x, S⟩
    · simp [Instr.eff] at h
    · simp [Instr.eff] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h; simp

/-! ## 2. Steps, weighted reachability, blocks, runs -/

/-- One step of program `P`: at `pc` the instruction `i` applies to `S`, giving `T`, weight `w`, and
the next pc `pc'` (the pc plus the offset, as integers). -/
def Step (P : List Instr) (pc : ℕ) (S : List D) (pc' : ℕ) (T : List D) (w : ℕ) : Prop :=
  ∃ i o, P[pc]? = some i ∧ i.eff S = some (T, w, o) ∧ (pc' : ℤ) = (pc : ℤ) + o

/-- Weighted reachability: zero or more steps; the weights add. -/
inductive Reach (P : List Instr) : ℕ → List D → ℕ → List D → ℕ → Prop
  | refl (pc : ℕ) (S : List D) : Reach P pc S pc S 0
  | step {pc pc1 pc2 : ℕ} {S S1 S2 : List D} {w1 w2 : ℕ} :
      Step P pc S pc1 S1 w1 → Reach P pc1 S1 pc2 S2 w2 → Reach P pc S pc2 S2 (w1 + w2)

/-- Run `P` from its first instruction until the pc is exactly the end of `P`. -/
def Block (P : List Instr) (S T : List D) (w : ℕ) : Prop := Reach P 0 S P.length T w

/-- A halting run: from pc 0 reach a `halt` instruction with total weight `w`. -/
def RunsW (P : List Instr) (S T : List D) (w : ℕ) : Prop :=
  ∃ pc, Reach P 0 S pc T w ∧ P[pc]? = some Instr.halt

theorem Reach.trans {P : List Instr} {pc1 pc2 pc3 : ℕ} {S1 S2 S3 : List D} {w1 w2 : ℕ}
    (h1 : Reach P pc1 S1 pc2 S2 w1) (h2 : Reach P pc2 S2 pc3 S3 w2) :
    Reach P pc1 S1 pc3 S3 (w1 + w2) := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih => rw [Nat.add_assoc]; exact Reach.step hs (ih h2)

theorem Reach.single {P : List Instr} {pc pc' : ℕ} {S T : List D} {w : ℕ}
    (h : Step P pc S pc' T w) : Reach P pc S pc' T w := by
  simpa using Reach.step h (Reach.refl pc' T)

theorem Step.frame {P : List Instr} {pc pc' : ℕ} {S T : List D} {w : ℕ}
    (h : Step P pc S pc' T w) (r : List D) : Step P pc (S ++ r) pc' (T ++ r) w := by
  obtain ⟨i, o, hi, he, hp⟩ := h
  exact ⟨i, o, hi, Instr.eff_frame i S T w o r he, hp⟩

/-- **Frame property.** A run on `S` is a run on `S ++ r` with the same weight and the same pcs. -/
theorem Reach.frame {P : List Instr} {pc pc' : ℕ} {S T : List D} {w : ℕ}
    (h : Reach P pc S pc' T w) (r : List D) : Reach P pc (S ++ r) pc' (T ++ r) w := by
  induction h with
  | refl => exact Reach.refl _ _
  | step hs _ ih => exact Reach.step (hs.frame r) ih

theorem Block.frame {P : List Instr} {S T : List D} {w : ℕ} (h : Block P S T w) (r : List D) :
    Block P (S ++ r) (T ++ r) w := Reach.frame h r

theorem RunsW.frame {P : List Instr} {S T : List D} {w : ℕ} (h : RunsW P S T w) (r : List D) :
    RunsW P (S ++ r) (T ++ r) w := by
  obtain ⟨pc, h1, h2⟩ := h
  exact ⟨pc, h1.frame r, h2⟩

/-- Position independence: a run of `P` is a run of `pre ++ P ++ post`, shifted by `pre.length`. -/
theorem Reach.embed {P Q : List Instr} (pre post : List Instr) (hQ : Q = pre ++ P ++ post)
    {pc pc' : ℕ} {S T : List D} {w : ℕ} (h : Reach P pc S pc' T w) :
    Reach Q (pre.length + pc) S (pre.length + pc') T w := by
  subst hQ
  induction h with
  | refl => exact Reach.refl _ _
  | @step pc pc1 pc2 S S1 S2 w1 w2 hs _ ih =>
    obtain ⟨i, o, hi, he, hp⟩ := hs
    have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 hi).1
    have hget : (pre ++ P ++ post)[pre.length + pc]? = some i := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      rw [Nat.add_sub_cancel_left, List.getElem?_append_left hlt]
      exact hi
    refine Reach.step ⟨i, o, hget, he, ?_⟩ ih
    push_cast; omega

theorem Block.nil (S : List D) : Block [] S S 0 := Reach.refl _ _

theorem Block.single {i : Instr} {S T : List D} {w : ℕ} (h : i.eff S = some (T, w, 1)) :
    Block [i] S T w :=
  Reach.single ⟨i, 1, by simp, h, by simp⟩

/-- Sequential composition of blocks. -/
theorem Block.append {P Q : List Instr} {S T U : List D} {w v : ℕ}
    (h1 : Block P S T w) (h2 : Block Q T U v) : Block (P ++ Q) S U (w + v) := by
  have a1 : Reach (P ++ Q) 0 S P.length T w := by
    have := Reach.embed (Q := P ++ Q) [] Q (by simp) h1
    simpa using this
  have a2 : Reach (P ++ Q) P.length T (P ++ Q).length U v := by
    have := Reach.embed (Q := P ++ Q) P [] (by simp) h2
    simpa using this
  exact Reach.trans a1 a2

/-- A block followed by `halt` is a halting run. -/
theorem Block.runsW {P : List Instr} {S T : List D} {w : ℕ} (h : Block P S T w) :
    RunsW (P ++ [Instr.halt]) S T w := by
  refine ⟨P.length, ?_, ?_⟩
  · have := Reach.embed (Q := P ++ [Instr.halt]) [] [Instr.halt] (by simp) h
    simpa using this
  · simp

/-! ## 3. Two branching programs -/

theorem eff_case_zero (lz l0 l1 lp : ℤ) (r : List D) :
    (Instr.case lz l0 l1 lp).eff (D.n 0 :: r) = some (D.n 0 :: r, 1, lz) := by
  simp [Instr.eff]

theorem eff_case_ne (lz k : ℤ) (x : D) (r : List D) (hx : x ≠ D.n 0) :
    (Instr.case lz k k k).eff (x :: r) = some (x :: r, 1, k) := by
  cases x with
  | n a =>
    have : a ≠ 0 := fun h => hx (by rw [h])
    simp only [Instr.eff, this, if_false]
    split_ifs <;> rfl
  | p a b => simp [Instr.eff]

theorem eff_case_leaf (k : ℤ) (a : ℕ) (r : List D) :
    (Instr.case 1 1 1 k).eff (D.n a :: r) = some (D.n a :: r, 1, 1) := by
  simp only [Instr.eff]
  split_ifs <;> rfl

theorem eff_case_pair (a b : D) (k : ℤ) (r : List D) :
    (Instr.case 1 1 1 k).eff (D.p a b :: r) = some (D.p a b :: r, 1, k) := by
  simp [Instr.eff]

/-- A generic two-way branch: the conditional instruction `c` either falls through into `Z` (which
ends with a jump over `F`) or jumps to `F`. -/
def branch (c : Instr) (Z F : List Instr) : List Instr :=
  [c] ++ Z ++ [Instr.jmp (F.length + 1)] ++ F

theorem branch_length (c : Instr) (Z F : List Instr) :
    (branch c Z F).length = Z.length + F.length + 2 := by
  simp [branch]; omega

theorem fetch_mid (A B : List Instr) (i : Instr) : (A ++ [i] ++ B)[A.length]? = some i := by
  simp

theorem branch_fall {c : Instr} {Z F : List Instr} {S T : List D} {w : ℕ}
    (hc : c.eff S = some (S, 1, 1)) (h : Block Z S T w) :
    Block (branch c Z F) S T (1 + w + 1) := by
  have s1 : Step (branch c Z F) 0 S 1 S 1 := ⟨c, 1, by simp [branch], hc, by simp⟩
  have s2 : Reach (branch c Z F) (1 + 0) S (1 + Z.length) T w :=
    Reach.embed (Q := branch c Z F) [c] ([Instr.jmp (F.length + 1)] ++ F) (by simp [branch]) h
  have s3 : Step (branch c Z F) (1 + Z.length) T (branch c Z F).length T 1 := by
    refine ⟨Instr.jmp (F.length + 1), F.length + 1, ?_, by simp [Instr.eff], ?_⟩
    · have := fetch_mid ([c] ++ Z) F (Instr.jmp (F.length + 1))
      have hA : ([c] ++ Z).length = 1 + Z.length := by simp [Nat.add_comm]
      rw [hA] at this
      simpa [branch] using this
    · rw [branch_length]; push_cast; omega
  exact Reach.trans (Reach.trans (Reach.single s1) s2) (Reach.single s3)

theorem branch_jump {c : Instr} {Z F : List Instr} {S T : List D} {w : ℕ}
    (hc : c.eff S = some (S, 1, (Z.length : ℤ) + 2)) (h : Block F S T w) :
    Block (branch c Z F) S T (1 + w) := by
  have s1 : Step (branch c Z F) 0 S (Z.length + 2) S 1 :=
    ⟨c, (Z.length : ℤ) + 2, by simp [branch], hc, by push_cast; omega⟩
  have hpre : ([c] ++ Z ++ [Instr.jmp (F.length + 1)]).length = Z.length + 2 := by
    simp
  have s2 := Reach.embed (Q := branch c Z F) ([c] ++ Z ++ [Instr.jmp (F.length + 1)]) []
    (by simp [branch]) h
  rw [hpre, Nat.add_zero] at s2
  have e : Z.length + 2 + F.length = (branch c Z F).length := by rw [branch_length]; omega
  rw [e] at s2
  exact Reach.trans (Reach.single s1) s2

/-- Branch on the top of the stack being the leaf `n 0` (run `Z`) or not (run `F`).
The top is left in place for the branches. -/
def caseZ (Z F : List Instr) : List Instr :=
  branch (Instr.case 1 ((Z.length : ℤ) + 2) ((Z.length : ℤ) + 2) ((Z.length : ℤ) + 2)) Z F

theorem caseZ_length (Z F : List Instr) : (caseZ Z F).length = Z.length + F.length + 2 :=
  branch_length _ _ _

theorem caseZ_zero {Z F : List Instr} {r T : List D} {w : ℕ}
    (h : Block Z (D.n 0 :: r) T w) : Block (caseZ Z F) (D.n 0 :: r) T (1 + w + 1) :=
  branch_fall (by simpa using eff_case_zero 1 _ _ _ r) h

theorem caseZ_ne {Z F : List Instr} {x : D} {r T : List D} {w : ℕ} (hx : x ≠ D.n 0)
    (h : Block F (x :: r) T w) : Block (caseZ Z F) (x :: r) T (1 + w) :=
  branch_jump (eff_case_ne 1 _ x r hx) h

/-- Branch on the top of the stack being a leaf (run `L`) or a pair (run `P`). -/
def caseLP (L P : List Instr) : List Instr :=
  branch (Instr.case 1 1 1 ((L.length : ℤ) + 2)) L P

theorem caseLP_leaf {L P : List Instr} {a : ℕ} {r T : List D} {w : ℕ}
    (h : Block L (D.n a :: r) T w) : Block (caseLP L P) (D.n a :: r) T (1 + w + 1) :=
  branch_fall (eff_case_leaf _ a r) h

theorem caseLP_pair {L P : List Instr} {a b : D} {r T : List D} {w : ℕ}
    (h : Block P (D.p a b :: r) T w) : Block (caseLP L P) (D.p a b :: r) T (1 + w) :=
  branch_jump (eff_case_pair a b _ r) h

end BSM
end LonelyCx
