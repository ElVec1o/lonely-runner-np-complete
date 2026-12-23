/-
# BSM bit programs, part 5: truncated subtraction `subProg`
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM5d`.

What this file does.  `subProg = unpackP ++ subCore`.  `subCore` runs the ripple-carry loop with the
full-subtractor table `subF` over the bits of the first number `X` (the second number `Y` is read
along), then looks at what is left: if `Y` has no bits left and the final borrow is `0` the
accumulator is reversed and gives `X - Y`; otherwise `X < Y` and the result is `0`.  This is the
truncated subtraction of the primitive `Instr.sub`.

* `finSub_bl`: the finishing branch.
* `subCore_bl`, `subProg_spec`: value `x.fst.toNat - x.snd.toNat`, weight at most
  `120 * (x.size + 1)^2`.
* `sub_replace`: any run of the primitive `sub` is matched by `subProg` at weight at most `120 w^2`.
-/
import LRSpectrumFull.CxBSM5d

namespace LonelyCx
namespace BSM

/-! ## 1. The finishing branch -/

/-- `[0, c, acc, b] -> [if b = 0 and c = 0 then brevAcc acc 0 / 2 else 0]`. -/
def finSub : List Instr :=
  [Instr.drop, Instr.roll 2] ++ caseZ
    (Instr.drop :: caseZ (Instr.drop :: revFinish) [Instr.drop, Instr.drop, Instr.zero])
    [Instr.drop, Instr.drop, Instr.drop, Instr.zero]

theorem finSub_bl (c acc b : ℕ) (r : List D) (hc : c ≤ 1) :
    BL finSub (D.n 0 :: D.n c :: D.n acc :: D.n b :: r)
      (D.n (if b = 0 ∧ c = 0 then brevAcc acc 0 / 2 else 0) :: r)
      (2 * Nat.size acc ^ 2 + 16 * Nat.size acc + 2 * Nat.size b + 24) := by
  have hsc : Nat.size c ≤ 1 := by
    have : Nat.size c ≤ Nat.size 1 := Nat.size_le_size hc
    simpa using this
  set s := Nat.size acc with hs
  have s1 : BL [Instr.drop] (D.n 0 :: D.n c :: D.n acc :: D.n b :: r)
      (D.n c :: D.n acc :: D.n b :: r) 2 := bl_dropn _ _ (by simp)
  have s2 : BL [Instr.roll 2] (D.n c :: D.n acc :: D.n b :: r) (D.n b :: D.n c :: D.n acc :: r)
      (s + Nat.size b + 5) := bl_roll2 _ _ _ _ (W := s + Nat.size b + 5) (by simp only [dsize_n]; omega)
  have s3 : BL (caseZ
      (Instr.drop :: caseZ (Instr.drop :: revFinish) [Instr.drop, Instr.drop, Instr.zero])
      [Instr.drop, Instr.drop, Instr.drop, Instr.zero])
      (D.n b :: D.n c :: D.n acc :: r)
      (D.n (if b = 0 ∧ c = 0 then brevAcc acc 0 / 2 else 0) :: r)
      (2 * s ^ 2 + 15 * s + Nat.size b + 17) := by
    by_cases hb0 : b = 0
    · subst hb0
      have inner : BL (caseZ (Instr.drop :: revFinish) [Instr.drop, Instr.drop, Instr.zero])
          (D.n c :: D.n acc :: r)
          (D.n (if c = 0 then brevAcc acc 0 / 2 else 0) :: r) (2 * s ^ 2 + 15 * s + 13) := by
        by_cases hc0 : c = 0
        · subst hc0
          obtain ⟨w, hw, hb⟩ := (bl_dropn 0 (D.n acc :: r) (W := 2) (by simp)).append
            (revFinish_bl acc r s le_rfl)
          refine ⟨1 + w + 1, by omega, ?_⟩
          simp only [if_true]
          exact caseZ_zero hb
        · have hx : D.n c ≠ D.n 0 := fun h => hc0 (by injection h)
          obtain ⟨w, hw, hb⟩ := (((bl_dropn c (D.n acc :: r) (W := 3) (by omega)).append
            (bl_dropn acc r (W := s + 2) (by omega))).append (bl_zero r))
          refine ⟨1 + w, by omega, ?_⟩
          simp only [hc0, if_false]
          exact caseZ_ne hx hb
      obtain ⟨w, hw, hb⟩ := (bl_dropn 0 (D.n c :: D.n acc :: r) (W := 2) (by simp)).append inner
      refine ⟨1 + w + 1, by omega, ?_⟩
      simp only [true_and]
      exact caseZ_zero hb
    · have hx : D.n b ≠ D.n 0 := fun h => hb0 (by injection h)
      obtain ⟨w, hw, hb⟩ := ((((bl_dropn b (D.n c :: D.n acc :: r) (W := Nat.size b + 2) (by omega)).append
        (bl_dropn c (D.n acc :: r) (W := 3) (by omega))).append
        (bl_dropn acc r (W := s + 2) (by omega))).append (bl_zero r))
      refine ⟨1 + w, by omega, ?_⟩
      simp only [hb0, false_and, if_false]
      exact caseZ_ne hx hb
  refine ((s1.append s2).append s3).mono ?_
  omega

/-! ## 2. The core of subtraction -/

def subCore : List Instr := setupP ++ loopZ (bodyP subF) ++ finSub

theorem subCore_bl (X Y : ℕ) (r : List D) :
    BL subCore (D.n Y :: D.n X :: r) (D.n (X - Y) :: r)
      (6 * (Nat.size X + Nat.size Y) ^ 2 + 80 * (Nat.size X + Nat.size Y) + 100) := by
  have st := setup_bl X Y r
  obtain ⟨k, w1, hw1, ⟨i1, i2, i3, i4⟩, ht1, hb1⟩ :=
    adder_loop subF (ThetaSub X Y) (fun q h _ => thetaSub_step X Y q h) (Nat.size X + 1) (Nat.size Y)
      (X, 0, 1, Y) r (by simp) (by simp) (by simp) (thetaSub_init X Y)
  generalize hq1 : (nxS subF)^[k] (X, 0, 1, Y) = q1 at i1 i2 i3 i4 ht1 hb1
  obtain ⟨a1, c1, acc1, b1⟩ := q1
  simp only at i1 i2 i3 i4 ht1
  subst ht1
  obtain ⟨hcc, i, R, hinv, hz, hnz⟩ := sub_final X Y (0, c1, acc1, b1) i4 rfl
  simp only at hcc hinv hz hnz
  have hf := finSub_bl c1 acc1 b1 r hcc
  have hval : (if b1 = 0 ∧ c1 = 0 then brevAcc acc1 0 / 2 else 0) = X - Y := by
    have h2 := hinv 0
    rw [zero_mul, zero_add] at h2
    by_cases hh : b1 = 0 ∧ c1 = 0
    · rw [if_pos hh, h2, hz hh]; omega
    · rw [if_neg hh]
      have : b1 ≠ 0 ∨ c1 ≠ 0 := by tauto
      exact (hnz this).symm
  rw [hval] at hf
  have L1 : BL (loopZ (bodyP subF)) (embS (X, 0, 1, Y) ++ r) (embS (0, c1, acc1, b1) ++ r)
      (Nat.size X * (4 * (Nat.size X + Nat.size Y) + 52) + 1) := by
    refine ⟨w1, hw1.trans ?_, hb1⟩
    have e : 4 * (Nat.size X + 1 + Nat.size Y + 8) + 16 = 4 * (Nat.size X + Nat.size Y) + 52 := by
      omega
    simp only [e]
    exact le_rfl
  have hq : 2 * Nat.size acc1 ^ 2 + 16 * Nat.size acc1 + 2 * Nat.size b1 + 24
      ≤ 2 * (Nat.size X + 1) ^ 2 + 16 * (Nat.size X + 1) + 2 * Nat.size Y + 24 := by
    have hs : Nat.size acc1 ≤ Nat.size X + 1 := by simp only [Nat.size_zero] at i1; omega
    have := Nat.mul_le_mul hs hs
    nlinarith
  have chain := (st.append L1).append hf
  refine chain.mono ?_
  nlinarith

def subProg : List Instr := unpackP ++ subCore

/-- **Truncated subtraction without the weighted primitive.** -/
theorem subProg_spec (x : D) (r : List D) :
    ∃ w ≤ 120 * (x.size + 1) ^ 2,
      Block subProg (x :: r) (D.n (x.fst.toNat - x.snd.toNat) :: r) w := by
  have hA := D.size_toNat_le x.fst
  have hB := D.size_toNat_le x.snd
  have hf := D.size_fst_le x
  have hs := D.size_snd_le x
  obtain ⟨w, hw, hb⟩ := (unpack_bl x r).append (subCore_bl x.fst.toNat x.snd.toNat r)
  refine ⟨w, ?_, hb⟩
  have hN : Nat.size x.fst.toNat + Nat.size x.snd.toNat ≤ 2 * x.size := by omega
  have hsq := Nat.mul_le_mul hN hN
  nlinarith

theorem eff_offset_sub (S T : List D) (w : ℕ) (o : ℤ)
    (h : Instr.sub.eff S = some (T, w, o)) : o = 1 := by
  rcases S with _ | ⟨x, S⟩ <;> simp [Instr.eff] at h
  omega

/-- Replacing the primitive `sub`. -/
theorem sub_replace {S T : List D} {w : ℕ} (h : Block [Instr.sub] S T w) :
    ∃ w' ≤ 120 * w ^ 2, Block subProg S T w' := by
  have he := block_single_inv eff_offset_sub h
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at he
  · simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact subProg_spec x S

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.subProg_spec
#print axioms LonelyCx.BSM.sub_replace
