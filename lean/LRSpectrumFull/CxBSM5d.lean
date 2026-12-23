/-
# BSM bit programs, part 4: unpacking a pair of naturals, the finishing step, and `addProg`
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM5c`.

What this file does.
* `normP`, `unpackP`: from a tree `x` on the stack produce the two leaves `x.fst.toNat`,
  `x.snd.toNat` (a non-leaf component counts as `0`, as `toNat` says).
* `revFinish`: from a leaf `z` produce `brevAcc z 0 / 2` (reverse the bit string and strip the
  sentinel bit).
* `addProg = unpackP ++ addCore`, where `addCore` runs the ripple-carry loop `loopZ (bodyP addF)`
  over the bits of the first number, exchanges the two numbers, runs it again over the rest of the
  second number, pushes the last carry, then reverses.  It uses only `zero`, `bit`, `unbit`,
  `case`, `roll`, `drop`, `unpair`, jumps: no weighted arithmetic instruction.
* `addProg_spec`: from `x :: r` the program reaches `n (x.fst.toNat + x.snd.toNat) :: r` with
  weight at most `120 * (x.size + 1)^2`.

Weights.  Only `roll`, `dup`, `drop` are charged for sizes, and reading the second number while
the first is on top needs a `roll` in every round, so the weight is quadratic in the sizes, not
linear.  The primitive it replaces had weight `x.size + 1`.
-/
import LRSpectrumFull.CxBSM5c

namespace LonelyCx
namespace BSM

/-! ## 1. Unpacking -/

/-- Turn the top value into a leaf: a leaf stays, a pair is replaced by `0`. -/
def normP : List Instr := caseLP [] [Instr.drop, Instr.zero]

theorem norm_bl (v : D) (S : List D) : BL normP (v :: S) (D.n v.toNat :: S) (v.size + 4) := by
  cases v with
  | n a =>
    have h : Block ([] : List Instr) (D.n a :: S) (D.n a :: S) 0 := Block.nil _
    exact ⟨1 + 0 + 1, by omega, caseLP_leaf h⟩
  | p a b =>
    have h := (bl_drop (D.p a b) S).append (bl_zero S)
    obtain ⟨w, hw, hb⟩ := h
    refine ⟨1 + w, ?_, caseLP_pair (L := []) (P := [Instr.drop, Instr.zero]) hb⟩
    simp only [D.size] at *; omega

/-- From `x :: r` to `[x.snd.toNat, x.fst.toNat] ++ r` (both leaves). -/
def unpackP : List Instr :=
  caseLP [Instr.drop, Instr.zero, Instr.zero] [Instr.unpair] ++ normP ++ [Instr.roll 1] ++ normP

theorem unpack_bl (x : D) (r : List D) :
    BL unpackP (x :: r) (D.n x.snd.toNat :: D.n x.fst.toNat :: r) (5 * x.size + 15) := by
  have hf := D.size_fst_le x
  have hs := D.size_snd_le x
  have hA := D.size_toNat_le x.fst
  have hB := D.size_toNat_le x.snd
  have s1 : BL (caseLP [Instr.drop, Instr.zero, Instr.zero] [Instr.unpair]) (x :: r)
      (x.fst :: x.snd :: r) (x.size + 5) := by
    cases x with
    | n a =>
      have h : BL [Instr.drop, Instr.zero, Instr.zero] (D.n a :: r) (D.n 0 :: D.n 0 :: r)
          (Nat.size a + 4) :=
        (((bl_dropn a r (W := Nat.size a + 2) le_rfl).append (bl_zero r)).append (bl_zero (D.n 0 :: r))).mono
          (W' := Nat.size a + 4) (by omega)
      obtain ⟨w, hw, hb⟩ := h
      exact ⟨1 + w + 1, by have := dsize_n a; omega, caseLP_leaf hb⟩
    | p a b =>
      exact ⟨1 + 1, by omega, caseLP_pair (L := [Instr.drop, Instr.zero, Instr.zero])
        (Block.single (i := Instr.unpair) (by simp [Instr.eff, D.fst, D.snd]))⟩
  have s2 := norm_bl x.fst (x.snd :: r)
  have s3 : BL [Instr.roll 1] (D.n x.fst.toNat :: x.snd :: r) (x.snd :: D.n x.fst.toNat :: r)
      (2 * x.size + 2) := bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have s4 := norm_bl x.snd (D.n x.fst.toNat :: r)
  exact (((s1.append s2).append s3).append s4).mono (by omega)

/-! ## 2. Reversal and stripping the sentinel -/

/-- From a leaf `z` produce `brevAcc z 0 / 2`. -/
def revFinish : List Instr := [Instr.zero, Instr.roll 1] ++ brevProg ++ [Instr.drop, Instr.unbit]

theorem revFinish_bl (z : ℕ) (r : List D) (s : ℕ) (hs : Nat.size z ≤ s) :
    BL revFinish (D.n z :: r) (D.n (brevAcc z 0 / 2) :: r) (2 * s ^ 2 + 15 * s + 8) := by
  have s1 : BL [Instr.zero] (D.n z :: r) (D.n 0 :: D.n z :: r) 1 := bl_zero _
  have s2 : BL [Instr.roll 1] (D.n 0 :: D.n z :: r) (D.n z :: D.n 0 :: r) (s + 3) :=
    bl_roll1 _ _ _ (W := s + 3) (by simp only [dsize_n, Nat.size_zero]; omega)
  obtain ⟨w, hw, hb⟩ := brevProg_spec z 0 s (by simpa using hs) r
  have s3 : BL brevProg (D.n z :: D.n 0 :: r) (D.n 0 :: D.n (brevAcc z 0) :: r)
      (s * (2 * (s + 3) + 8) + 1) := by
    refine ⟨w, hw.trans ?_, hb⟩
    have := Nat.mul_le_mul_right (2 * (s + 3) + 8) hs
    omega
  have s4 : BL [Instr.drop] (D.n 0 :: D.n (brevAcc z 0) :: r) (D.n (brevAcc z 0) :: r) 2 :=
    bl_dropn _ _ (by simp)
  have s5 : BL [Instr.unbit] (D.n (brevAcc z 0) :: r) (D.n (brevAcc z 0 / 2) :: r) 1 :=
    bl_unbit _ _
  refine ((((s1.append s2).append s3).append s4).append s5).mono ?_
  nlinarith

/-! ## 3. Setup, exchange, finish for addition -/

def setupP : List Instr := [Instr.zero, Instr.bit true, Instr.zero, Instr.roll 3]

theorem setup_bl (A B : ℕ) (r : List D) :
    BL setupP (D.n B :: D.n A :: r) (embS (A, 0, 1, B) ++ r)
      (Nat.size A + Nat.size B + 9) := by
  have s1 : BL [Instr.zero] (D.n B :: D.n A :: r) (D.n 0 :: D.n B :: D.n A :: r) 1 := bl_zero _
  have s2 := bl_bitB true 0 (D.n B :: D.n A :: r)
  have s3 : BL [Instr.zero] (D.n (Nat.bit true 0) :: D.n B :: D.n A :: r)
      (D.n 0 :: D.n (Nat.bit true 0) :: D.n B :: D.n A :: r) 1 := bl_zero _
  have e1 : Nat.bit true 0 = 1 := rfl
  have s4 : BL [Instr.roll 3] (D.n 0 :: D.n (Nat.bit true 0) :: D.n B :: D.n A :: r)
      (D.n A :: D.n 0 :: D.n (Nat.bit true 0) :: D.n B :: r)
      (Nat.size A + Nat.size B + 6) :=
    bl_roll3 _ _ _ _ _ (W := Nat.size A + Nat.size B + 6) (by simp only [dsize_n, e1]; simp; omega)
  have := (((s1.append s2).append s3).append s4).mono (W' := Nat.size A + Nat.size B + 9)
    (by omega)
  refine this.cast ?_
  simp [embS, e1]

def swapP : List Instr := [Instr.roll 2, Instr.roll 2, Instr.roll 3]

theorem swap_bl (a c acc b : ℕ) (r : List D) {W : ℕ}
    (hW : 1 + (Nat.size a + 1) + (Nat.size c + 1) + (Nat.size acc + 1) + (Nat.size b + 1) ≤ W) :
    BL swapP (embS (a, c, acc, b) ++ r) (embS (b, c, acc, a) ++ r) (3 * W) := by
  have s1 : BL [Instr.roll 2] (D.n a :: D.n c :: D.n acc :: D.n b :: r)
      (D.n acc :: D.n a :: D.n c :: D.n b :: r) W :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s2 : BL [Instr.roll 2] (D.n acc :: D.n a :: D.n c :: D.n b :: r)
      (D.n c :: D.n acc :: D.n a :: D.n b :: r) W :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s3 : BL [Instr.roll 3] (D.n c :: D.n acc :: D.n a :: D.n b :: r)
      (D.n b :: D.n c :: D.n acc :: D.n a :: r) W :=
    bl_roll3 _ _ _ _ _ (by simp only [dsize_n]; omega)
  exact ((s1.append s2).append s3).mono (by omega)

/-- Finish for addition: `[0, c, acc, 0] -> [(A+B)]` where `brevAcc (bit c acc) 0 / 2` is read off. -/
def finAdd : List Instr :=
  [Instr.drop, Instr.roll 2, Instr.drop] ++ caseZ [Instr.drop, Instr.bit false]
    [Instr.drop, Instr.bit true] ++ revFinish

theorem finAdd_bl (c acc : ℕ) (r : List D) (hc : c ≤ 1) :
    BL finAdd (D.n 0 :: D.n c :: D.n acc :: D.n 0 :: r)
      (D.n (brevAcc (Nat.bit (decide (c ≠ 0)) acc) 0 / 2) :: r)
      (2 * (Nat.size acc) ^ 2 + 20 * Nat.size acc + 39) := by
  have hsc : Nat.size c ≤ 1 := by
    have : Nat.size c ≤ Nat.size 1 := Nat.size_le_size hc
    simpa using this
  set s := Nat.size acc with hs
  have s1 : BL [Instr.drop] (D.n 0 :: D.n c :: D.n acc :: D.n 0 :: r)
      (D.n c :: D.n acc :: D.n 0 :: r) 2 := bl_dropn _ _ (by simp)
  have s2 : BL [Instr.roll 2] (D.n c :: D.n acc :: D.n 0 :: r) (D.n 0 :: D.n c :: D.n acc :: r)
      (s + 5) := bl_roll2 _ _ _ _ (by simp only [dsize_n]; simp; omega)
  have s3 : BL [Instr.drop] (D.n 0 :: D.n c :: D.n acc :: r) (D.n c :: D.n acc :: r) 2 :=
    bl_dropn _ _ (by simp)
  have s4 : BL (caseZ [Instr.drop, Instr.bit false] [Instr.drop, Instr.bit true])
      (D.n c :: D.n acc :: r) (D.n (Nat.bit (decide (c ≠ 0)) acc) :: r) 5 := by
    by_cases h0 : c = 0
    · subst h0
      have d := (bl_dropn 0 (D.n acc :: r) (W := 2) (by simp)).append (bl_bitB false acc r)
      obtain ⟨w, hw, hb⟩ := d
      refine ⟨1 + w + 1, by omega, ?_⟩
      have e : decide ((0 : ℕ) ≠ 0) = false := by simp
      rw [e]
      exact caseZ_zero hb
    · have hx : D.n c ≠ D.n 0 := fun h => h0 (by injection h)
      have e : decide (c ≠ 0) = true := by simp [h0]
      have d := (bl_dropn c (D.n acc :: r) (W := 3) (by omega)).append (bl_bitB true acc r)
      obtain ⟨w, hw, hb⟩ := d
      refine ⟨1 + w, by omega, ?_⟩
      rw [e]
      exact caseZ_ne hx hb
  have s5 := revFinish_bl (Nat.bit (decide (c ≠ 0)) acc) r (s + 1)
    (by have := size_bit_le (decide (c ≠ 0)) acc; omega)
  refine ((((s1.append s2).append s3).append s4).append s5).mono ?_
  nlinarith

/-! ## 4. The core of addition -/

def addCore : List Instr :=
  setupP ++ loopZ (bodyP addF) ++ swapP ++ loopZ (bodyP addF) ++ finAdd

theorem thetaAdd_swap (A B : ℕ) (q : AS) (h : ThetaAdd A B q) :
    ThetaAdd B A (q.2.2.2, q.2.1, q.2.2.1, q.1) := by
  obtain ⟨hc, i, R, ha, hb, hrel, hR, hinv⟩ := h
  exact ⟨hc, i, R, hb, ha, by rw [Nat.add_comm]; exact hrel, hR, hinv⟩

theorem add_value {acc i R c X Y : ℕ} (hinv : RInv acc i R) (hc : c ≤ 1)
    (hrel : X + Y = R + c * 2 ^ i) :
    brevAcc (Nat.bit (decide (c ≠ 0)) acc) 0 / 2 = X + Y := by
  have h2 := RInv_step hinv (decide (c ≠ 0)) 0
  rw [h2, dec_ne_toNat c hc, zero_mul, zero_add, hrel]
  generalize R + c * 2 ^ i = m
  omega

theorem addCore_bl (A B : ℕ) (r : List D) :
    BL addCore (D.n B :: D.n A :: r) (D.n (A + B) :: r)
      (6 * (Nat.size A + Nat.size B) ^ 2 + 80 * (Nat.size A + Nat.size B) + 100) := by
  have st := setup_bl A B r
  obtain ⟨k, w1, hw1, ⟨i1, i2, i3, i4⟩, ht1, hb1⟩ :=
    adder_loop addF (ThetaAdd A B) (fun q h _ => thetaAdd_step A B q h) (Nat.size A + 1) (Nat.size B) (A, 0, 1, B) r
      (by simp) (by simp) (by simp) (thetaAdd_init A B)
  generalize hq1 : (nxS addF)^[k] (A, 0, 1, B) = q1 at i1 i2 i3 i4 ht1 hb1
  obtain ⟨a1, c1, acc1, b1⟩ := q1
  simp only at i1 i2 i3 i4 ht1
  subst ht1
  have sw := swap_bl 0 c1 acc1 b1 r (W := Nat.size A + Nat.size B + 9) (by
    have : Nat.size c1 ≤ 1 := by
      have := Nat.size_le_size i3
      simpa using this
    simp only [Nat.size_zero] at i1 ⊢
    omega)
  obtain ⟨k2, w2, hw2, ⟨j1, j2, j3, j4⟩, ht2, hb2⟩ :=
    adder_loop addF (ThetaAdd B A) (fun q h _ => thetaAdd_step B A q h) (Nat.size B + (Nat.size A + 1)) 0
      (b1, c1, acc1, 0) r (by simp only [Nat.size_zero] at i1 ⊢; omega) (by simp) i3
      (by simpa using thetaAdd_swap A B _ i4)
  generalize hq2 : (nxS addF)^[k2] (b1, c1, acc1, 0) = q2 at j1 j2 j3 j4 ht2 hb2
  obtain ⟨a2, c2, acc2, b2⟩ := q2
  simp only at j1 j2 j3 j4 ht2
  subst ht2
  have hb2z : b2 = 0 := Nat.size_eq_zero.1 (Nat.le_zero.1 j2)
  subst hb2z
  obtain ⟨hcc, i, R, hrel, hinv⟩ := add_final B A (0, c2, acc2, 0) j4 rfl rfl
  simp only at hcc hrel hinv
  have hf := finAdd_bl c2 acc2 r hcc
  rw [add_value hinv hcc hrel] at hf
  have hfin : B + A = A + B := Nat.add_comm _ _
  rw [hfin] at hf
  have hsz : Nat.size acc2 ≤ Nat.size B + (Nat.size A + 1) := by
    simp only [Nat.size_zero] at j1; omega
  have hq : ∀ m : ℕ, Nat.size acc2 ≤ m → 2 * (Nat.size acc2) ^ 2 + 20 * Nat.size acc2 + 39
      ≤ 2 * m ^ 2 + 20 * m + 39 := by
    intro m hm
    have := Nat.mul_le_mul hm hm
    nlinarith
  have hfw := hq _ hsz
  have L1 : BL (loopZ (bodyP addF)) (embS (A, 0, 1, B) ++ r) (embS (0, c1, acc1, b1) ++ r)
      (Nat.size A * (4 * (Nat.size A + Nat.size B) + 52) + 1) := by
    refine ⟨w1, hw1.trans ?_, hb1⟩
    have e : 4 * (Nat.size A + 1 + Nat.size B + 8) + 16 = 4 * (Nat.size A + Nat.size B) + 52 := by
      omega
    simp only [e]
    exact le_rfl
  have L2 : BL (loopZ (bodyP addF)) (embS (b1, c1, acc1, 0) ++ r) (embS (0, c2, acc2, 0) ++ r)
      (Nat.size B * (4 * (Nat.size A + Nat.size B) + 52) + 1) := by
    refine ⟨w2, hw2.trans ?_, hb2⟩
    have e : 4 * (Nat.size B + (Nat.size A + 1) + 0 + 8) + 16 = 4 * (Nat.size A + Nat.size B) + 52 := by
      omega
    simp only [e]
    have := Nat.mul_le_mul_right (4 * (Nat.size A + Nat.size B) + 52) i2
    omega
  have chain := ((((st.append L1).append sw).append L2).append hf)
  refine chain.mono ?_
  nlinarith

/-! ## 5. The addition program -/

/-- Addition as a bit program: `x :: r` goes to `n (x.fst.toNat + x.snd.toNat) :: r`. -/
def addProg : List Instr := unpackP ++ addCore

/-- **Addition without the weighted primitive.**  The program `addProg` uses only data-movement
instructions, `case`, `bit`, `unbit`, `unpair` and jumps; its weight is at most
`120 * (x.size + 1)^2`. -/
theorem addProg_spec (x : D) (r : List D) :
    ∃ w ≤ 120 * (x.size + 1) ^ 2,
      Block addProg (x :: r) (D.n (x.fst.toNat + x.snd.toNat) :: r) w := by
  have hA := D.size_toNat_le x.fst
  have hB := D.size_toNat_le x.snd
  have hf := D.size_fst_le x
  have hs := D.size_snd_le x
  obtain ⟨w, hw, hb⟩ := (unpack_bl x r).append (addCore_bl x.fst.toNat x.snd.toNat r)
  refine ⟨w, ?_, hb⟩
  have hN : Nat.size x.fst.toNat + Nat.size x.snd.toNat ≤ 2 * x.size := by omega
  have hsq := Nat.mul_le_mul hN hN
  nlinarith

/-! ## 6. Inversion of a one-instruction block -/

theorem block_single_inv {i : Instr} (hi1 : ∀ S T w o, i.eff S = some (T, w, o) → o = 1)
    {S T : List D} {w : ℕ} (h : Block [i] S T w) : i.eff S = some (T, w, 1) := by
  have h' : Reach [i] 0 S 1 T w := h
  cases h' with
  | @step pc pc1 pc2 S0 S1 S2 w1 w2 hs h2 =>
    obtain ⟨i', o, hget, he, hp⟩ := hs
    have hi : i' = i := by simpa using hget.symm
    subst hi
    have ho := hi1 _ _ _ _ he
    subst ho
    obtain rfl : pc1 = 1 := by omega
    cases h2 with
    | refl => simpa using he
    | step hs2 _ =>
      obtain ⟨i2, o2, hget2, _, _⟩ := hs2
      simp at hget2

theorem eff_offset_add (S T : List D) (w : ℕ) (o : ℤ)
    (h : Instr.add.eff S = some (T, w, o)) : o = 1 := by
  rcases S with _ | ⟨x, S⟩ <;> simp [Instr.eff] at h
  omega

/-- Replacing the primitive: any run of the primitive `add` is matched by `addProg` on the same
stack, at weight at most `120 * w^2` where `w` is the primitive's weight. -/
theorem add_replace {S T : List D} {w : ℕ} (h : Block [Instr.add] S T w) :
    ∃ w' ≤ 120 * w ^ 2, Block addProg S T w' := by
  have he := block_single_inv eff_offset_add h
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at he
  · simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨w', hw', hb⟩ := addProg_spec x S
    exact ⟨w', hw', hb⟩

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.addProg_spec
#print axioms LonelyCx.BSM.add_replace
