/-
# BSM bit programs for multiplication (Stage II-b, block 2, part 2)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM7` (expansion of primitives, `Rep`) and so `CxBSM6`, `CxBSM5*` (`addProg`, `loopZ_run`).

What this file does.  `mulProg` multiplies the two components of the top tree by the school method
(shift and add), using only `zero`, `bit`, `unbit`, `case`, `roll`, `dup`, `drop`, `pair`, `unpair`,
jumps and the bit program `addProg`: no weighted arithmetic instruction.

State of the loop, top of stack first: `[b, a, acc]`.  One round looks at the lowest bit of `b`; if it
is set it adds `a` to `acc` (through `addProg` on the pair `(acc, a)`); then `a` is doubled and `b`
is halved.  The loop invariant is `acc + a * b = A * B` together with `size a + size b <= size A + size B`.

* `bl_rollG`, `bl_dupG`: roll and dup on an explicit prefix with an explicit weight.
* `mulProg`, `mulProg_spec`: from `x :: r` reach `n (x.fst.toNat * x.snd.toNat) :: r` with weight at
  most `3000 * (x.size + 1)^3`.
* `mul_replace`: any run of the primitive `mul` of weight `w` is matched by `mulProg` with weight at
  most `3000 * w^2`.
* `noArith_mulProg`: no weighted arithmetic instruction occurs in `mulProg`.

What is not done.  Nothing here mentions a Turing machine; weights are those of `Instr.eff`.
-/
import LRSpectrumFull.CxBSM7

namespace LonelyCx
namespace BSM

/-! ## 0. Roll and dup on an explicit prefix -/

theorem bl_rollG (pre : List D) (v : D) (rest : List D) {W : ℕ}
    (hW : 1 + (pre.map D.size).sum + v.size ≤ W) :
    BL [Instr.roll pre.length] (pre ++ v :: rest) (v :: (pre ++ rest)) W := by
  refine BL.one ?_ hW
  have h1 : (pre ++ v :: rest).drop pre.length = v :: rest := List.drop_left' rfl
  have h2 : (pre ++ v :: rest).take pre.length = pre := List.take_left' rfl
  have h3 : (pre ++ v :: rest).take (pre.length + 1) = pre ++ [v] := by
    rw [List.take_append]; simp
  simp [Instr.eff, h1, h2, topw, h3]
  try omega

theorem bl_dupG (pre : List D) (v : D) (rest : List D) {W : ℕ}
    (hW : 1 + (pre.map D.size).sum + v.size ≤ W) :
    BL [Instr.dup pre.length] (pre ++ v :: rest) (v :: (pre ++ v :: rest)) W := by
  refine BL.one ?_ hW
  have h1 : (pre ++ v :: rest).drop pre.length = v :: rest := List.drop_left' rfl
  have h3 : (pre ++ v :: rest).take (pre.length + 1) = pre ++ [v] := by
    rw [List.take_append]; simp
  simp [Instr.eff, h1, topw, h3]
  try omega

theorem bl_dup0 (x : D) (S : List D) : BL [Instr.dup 0] (x :: S) (x :: x :: S) (1 + x.size) := by
  refine BL.one ?_ le_rfl
  simp [Instr.eff, topw]
  try omega

/-! ## 1. The programs -/

def mulEven : List Instr := [Instr.unbit, Instr.roll 1, Instr.bit false, Instr.roll 1]

def mulOdd : List Instr :=
  [Instr.roll 1, Instr.dup 0, Instr.roll 3, Instr.pair] ++ addProg ++
    [Instr.roll 2, Instr.unbit, Instr.roll 2, Instr.bit false, Instr.roll 1]

def mulBody : List Instr := caseBit mulEven mulOdd

def mulSetup : List Instr := [Instr.zero, Instr.roll 1, Instr.roll 2, Instr.roll 1]

/-- Multiplication by shift and add on the pair on top of the stack. -/
def mulProg : List Instr :=
  unpackP ++ mulSetup ++ loopZ mulBody ++ [Instr.drop, Instr.drop]

/-! ## 2. One round -/

theorem bit_false_eq (a : ℕ) : Nat.bit false a = 2 * a := by simp [Nat.bit_val]

theorem mulEven_bl (b a acc : ℕ) (r : List D) {P : ℕ} (hb0 : b ≠ 0)
    (hsb : Nat.size b ≤ P) (hsa : Nat.size (Nat.bit false a) ≤ P) (hsa' : Nat.size a ≤ P)
    (hsc : Nat.size acc ≤ P) :
    BL mulEven (D.n b :: D.n a :: D.n acc :: r)
      (D.n (b / 2) :: D.n (Nat.bit false a) :: D.n acc :: r) (4 * P + 8) := by
  have hh := size_half_le b
  have s1 := bl_unbit b (D.n a :: D.n acc :: r)
  have s2 : BL [Instr.roll 1] (D.n (b / 2) :: D.n a :: D.n acc :: r)
      (D.n a :: D.n (b / 2) :: D.n acc :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have s3 := bl_bitB false a (D.n (b / 2) :: D.n acc :: r)
  have s4 : BL [Instr.roll 1] (D.n (Nat.bit false a) :: D.n (b / 2) :: D.n acc :: r)
      (D.n (b / 2) :: D.n (Nat.bit false a) :: D.n acc :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  refine (((s1.append s2).append s3).append s4).mono ?_
  omega

theorem mulOdd_bl (b a acc : ℕ) (r : List D) {P : ℕ}
    (hsb : Nat.size b ≤ P) (hsb2 : Nat.size (b / 2) ≤ P) (hsa : Nat.size (Nat.bit false a) ≤ P)
    (hsa' : Nat.size a ≤ P) (hsc : Nat.size acc ≤ P) (hsc' : Nat.size (acc + a) ≤ P) :
    BL mulOdd (D.n b :: D.n a :: D.n acc :: r)
      (D.n (b / 2) :: D.n (Nat.bit false a) :: D.n (acc + a) :: r) (500 * (P + 2) ^ 2) := by
  have s1 : BL [Instr.roll 1] (D.n b :: D.n a :: D.n acc :: r) (D.n a :: D.n b :: D.n acc :: r)
      (4 * P + 8) := bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have s2 := bl_dup0 (D.n a) (D.n b :: D.n acc :: r)
  have s3 : BL [Instr.roll 3] (D.n a :: D.n a :: D.n b :: D.n acc :: r)
      (D.n acc :: D.n a :: D.n a :: D.n b :: r) (4 * P + 8) :=
    bl_roll3 _ _ _ _ _ (by simp only [dsize_n]; omega)
  have s4 := bl_pair (D.n acc) (D.n a) (D.n a :: D.n b :: r)
  obtain ⟨w5, hw5, b5⟩ := addProg_spec (D.p (D.n acc) (D.n a)) (D.n a :: D.n b :: r)
  have hv : (D.p (D.n acc) (D.n a)).fst.toNat + (D.p (D.n acc) (D.n a)).snd.toNat = acc + a := rfl
  rw [hv] at b5
  have hsz : (D.p (D.n acc) (D.n a)).size + 1 ≤ 2 * P + 4 := by
    simp only [D.size]; omega
  have hw5' : w5 ≤ 480 * (P + 2) ^ 2 := by
    have := Nat.mul_le_mul hsz hsz
    have h2 : (D.p (D.n acc) (D.n a)).size + 1 ≤ 2 * (P + 2) := by omega
    have h3 := Nat.mul_le_mul h2 h2
    nlinarith
  have s5 : BL addProg (D.p (D.n acc) (D.n a) :: D.n a :: D.n b :: r)
      (D.n (acc + a) :: D.n a :: D.n b :: r) (480 * (P + 2) ^ 2) := ⟨w5, hw5', b5⟩
  have s6 : BL [Instr.roll 2] (D.n (acc + a) :: D.n a :: D.n b :: r)
      (D.n b :: D.n (acc + a) :: D.n a :: r) (4 * P + 8) :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s7 := bl_unbit b (D.n (acc + a) :: D.n a :: r)
  have s8 : BL [Instr.roll 2] (D.n (b / 2) :: D.n (acc + a) :: D.n a :: r)
      (D.n a :: D.n (b / 2) :: D.n (acc + a) :: r) (4 * P + 8) :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s9 := bl_bitB false a (D.n (b / 2) :: D.n (acc + a) :: r)
  have s10 : BL [Instr.roll 1] (D.n (Nat.bit false a) :: D.n (b / 2) :: D.n (acc + a) :: r)
      (D.n (b / 2) :: D.n (Nat.bit false a) :: D.n (acc + a) :: r) (4 * P + 8) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have all := (((((((((s1.append s2).append s3).append s4).append s5).append s6).append s7).append
    s8).append s9).append s10)
  refine all.mono ?_
  have := dsize_n a
  nlinarith

/-! ## 3. The loop -/

abbrev MS := ℕ × ℕ × ℕ

def mulNx (s : MS) : MS :=
  (s.1 / 2, Nat.bit false s.2.1, if s.1 % 2 = 1 then s.2.2 + s.2.1 else s.2.2)

def mulEmb (r : List D) (s : MS) : List D := [D.n s.1, D.n s.2.1, D.n s.2.2] ++ r

def MulInv (A B P : ℕ) (s : MS) : Prop :=
  s.2.2 + s.2.1 * s.1 = A * B ∧ Nat.size s.2.1 + Nat.size s.1 ≤ P

theorem mul_acc_size (A B acc a b : ℕ) (h : acc + a * b = A * B) :
    Nat.size acc ≤ Nat.size A + Nat.size B := by
  have : acc ≤ A * B := by omega
  exact (Nat.size_le_size this).trans (size_mul_le' A B)

theorem mulInv_step (A B P : ℕ) (s : MS) (h : MulInv A B P s) (hne : s.1 ≠ 0) :
    MulInv A B P (mulNx s) := by
  obtain ⟨b, a, acc⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2 hne
  have hh := size_half b hne
  have hb := size_bit_le false a
  refine ⟨?_, ?_⟩
  · simp only [mulNx, bit_false_eq]
    have key : a * b = a * (2 * (b / 2)) + a * (b % 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    by_cases ho : b % 2 = 1
    · simp only [ho, if_true]
      rw [ho, Nat.mul_one] at key
      nlinarith
    · have : b % 2 = 0 := by omega
      simp only [ho, if_false]
      rw [this, Nat.mul_zero, Nat.add_zero] at key
      nlinarith
  · simp only [mulNx]
    omega

theorem mulBody_bl (A B P : ℕ) (r : List D) (s : MS) (h : MulInv A B P s) (hne : s.1 ≠ 0)
    (hP : Nat.size A + Nat.size B ≤ P) :
    BL mulBody (mulEmb r s) (mulEmb r (mulNx s)) (510 * (P + 2) ^ 2) := by
  have hn := mulInv_step A B P s h hne
  obtain ⟨b, a, acc⟩ := s
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := hn
  simp only at h1 h2 hne
  have hacc := mul_acc_size A B acc a b h1
  have hh := size_half b hne
  have hb := size_bit_le false a
  have hbpos : 1 ≤ Nat.size b := by
    have := Nat.size_pos.2 (Nat.pos_of_ne_zero hne); omega
  by_cases ho : b % 2 = 1
  · simp only [mulNx, ho, if_true, mulEmb] at h1' h2' ⊢
    have hacc' := mul_acc_size A B (acc + a) (Nat.bit false a) (b / 2) h1'
    obtain ⟨w, hw, hb'⟩ := mulOdd_bl b a acc r (P := P) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hp1 : 1 ≤ (P + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact ⟨1 + w, by omega, caseBit_odd ho hb'⟩
  · have he : b % 2 = 0 := by omega
    simp only [mulNx, ho, if_false, mulEmb] at h1' h2' ⊢
    obtain ⟨w, hw, hb'⟩ := mulEven_bl b a acc r (P := P) hne (by omega) (by omega) (by omega)
      (by omega)
    exact ⟨1 + w + 1, by nlinarith, caseBit_even he hb'⟩

/-! ## 4. The specification -/

theorem noArith_mulProg : noArith mulProg = true := by decide +kernel

theorem mulProg_spec (x : D) (r : List D) :
    ∃ w ≤ 3000 * (x.size + 1) ^ 3,
      Block mulProg (x :: r) (D.n (x.fst.toNat * x.snd.toNat) :: r) w := by
  have hA := D.size_toNat_le x.fst
  have hB := D.size_toNat_le x.snd
  have hf := D.size_fst_le x
  have hs := D.size_snd_le x
  set A := x.fst.toNat with hAdef
  set B := x.snd.toNat with hBdef
  set P := Nat.size A + Nat.size B with hPdef
  have st1 := unpack_bl x r
  -- setup: [b, a] -> [b, a, 0]
  have u1 : BL [Instr.zero] (D.n B :: D.n A :: r) (D.n 0 :: D.n B :: D.n A :: r) 1 := bl_zero _
  have u2 : BL [Instr.roll 1] (D.n 0 :: D.n B :: D.n A :: r) (D.n B :: D.n 0 :: D.n A :: r)
      (P + 3) := bl_roll1 _ _ _ (by simp only [dsize_n, Nat.size_zero]; omega)
  have u3 : BL [Instr.roll 2] (D.n B :: D.n 0 :: D.n A :: r) (D.n A :: D.n B :: D.n 0 :: r)
      (P + 4) := bl_roll2 _ _ _ _ (by simp only [dsize_n, Nat.size_zero]; omega)
  have u4 : BL [Instr.roll 1] (D.n A :: D.n B :: D.n 0 :: r) (D.n B :: D.n A :: D.n 0 :: r)
      (P + 3) := bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have setup : BL mulSetup (D.n B :: D.n A :: r) (D.n B :: D.n A :: D.n 0 :: r) (3 * P + 11) := by
    have := (((u1.append u2).append u3).append u4)
    exact this.mono (by omega)
  -- the loop
  have run := loopZ_run (σ := MS) mulBody (510 * (P + 2) ^ 2) (mulEmb r) (fun s => s.1) mulNx
    (MulInv A B P) (fun s => Nat.size s.1) (fun s => ⟨[D.n s.2.1, D.n s.2.2] ++ r, rfl⟩)
    (fun s h hne => mulInv_step A B P s h hne)
    (fun s _ hne => by simp only [mulNx]; exact Nat.lt_of_add_one_le (size_half s.1 hne).le)
    (fun s h hne => by
      obtain ⟨w, hw, hb⟩ := mulBody_bl A B P r s h hne le_rfl
      exact ⟨w, hw, hb⟩)
    (Nat.size B) (B, A, 0) le_rfl ⟨by simp, by simp [hPdef]⟩
  obtain ⟨k, hk, w, hw, hI, ht, hb⟩ := run
  generalize hq : mulNx^[k] (B, A, 0) = q at hI ht hb
  obtain ⟨b', a', acc'⟩ := q
  obtain ⟨h1, h2⟩ := hI
  simp only at h1 h2 ht
  subst ht
  have hacc : acc' = A * B := by simpa using h1
  have hacs := mul_acc_size A B acc' a' 0 (by simpa using h1)
  have cl1 : BL [Instr.drop] (D.n 0 :: D.n a' :: D.n acc' :: r) (D.n a' :: D.n acc' :: r) 2 :=
    bl_dropn 0 _ (by simp)
  have cl2 : BL [Instr.drop] (D.n a' :: D.n acc' :: r) (D.n acc' :: r) (P + 2) :=
    bl_dropn a' _ (by simp at h2; omega)
  have fin : BL [Instr.drop, Instr.drop] (D.n 0 :: D.n a' :: D.n acc' :: r) (D.n acc' :: r) (P + 4) := by
    have := cl1.append cl2
    exact this.mono (by omega)
  have L : BL (loopZ mulBody) (D.n B :: D.n A :: D.n 0 :: r) (D.n 0 :: D.n a' :: D.n acc' :: r)
      (Nat.size B * (510 * (P + 2) ^ 2 + 2) + 1) := by
    refine ⟨w, hw.trans ?_, by simpa [mulEmb] using hb⟩
    have := Nat.mul_le_mul_right (510 * (P + 2) ^ 2 + 2) hk
    omega
  have chain := ((st1.append setup).append L).append fin
  have hr : acc' = x.fst.toNat * x.snd.toNat := by rw [hacc]
  obtain ⟨w0, hw0, hb0⟩ := chain
  refine ⟨w0, ?_, ?_⟩
  · refine hw0.trans ?_
    have hPs : P ≤ 2 * x.size := by omega
    have hBs : Nat.size B ≤ x.size := by omega
    have h3 : (P + 2) ^ 2 ≤ 4 * (x.size + 1) ^ 2 := by nlinarith
    have h4 : Nat.size B * (510 * (P + 2) ^ 2 + 2) ≤ x.size * (2040 * (x.size + 1) ^ 2 + 2) := by
      apply Nat.mul_le_mul hBs; omega
    nlinarith [Nat.zero_le x.size]
  · rw [hr] at hb0
    simpa [mulProg, List.append_assoc] using hb0

theorem eff_mul_off (S : List D) (T : List D) (w : ℕ) (o : ℤ)
    (h : Instr.mul.eff S = some (T, w, o)) : o = 1 := eff_prim_off Instr.mul rfl S T w o h

/-- Replacing the primitive: any run of the primitive `mul` is matched by `mulProg`. -/
theorem mul_replace {S T : List D} {w : ℕ} (h : Block [Instr.mul] S T w) :
    ∃ w' ≤ 3000 * w ^ 2, Block mulProg S T w' := by
  have he := block_single_inv (fun S T w o h => eff_mul_off S T w o h) h
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at he
  · simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨w', hw', hb⟩ := mulProg_spec x S
    refine ⟨w', ?_, hb⟩
    have : (x.size + 1) ^ 3 ≤ ((x.size + 1) * (x.size + 1)) ^ 2 := by
      have h1 : 1 ≤ x.size + 1 := by omega
      calc (x.size + 1) ^ 3 ≤ (x.size + 1) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
        _ = _ := by ring
    omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.mulProg_spec
#print axioms LonelyCx.BSM.mul_replace
#print axioms LonelyCx.BSM.noArith_mulProg
