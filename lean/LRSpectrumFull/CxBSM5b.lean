/-
# BSM bit programs, part 2: the ripple-carry loop body and loop for an arbitrary full-adder table
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM5`.

What this file does.  A table `f : Bool -> Bool -> Bool -> Bool x Bool` maps (bit of the top number,
bit of the second number, carry in) to (result bit, carry out).  With the stack
`[a, c, acc, b]` (four leaves; `a` on top, `c` the carry as `0/1`, `acc` the accumulator of result
bits, `b` the second number) the program `bodyP f` removes the lowest bits of `a` and `b`, applies
`f`, pushes the result bit onto `acc` and replaces `c` by the carry out.  The same program serves
addition and subtraction; only the table changes.

* `bodyP f`, `body_bl`: one round, weight at most `4 K + 14` with `K = P + Q + 8` when
  `size a + size acc <= P`, `size b <= Q`, `c <= 1`, `a != 0`.
* `adder_loop`: the loop `loopZ (bodyP f)` runs `nxS f` repeatedly until `a = 0`, with a user
  supplied invariant `Theta` for the arithmetic meaning, and weight at most
  `size a * (4 K + 16) + 1`.

What is not done.  The arithmetic meaning (addition, subtraction) is in the next file.
-/
import LRSpectrumFull.CxBSM5

namespace LonelyCx
namespace BSM

/-! ## 1. Pieces of the round -/

/-- A full-adder table: (bit of top number, bit of second number, carry in) -> (bit, carry out). -/
abbrev FA := Bool → Bool → Bool → Bool × Bool

/-- Push the leaf `0` or `1`. -/
def pushC (c : Bool) : List Instr := if c then [Instr.zero, Instr.bit true] else [Instr.zero]

theorem pushC_bl (c : Bool) (S : List D) : BL (pushC c) S (D.n c.toNat :: S) 2 := by
  cases c
  · exact (bl_zero S).mono (by omega)
  · have h := (bl_zero S).append (bl_bitB true 0 S)
    exact h.cast (by simp [Nat.bit])

/-- After the carry has been dropped the stack is `[b', a', acc]`: push the result bit and the carry
out, and restore the order `[a', c', acc', b']`. -/
def fin (f : FA) (a0 b0 c : Bool) : List Instr :=
  [Instr.roll 2, Instr.bit (f a0 b0 c).1] ++ pushC (f a0 b0 c).2 ++ [Instr.roll 3]

theorem fin_bl (f : FA) (a0 b0 c : Bool) (b' a' acc : ℕ) (r : List D) {K : ℕ}
    (h1 : 1 + (Nat.size b' + 1) + (Nat.size a' + 1) + (Nat.size acc + 1) ≤ K)
    (h2 : 1 + 2 + (Nat.size (Nat.bit (f a0 b0 c).1 acc) + 1) + (Nat.size b' + 1)
      + (Nat.size a' + 1) ≤ K) :
    BL (fin f a0 b0 c) (D.n b' :: D.n a' :: D.n acc :: r)
      (D.n a' :: D.n (f a0 b0 c).2.toNat :: D.n (Nat.bit (f a0 b0 c).1 acc) :: D.n b' :: r)
      (K + 1 + 2 + K) := by
  have s1 : BL [Instr.roll 2] (D.n b' :: D.n a' :: D.n acc :: r)
      (D.n acc :: D.n b' :: D.n a' :: r) K :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s2 : BL [Instr.bit (f a0 b0 c).1] (D.n acc :: D.n b' :: D.n a' :: r)
      (D.n (Nat.bit (f a0 b0 c).1 acc) :: D.n b' :: D.n a' :: r) 1 := bl_bitB _ _ _
  have s3 := pushC_bl (f a0 b0 c).2 (D.n (Nat.bit (f a0 b0 c).1 acc) :: D.n b' :: D.n a' :: r)
  have hs := size_bool_le (f a0 b0 c).2
  have s4 : BL [Instr.roll 3]
      (D.n (f a0 b0 c).2.toNat :: D.n (Nat.bit (f a0 b0 c).1 acc) :: D.n b' :: D.n a' :: r)
      (D.n a' :: D.n (f a0 b0 c).2.toNat :: D.n (Nat.bit (f a0 b0 c).1 acc) :: D.n b' :: r) K :=
    bl_roll3 _ _ _ _ _ (by simp only [dsize_n]; omega)
  exact (((s1.append s2).append s3).append s4).mono (by omega)

/-- After `unbit` on both numbers the stack is `[b', a', c, acc]`: fetch the carry, drop it, and
continue with `fin` for the right carry value. -/
def tailP (f : FA) (a0 b0 : Bool) : List Instr :=
  Instr.roll 2 :: caseZ (Instr.drop :: fin f a0 b0 false) (Instr.drop :: fin f a0 b0 true)

theorem tail_bl (f : FA) (a0 b0 : Bool) (b' a' c acc : ℕ) (r : List D) {K : ℕ} (hc : c ≤ 1)
    (h1 : 1 + (Nat.size b' + 1) + (Nat.size a' + 1) + (Nat.size acc + 1) ≤ K)
    (h2 : 1 + 2 + (Nat.size (Nat.bit (f a0 b0 (decide (c ≠ 0))).1 acc) + 1) + (Nat.size b' + 1)
      + (Nat.size a' + 1) ≤ K) :
    BL (tailP f a0 b0) (D.n b' :: D.n a' :: D.n c :: D.n acc :: r)
      (D.n a' :: D.n (f a0 b0 (decide (c ≠ 0))).2.toNat
        :: D.n (Nat.bit (f a0 b0 (decide (c ≠ 0))).1 acc) :: D.n b' :: r)
      (K + 2 + 3 + (K + 1 + 2 + K)) := by
  have hsc : Nat.size c ≤ 1 := by
    have : Nat.size c ≤ Nat.size 1 := Nat.size_le_size hc
    simpa using this
  have s1 : BL [Instr.roll 2] (D.n b' :: D.n a' :: D.n c :: D.n acc :: r)
      (D.n c :: D.n b' :: D.n a' :: D.n acc :: r) K :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n]; omega)
  have s2 : BL (caseZ (Instr.drop :: fin f a0 b0 false) (Instr.drop :: fin f a0 b0 true))
      (D.n c :: D.n b' :: D.n a' :: D.n acc :: r)
      (D.n a' :: D.n (f a0 b0 (decide (c ≠ 0))).2.toNat
        :: D.n (Nat.bit (f a0 b0 (decide (c ≠ 0))).1 acc) :: D.n b' :: r)
      (2 + 3 + (K + 1 + 2 + K)) := by
    by_cases hc0 : c = 0
    · subst hc0
      have e : decide ((0 : ℕ) ≠ 0) = false := by simp
      rw [e]
      have d1 : BL [Instr.drop] (D.n 0 :: D.n b' :: D.n a' :: D.n acc :: r)
          (D.n b' :: D.n a' :: D.n acc :: r) 3 := bl_dropn _ _ (by simp)
      have d2 := fin_bl f a0 b0 false b' a' acc r h1 (by simpa using h2)
      obtain ⟨w, hw, hb⟩ := d1.append d2
      exact ⟨1 + w + 1, by omega, caseZ_zero hb⟩
    · have hx : D.n c ≠ D.n 0 := fun h => hc0 (by injection h)
      have e : decide (c ≠ 0) = true := by simp [hc0]
      rw [e]
      have d1 : BL [Instr.drop] (D.n c :: D.n b' :: D.n a' :: D.n acc :: r)
          (D.n b' :: D.n a' :: D.n acc :: r) 3 := bl_dropn _ _ (by omega)
      have d2 := fin_bl f a0 b0 true b' a' acc r h1 (by simpa [e] using h2)
      obtain ⟨w, hw, hb⟩ := d1.append d2
      exact ⟨1 + w, by omega, caseZ_ne hx hb⟩
  have := s1.append s2
  exact this.mono (by omega)

/-! ## 2. The round and the loop -/

/-- One round of the ripple-carry loop on the stack `[a, c, acc, b]` (`a` on top). -/
def bodyP (f : FA) : List Instr :=
  caseBitP fun a0 => [Instr.unbit, Instr.roll 3] ++
    caseBitP fun b0 => Instr.unbit :: tailP f a0 b0

/-- The abstract state `(a, c, acc, b)` and its successor. -/
abbrev AS := ℕ × ℕ × ℕ × ℕ

def nxS (f : FA) (q : AS) : AS :=
  (q.1 / 2, (f (decide (q.1 % 2 = 1)) (decide (q.2.2.2 % 2 = 1)) (decide (q.2.1 ≠ 0))).2.toNat,
    Nat.bit (f (decide (q.1 % 2 = 1)) (decide (q.2.2.2 % 2 = 1)) (decide (q.2.1 ≠ 0))).1 q.2.2.1,
    q.2.2.2 / 2)

def embS (q : AS) : List D := [D.n q.1, D.n q.2.1, D.n q.2.2.1, D.n q.2.2.2]

theorem body_bl (f : FA) (a c acc b : ℕ) (r : List D) {P Q : ℕ} (ha : a ≠ 0)
    (hP : Nat.size a + Nat.size acc ≤ P) (hQ : Nat.size b ≤ Q) (hc : c ≤ 1) :
    BL (bodyP f) (embS (a, c, acc, b) ++ r) (embS (nxS f (a, c, acc, b)) ++ r)
      (4 * (P + Q + 8) + 14) := by
  have hsc : Nat.size c ≤ 1 := by
    have : Nat.size c ≤ Nat.size 1 := Nat.size_le_size hc
    simpa using this
  have hh := size_half a ha
  have hha := size_half_le a
  have hhb := size_half_le b
  have hbit := size_bit_le (f (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0))).1 acc
  -- the inner part for fixed bits
  have inner : ∀ a0 b0 : Bool,
      BL (Instr.unbit :: tailP f a0 b0) (D.n b :: D.n (a / 2) :: D.n c :: D.n acc :: r)
        (D.n (a / 2) :: D.n (f a0 b0 (decide (c ≠ 0))).2.toNat
          :: D.n (Nat.bit (f a0 b0 (decide (c ≠ 0))).1 acc) :: D.n (b / 2) :: r)
        (3 * (P + Q + 8) + 9) := by
    intro a0 b0
    have hbit' := size_bit_le (f a0 b0 (decide (c ≠ 0))).1 acc
    have t := tail_bl f a0 b0 (b / 2) (a / 2) c acc r (K := P + Q + 8) hc
      (by omega) (by omega)
    exact ((bl_unbit b _).append t).mono (by omega)
  have outer : ∀ a0 : Bool,
      BL ([Instr.unbit, Instr.roll 3] ++ caseBitP fun b0 => Instr.unbit :: tailP f a0 b0)
        (D.n a :: D.n c :: D.n acc :: D.n b :: r)
        (D.n (a / 2) :: D.n (f a0 (decide (b % 2 = 1)) (decide (c ≠ 0))).2.toNat
          :: D.n (Nat.bit (f a0 (decide (b % 2 = 1)) (decide (c ≠ 0))).1 acc)
          :: D.n (b / 2) :: r) (4 * (P + Q + 8) + 12) := by
    intro a0
    have s1 : BL [Instr.unbit] (D.n a :: D.n c :: D.n acc :: D.n b :: r)
        (D.n (a / 2) :: D.n c :: D.n acc :: D.n b :: r) 1 := bl_unbit _ _
    have s2 : BL [Instr.roll 3] (D.n (a / 2) :: D.n c :: D.n acc :: D.n b :: r)
        (D.n b :: D.n (a / 2) :: D.n c :: D.n acc :: r) (P + Q + 8) :=
      bl_roll3 _ _ _ _ _ (by simp only [dsize_n]; omega)
    have s3 := caseBitP_bl (g := fun b0 => Instr.unbit :: tailP f a0 b0) (a := b)
      (r := D.n (a / 2) :: D.n c :: D.n acc :: r) (inner a0 (decide (b % 2 = 1)))
    exact (((s1.append s2).append s3)).mono (by omega)
  have s4 := caseBitP_bl
    (g := fun a0 => [Instr.unbit, Instr.roll 3] ++ caseBitP fun b0 => Instr.unbit :: tailP f a0 b0)
    (a := a) (r := D.n c :: D.n acc :: D.n b :: r) (outer (decide (a % 2 = 1)))
  exact (s4.cast (by simp [embS, nxS])).mono (by omega)

/-- **The ripple-carry loop.**  Starting from the stack `[a, c, acc, b] ++ r`, `loopZ (bodyP f)`
iterates `nxS f` until the top number is `0`.  `Theta` is an invariant carrying the arithmetic
meaning; the size invariants bound the weight of every round. -/
theorem adder_loop (f : FA) (Θ : AS → Prop) (hΘ : ∀ q, Θ q → q.1 ≠ 0 → Θ (nxS f q))
    (P Q : ℕ) (q0 : AS) (r : List D)
    (h1 : Nat.size q0.1 + Nat.size q0.2.2.1 ≤ P) (h2 : Nat.size q0.2.2.2 ≤ Q) (h3 : q0.2.1 ≤ 1)
    (hT : Θ q0) :
    ∃ k, ∃ w ≤ Nat.size q0.1 * (4 * (P + Q + 8) + 16) + 1,
      (Nat.size ((nxS f)^[k] q0).1 + Nat.size ((nxS f)^[k] q0).2.2.1 ≤ P ∧
        Nat.size ((nxS f)^[k] q0).2.2.2 ≤ Q ∧ ((nxS f)^[k] q0).2.1 ≤ 1 ∧ Θ ((nxS f)^[k] q0)) ∧
      ((nxS f)^[k] q0).1 = 0 ∧
      Block (loopZ (bodyP f)) (embS q0 ++ r) (embS ((nxS f)^[k] q0) ++ r) w := by
  have run := loopZ_run (σ := AS) (bodyP f) (4 * (P + Q + 8) + 14) (fun q => embS q ++ r)
    (fun q => q.1) (nxS f)
    (fun q => Nat.size q.1 + Nat.size q.2.2.1 ≤ P ∧ Nat.size q.2.2.2 ≤ Q ∧ q.2.1 ≤ 1 ∧ Θ q)
    (fun q => Nat.size q.1) (fun q => ⟨D.n q.2.1 :: D.n q.2.2.1 :: D.n q.2.2.2 :: r, rfl⟩)
    ?_ ?_ ?_ (Nat.size q0.1) q0 le_rfl ⟨h1, h2, h3, hT⟩
  · obtain ⟨k, hk, w, hw, hI, ht, hb⟩ := run
    refine ⟨k, w, ?_, hI, ht, hb⟩
    have e : 4 * (P + Q + 8) + 14 + 2 = 4 * (P + Q + 8) + 16 := by omega
    rw [e] at hw
    have := Nat.mul_le_mul_right (4 * (P + Q + 8) + 16) hk
    omega
  · rintro ⟨a, c, acc, b⟩ ⟨i1, i2, i3, i4⟩ hne
    simp only at hne i1 i2 i3 i4
    have hh := size_half a hne
    have hbit := size_bit_le (f (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0))).1 acc
    have hhb := size_half_le b
    refine ⟨?_, ?_, ?_, hΘ _ i4 hne⟩
    · simp only [nxS]; omega
    · simp only [nxS]; omega
    · simp only [nxS]; exact Bool.toNat_le _
  · rintro ⟨a, c, acc, b⟩ _ hne
    simp only at hne
    simp only [nxS]
    have := size_half a hne
    omega
  · rintro ⟨a, c, acc, b⟩ ⟨i1, i2, i3, i4⟩ hne
    simp only at hne i1 i2 i3 i4
    exact body_bl f a c acc b r hne i1 i2 i3

end BSM
end LonelyCx
