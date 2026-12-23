/-
# BSM bit programs for division, part 1: the arithmetic of long division (Stage II-b, block 2)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM7b` (and so the bit-reversal `brevAcc` of `CxBSM5`).

What this file does.  Pure arithmetic, no machine.  Long division of `a` by `B > 0` reads the bits
of `a` from the top.  The machine can only read the lowest bit, so it first reverses `a` with a
sentinel (`brevAcc a 1`) and then pops bits from that number.  This file proves that popping the
bits of `brevAcc a 1` and applying the long-division step bit by bit gives `(a % B, a / B)`.

* `popStep B (R, Q) c`: the long-division step: `R' = 2R + c`; if `B <= R'` then `(R' - B, 2Q + 1)`
  else `(R', 2Q)`.
* `popAll B y st`: pop the low bits of `y` (down to the sentinel `1`) applying `popStep`.
* `divAll B x st`: apply `popStep` along the bits of `x` from the top (the order of long division).
* `popAll_brev`: `popAll B (brevAcc x y) st = popAll B y (divAll B x st)` for `y >= 1`.
* `divAll_correct`: `divAll B x (0, 0) = (x % B, x / B)` for `B > 0`.
* `size_brevAcc`: `Nat.size (brevAcc x y) = Nat.size x + Nat.size y` for `y >= 1`.

What is not done.  Nothing here mentions a Turing machine.
-/
import LRSpectrumFull.CxBSM7b

namespace LonelyCx
namespace BSM

/-! ## 1. The long-division step and the two orders of traversal -/

/-- One step of long division: the state is `(R, Q)`, the new bit is `c`. -/
def popStep (B : ℕ) (st : ℕ × ℕ) (c : Bool) : ℕ × ℕ :=
  if B ≤ Nat.bit c st.1 then (Nat.bit c st.1 - B, Nat.bit true st.2)
  else (Nat.bit c st.1, Nat.bit false st.2)

/-- Pop the low bits of `y` down to the sentinel. -/
def popAll (B : ℕ) (y : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if h : y ≤ 1 then st else popAll B (y / 2) (popStep B st (decide (y % 2 = 1)))
termination_by y
decreasing_by omega

/-- Apply `popStep` along the bits of `x` from the top. -/
def divAll (B : ℕ) (x : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if h : x = 0 then st else popStep B (divAll B (x / 2) st) (decide (x % 2 = 1))
termination_by x
decreasing_by omega

theorem popAll_le (B y : ℕ) (st : ℕ × ℕ) (h : y ≤ 1) : popAll B y st = st := by
  rw [popAll]; simp [h]

theorem popAll_gt (B y : ℕ) (st : ℕ × ℕ) (h : 2 ≤ y) :
    popAll B y st = popAll B (y / 2) (popStep B st (decide (y % 2 = 1))) := by
  rw [popAll]; simp only [dite_eq_ite]
  rw [if_neg (by omega)]

theorem divAll_zero (B : ℕ) (st : ℕ × ℕ) : divAll B 0 st = st := by
  rw [divAll]; simp

theorem divAll_ne (B x : ℕ) (st : ℕ × ℕ) (h : x ≠ 0) :
    divAll B x st = popStep B (divAll B (x / 2) st) (decide (x % 2 = 1)) := by
  rw [divAll]; simp [h]

theorem bit_ge_two (c : Bool) (y : ℕ) (hy : 1 ≤ y) : 2 ≤ Nat.bit c y := by
  rw [Nat.bit_val]; omega

theorem popAll_bit (B y : ℕ) (st : ℕ × ℕ) (c : Bool) (hy : 1 ≤ y) :
    popAll B (Nat.bit c y) st = popAll B y (popStep B st c) := by
  rw [popAll_gt B _ _ (bit_ge_two c y hy), bit_div2, bit_mod2]

theorem popAll_brev (B : ℕ) : ∀ (x y : ℕ) (st : ℕ × ℕ), 1 ≤ y →
    popAll B (brevAcc x y) st = popAll B y (divAll B x st) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y st hy
    by_cases hx : x = 0
    · subst hx; rw [brevAcc_zero, divAll_zero]
    · rw [brevAcc_ne x y hx, divAll_ne B x st hx]
      have h1 : 1 ≤ Nat.bit (decide (x % 2 = 1)) y := by
        have := bit_ge_two (decide (x % 2 = 1)) y hy; omega
      rw [ih (x / 2) (by omega) _ st h1, popAll_bit B y _ _ hy]

/-! ## 2. Correctness of long division -/

theorem popStep_lt (B : ℕ) (hB : 0 < B) (st : ℕ × ℕ) (c : Bool) (h : st.1 < B) :
    (popStep B st c).1 < B := by
  have hc : (c.toNat) ≤ 1 := by cases c <;> simp
  have hv : Nat.bit c st.1 = 2 * st.1 + c.toNat := Nat.bit_val c st.1
  unfold popStep
  split_ifs with hge
  · simp only; omega
  · simp only; omega

theorem divAll_correct (B : ℕ) (hB : 0 < B) : ∀ x : ℕ, divAll B x (0, 0) = (x % B, x / B) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; rw [divAll_zero]; simp
    · rw [divAll_ne B x _ hx, ih (x / 2) (by omega)]
      have hc : (decide (x % 2 = 1)).toNat = x % 2 := dec_toNat x
      have hv : Nat.bit (decide (x % 2 = 1)) ((x / 2) % B) = 2 * ((x / 2) % B) + x % 2 := by
        rw [Nat.bit_val, hc]
      have hv2 : ∀ q : ℕ, Nat.bit true q = 2 * q + 1 := fun q => by simp [Nat.bit_val]
      have hv3 : ∀ q : ℕ, Nat.bit false q = 2 * q := fun q => by simp [Nat.bit_val]
      have hx2 : x = 2 * (x / 2) + x % 2 := by omega
      have hd : x / 2 = B * ((x / 2) / B) + (x / 2) % B := (Nat.div_add_mod _ _).symm
      have hr : (x / 2) % B < B := Nat.mod_lt _ hB
      have hxm : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
      unfold popStep
      simp only [hv]
      split_ifs with hge
      · have hlt : 2 * ((x / 2) % B) + x % 2 - B < B := by omega
        have e : B * (2 * ((x / 2) / B) + 1) = 2 * (B * ((x / 2) / B)) + B := by ring
        have key := (Nat.div_mod_unique (a := x) (d := 2 * ((x / 2) / B) + 1)
          (c := 2 * ((x / 2) % B) + x % 2 - B) hB).2 ⟨by omega, hlt⟩
        rw [hv2]
        exact Prod.ext key.2.symm key.1.symm
      · have hlt : 2 * ((x / 2) % B) + x % 2 < B := by omega
        have e : B * (2 * ((x / 2) / B)) = 2 * (B * ((x / 2) / B)) := by ring
        have key := (Nat.div_mod_unique (a := x) (d := 2 * ((x / 2) / B))
          (c := 2 * ((x / 2) % B) + x % 2) hB).2 ⟨by omega, hlt⟩
        rw [hv3]
        exact Prod.ext key.2.symm key.1.symm

/-! ## 3. The size of the reversed number -/

theorem size_brevAcc : ∀ (x y : ℕ), 1 ≤ y → Nat.size (brevAcc x y) = Nat.size x + Nat.size y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hy
    by_cases hx : x = 0
    · subst hx; simp [brevAcc_zero]
    · rw [brevAcc_ne x y hx]
      have h1 : 1 ≤ Nat.bit (decide (x % 2 = 1)) y := by
        have := bit_ge_two (decide (x % 2 = 1)) y hy; omega
      rw [ih (x / 2) (by omega) _ h1]
      have hne : Nat.bit (decide (x % 2 = 1)) y ≠ 0 := by omega
      rw [Nat.size_bit hne]
      have := size_half x hx
      omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.popAll_brev
#print axioms LonelyCx.BSM.divAll_correct
#print axioms LonelyCx.BSM.size_brevAcc
