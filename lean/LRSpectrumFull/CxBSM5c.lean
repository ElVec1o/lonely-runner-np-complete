/-
# BSM bit programs, part 3: the arithmetic meaning of the ripple-carry loop (pure number theory)
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM5b`.  No machine statements in this file: only the arithmetic of the abstract state
`(a, c, acc, b)` of `nxS`.

* `addF`, `subF`: the full-adder and full-subtractor tables (with their one-line identities).
* `RInv acc i R`: the accumulator `acc` encodes the lowest `i` result bits `R`, in reversed order
  with a leading sentinel bit: `brevAcc acc y = y * 2^(i+1) + 2 R + 1` for all `y`.
* `ThetaAdd X Y q`, `ThetaSub X Y q`: invariants of the loop started on `(X, 0, 1, Y)`.
* `thetaAdd_step`, `thetaSub_step`: preserved by `nxS addF`, `nxS subF`.
* `add_final`, `sub_final`: what the invariant says when the numbers are exhausted.
-/
import LRSpectrumFull.CxBSM5b

namespace LonelyCx
namespace BSM

/-! ## 1. Tables -/

def addF : FA := fun a0 b0 c =>
  (decide ((a0.toNat + b0.toNat + c.toNat) % 2 = 1), decide (2 ≤ a0.toNat + b0.toNat + c.toNat))

def subF : FA := fun a0 b0 c =>
  (decide (a0.toNat + 2 * (decide (a0.toNat < b0.toNat + c.toNat)).toNat
      - (b0.toNat + c.toNat) = 1),
   decide (a0.toNat < b0.toNat + c.toNat))

theorem addF_id (a0 b0 c : Bool) :
    a0.toNat + b0.toNat + c.toNat = (addF a0 b0 c).1.toNat + 2 * (addF a0 b0 c).2.toNat := by
  cases a0 <;> cases b0 <;> cases c <;> decide

theorem subF_id (a0 b0 c : Bool) :
    a0.toNat + 2 * (subF a0 b0 c).2.toNat = (subF a0 b0 c).1.toNat + b0.toNat + c.toNat := by
  cases a0 <;> cases b0 <;> cases c <;> decide

/-! ## 2. Small facts about bits -/

theorem bit_div2 (b : Bool) (n : ℕ) : Nat.bit b n / 2 = n := by
  rw [Nat.bit_val]; cases b <;> simp <;> omega

theorem bit_mod2 (b : Bool) (n : ℕ) : decide (Nat.bit b n % 2 = 1) = b := by
  rw [Nat.bit_val]; cases b <;> simp <;> omega

theorem dec_toNat (a : ℕ) : (decide (a % 2 = 1)).toNat = a % 2 := by
  by_cases h : a % 2 = 1 <;> simp [h] <;> omega

theorem dec_ne_toNat (c : ℕ) (hc : c ≤ 1) : (decide (c ≠ 0)).toNat = c := by
  by_cases h : c = 0
  · subst h; simp
  · have : c = 1 := by omega
    subst this; simp

/-! ## 3. The accumulator invariant -/

def RInv (acc i R : ℕ) : Prop := ∀ y, brevAcc acc y = y * 2 ^ (i + 1) + 2 * R + 1

theorem RInv_ne {acc i R : ℕ} (h : RInv acc i R) : acc ≠ 0 := by
  intro h0
  have := h 0
  rw [h0, brevAcc_zero] at this
  omega

theorem RInv_init : RInv 1 0 0 := by
  intro y
  rw [brevAcc_ne 1 y (by norm_num)]
  simp [brevAcc_zero, Nat.bit_val]
  omega

theorem RInv_step {acc i R : ℕ} (h : RInv acc i R) (rr : Bool) :
    RInv (Nat.bit rr acc) (i + 1) (R + rr.toNat * 2 ^ i) := by
  intro y
  have hne : Nat.bit rr acc ≠ 0 := by
    have := RInv_ne h
    rw [Nat.bit_val]
    cases rr <;> simp <;> omega
  rw [brevAcc_ne _ _ hne, bit_div2, bit_mod2, h (Nat.bit rr y), Nat.bit_val, pow_succ, pow_succ]
  cases rr <;> simp <;> ring

/-! ## 4. Addition -/

def ThetaAdd (X Y : ℕ) (q : AS) : Prop :=
  q.2.1 ≤ 1 ∧ ∃ i R, q.1 = X / 2 ^ i ∧ q.2.2.2 = Y / 2 ^ i ∧
    X % 2 ^ i + Y % 2 ^ i = R + q.2.1 * 2 ^ i ∧ R < 2 ^ i ∧ RInv q.2.2.1 i R

theorem thetaAdd_init (X Y : ℕ) : ThetaAdd X Y (X, 0, 1, Y) :=
  ⟨by simp, 0, 0, by simp, by simp, by simp [Nat.mod_one], by simp, RInv_init⟩

theorem add_arith (u v t R c a1 b1 rr c' : ℕ) (hrel : u + v = R + c * t)
    (hfa : a1 + b1 + c = rr + 2 * c') :
    (u + t * a1) + (v + t * b1) = (R + rr * t) + c' * (t * 2) := by
  have h1 : (u : ℤ) + v = R + c * t := by exact_mod_cast hrel
  have h2 : (a1 : ℤ) + b1 + c = rr + 2 * c' := by exact_mod_cast hfa
  have : ((u + t * a1 + (v + t * b1) : ℕ) : ℤ) = ((R + rr * t + c' * (t * 2) : ℕ) : ℤ) := by
    push_cast
    linear_combination h1 + (t : ℤ) * h2
  exact_mod_cast this

theorem thetaAdd_step (X Y : ℕ) (q : AS) (h : ThetaAdd X Y q) : ThetaAdd X Y (nxS addF q) := by
  obtain ⟨a, c, acc, b⟩ := q
  obtain ⟨hc, i, R, ha, hb, hrel, hR, hinv⟩ := h
  simp only at hc ha hb hrel hR hinv
  set rc := addF (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0)) with hrc
  have hfa := addF_id (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0))
  rw [dec_toNat, dec_toNat, dec_ne_toNat c hc] at hfa
  refine ⟨?_, i + 1, R + rc.1.toNat * 2 ^ i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Bool.toNat_le _
  · simp only [nxS]; rw [ha, Nat.div_div_eq_div_mul, pow_succ]
  · simp only [nxS]; rw [hb, Nat.div_div_eq_div_mul, pow_succ]
  · simp only [nxS]
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ← ha, ← hb]
    exact add_arith _ _ _ _ _ _ _ _ _ hrel hfa
  · have := Bool.toNat_le rc.1
    have h2 : 2 ^ i > 0 := by positivity
    rw [pow_succ]
    cases rc.1 <;> simp <;> omega
  · simp only [nxS]
    exact RInv_step hinv _

theorem add_final (X Y : ℕ) (q : AS) (h : ThetaAdd X Y q) (h1 : q.1 = 0) (h2 : q.2.2.2 = 0) :
    q.2.1 ≤ 1 ∧ ∃ i R, X + Y = R + q.2.1 * 2 ^ i ∧ RInv q.2.2.1 i R := by
  obtain ⟨hc, i, R, ha, hb, hrel, hR, hinv⟩ := h
  refine ⟨hc, i, R, ?_, hinv⟩
  have hX : X < 2 ^ i := by
    rw [h1] at ha
    exact (Nat.div_eq_zero_iff.1 ha.symm).resolve_left (by positivity)
  have hY : Y < 2 ^ i := by
    rw [h2] at hb
    exact (Nat.div_eq_zero_iff.1 hb.symm).resolve_left (by positivity)
  rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hY] at hrel
  exact hrel

/-! ## 5. Truncated subtraction -/

def ThetaSub (X Y : ℕ) (q : AS) : Prop :=
  q.2.1 ≤ 1 ∧ ∃ i R, q.1 = X / 2 ^ i ∧ q.2.2.2 = Y / 2 ^ i ∧
    X % 2 ^ i + q.2.1 * 2 ^ i = R + Y % 2 ^ i ∧ R < 2 ^ i ∧ RInv q.2.2.1 i R

theorem thetaSub_init (X Y : ℕ) : ThetaSub X Y (X, 0, 1, Y) :=
  ⟨by simp, 0, 0, by simp, by simp, by simp [Nat.mod_one], by simp, RInv_init⟩

theorem sub_arith (u v t R c a1 b1 rr c' : ℕ) (hrel : u + c * t = R + v)
    (hfa : a1 + 2 * c' = rr + b1 + c) :
    (u + t * a1) + c' * (t * 2) = (R + rr * t) + (v + t * b1) := by
  have h1 : (u : ℤ) + c * t = R + v := by exact_mod_cast hrel
  have h2 : (a1 : ℤ) + 2 * c' = rr + b1 + c := by exact_mod_cast hfa
  have : ((u + t * a1 + c' * (t * 2) : ℕ) : ℤ) = ((R + rr * t + (v + t * b1) : ℕ) : ℤ) := by
    push_cast
    linear_combination h1 + (t : ℤ) * h2
  exact_mod_cast this

theorem thetaSub_step (X Y : ℕ) (q : AS) (h : ThetaSub X Y q) : ThetaSub X Y (nxS subF q) := by
  obtain ⟨a, c, acc, b⟩ := q
  obtain ⟨hc, i, R, ha, hb, hrel, hR, hinv⟩ := h
  simp only at hc ha hb hrel hR hinv
  set rc := subF (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0)) with hrc
  have hfa := subF_id (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c ≠ 0))
  rw [dec_toNat, dec_toNat, dec_ne_toNat c hc] at hfa
  refine ⟨?_, i + 1, R + rc.1.toNat * 2 ^ i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Bool.toNat_le _
  · simp only [nxS]; rw [ha, Nat.div_div_eq_div_mul, pow_succ]
  · simp only [nxS]; rw [hb, Nat.div_div_eq_div_mul, pow_succ]
  · simp only [nxS]
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ← ha, ← hb]
    exact sub_arith _ _ _ _ _ _ _ _ _ hrel hfa
  · have := Bool.toNat_le rc.1
    have h2 : 2 ^ i > 0 := by positivity
    rw [pow_succ]
    cases rc.1 <;> simp <;> omega
  · simp only [nxS]
    exact RInv_step hinv _

theorem sub_final (X Y : ℕ) (q : AS) (h : ThetaSub X Y q) (h1 : q.1 = 0) :
    q.2.1 ≤ 1 ∧ ∃ i R, RInv q.2.2.1 i R ∧
      ((q.2.2.2 = 0 ∧ q.2.1 = 0) → X - Y = R) ∧ ((q.2.2.2 ≠ 0 ∨ q.2.1 ≠ 0) → X - Y = 0) := by
  obtain ⟨a, c, acc, b⟩ := q
  obtain ⟨hc, i, R, ha, hb, hrel, hR, hinv⟩ := h
  simp only at hc ha hb hrel hR hinv h1 ⊢
  have hX : X < 2 ^ i := by
    rw [h1] at ha
    exact (Nat.div_eq_zero_iff.1 ha.symm).resolve_left (by positivity)
  have hYm : Y % 2 ^ i ≤ Y := Nat.mod_le _ _
  rw [Nat.mod_eq_of_lt hX] at hrel
  refine ⟨hc, i, R, hinv, ?_, ?_⟩
  · rintro ⟨hb0, hc0⟩
    have hY : Y < 2 ^ i := by
      rw [hb0] at hb
      exact (Nat.div_eq_zero_iff.1 hb.symm).resolve_left (by positivity)
    rw [Nat.mod_eq_of_lt hY, hc0] at hrel
    omega
  · rintro (hb0 | hc0)
    · have hY : 2 ^ i ≤ Y := by
        by_contra hlt
        simp only [not_le] at hlt
        have : Y / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
        rw [this] at hb
        exact hb0 hb
      omega
    · have hc1 : c = 1 := by omega
      subst hc1
      omega

end BSM
end LonelyCx
