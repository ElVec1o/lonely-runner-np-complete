/-
# BSM bit programs, part 1: branching on a bit, a generic loop lemma, the bit-reversal loop
(Stage II-b, block 1)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM4b` (machine, loop combinators, compiler).

What this file does.  A natural number is a leaf `D.n a`.  The instruction `case` tells whether
the leaf is `0`, even or odd, `unbit` removes the lowest bit and `bit b` pushes a new lowest bit.
Everything below uses only these instructions, `roll`, `drop`, `zero`, `pair`-free control flow
and jumps: no weighted arithmetic primitive.

* `caseBit Z F`, `caseBitP g`: run `Z` if the top leaf is even (or zero), `F` if it is odd.
* `loopZ_run`: a generic loop lemma for `loopZ B` over an abstract state with an invariant, a
  measure and a one-round block; it reports the number of rounds, the iterate of the state map
  reached and the weight (at most rounds * (M + 2) + 1).
* Facts about `Nat.size` of halves and of `Nat.bit`.
* `brevAcc x y`: push the bits of `x`, lowest first, onto `y` (reversal of the bit string of `x`).
* `brevProg` and `brevProg_spec`: the loop `[x, y] -> [0, brevAcc x y]` with weight at most
  `size x * (2 * (P + 3) + 6) + 1` when `size x + size y <= P`.

What is not done.  Nothing here mentions a Turing machine; weights are those of `Instr.eff`.
-/
import LRSpectrumFull.CxBSM4b

namespace LonelyCx
namespace BSM

/-! ## 1. Branching on the lowest bit -/

/-- Run `Z` if the top leaf is zero or even, `F` if it is odd.  The leaf is left in place. -/
def caseBit (Z F : List Instr) : List Instr :=
  branch (Instr.case 1 1 ((Z.length : ℤ) + 2) 1) Z F

theorem caseBit_even {Z F : List Instr} {a : ℕ} {r T : List D} {w : ℕ} (ha : a % 2 = 0)
    (h : Block Z (D.n a :: r) T w) : Block (caseBit Z F) (D.n a :: r) T (1 + w + 1) :=
  branch_fall (by simp [Instr.eff, ha]) h

theorem caseBit_odd {Z F : List Instr} {a : ℕ} {r T : List D} {w : ℕ} (ha : a % 2 = 1)
    (h : Block F (D.n a :: r) T w) : Block (caseBit Z F) (D.n a :: r) T (1 + w) := by
  have h0 : a ≠ 0 := by omega
  have h1 : ¬ a % 2 = 0 := by omega
  exact branch_jump (by simp [Instr.eff, h0, h1]) h

/-- Branch on the lowest bit with the bit as a parameter of the two branches. -/
def caseBitP (g : Bool → List Instr) : List Instr := caseBit (g false) (g true)

theorem caseBitP_bl {g : Bool → List Instr} {a : ℕ} {r T : List D} {W : ℕ}
    (h : BL (g (decide (a % 2 = 1))) (D.n a :: r) T W) :
    BL (caseBitP g) (D.n a :: r) T (W + 2) := by
  obtain ⟨w, hw, hb⟩ := h
  by_cases ha : a % 2 = 1
  · simp only [ha, decide_true] at hb
    exact ⟨1 + w, by omega, caseBit_odd ha hb⟩
  · have he : a % 2 = 0 := by omega
    simp only [ha, decide_false] at hb
    exact ⟨1 + w + 1, by omega, caseBit_even he hb⟩

/-! ## 2. A generic loop lemma -/

/-- **Generic counter-style loop.**  `emb s` is the stack for the abstract state `s`, whose top is the
leaf `top s`; the loop `loopZ B` runs while the top is nonzero.  One round takes `emb s` to
`emb (nx s)` at weight at most `M`; the measure `m` decreases.  The conclusion gives the number `k` of
rounds (at most `n`), the weight, the invariant at the end, and `top = 0` there. -/
theorem loopZ_run {σ : Type} (B : List Instr) (M : ℕ) (emb : σ → List D) (top : σ → ℕ)
    (nx : σ → σ) (Inv : σ → Prop) (m : σ → ℕ)
    (hemb : ∀ s, ∃ r, emb s = D.n (top s) :: r)
    (hinv : ∀ s, Inv s → top s ≠ 0 → Inv (nx s))
    (hdec : ∀ s, Inv s → top s ≠ 0 → m (nx s) < m s)
    (hstep : ∀ s, Inv s → top s ≠ 0 → ∃ w ≤ M, Block B (emb s) (emb (nx s)) w) :
    ∀ (n : ℕ) (s : σ), m s ≤ n → Inv s → ∃ k ≤ n, ∃ w ≤ k * (M + 2) + 1,
      Inv (nx^[k] s) ∧ top (nx^[k] s) = 0 ∧ Block (loopZ B) (emb s) (emb (nx^[k] s)) w := by
  have hexit : ∀ s, top s = 0 → Block (loopZ B) (emb s) (emb s) 1 := by
    intro s h0
    obtain ⟨r, hr⟩ := hemb s
    have : emb s = D.n 0 :: r := by rw [hr, h0]
    rw [this]
    exact loopWith_exit (loopZ_zero_eff B r)
  intro n
  induction n with
  | zero =>
    intro s hm hI
    by_cases h0 : top s = 0
    · exact ⟨0, le_rfl, 1, by omega, by simpa using hI, by simpa using h0, by simpa using hexit s h0⟩
    · exfalso
      have := hdec s hI h0
      omega
  | succ n ih =>
    intro s hm hI
    by_cases h0 : top s = 0
    · exact ⟨0, by omega, 1, by omega, by simpa using hI, by simpa using h0,
        by simpa using hexit s h0⟩
    · obtain ⟨w1, hw1, b1⟩ := hstep s hI h0
      have hd := hdec s hI h0
      obtain ⟨k, hk, w2, hw2, hI2, ht2, b2⟩ := ih (nx s) (by omega) (hinv s hI h0)
      refine ⟨k + 1, by omega, 1 + w1 + 1 + w2, ?_, ?_, ?_, ?_⟩
      · have e : (k + 1) * (M + 2) = k * (M + 2) + (M + 2) := by ring
        omega
      · rw [Function.iterate_succ_apply]; exact hI2
      · rw [Function.iterate_succ_apply]; exact ht2
      · rw [Function.iterate_succ_apply]
        obtain ⟨r, hr⟩ := hemb s
        have hc : (Instr.case ((B.length : ℤ) + 2) 1 1 1).eff (emb s) = some (emb s, 1, 1) := by
          rw [hr]; exact loopZ_ne_eff B (top s) h0 r
        exact loopWith_step hc b1 b2

/-! ## 3. Sizes of halves and of `Nat.bit` -/

theorem size_half (a : ℕ) (h : a ≠ 0) : Nat.size (a / 2) + 1 = Nat.size a := by
  have hb : Nat.bit (Nat.bodd a) (Nat.div2 a) = a := Nat.bit_bodd_div2 a
  have h2 : Nat.bit (Nat.bodd a) (Nat.div2 a) ≠ 0 := by rw [hb]; exact h
  have := Nat.size_bit h2
  rw [hb, Nat.div2_val] at this
  omega

theorem size_half_le (a : ℕ) : Nat.size (a / 2) ≤ Nat.size a := by
  by_cases h : a = 0
  · subst h; simp
  · have := size_half a h; omega

theorem size_bit_le (b : Bool) (n : ℕ) : Nat.size (Nat.bit b n) ≤ Nat.size n + 1 := by
  by_cases h : Nat.bit b n = 0
  · rw [h]; simp
  · rw [Nat.size_bit h]

theorem size_bool_le (c : Bool) : Nat.size c.toNat ≤ 1 := by
  cases c <;> decide

theorem dsize_n (a : ℕ) : (D.n a).size = Nat.size a + 1 := by simp [D.size]

theorem bit_decide_div (a : ℕ) : Nat.bit (decide (a % 2 = 1)) (a / 2) = a := by
  rw [Nat.bit_val]
  by_cases h : a % 2 = 1 <;> simp [h] <;> omega

/-! ## 4. One-instruction blocks on explicit stacks -/

theorem bl_unbit (a : ℕ) (S : List D) : BL [Instr.unbit] (D.n a :: S) (D.n (a / 2) :: S) 1 :=
  BL.one rfl le_rfl

theorem bl_roll1 (x y : D) (S : List D) {W : ℕ} (hW : 1 + x.size + y.size ≤ W) :
    BL [Instr.roll 1] (x :: y :: S) (y :: x :: S) W := by
  refine BL.one (w := 1 + x.size + y.size) ?_ hW
  simp [Instr.eff, topw]; omega

theorem bl_roll2 (x y z : D) (S : List D) {W : ℕ} (hW : 1 + x.size + y.size + z.size ≤ W) :
    BL [Instr.roll 2] (x :: y :: z :: S) (z :: x :: y :: S) W := by
  refine BL.one (w := 1 + x.size + y.size + z.size) ?_ hW
  simp [Instr.eff, topw]; omega

theorem bl_roll3 (x y z u : D) (S : List D) {W : ℕ}
    (hW : 1 + x.size + y.size + z.size + u.size ≤ W) :
    BL [Instr.roll 3] (x :: y :: z :: u :: S) (u :: x :: y :: z :: S) W := by
  refine BL.one (w := 1 + x.size + y.size + z.size + u.size) ?_ hW
  simp [Instr.eff, topw]; omega

theorem bl_bitB (b : Bool) (a : ℕ) (S : List D) :
    BL [Instr.bit b] (D.n a :: S) (D.n (Nat.bit b a) :: S) 1 := BL.one rfl le_rfl

theorem bl_dropn (a : ℕ) (S : List D) {W : ℕ} (hW : Nat.size a + 2 ≤ W) :
    BL [Instr.drop] (D.n a :: S) S W := by
  refine BL.one (w := 1 + (D.n a).size) rfl ?_
  rw [dsize_n]; omega

/-! ## 5. The bit-reversal loop -/

/-- Push the bits of `x`, lowest first, onto `y`. -/
def brevAcc : ℕ → ℕ → ℕ
  | 0, y => y
  | x + 1, y => brevAcc ((x + 1) / 2) (Nat.bit (decide ((x + 1) % 2 = 1)) y)
termination_by x => x
decreasing_by omega

theorem brevAcc_zero (y : ℕ) : brevAcc 0 y = y := by rw [brevAcc]

theorem brevAcc_ne (x y : ℕ) (h : x ≠ 0) :
    brevAcc x y = brevAcc (x / 2) (Nat.bit (decide (x % 2 = 1)) y) := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [brevAcc]

/-- Body of the reversal loop on the stack `[x, y]`: pop the lowest bit of `x`, push it on `y`. -/
def brevBody : List Instr :=
  caseBitP fun b => [Instr.unbit, Instr.roll 1, Instr.bit b, Instr.roll 1]

def brevProg : List Instr := loopZ brevBody

/-- State of the reversal: the two numbers. -/
abbrev BRS := ℕ × ℕ

def brevNx (s : BRS) : BRS := (s.1 / 2, Nat.bit (decide (s.1 % 2 = 1)) s.2)

def brevEmb (s : BRS) : List D := [D.n s.1, D.n s.2]

theorem bbrevBody_bl (x y : ℕ) (r : List D) {P : ℕ} (hx : x ≠ 0) (hP : Nat.size x + Nat.size y ≤ P) :
    BL brevBody (D.n x :: D.n y :: r) (D.n (x / 2) :: D.n (Nat.bit (decide (x % 2 = 1)) y) :: r)
      (2 * (P + 3) + 6) := by
  have hh := size_half x hx
  have hb := size_bit_le (decide (x % 2 = 1)) y
  -- the concrete branch with the bit as a parameter
  have key : ∀ b : Bool,
      BL [Instr.unbit, Instr.roll 1, Instr.bit b, Instr.roll 1] (D.n x :: D.n y :: r)
        (D.n (x / 2) :: D.n (Nat.bit b y) :: r) (2 * (P + 3) + 4) := by
    intro b
    have s1 : BL [Instr.unbit] (D.n x :: D.n y :: r) (D.n (x / 2) :: D.n y :: r) 1 := bl_unbit _ _
    have s2 : BL [Instr.roll 1] (D.n (x / 2) :: D.n y :: r) (D.n y :: D.n (x / 2) :: r) (P + 3) :=
      bl_roll1 _ _ _ (W := P + 3) (by simp only [dsize_n]; omega)
    have s3 : BL [Instr.bit b] (D.n y :: D.n (x / 2) :: r)
        (D.n (Nat.bit b y) :: D.n (x / 2) :: r) 1 := bl_bitB _ _ _
    have s4 : BL [Instr.roll 1] (D.n (Nat.bit b y) :: D.n (x / 2) :: r)
        (D.n (x / 2) :: D.n (Nat.bit b y) :: r) (P + 3) :=
      bl_roll1 _ _ _ (W := P + 3) (by
        simp only [dsize_n]
        have := size_bit_le b y
        omega)
    have := ((s1.append s2).append s3).append s4
    refine this.mono ?_
    omega
  have := caseBitP_bl (g := fun b => [Instr.unbit, Instr.roll 1, Instr.bit b, Instr.roll 1])
    (a := x) (r := D.n y :: r) (key (decide (x % 2 = 1)))
  exact this.mono (by omega)

theorem brevProg_spec (x0 y0 P : ℕ) (hP : Nat.size x0 + Nat.size y0 ≤ P) (r : List D) :
    ∃ w ≤ Nat.size x0 * (2 * (P + 3) + 8) + 1,
      Block brevProg (D.n x0 :: D.n y0 :: r) (D.n 0 :: D.n (brevAcc x0 y0) :: r) w := by
  have run := loopZ_run (σ := BRS) brevBody (2 * (P + 3) + 6) (fun s => brevEmb s ++ r) (fun s => s.1)
    brevNx (fun s => Nat.size s.1 + Nat.size s.2 ≤ P ∧ brevAcc s.1 s.2 = brevAcc x0 y0)
    (fun s => Nat.size s.1) (fun s => ⟨D.n s.2 :: r, rfl⟩) ?_ ?_ ?_ (Nat.size x0) (x0, y0) le_rfl ⟨hP, rfl⟩
  · obtain ⟨k, hk, w, hw, ⟨_, hY⟩, ht, hb⟩ := run
    have hz : (brevNx^[k] (x0, y0)).1 = 0 := ht
    generalize brevNx^[k] (x0, y0) = q at hz hY hb
    refine ⟨w, ?_, ?_⟩
    · have e8 : 2 * (P + 3) + 6 + 2 = 2 * (P + 3) + 8 := by omega
      rw [e8] at hw
      have := Nat.mul_le_mul_right (2 * (P + 3) + 8) hk
      omega
    · obtain ⟨u, v⟩ := q
      simp only at hz hY
      subst hz
      rw [brevAcc_zero] at hY
      simpa [brevEmb, brevProg, hY] using hb
  · intro s ⟨h1, h2⟩ hne
    refine ⟨?_, ?_⟩
    · have := size_half s.1 hne
      have hb := size_bit_le (decide (s.1 % 2 = 1)) s.2
      simp only [brevNx]
      omega
    · simp only [brevNx]
      rw [brevAcc_ne s.1 s.2 hne] at h2
      exact h2
  · intro s _ hne
    simp only [brevNx]
    have := size_half s.1 hne
    omega
  · intro s ⟨h1, _⟩ hne
    obtain ⟨x, y⟩ := s
    simp only at hne h1
    obtain ⟨w, hw, hb⟩ := bbrevBody_bl x y r hne h1
    exact ⟨w, hw, by simpa [brevEmb, brevNx] using hb⟩

end BSM
end LonelyCx
