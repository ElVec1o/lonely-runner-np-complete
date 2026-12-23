/-
# BSM bit programs for division, part 2: one round of long division (Stage II-b, block 2)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM8` (arithmetic of long division) and so `CxBSM7b`.

What this file does.  The programs of one round of long division, with their block lemmas.
Loop state, top of stack first: `[T, Q, R, Y, B]`, where `T` is a counter (it is the dividend halved
once per round, so the loop runs `size a` rounds), `Q` the quotient so far, `R` the remainder so far,
`Y = brevAcc a 1` the reversed dividend with a sentinel, `B` the divisor.  A round
* halves `T`; pops the lowest bit `c` of `Y` (the next bit of the dividend from the top);
  sets `R' = 2R + c`;
* computes `e = B - R'` with `subProg` (truncated subtraction); `e = 0` exactly when `B <= R'`;
* if `e = 0`: `R := R' - B` (second `subProg`), `Q := 2Q + 1`; otherwise `R := R'`, `Q := 2Q`.

The programs use only `unbit`, `bit`, `roll`, `dup`, `drop`, `pair`, `case`, jumps and `subProg`.
Each round has weight at most `1000 * (P + 2)^2` when every number involved has bit length `<= P`.

What is not done.  Nothing here mentions a Turing machine; weights are those of `Instr.eff`.
-/
import LRSpectrumFull.CxBSM8

namespace LonelyCx
namespace BSM

local macro "szs" : tactic =>
  `(tactic| (simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, dsize_n]; omega))

/-! ## 1. The programs -/

def divBit (c : Bool) : List Instr := [Instr.unbit, Instr.roll 3, Instr.bit c]

def divGe : List Instr :=
  [Instr.drop, Instr.dup 4, Instr.roll 1, Instr.pair] ++ subProg ++
    [Instr.roll 3, Instr.bit true, Instr.roll 3]

def divLt : List Instr := [Instr.drop, Instr.roll 3, Instr.bit false, Instr.roll 3]

def divCmp : List Instr :=
  [Instr.dup 0, Instr.dup 5, Instr.pair] ++ subProg ++ caseZ divGe divLt

def divBody : List Instr := [Instr.unbit, Instr.roll 3] ++ caseBitP divBit ++ divCmp

/-! ## 2. First half of the round: halve `T`, pop a bit of `Y`, form `R'` -/

theorem div1_bl (T Q R Y B : ℕ) (r : List D) {P : ℕ} (hsT : Nat.size T ≤ P) (hsQ : Nat.size Q ≤ P)
    (hsR : Nat.size R ≤ P) (hsY : Nat.size Y ≤ P) (hsB : Nat.size B ≤ P)
    (hsR' : Nat.size (Nat.bit (decide (Y % 2 = 1)) R) ≤ P) :
    BL ([Instr.unbit, Instr.roll 3] ++ caseBitP divBit)
      (D.n T :: D.n Q :: D.n R :: D.n Y :: D.n B :: r)
      (D.n (Nat.bit (decide (Y % 2 = 1)) R) :: D.n (Y / 2) :: D.n (T / 2) :: D.n Q :: D.n B :: r)
      (8 * P + 20) := by
  have hT2 := size_half_le T
  have hY2 := size_half_le Y
  have s1 := bl_unbit T (D.n Q :: D.n R :: D.n Y :: D.n B :: r)
  have s2 : BL [Instr.roll 3] (D.n (T / 2) :: D.n Q :: D.n R :: D.n Y :: D.n B :: r)
      (D.n Y :: D.n (T / 2) :: D.n Q :: D.n R :: D.n B :: r) (4 * P + 5) :=
    bl_rollG [D.n (T / 2), D.n Q, D.n R] (D.n Y) (D.n B :: r) (by szs)
  have inner : BL (divBit (decide (Y % 2 = 1)))
      (D.n Y :: D.n (T / 2) :: D.n Q :: D.n R :: D.n B :: r)
      (D.n (Nat.bit (decide (Y % 2 = 1)) R) :: D.n (Y / 2) :: D.n (T / 2) :: D.n Q :: D.n B :: r)
      (4 * P + 7) := by
    have t1 := bl_unbit Y (D.n (T / 2) :: D.n Q :: D.n R :: D.n B :: r)
    have t2 : BL [Instr.roll 3] (D.n (Y / 2) :: D.n (T / 2) :: D.n Q :: D.n R :: D.n B :: r)
        (D.n R :: D.n (Y / 2) :: D.n (T / 2) :: D.n Q :: D.n B :: r) (4 * P + 5) :=
      bl_rollG [D.n (Y / 2), D.n (T / 2), D.n Q] (D.n R) (D.n B :: r) (by szs)
    have t3 := bl_bitB (decide (Y % 2 = 1)) R (D.n (Y / 2) :: D.n (T / 2) :: D.n Q :: D.n B :: r)
    have := (t1.append t2).append t3
    exact this.mono (by omega)
  have s3 := caseBitP_bl (g := divBit) (a := Y)
    (r := D.n (T / 2) :: D.n Q :: D.n R :: D.n B :: r) inner
  have := (s1.append s2).append s3
  exact this.mono (by omega)

/-! ## 3. Second half: compare, subtract, update `Q` and `R` -/

theorem divGe_bl (R' Y' T' Q B : ℕ) (r : List D) {P : ℕ} (hge : B ≤ R')
    (hsR' : Nat.size R' ≤ P) (hsY : Nat.size Y' ≤ P) (hsT : Nat.size T' ≤ P)
    (hsQ : Nat.size Q + 1 ≤ P) (hsB : Nat.size B ≤ P) :
    BL divCmp (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit true Q) :: D.n (R' - B) :: D.n Y' :: D.n B :: r)
      (990 * (P + 2) ^ 2) := by
  have hQb := size_bit_le true Q
  have hRB : Nat.size (R' - B) ≤ P := (Nat.size_le_size (Nat.sub_le R' B)).trans hsR'
  have c1 := bl_dup0 (D.n R') (D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  have c2 : BL [Instr.dup 5] (D.n R' :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n B :: D.n R' :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (6 * P + 7) := by
    have := bl_dupG [D.n R', D.n R', D.n Y', D.n T', D.n Q] (D.n B) r (W := 6 * P + 7) (by szs)
    exact this
  have c3 := bl_pair (D.n B) (D.n R') (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  obtain ⟨w4, hw4, b4⟩ := subProg_spec (D.p (D.n B) (D.n R'))
    (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  have hsz : (D.p (D.n B) (D.n R')).size + 1 ≤ 2 * (P + 2) := by simp only [D.size]; omega
  have hw4' : w4 ≤ 480 * (P + 2) ^ 2 := by
    have := Nat.mul_le_mul hsz hsz
    nlinarith
  have e0 : B - R' = 0 := by omega
  have hv : (D.p (D.n B) (D.n R')).fst.toNat - (D.p (D.n B) (D.n R')).snd.toNat = 0 := e0
  rw [hv] at b4
  have c4 : BL subProg (D.p (D.n B) (D.n R') :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n 0 :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (480 * (P + 2) ^ 2) :=
    ⟨w4, hw4', b4⟩
  -- the branch
  have g1 : BL [Instr.drop] (D.n 0 :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) 2 := bl_dropn 0 _ (by simp)
  have g2 : BL [Instr.dup 4] (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n B :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (5 * P + 6) := by
    have := bl_dupG [D.n R', D.n Y', D.n T', D.n Q] (D.n B) r (W := 5 * P + 6) (by szs)
    exact this
  have g3 : BL [Instr.roll 1] (D.n B :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n R' :: D.n B :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have g4 := bl_pair (D.n R') (D.n B) (D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  obtain ⟨w5, hw5, b5⟩ := subProg_spec (D.p (D.n R') (D.n B))
    (D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  have hsz2 : (D.p (D.n R') (D.n B)).size + 1 ≤ 2 * (P + 2) := by simp only [D.size]; omega
  have hw5' : w5 ≤ 480 * (P + 2) ^ 2 := by
    have := Nat.mul_le_mul hsz2 hsz2
    nlinarith
  have hv2 : (D.p (D.n R') (D.n B)).fst.toNat - (D.p (D.n R') (D.n B)).snd.toNat = R' - B := rfl
  rw [hv2] at b5
  have g5 : BL subProg (D.p (D.n R') (D.n B) :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n (R' - B) :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (480 * (P + 2) ^ 2) :=
    ⟨w5, hw5', b5⟩
  have g6 : BL [Instr.roll 3] (D.n (R' - B) :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n Q :: D.n (R' - B) :: D.n Y' :: D.n T' :: D.n B :: r) (4 * P + 5) :=
    bl_rollG [D.n (R' - B), D.n Y', D.n T'] (D.n Q) (D.n B :: r) (by szs)
  have g7 := bl_bitB true Q (D.n (R' - B) :: D.n Y' :: D.n T' :: D.n B :: r)
  have g8 : BL [Instr.roll 3] (D.n (Nat.bit true Q) :: D.n (R' - B) :: D.n Y' :: D.n T' :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit true Q) :: D.n (R' - B) :: D.n Y' :: D.n B :: r) (4 * P + 5) :=
    bl_rollG [D.n (Nat.bit true Q), D.n (R' - B), D.n Y'] (D.n T') (D.n B :: r) (by szs)
  have gg := (((((((g1.append g2).append g3).append g4).append g5).append g6).append g7).append g8)
  obtain ⟨wg, hwg, bg⟩ := gg
  have hz : Block (caseZ divGe divLt) (D.n 0 :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit true Q) :: D.n (R' - B) :: D.n Y' :: D.n B :: r) (1 + wg + 1) :=
    caseZ_zero (by simpa [divGe, List.append_assoc] using bg)
  have h1 := ((c1.append c2).append c3).append c4
  obtain ⟨wh, hwh, bh⟩ := h1
  have tot := bh.append hz
  refine ⟨wh + (1 + wg + 1), ?_, by simpa [divCmp, List.append_assoc] using tot⟩
  have hX : P + 4 ≤ (P + 2) ^ 2 := by nlinarith
  have := dsize_n R'
  omega

theorem divLt_bl (R' Y' T' Q B : ℕ) (r : List D) {P : ℕ} (hlt : ¬ B ≤ R')
    (hsR' : Nat.size R' ≤ P) (hsY : Nat.size Y' ≤ P) (hsT : Nat.size T' ≤ P)
    (hsQ : Nat.size Q + 1 ≤ P) (hsB : Nat.size B ≤ P) :
    BL divCmp (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit false Q) :: D.n R' :: D.n Y' :: D.n B :: r)
      (990 * (P + 2) ^ 2) := by
  have hQb := size_bit_le false Q
  have hBR : Nat.size (B - R') ≤ P := (Nat.size_le_size (Nat.sub_le B R')).trans hsB
  have c1 := bl_dup0 (D.n R') (D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  have c2 : BL [Instr.dup 5] (D.n R' :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n B :: D.n R' :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (6 * P + 7) := by
    have := bl_dupG [D.n R', D.n R', D.n Y', D.n T', D.n Q] (D.n B) r (W := 6 * P + 7) (by szs)
    exact this
  have c3 := bl_pair (D.n B) (D.n R') (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  obtain ⟨w4, hw4, b4⟩ := subProg_spec (D.p (D.n B) (D.n R'))
    (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
  have hsz : (D.p (D.n B) (D.n R')).size + 1 ≤ 2 * (P + 2) := by simp only [D.size]; omega
  have hw4' : w4 ≤ 480 * (P + 2) ^ 2 := by
    have := Nat.mul_le_mul hsz hsz
    nlinarith
  have hv : (D.p (D.n B) (D.n R')).fst.toNat - (D.p (D.n B) (D.n R')).snd.toNat = B - R' := rfl
  rw [hv] at b4
  have c4 : BL subProg (D.p (D.n B) (D.n R') :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n (B - R') :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (480 * (P + 2) ^ 2) :=
    ⟨w4, hw4', b4⟩
  have hne : D.n (B - R') ≠ D.n 0 := fun h => by
    have := congrArg (fun d => match d with | D.n a => a | _ => 0) h
    simp only at this; omega
  have g1 : BL [Instr.drop] (D.n (B - R') :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r) (P + 3) :=
    bl_dropn _ _ (by omega)
  have g2 : BL [Instr.roll 3] (D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n Q :: D.n R' :: D.n Y' :: D.n T' :: D.n B :: r) (4 * P + 5) :=
    bl_rollG [D.n R', D.n Y', D.n T'] (D.n Q) (D.n B :: r) (by szs)
  have g3 := bl_bitB false Q (D.n R' :: D.n Y' :: D.n T' :: D.n B :: r)
  have g4 : BL [Instr.roll 3] (D.n (Nat.bit false Q) :: D.n R' :: D.n Y' :: D.n T' :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit false Q) :: D.n R' :: D.n Y' :: D.n B :: r) (4 * P + 5) :=
    bl_rollG [D.n (Nat.bit false Q), D.n R', D.n Y'] (D.n T') (D.n B :: r) (by szs)
  have gg := (((g1.append g2).append g3).append g4)
  obtain ⟨wg, hwg, bg⟩ := gg
  have hz : Block (caseZ divGe divLt)
      (D.n (B - R') :: D.n R' :: D.n Y' :: D.n T' :: D.n Q :: D.n B :: r)
      (D.n T' :: D.n (Nat.bit false Q) :: D.n R' :: D.n Y' :: D.n B :: r) (1 + wg) :=
    caseZ_ne hne (by simpa [divLt, List.append_assoc] using bg)
  have h1 := ((c1.append c2).append c3).append c4
  obtain ⟨wh, hwh, bh⟩ := h1
  have tot := bh.append hz
  refine ⟨wh + (1 + wg), ?_, by simpa [divCmp, List.append_assoc] using tot⟩
  have hX : P + 4 ≤ (P + 2) ^ 2 := by nlinarith
  have := dsize_n R'
  omega

/-! ## 4. The whole round -/

abbrev DS := ℕ × ℕ × ℕ × ℕ

/-- The next loop state (`T`, `Q`, `R`, `Y`). -/
def dNx (B : ℕ) (s : DS) : DS :=
  ((popStep B (s.2.2.1, s.2.1) (decide (s.2.2.2 % 2 = 1))).2 |> fun q =>
    (s.1 / 2, q, (popStep B (s.2.2.1, s.2.1) (decide (s.2.2.2 % 2 = 1))).1, s.2.2.2 / 2))

def dEmb (B : ℕ) (r : List D) (s : DS) : List D :=
  [D.n s.1, D.n s.2.1, D.n s.2.2.1, D.n s.2.2.2, D.n B] ++ r

theorem divRound_bl (T Q R Y B : ℕ) (r : List D) {P : ℕ} (hsT : Nat.size T ≤ P)
    (hsQ : Nat.size Q + 1 ≤ P) (hsR : Nat.size R ≤ P) (hsY : Nat.size Y ≤ P) (hsB : Nat.size B ≤ P)
    (hsR' : Nat.size (Nat.bit (decide (Y % 2 = 1)) R) ≤ P) :
    BL divBody (dEmb B r (T, Q, R, Y)) (dEmb B r (dNx B (T, Q, R, Y))) (1000 * (P + 2) ^ 2) := by
  have hT2 := size_half_le T
  have hY2 := size_half_le Y
  have d1 := div1_bl T Q R Y B r (P := P) hsT (by omega) hsR hsY hsB hsR'
  have hX : P + 4 ≤ (P + 2) ^ 2 := by nlinarith
  by_cases hge : B ≤ Nat.bit (decide (Y % 2 = 1)) R
  · have d2 := divGe_bl (Nat.bit (decide (Y % 2 = 1)) R) (Y / 2) (T / 2) Q B r (P := P) hge hsR'
      (by omega) (by omega) hsQ hsB
    have := d1.append d2
    have e : dEmb B r (dNx B (T, Q, R, Y)) =
        D.n (T / 2) :: D.n (Nat.bit true Q) :: D.n (Nat.bit (decide (Y % 2 = 1)) R - B) ::
          D.n (Y / 2) :: D.n B :: r := by
      simp [dEmb, dNx, popStep, hge]
    rw [e]
    simp only [dEmb] at *
    simpa [divBody, List.append_assoc] using this.mono (W' := 1000 * (P + 2) ^ 2) (by omega)
  · have d2 := divLt_bl (Nat.bit (decide (Y % 2 = 1)) R) (Y / 2) (T / 2) Q B r (P := P) hge hsR'
      (by omega) (by omega) hsQ hsB
    have := d1.append d2
    have e : dEmb B r (dNx B (T, Q, R, Y)) =
        D.n (T / 2) :: D.n (Nat.bit false Q) :: D.n (Nat.bit (decide (Y % 2 = 1)) R) ::
          D.n (Y / 2) :: D.n B :: r := by
      simp [dEmb, dNx, popStep, hge]
    rw [e]
    simp only [dEmb] at *
    simpa [divBody, List.append_assoc] using this.mono (W' := 1000 * (P + 2) ^ 2) (by omega)

end BSM
end LonelyCx
