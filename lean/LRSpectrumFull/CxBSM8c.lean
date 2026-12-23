/-
# BSM bit programs for division, part 3: the loop and `divProg_spec` (Stage II-b, block 2)

STATUS: stack machine over binary trees (not itself a Turing machine); its simulation by a multi-stack Turing machine is TM2T/TM2U.

Imports `CxBSM8b` (one round of long division) and `CxBSM8` (its arithmetic).

What this file does.
* `divMain`: set up `[T, Q, R, Y, B] = [a, 0, 0, brevAcc a 1, B]`, run `loopZ divBody`, keep `Q`.
* `divProg = unpackP ++ caseZ divZero divMain`: the guard `B = 0` returns `0` (division by zero is
  `0`, as in the primitive: `Nat` division).
* `DInv`: the loop invariant (popping the rest of `Y` from the current `(R, Q)` gives
  `(a % B, a / B)`; `size Y = size T + 1`; `R < B`; `size Q + size T <= size a`).
* `divProg_spec`: from `x :: r` reach `n (x.fst.toNat / x.snd.toNat) :: r` with weight at most
  `75000 * (x.size + 1)^3`.
* `div_replace`: any run of the primitive `div` of weight `w` is matched by `divProg` with weight at
  most `75000 * w^2`.
* `noArith_divProg`.

What is not done.  Nothing here mentions a Turing machine; weights are those of `Instr.eff`.
-/
import LRSpectrumFull.CxBSM8b

namespace LonelyCx
namespace BSM

local macro "szs" : tactic =>
  `(tactic| (simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, dsize_n]; omega))

/-! ## 1. The programs -/

def divSetup : List Instr :=
  [Instr.roll 1, Instr.dup 0, Instr.zero, Instr.bit true, Instr.roll 1] ++ brevProg ++
    [Instr.drop, Instr.roll 1, Instr.zero, Instr.zero, Instr.roll 2]

def divClean : List Instr :=
  [Instr.drop, Instr.roll 1, Instr.drop, Instr.roll 1, Instr.drop, Instr.roll 1, Instr.drop]

def divMain : List Instr := divSetup ++ loopZ divBody ++ divClean

def divZero : List Instr := [Instr.drop, Instr.drop, Instr.zero]

/-- Division of the first component of the top tree by the second (`0` when the divisor is `0`). -/
def divProg : List Instr := unpackP ++ caseZ divZero divMain

theorem noArith_divProg : noArith divProg = true := by decide +kernel

/-! ## 2. The invariant -/

def DInv (a B : ℕ) (s : DS) : Prop :=
  popAll B s.2.2.2 (s.2.2.1, s.2.1) = (a % B, a / B) ∧ 1 ≤ s.2.2.2 ∧
    Nat.size s.2.2.2 = Nat.size s.1 + 1 ∧ s.2.2.1 < B ∧ Nat.size s.2.1 + Nat.size s.1 ≤ Nat.size a

theorem popStep_snd_size (B : ℕ) (st : ℕ × ℕ) (c : Bool) :
    Nat.size (popStep B st c).2 ≤ Nat.size st.2 + 1 := by
  unfold popStep
  split_ifs
  · exact size_bit_le true st.2
  · exact size_bit_le false st.2

theorem DInv_step (a B : ℕ) (hB : 0 < B) (s : DS) (h : DInv a B s) (hne : s.1 ≠ 0) :
    DInv a B (dNx B s) := by
  obtain ⟨T, Q, R, Y⟩ := s
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5 hne
  have hT := size_half T hne
  have hTpos : 1 ≤ Nat.size T := by
    have := Nat.size_pos.2 (Nat.pos_of_ne_zero hne); omega
  have hY2 : 2 ≤ Y := by
    by_contra hlt
    have : Nat.size Y ≤ Nat.size 1 := Nat.size_le_size (by omega)
    have h1' : Nat.size 1 = 1 := by simp
    omega
  have hYne : Y ≠ 0 := by omega
  have hY := size_half Y hYne
  have hps := popStep_snd_size B (R, Q) (decide (Y % 2 = 1))
  have hpl := popStep_lt B hB (R, Q) (decide (Y % 2 = 1)) h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [popAll_gt B Y (R, Q) hY2] at h1
    simpa [dNx] using h1
  · have : 0 < Nat.size (Y / 2) := by simp only at *; omega
    exact Nat.size_pos.1 this
  · simp only [dNx]; omega
  · simpa [dNx] using hpl
  · simp only [dNx] at *
    omega

/-! ## 3. The main block -/

theorem divMain_bl (a B : ℕ) (r : List D) (hB : B ≠ 0) :
    BL divMain (D.n B :: D.n a :: r) (D.n (a / B) :: r)
      (1100 * (Nat.size a + Nat.size B + 4) ^ 3) := by
  set P := Nat.size a + Nat.size B + 2 with hPdef
  have hBpos : 0 < B := Nat.pos_of_ne_zero hB
  -- setup
  have e1 : Nat.bit true 0 = 1 := rfl
  have hs1 : Nat.size 1 = 1 := by simp
  have hbr1 : 1 ≤ 1 := le_rfl
  have hsY : Nat.size (brevAcc a 1) = Nat.size a + 1 := by
    rw [size_brevAcc a 1 le_rfl, hs1]
  have u1 : BL [Instr.roll 1] (D.n B :: D.n a :: r) (D.n a :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have u2 := bl_dup0 (D.n a) (D.n B :: r)
  have u3 : BL [Instr.zero] (D.n a :: D.n a :: D.n B :: r) (D.n 0 :: D.n a :: D.n a :: D.n B :: r) 1 :=
    bl_zero _
  have u4 : BL [Instr.bit true] (D.n 0 :: D.n a :: D.n a :: D.n B :: r)
      (D.n 1 :: D.n a :: D.n a :: D.n B :: r) 1 := by
    have := bl_bitB true 0 (D.n a :: D.n a :: D.n B :: r)
    rw [e1] at this
    exact this
  have u5 : BL [Instr.roll 1] (D.n 1 :: D.n a :: D.n a :: D.n B :: r)
      (D.n a :: D.n 1 :: D.n a :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n, hs1]; omega)
  obtain ⟨wb, hwb, bb⟩ := brevProg_spec a 1 P (by rw [hs1]; omega) (D.n a :: D.n B :: r)
  have u6 : BL brevProg (D.n a :: D.n 1 :: D.n a :: D.n B :: r)
      (D.n 0 :: D.n (brevAcc a 1) :: D.n a :: D.n B :: r) (P * (2 * (P + 3) + 8) + 1) := by
    refine ⟨wb, hwb.trans ?_, bb⟩
    have : Nat.size a ≤ P := by omega
    have := Nat.mul_le_mul_right (2 * (P + 3) + 8) this
    omega
  have u7 : BL [Instr.drop] (D.n 0 :: D.n (brevAcc a 1) :: D.n a :: D.n B :: r)
      (D.n (brevAcc a 1) :: D.n a :: D.n B :: r) 2 := bl_dropn 0 _ (by simp)
  have u8 : BL [Instr.roll 1] (D.n (brevAcc a 1) :: D.n a :: D.n B :: r)
      (D.n a :: D.n (brevAcc a 1) :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have u9 : BL [Instr.zero] (D.n a :: D.n (brevAcc a 1) :: D.n B :: r)
      (D.n 0 :: D.n a :: D.n (brevAcc a 1) :: D.n B :: r) 1 := bl_zero _
  have u10 : BL [Instr.zero] (D.n 0 :: D.n a :: D.n (brevAcc a 1) :: D.n B :: r)
      (D.n 0 :: D.n 0 :: D.n a :: D.n (brevAcc a 1) :: D.n B :: r) 1 := bl_zero _
  have u11 : BL [Instr.roll 2] (D.n 0 :: D.n 0 :: D.n a :: D.n (brevAcc a 1) :: D.n B :: r)
      (D.n a :: D.n 0 :: D.n 0 :: D.n (brevAcc a 1) :: D.n B :: r) (P + 4) :=
    bl_roll2 _ _ _ _ (by simp only [dsize_n, Nat.size_zero]; omega)
  have setup : BL divSetup (D.n B :: D.n a :: r)
      (dEmb B r (a, 0, 0, brevAcc a 1)) (2 * P ^ 2 + 40 * P + 40) := by
    have := ((((((((((u1.append u2).append u3).append u4).append u5).append u6).append u7).append
      u8).append u9).append u10).append u11)
    have hda := dsize_n a
    have hsa : Nat.size a ≤ P := by omega
    have h2 := this.mono (W' := 2 * P ^ 2 + 40 * P + 40) (by nlinarith)
    simpa [divSetup, dEmb, List.append_assoc] using h2
  -- the loop
  have run := loopZ_run (σ := DS) divBody (1000 * (P + 2) ^ 2) (dEmb B r) (fun s => s.1) (dNx B)
    (DInv a B) (fun s => Nat.size s.1)
    (fun s => ⟨[D.n s.2.1, D.n s.2.2.1, D.n s.2.2.2, D.n B] ++ r, rfl⟩)
    (fun s h hne => DInv_step a B hBpos s h hne)
    (fun s _ hne => by
      simp only [dNx]
      exact Nat.lt_of_add_one_le (size_half s.1 hne).le)
    (fun s h hne => by
      obtain ⟨T, Q, R, Y⟩ := s
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only at h1 h2 h3 h4 h5 hne
      have hR : Nat.size R ≤ Nat.size B := Nat.size_le_size h4.le
      have hRb := size_bit_le (decide (Y % 2 = 1)) R
      obtain ⟨w, hw, hb⟩ := divRound_bl T Q R Y B r (P := P) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact ⟨w, hw, hb⟩)
    (Nat.size a) (a, 0, 0, brevAcc a 1) le_rfl
    ⟨by
      show popAll B (brevAcc a 1) (0, 0) = (a % B, a / B)
      rw [popAll_brev B a 1 (0, 0) le_rfl, popAll_le B 1 _ le_rfl, divAll_correct B hBpos a],
     by have : 0 < Nat.size (brevAcc a 1) := by omega
        exact Nat.size_pos.1 this,
     by simp only; omega, hBpos, by simp⟩
  obtain ⟨k, hk, w, hw, hI, ht, hb⟩ := run
  generalize hq : (dNx B)^[k] (a, 0, 0, brevAcc a 1) = q at hI ht hb
  obtain ⟨T', Q', R', Y'⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  simp only at h1 h2 h3 h4 h5 ht
  subst ht
  have hY1 : Y' = 1 := by
    have : Nat.size Y' ≤ 1 := by simp at h3; omega
    have h' : Y' < 2 := by
      have := (Nat.size_le (m := Y') (n := 1)).1 this
      simpa using this
    omega
  subst hY1
  rw [popAll_le B 1 _ le_rfl] at h1
  have hQ' : Q' = a / B := by
    have := congrArg Prod.snd h1
    simpa using this
  have hR' : Nat.size R' ≤ Nat.size B := Nat.size_le_size h4.le
  have hQs : Nat.size Q' ≤ Nat.size a := by simp at h5; omega
  have k1 : BL [Instr.drop] (D.n 0 :: D.n Q' :: D.n R' :: D.n 1 :: D.n B :: r)
      (D.n Q' :: D.n R' :: D.n 1 :: D.n B :: r) 2 := bl_dropn 0 _ (by simp)
  have k2 : BL [Instr.roll 1] (D.n Q' :: D.n R' :: D.n 1 :: D.n B :: r)
      (D.n R' :: D.n Q' :: D.n 1 :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have k3 : BL [Instr.drop] (D.n R' :: D.n Q' :: D.n 1 :: D.n B :: r)
      (D.n Q' :: D.n 1 :: D.n B :: r) (P + 2) := bl_dropn _ _ (by omega)
  have k4 : BL [Instr.roll 1] (D.n Q' :: D.n 1 :: D.n B :: r)
      (D.n 1 :: D.n Q' :: D.n B :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n, hs1]; omega)
  have k5 : BL [Instr.drop] (D.n 1 :: D.n Q' :: D.n B :: r) (D.n Q' :: D.n B :: r) 3 :=
    bl_dropn 1 _ (by simp [hs1])
  have k6 : BL [Instr.roll 1] (D.n Q' :: D.n B :: r) (D.n B :: D.n Q' :: r) (2 * P + 3) :=
    bl_roll1 _ _ _ (by simp only [dsize_n]; omega)
  have k7 : BL [Instr.drop] (D.n B :: D.n Q' :: r) (D.n Q' :: r) (P + 2) :=
    bl_dropn _ _ (by omega)
  have clean : BL divClean (D.n 0 :: D.n Q' :: D.n R' :: D.n 1 :: D.n B :: r) (D.n Q' :: r)
      (10 * P + 20) := by
    have := (((((k1.append k2).append k3).append k4).append k5).append k6).append k7
    have h2 := this.mono (W' := 10 * P + 20) (by omega)
    simpa [divClean, List.append_assoc] using h2
  have L : BL (loopZ divBody) (dEmb B r (a, 0, 0, brevAcc a 1))
      (D.n 0 :: D.n Q' :: D.n R' :: D.n 1 :: D.n B :: r)
      (Nat.size a * (1000 * (P + 2) ^ 2 + 2) + 1) := by
    refine ⟨w, hw.trans ?_, by simpa [dEmb] using hb⟩
    have := Nat.mul_le_mul_right (1000 * (P + 2) ^ 2 + 2) hk
    omega
  have chain := (setup.append L).append clean
  rw [hQ'] at chain
  refine chain.mono ?_
  have hX : P + 4 ≤ (P + 2) ^ 2 := by nlinarith
  have hsa : Nat.size a ≤ P := by omega
  have h3 : P + 2 = Nat.size a + Nat.size B + 4 := by omega
  rw [← h3]
  have h4 : Nat.size a * (1000 * (P + 2) ^ 2 + 2) ≤ P * (1000 * (P + 2) ^ 2 + 2) :=
    Nat.mul_le_mul_right _ hsa
  nlinarith [Nat.zero_le P, Nat.zero_le (P * P)]

/-! ## 4. The specification -/

theorem divProg_spec (x : D) (r : List D) :
    ∃ w ≤ 75000 * (x.size + 1) ^ 3,
      Block divProg (x :: r) (D.n (x.fst.toNat / x.snd.toNat) :: r) w := by
  have hA := D.size_toNat_le x.fst
  have hB := D.size_toNat_le x.snd
  have hf := D.size_fst_le x
  have hs := D.size_snd_le x
  have st1 := unpack_bl x r
  set a := x.fst.toNat with ha
  set b := x.snd.toNat with hb
  by_cases hb0 : b = 0
  · have z1 : BL [Instr.drop] (D.n b :: D.n a :: r) (D.n a :: r) 2 := by
      rw [hb0]; exact bl_dropn 0 _ (by simp)
    have z2 : BL [Instr.drop] (D.n a :: r) r (Nat.size a + 2) := bl_dropn a _ le_rfl
    have z3 := bl_zero r
    have z := (z1.append z2).append z3
    obtain ⟨wz, hwz, bz⟩ := z
    have hz : Block (caseZ divZero divMain) (D.n b :: D.n a :: r) (D.n 0 :: r) (1 + wz + 1) := by
      rw [hb0] at bz ⊢
      exact caseZ_zero (by simpa [divZero, List.append_assoc] using bz)
    obtain ⟨w1, hw1, b1⟩ := st1
    refine ⟨w1 + (1 + wz + 1), ?_, ?_⟩
    · have hX : 1 ≤ (x.size + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hY : x.size + 1 ≤ (x.size + 1) ^ 3 := by
        calc x.size + 1 = (x.size + 1) ^ 1 := (pow_one _).symm
          _ ≤ (x.size + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    · have := b1.append hz
      rw [hb0, Nat.div_zero]
      simpa [divProg] using this
  · have hne : D.n b ≠ D.n 0 := fun h => hb0 (by injection h)
    obtain ⟨wm, hwm, bm⟩ := divMain_bl a b r hb0
    have hz : Block (caseZ divZero divMain) (D.n b :: D.n a :: r) (D.n (a / b) :: r) (1 + wm) :=
      caseZ_ne hne bm
    obtain ⟨w1, hw1, b1⟩ := st1
    refine ⟨w1 + (1 + wm), ?_, by simpa [divProg] using b1.append hz⟩
    have hsum : Nat.size a + Nat.size b + 4 ≤ 2 * (x.size + 2) := by omega
    have h3 : (Nat.size a + Nat.size b + 4) ^ 3 ≤ (2 * (x.size + 2)) ^ 3 :=
      Nat.pow_le_pow_left hsum 3
    have h4 : (2 * (x.size + 2)) ^ 3 ≤ 64 * (x.size + 1) ^ 3 := by
      have : 2 * (x.size + 2) ≤ 4 * (x.size + 1) := by omega
      calc (2 * (x.size + 2)) ^ 3 ≤ (4 * (x.size + 1)) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 64 * (x.size + 1) ^ 3 := by ring
    have hY : x.size + 1 ≤ (x.size + 1) ^ 3 := by
      calc x.size + 1 = (x.size + 1) ^ 1 := (pow_one _).symm
        _ ≤ (x.size + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 1100 * (Nat.size a + Nat.size b + 4) ^ 3 ≤ 70400 * (x.size + 1) ^ 3 := by
      have := Nat.mul_le_mul_left 1100 (h3.trans h4)
      omega
    omega

theorem eff_div_off (S : List D) (T : List D) (w : ℕ) (o : ℤ)
    (h : Instr.div.eff S = some (T, w, o)) : o = 1 := eff_prim_off Instr.div rfl S T w o h

/-- Replacing the primitive: any run of the primitive `div` is matched by `divProg`. -/
theorem div_replace {S T : List D} {w : ℕ} (h : Block [Instr.div] S T w) :
    ∃ w' ≤ 75000 * w ^ 2, Block divProg S T w' := by
  have he := block_single_inv (fun S T w o h => eff_div_off S T w o h) h
  rcases S with _ | ⟨x, S⟩
  · simp [Instr.eff] at he
  · simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨w', hw', hb⟩ := divProg_spec x S
    refine ⟨w', ?_, hb⟩
    have : (x.size + 1) ^ 3 ≤ ((x.size + 1) * (x.size + 1)) ^ 2 := by
      have h1 : 1 ≤ x.size + 1 := by omega
      calc (x.size + 1) ^ 3 ≤ (x.size + 1) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
        _ = _ := by ring
    omega

end BSM
end LonelyCx

#print axioms LonelyCx.BSM.divProg_spec
#print axioms LonelyCx.BSM.div_replace
#print axioms LonelyCx.BSM.noArith_divProg
