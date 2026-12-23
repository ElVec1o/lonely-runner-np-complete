/-
# LONELY in NP with a Turing-machine verifier (Stage III, concrete statement)

STATUS: Stage III final concrete statement; Mathlib's `Turing.TM2ComputableInPolyTime` is taken as the
meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Main statement.

* `lonely_np_tm2`: NP membership of `LONELY` with an explicit witness type (pairs of naturals under the
  standard encoding) and a verifier `checkLonely` that is polynomial-time computable on a multi-stack
  Turing machine in Mathlib's sense, with witness bound `psize w ≤ (psize x + 3) ^ 3`.  The generic
  `InNP.tm2` is NOT used for this claim because `InNP` allows arbitrary witness types.
-/
import LRSpectrumFull.TM2U
import LRSpectrumFull.CxNP

namespace LonelyCx

open Turing LonelyNP LonelyCx.TM2P

/-- NP membership of `LONELY` with an explicit witness type (pairs of naturals under the standard
encoding) and a verifier that is polynomial-time computable on a multi-stack Turing machine in Mathlib's
sense; the generic `InNP.tm2` is NOT used for this claim because `InNP` allows arbitrary witness types.
The exponent is `c = 3`, as in `lonely_inNP`. -/
theorem lonely_np_tm2 :
    Nonempty (TM2ComputableInPolyTime (fun p : LInst × (ℕ × ℕ) => ser (enc p))
      (fun b : Bool => ser (enc b)) checkLonely) ∧
    ∀ x : LInst, x ∈ LONELY ↔
      ∃ w : ℕ × ℕ, psize w ≤ (psize x + 3) ^ 3 ∧ checkLonely (x, w) = true := by
  refine ⟨PTime.tm2 PTime.checkLonely, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hc⟩ := checkLonely_complete x hx
    refine ⟨w, hw.trans ?_, hc⟩
    have : (psize x + 3) ^ 3 = psize x ^ 3 + 9 * psize x ^ 2 + 27 * psize x + 27 := by ring
    omega
  · rintro ⟨w, _, hc⟩
    exact checkLonely_sound x w hc

end LonelyCx

#print axioms LonelyCx.lonely_np_tm2
