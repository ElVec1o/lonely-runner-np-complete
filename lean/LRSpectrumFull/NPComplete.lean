/-
# Karp track K2, final module: LONELY is NP-complete (for Mathlib multi-stack machines)

Meaning of the headline `lonely_np_complete`: `NPtm LONELY` and every `NPtm` language over a `SerPT`-encoded
type reduces to `LONELY` by a many-one reduction in the function algebra `PT` (`PolyRed`); by
`PTime.tm2_fin` every such reduction is computed by a `TM2ComputableInPolyTime` machine with finite stack
alphabets (`lonely_np_complete_tm`).

LIMITS.  NP is relative to Mathlib's multi-stack machines with finite alphabets (`NPtm`); the multi-stack
to single-tape simulation, Karp's theorem beyond the chain formalised here, and encoding-independence are
not claimed; hardness is weak (LONELY has a pseudo-polynomial decider, `CxNP.lean`).  Instances are binary
trees serialised over four letters, numbers in binary; the statement is relative to this encoding.

Status note: headers of earlier files (`CxRed`, `CxNP`, `TM2P` to `TM2T` and the `CxBSM` family) that say NP-hardness or
Turing-machine soundness is not formalised predate this file; this file, together with `TM2U` (`PT.tm2`, `PTime.tm2`) and
`CLPTime`, supersedes them: every `PT` function is computed in polynomial time by a Mathlib multi-stack machine
(`PT.tm2_fin`), and every `NPtm` language reduces to LONELY (`lonely_np_complete`).

Wording limits.
* `EXACT1` is the variant with multiplicity: exactly one entry true per row, counted with multiplicity.
* SUBSETSUM, PARTITION, EXACT1 and TCSP: hardness only (`npTm_polyRed_*`, `npTm_le_tcsp`), not membership in `NPtm`.
* 3-SAT: only a source (`sat3_polyRed_*`); its own NP-hardness (a standalone Cook-Levin theorem to 3-SAT) is not
  formalised, since the tableau targets TCSP.
* Hardness for the fixed threshold `δ` (`lonelyδ_np_complete`) is stated only for rational `0 < δ < 1/2`.
* The reductions are non-uniform in the machine: Lean proves that a reduction exists for each `NPtm` language; it does
  not extract the reduction as a program from the verifier.
* Everything is relative to Mathlib multi-stack machines (`TM2ComputableInPolyTime`, finite alphabets), to the tree
  serialisation over four letters, and to the `SerPT` hypothesis on the instance type (`lonely_np_complete_bool` and
  `lonely_np_complete_nat` do not need it); no single-tape simulation is claimed.
* `InNP`, `InNP.tm2` and `lonely_inNP` (`CxNP`) are not the NP of this file; use `NPtm` (`lonely_npTm`), or `InNPD`
  (`lonely_inNPD`) for membership.
-/
import LRSpectrumFull.CLPTime
import LRSpectrumFull.CxRed
import LRSpectrumFull.KarpSS

namespace LonelyCx

open LonelyNP Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

/-! ## 1. Hardness: every `NPtm` language reduces to TCSP -/

/-- **Cook-Levin step.** -/
theorem npTm_le_tcsp {α : Type} [Enc α] [SerPT α] {L : Set α} (h : NPtm L) : PolyRed L TCSP := by
  obtain ⟨R, T, hfin, c, hc⟩ := h
  classical
  exact ⟨instOf T (Codes.ofFinite T.toTM2ComputableAux hfin) c, ptime_instOf T _ c,
    inst_iff_fin T hfin c hc⟩

/-! ## 2. Membership: LONELY (and pullbacks of it) is in `NPtm` -/

/-- Unpacking `w = s * 2^K + v`. -/
theorem pack_unpack (v s K : ℕ) (hv : v < 2 ^ K) :
    (s * 2 ^ K + v) % 2 ^ K = v ∧ (s * 2 ^ K + v) / 2 ^ K = s := by
  have hpos : 0 < 2 ^ K := by positivity
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hv
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hv, Nat.zero_add]

theorem size_pack (v s K : ℕ) (hv : v < 2 ^ K) : Nat.size (s * 2 ^ K + v) ≤ Nat.size s + K := by
  rw [Nat.size_le, pow_add]
  have hs : s < 2 ^ Nat.size s := Nat.lt_size_self s
  calc s * 2 ^ K + v < s * 2 ^ K + 2 ^ K := by omega
    _ = (s + 1) * 2 ^ K := by ring
    _ ≤ 2 ^ Nat.size s * 2 ^ K := Nat.mul_le_mul_right _ hs

/-- The packed verifier: the witness `w` encodes `(v, s) = (w % 2^K, w / 2^K)`, `K = 2 * psize x`. -/
def verR (x : LInst × ℕ) : Bool :=
  checkLonely (x.1, (x.2 % 2 ^ (2 * psize x.1), x.2 / 2 ^ (2 * psize x.1)))

theorem ptime_verR : PTime verR := by
  have hK : PTime fun x : LInst × ℕ => 2 * psize x.1 :=
    (PTime.const' 2).mul' (ptime_psize.comp' PTime.fst')
  have hKb : PolyBdd psize fun x : LInst × ℕ => 2 * psize x.1 := by
    refine ⟨2, fun x => ?_⟩
    have h1 : psize x.1 ≤ psize x := by
      show (enc x.1).size ≤ (D.p (enc x.1) (enc x.2)).size
      simp only [D.size]; omega
    nlinarith
  have hp : PTime fun x : LInst × ℕ => 2 ^ (2 * psize x.1) :=
    PTime.nat_pow_bdd (b := fun _ => 2) (PTime.const' 2) hK hKb
  exact PTime.checkLonely.comp' (PTime.fst'.pair' ((PTime.mod' PTime.snd' hp).pair'
    (PTime.div' PTime.snd' hp)))

theorem verR_sound (x : LInst) (w : ℕ) (h : verR (x, w) = true) : x ∈ LONELY :=
  checkLonely_sound x _ h

theorem verR_complete (x : LInst) (hx : x ∈ LONELY) :
    ∃ w : ℕ, Nat.size w ≤ 4 * psize x ∧ verR (x, w) = true := by
  obtain ⟨⟨v, s⟩, hw, hc⟩ := checkLonely_complete x hx
  rw [psize_pair] at hw
  have hvs : Nat.size v ≤ 2 * psize x := by omega
  have hv : v < 2 ^ (2 * psize x) :=
    (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by norm_num) hvs)
  obtain ⟨h1, h2⟩ := pack_unpack v s _ hv
  refine ⟨s * 2 ^ (2 * psize x) + v, ?_, ?_⟩
  · have := size_pack v s _ hv
    omega
  · simp only [verR, h1, h2]; exact hc

/-- **Pullbacks of LONELY along `PTime` maps are in `NPtm`.** -/
theorem npTm_pullback {α : Type} [Enc α] {g : α → LInst} (hg : PTime g) :
    NPtm {a | g a ∈ LONELY} := by
  obtain ⟨c0, hc0⟩ := hg.psize_le
  have hR : PTime fun p : α × ℕ => verR (g p.1, p.2) :=
    ptime_verR.comp' ((hg.comp' PTime.fst').pair' PTime.snd')
  refine NPtm.of_ptime hR (c0 + 2) fun a => ?_
  constructor
  · intro ha
    obtain ⟨w, hw, hv⟩ := verR_complete (g a) ha
    refine ⟨w, hw.trans ?_, hv⟩
    have h1 : psize (g a) ≤ (psize a + c0) ^ c0 := hc0 a
    have h2 : 4 ≤ (psize a + (c0 + 2)) ^ 2 := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ psize a + (c0 + 2)) 2
      simpa using this
    calc 4 * psize (g a) ≤ 4 * (psize a + c0) ^ c0 := by omega
      _ ≤ (psize a + (c0 + 2)) ^ 2 * (psize a + (c0 + 2)) ^ c0 :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by omega) _)
      _ = (psize a + (c0 + 2)) ^ (c0 + 2) := by ring
  · rintro ⟨w, _, hv⟩
    exact verR_sound _ w hv

/-- **LONELY is in NPtm** (packed witness `(v, s)`). -/
theorem lonely_npTm : NPtm LONELY := npTm_pullback (g := fun x => x) PTime.id'

/-- **The fixed-threshold problem is in NPtm** (for rational `δ > 0`), via `V ↦ (V, num δ, den δ)`. -/
theorem lonely_delta_npTm (δ : ℚ) (h0 : 0 < δ) : NPtm (LONELYδ δ) := by
  have h := npTm_pullback (g := fun V : List ℕ => ((V, δ.num.toNat, δ.den) : LInst))
    (PTime.id'.pair' (PTime.const' (δ.num.toNat, δ.den)))
  have hnum : ((δ.num.toNat : ℕ) : ℝ) / (δ.den : ℝ) = (δ : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have : ((δ.num.toNat : ℕ) : ℤ) = δ.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0.le)
    exact_mod_cast this
  have hset : {V : List ℕ | ((V, δ.num.toNat, δ.den) : LInst) ∈ LONELY} = LONELYδ δ := by
    ext V
    show (WFV V ∧ 0 < δ.den ∧ Lonely V.toFinset ((δ.num.toNat : ℝ) / (δ.den : ℝ))) ↔ _
    rw [hnum]
    simp only [LONELYδ, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, δ.den_pos, h.2⟩⟩
  rw [← hset]; exact h

/-! ## 3. The headline -/

/-- **LONELY is NP-complete** (NPtm membership; every `NPtm` language reduces by a `PT` many-one
reduction).  Hardness at the threshold `1/4` (`tcsp_polyRed_LONELY`). -/
theorem lonely_np_complete : NPtm LONELY ∧
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L → PolyRed L LONELY :=
  ⟨lonely_npTm, fun _ _ _ _ h =>
    (npTm_le_tcsp h).trans (tcsp_polyRed_LONELY (1 / 4) (by norm_num) (by norm_num))⟩

/-- A `PolyRed` yields a reduction computed by a multi-stack machine with finite stack alphabets. -/
theorem polyRed_machine {α β : Type} [Enc α] [Enc β] {A : Set α} {B : Set β} (h : PolyRed A B) :
    ∃ f : α → β, (∀ a, a ∈ A ↔ f a ∈ B) ∧
      ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
        ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨f, hf, hfe⟩ := h
  obtain ⟨T, hT⟩ := PTime.tm2_fin hf
  exact ⟨f, hfe, T, hT⟩

/-- **F1: the machine form.**  The reduction is computed by a polynomial-time multi-stack machine
(`TM2ComputableInPolyTime`) with finite alphabets on every stack. -/
theorem lonely_np_complete_tm : NPtm LONELY ∧
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → LInst, (∀ a, a ∈ L ↔ f a ∈ LONELY) ∧
        ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
          ∀ k, Finite (T.tm.Γ k) :=
  ⟨lonely_npTm, fun α _ _ L h => polyRed_machine (lonely_np_complete.2 α L h)⟩

/-- **F3: binary strings.** -/
theorem lonely_np_complete_bool : ∀ L : Set (List Bool), NPtm L → PolyRed L LONELY :=
  fun L h => lonely_np_complete.2 (List Bool) L h

/-- Languages of naturals. -/
theorem lonely_np_complete_nat : ∀ L : Set ℕ, NPtm L → PolyRed L LONELY :=
  fun L h => lonely_np_complete.2 ℕ L h

/-! ## 4. The fixed-threshold version and further NPtm-hard problems -/

theorem npTm_polyRed_exact1 {α : Type} [Enc α] [SerPT α] {L : Set α} (h : NPtm L) :
    PolyRed L EXACT1 := (npTm_le_tcsp h).trans tcsp_polyRed_exact1

theorem npTm_polyRed_subsetSum {α : Type} [Enc α] [SerPT α] {L : Set α} (h : NPtm L) :
    PolyRed L SUBSETSUM := (npTm_le_tcsp h).trans tcsp_polyRed_subsetSum

theorem npTm_polyRed_partition {α : Type} [Enc α] [SerPT α] {L : Set α} (h : NPtm L) :
    PolyRed L PARTITION := (npTm_le_tcsp h).trans tcsp_polyRed_partition

/-- **F2, hardness half**: every `NPtm` language reduces to `LONELYδ δ` for rational `0 < δ < 1/2`. -/
theorem npTm_polyRed_lonelyδ (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) {α : Type} [Enc α] [SerPT α]
    {L : Set α} (h : NPtm L) : PolyRed L (LONELYδ δ) :=
  (npTm_polyRed_partition h).trans (partition_le_lonely δ h0 h1)

/-- **F2: the fixed-threshold problem is NP-complete** (same sense as `lonely_np_complete`). -/
theorem lonelyδ_np_complete (δ : ℚ) (h0 : 0 < δ) (h1 : δ < 1 / 2) : NPtm (LONELYδ δ) ∧
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L → PolyRed L (LONELYδ δ) :=
  ⟨lonely_delta_npTm δ h0, fun _ _ _ _ h => npTm_polyRed_lonelyδ δ h0 h1 h⟩

end LonelyCx

#print axioms LonelyCx.npTm_le_tcsp
#print axioms LonelyCx.pack_unpack
#print axioms LonelyCx.size_pack
#print axioms LonelyCx.ptime_verR
#print axioms LonelyCx.verR_sound
#print axioms LonelyCx.verR_complete
#print axioms LonelyCx.npTm_pullback
#print axioms LonelyCx.lonely_npTm
#print axioms LonelyCx.lonely_delta_npTm
#print axioms LonelyCx.lonely_np_complete
#print axioms LonelyCx.polyRed_machine
#print axioms LonelyCx.lonely_np_complete_tm
#print axioms LonelyCx.lonely_np_complete_bool
#print axioms LonelyCx.lonely_np_complete_nat
#print axioms LonelyCx.npTm_polyRed_exact1
#print axioms LonelyCx.npTm_polyRed_subsetSum
#print axioms LonelyCx.npTm_polyRed_partition
#print axioms LonelyCx.npTm_polyRed_lonelyδ
#print axioms LonelyCx.lonelyδ_np_complete
