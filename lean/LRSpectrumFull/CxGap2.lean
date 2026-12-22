/-
# The speed families of the exponent-1/3 gap construction as `PT` maps (Stage Z3, partial)

Imports Mathlib, `CxGap`, `CxRed` (hence `CxLib`, `CxNP`, `CxCore`).

IMPORTANT STATUS NOTE.  `PT` is a *stand-in for polynomial time* (see `CxCore.lean`): that every `PT`
function is polynomial-time on a Turing machine is NOT formalised.  What is checked here:

* `famV` is the list-level version of the four families of `GSys.V` (clock, reference, `Z`, layers
  of the exclusions), as a function of the parameters `C, M, h` (in unary, so that the ranges
  `2CM`, `(h-1)/2`, `2C` are polynomial in the size of the input), `B`, the list of primes and the
  list of exclusions `(c0, q, j)` with `c0 = cfun h r q`;
* `ptime_famV` : `famV` is in `PTime`; `famV_psize` : its output size is polynomially bounded;
* `famV_eq` : for a `GSys` with `g = 3`, `k = ⌈log_3 B⌉`, `Z = P` and an input that encodes it, the
  output list, as a finite set, is exactly `GSys.V`.

NOT done here (see the report): `PT` computation of the variable primes, of `M`, `h`, of the offsets and
of `c0`, the list encoding of formulas and the bridge to `CNFData`, the complexity-level
reduction statement.
-/
import Mathlib
import LRSpectrumFull.CxGap
import LRSpectrumFull.CxRed

namespace LonelyCxGap

open LonelyCx LonelyNPGap LonelyNPRegime

section Basic

lemma length_le_psize {γ : Type} [Enc γ] (l : List γ) : l.length ≤ psize l := by
  have := D.length_toList_le (enc l)
  rw [toList_enc, List.length_map] at this
  exact this

lemma psize_fst_le {α β : Type} [Enc α] [Enc β] (a : α) (b : β) : psize a ≤ psize (a, b) := by
  show (enc a).size ≤ (D.p (enc a) (enc b)).size
  simp [D.size]
  omega

lemma psize_snd_le {α β : Type} [Enc α] [Enc β] (a : α) (b : β) : psize b ≤ psize (a, b) := by
  show (enc b).size ≤ (D.p (enc a) (enc b)).size
  simp [D.size]
  omega

lemma pb_fst {α β : Type} [Enc α] [Enc β] {n : α → ℕ} (h : PolyBdd psize n) :
    PolyBdd psize (fun x : α × β => n x.1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun x => (hc x.1).trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (psize_fst_le x.1 x.2) c) c

lemma pb_len {γ : Type} [Enc γ] : PolyBdd psize (fun l : List γ => l.length) :=
  PolyBdd.of_le (fun l => length_le_psize l) PolyBdd.self

end Basic

/-! ## The input and the families -/

/-- Input: `C, M, h` in unary, `B`, the variable primes, the exclusions `(c0, q, j)`. -/
abbrev Inp := List Unit × List Unit × List Unit × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

namespace Inp
def C (x : Inp) : ℕ := x.1.length
def M (x : Inp) : ℕ := x.2.1.length
def h (x : Inp) : ℕ := x.2.2.1.length
def B (x : Inp) : ℕ := x.2.2.2.1
def Ps (x : Inp) : List ℕ := x.2.2.2.2.1
def Ys (x : Inp) : List (ℕ × ℕ × ℕ) := x.2.2.2.2.2
def Pr (x : Inp) : ℕ := (Ps x).prod
def L (x : Inp) : ℕ := h x * Pr x
def N (x : Inp) : ℕ := 2 * C x * M x
def k (x : Inp) : ℕ := LonelyCx.nclog 3 (B x)

def clockL (x : Inp) : List ℕ :=
  (powList 3 (k x)).flatMap fun gp =>
    (((List.range (N x)).map (· + 1)).filter fun j => decide (j % M x ≠ 0)).map fun j => gp * j * L x

def refL (x : Inp) : List ℕ :=
  (((List.range ((h x - 1) / 2)).map (· + 1)).filter fun c => decide (h x ≤ M x * c)).map
    fun c => c * M x * B x * Pr x

def zL (x : Inp) : List ℕ := (Ps x).map fun p => M x * B x * h x * (Pr x / p)

def yL (x : Inp) : List ℕ :=
  (Ys x).flatMap fun t => ((List.range (2 * C x)).map (· + 1)).map fun z =>
    ((z * t.2.2 * t.1) % (h x * t.2.1)) * M x * B x * (Pr x / t.2.1)

/-- The list of speeds. -/
def famV (x : Inp) : List ℕ := clockL x ++ refL x ++ zL x ++ yL x

end Inp


/-! ## `PTime` of the families -/

section PT

open LonelyCx LonelyCx.RedP

lemma pb_len_of {α γ : Type} [Enc α] [Enc γ] {f : α → List γ} (hf : PTime f) :
    PolyBdd psize (fun x => (f x).length) :=
  PolyBdd.of_le (fun x => length_le_psize (f x)) hf.psize_le

theorem pt_C : PTime Inp.C := PTime.list_length.comp' PTime.fst'
theorem pt_M : PTime Inp.M := PTime.list_length.comp' (PTime.fst'.comp' PTime.snd')
theorem pt_h : PTime Inp.h :=
  PTime.list_length.comp' (PTime.fst'.comp' (PTime.snd'.comp' PTime.snd'))
theorem pt_B : PTime Inp.B :=
  PTime.fst'.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd'))
theorem pt_Ps : PTime Inp.Ps :=
  PTime.fst'.comp' (PTime.snd'.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd')))
theorem pt_Ys : PTime Inp.Ys :=
  PTime.snd'.comp' (PTime.snd'.comp' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd')))

theorem pt_Pr : PTime Inp.Pr := PTime.list_prod.comp' pt_Ps
theorem pt_L : PTime Inp.L := pt_h.mul' pt_Pr
theorem pt_N : PTime Inp.N := ((PTime.const' 2).mul' pt_C).mul' pt_M
theorem pt_k : PTime Inp.k := PTime.nclog (PTime.const' 3) pt_B

theorem pb_C : PolyBdd psize Inp.C := pb_len_of (f := fun x : Inp => x.1) PTime.fst'
theorem pb_M : PolyBdd psize Inp.M :=
  pb_len_of (f := fun x : Inp => x.2.1) (PTime.fst'.comp' PTime.snd')
theorem pb_h : PolyBdd psize Inp.h :=
  pb_len_of (f := fun x : Inp => x.2.2.1) (PTime.fst'.comp' (PTime.snd'.comp' PTime.snd'))
theorem pb_N : PolyBdd psize Inp.N := ((PolyBdd.const 2).mul pb_C).mul pb_M
theorem pb_2C : PolyBdd psize (fun x : Inp => 2 * Inp.C x) := (PolyBdd.const 2).mul pb_C
theorem pb_k : PolyBdd psize Inp.k :=
  PolyBdd.of_le (fun x => nclog_le 3 (Inp.B x)) ((PTime.size_bdd pt_B).add (PolyBdd.const 1))
theorem pb_h2 : PolyBdd psize (fun x : Inp => (Inp.h x - 1) / 2) :=
  PolyBdd.of_le (fun x => by omega) pb_h

/-- the common inner list `[1, …, n]` (for a bound `n` of polynomial value). -/
theorem pt_range1 {γ : Type} [Enc γ] {n : γ → ℕ} (hn : PTime n) (hb : PolyBdd psize n) :
    PTime fun a => (List.range (n a)).map (· + 1) :=
  (PTime.list_map1 (PTime.id'.add' (PTime.const' 1))).comp' (PTime.list_range hn hb)

theorem pt_clockL : PTime Inp.clockL := by
  have hp : PTime fun x : Inp => LonelyCx.powList 3 (Inp.k x) :=
    PTime.powList (PTime.const' 3) pt_k pb_k
  have hr : PTime fun z : Inp × ℕ => (List.range (Inp.N z.1)).map (· + 1) :=
    pt_range1 (n := fun z : Inp × ℕ => Inp.N z.1) (pt_N.comp' PTime.fst') (pb_fst (β := ℕ) pb_N)
  have hc : PTime fun y : (Inp × ℕ) × ℕ => decide (y.2 % Inp.M y.1.1 ≠ 0) := by
    have hm : PTime fun y : (Inp × ℕ) × ℕ => y.2 % Inp.M y.1.1 :=
      PTime.snd'.mod' (pt_M.comp' (PTime.fst'.comp' PTime.fst'))
    have := PTime.not' (hm.beq' (PTime.const' 0))
    exact this.of_eq fun y => by simp
  have hf : PTime fun z : Inp × ℕ => ((List.range (Inp.N z.1)).map (· + 1)).filter
      fun j => decide (j % Inp.M z.1 ≠ 0) :=
    (PTime.list_filter hc).comp' (PTime.id'.pair' hr)
  have hg : PTime fun y : (Inp × ℕ) × ℕ => y.1.2 * y.2 * Inp.L y.1.1 :=
    ((PTime.snd'.comp' PTime.fst').mul' PTime.snd').mul' (pt_L.comp' (PTime.fst'.comp' PTime.fst'))
  exact PTime.flatMap' (PTime.map' hg hf) hp

theorem pt_refL : PTime Inp.refL := by
  have hr : PTime fun x : Inp => (List.range ((Inp.h x - 1) / 2)).map (· + 1) :=
    pt_range1 (n := fun x : Inp => (Inp.h x - 1) / 2)
      (((pt_h.sub' (PTime.const' 1)).div' (PTime.const' 2))) pb_h2
  have hc : PTime fun y : Inp × ℕ => decide (Inp.h y.1 ≤ Inp.M y.1 * y.2) :=
    (pt_h.comp' PTime.fst').ble' ((pt_M.comp' PTime.fst').mul' PTime.snd')
  have hf : PTime fun x : Inp => ((List.range ((Inp.h x - 1) / 2)).map (· + 1)).filter
      fun c => decide (Inp.h x ≤ Inp.M x * c) :=
    (PTime.list_filter hc).comp' (PTime.id'.pair' hr)
  have hg : PTime fun y : Inp × ℕ => y.2 * Inp.M y.1 * Inp.B y.1 * Inp.Pr y.1 :=
    ((PTime.snd'.mul' (pt_M.comp' PTime.fst')).mul' (pt_B.comp' PTime.fst')).mul'
      (pt_Pr.comp' PTime.fst')
  exact PTime.map' hg hf

theorem pt_zL : PTime Inp.zL := by
  have hg : PTime fun y : Inp × ℕ =>
      Inp.M y.1 * Inp.B y.1 * Inp.h y.1 * (Inp.Pr y.1 / y.2) :=
    (((pt_M.comp' PTime.fst').mul' (pt_B.comp' PTime.fst')).mul' (pt_h.comp' PTime.fst')).mul'
      ((pt_Pr.comp' PTime.fst').div' PTime.snd')
  exact PTime.map' hg pt_Ps

theorem pt_yL : PTime Inp.yL := by
  have hr : PTime fun z : Inp × (ℕ × ℕ × ℕ) => (List.range (2 * Inp.C z.1)).map (· + 1) :=
    pt_range1 (n := fun z : Inp × (ℕ × ℕ × ℕ) => 2 * Inp.C z.1)
      ((PTime.const' 2).mul' (pt_C.comp' PTime.fst')) (pb_fst (β := ℕ × ℕ × ℕ) pb_2C)
  have hg : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ =>
      ((y.2 * y.1.2.2.2 * y.1.2.1) % (Inp.h y.1.1 * y.1.2.2.1)) * Inp.M y.1.1 * Inp.B y.1.1 *
        (Inp.Pr y.1.1 / y.1.2.2.1) := by
    have t1 : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ => y.1.2 := PTime.snd'.comp' PTime.fst'
    have c0 : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ => y.1.2.1 :=
      PTime.fst'.comp' t1
    have q0 : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ => y.1.2.2.1 :=
      PTime.fst'.comp' (PTime.snd'.comp' t1)
    have j0 : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ => y.1.2.2.2 :=
      PTime.snd'.comp' (PTime.snd'.comp' t1)
    have x1 : PTime fun y : (Inp × (ℕ × ℕ × ℕ)) × ℕ => y.1.1 :=
      PTime.fst'.comp' PTime.fst'
    exact ((((PTime.snd'.mul' j0).mul' c0).mod' ((pt_h.comp' x1).mul' q0)).mul'
      (pt_M.comp' x1)).mul' (pt_B.comp' x1) |>.mul' ((pt_Pr.comp' x1).div' q0)
  exact PTime.flatMap' (PTime.map' hg hr) pt_Ys

theorem ptime_famV : PTime Inp.famV :=
  (PTime.list_append.comp' (((PTime.list_append.comp' ((PTime.list_append.comp'
    (pt_clockL.pair' pt_refL)).pair' pt_zL))).pair' pt_yL)).of_eq fun x => rfl

/-- The output size of the list-level construction is polynomial in the size of the input. -/
theorem famV_psize : ∃ c : ℕ, ∀ x : Inp, psize (Inp.famV x) ≤ (psize x + c) ^ c :=
  ptime_famV.psize_le

end PT


/-! ## Correctness of the list-level construction -/

section Correct

open LonelyCx

lemma mem_clockL (x : Inp) (v : ℕ) :
    v ∈ Inp.clockL x ↔ ∃ i, i ≤ Inp.k x ∧ ∃ j, 1 ≤ j ∧ j ≤ Inp.N x ∧ ¬ Inp.M x ∣ j ∧
      v = 3 ^ i * j * Inp.L x := by
  simp only [Inp.clockL, LonelyCx.powList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨gp, ⟨i, hi, rfl⟩, j, ⟨⟨a, ha, rfl⟩, hd⟩, rfl⟩
    refine ⟨i, by omega, a + 1, by omega, by omega, ?_, rfl⟩
    intro hdv
    exact hd (Nat.mod_eq_zero_of_dvd hdv)
  · rintro ⟨i, hi, j, hj1, hj2, hd, rfl⟩
    refine ⟨3 ^ i, ⟨i, by omega, rfl⟩, j, ⟨⟨j - 1, by omega, by omega⟩, ?_⟩, rfl⟩
    intro h0
    exact hd (Nat.dvd_of_mod_eq_zero h0)

lemma mem_refL (x : Inp) (v : ℕ) :
    v ∈ Inp.refL x ↔ ∃ c, 1 ≤ c ∧ 2 * c < Inp.h x ∧ Inp.h x ≤ Inp.M x * c ∧
      v = c * Inp.M x * Inp.B x * Inp.Pr x := by
  simp only [Inp.refL, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨⟨a, ha, rfl⟩, hd⟩, rfl⟩
    exact ⟨a + 1, by omega, by omega, hd, rfl⟩
  · rintro ⟨c, hc1, hc2, hc3, rfl⟩
    exact ⟨c, ⟨⟨c - 1, by omega, by omega⟩, hc3⟩, rfl⟩

lemma mem_zL (x : Inp) (v : ℕ) :
    v ∈ Inp.zL x ↔ ∃ p ∈ Inp.Ps x, v = Inp.M x * Inp.B x * Inp.h x * (Inp.Pr x / p) := by
  simp only [Inp.zL, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

lemma mem_yL (x : Inp) (v : ℕ) :
    v ∈ Inp.yL x ↔ ∃ t ∈ Inp.Ys x, ∃ z, 1 ≤ z ∧ z ≤ 2 * Inp.C x ∧
      v = ((z * t.2.2 * t.1) % (Inp.h x * t.2.1)) * Inp.M x * Inp.B x * (Inp.Pr x / t.2.1) := by
  simp only [Inp.yL, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, z, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨t, ht, a + 1, by omega, by omega, rfl⟩
  · rintro ⟨t, ht, z, hz1, hz2, rfl⟩
    exact ⟨t, ht, z, ⟨z - 1, by omega, by omega⟩, rfl⟩

/-- **Z3 (correctness of the list-level construction).**  If `x` encodes the system `S`
(`g = 3`, `k = ⌈log_3 B⌉`, `Z = P`; `C, M, h, B` equal; the list of primes is a duplicate-free list of
`P`; the exclusions are the images `(cfun h r q, q, j)` of `Y`), then the speeds listed by `famV x`
are exactly `S.V`. -/
theorem famV_eq (S : GSys) (hg : S.g = 3) (hk : S.k = Nat.clog 3 S.B) (hZ : S.Z = S.P)
    (hNN : S.N = 2 * S.C * S.M) (x : Inp)
    (hC : Inp.C x = S.C) (hM : Inp.M x = S.M) (hh : Inp.h x = S.h) (hB : Inp.B x = S.B)
    (hPn : (Inp.Ps x).Nodup) (hPs : (Inp.Ps x).toFinset = S.P)
    (hYs : ∀ t, t ∈ Inp.Ys x ↔ ∃ y ∈ S.Y, t = (cfun S.h y.1 y.2.1, y.2.1, y.2.2)) (v : ℕ) :
    v ∈ Inp.famV x ↔ v ∈ S.V := by
  have hPr : Inp.Pr x = S.Pr := by
    unfold Inp.Pr GSys.Pr
    rw [← hPs, List.prod_toFinset _ hPn]
    simp
  have hkk : Inp.k x = S.k := by
    rw [hk, Inp.k, hB]
    exact nclog_eq 3 _ (by norm_num)
  have hN : Inp.N x = S.N := by rw [hNN, Inp.N, hC, hM]
  have eL : Inp.L x = S.L := by unfold Inp.L GSys.L; rw [hh, hPr]
  rw [Inp.famV, List.mem_append, List.mem_append, List.mem_append, mem_clockL, mem_refL, mem_zL,
    mem_yL, S.mem_V_iff, or_assoc, or_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · simp only [hkk, hN, hM, eL, hg]
  · simp only [hh, hM, hB, hPr]
  · simp only [hM, hB, hh, hPr, hZ, ← hPs, List.mem_toFinset]
  · constructor
    · rintro ⟨t, ht, z, hz1, hz2, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hYs t).1 ht
      refine ⟨y, hy, z, hz1, by rw [← hC]; exact hz2, ?_⟩
      show _ = ((z * y.2.2 * cfun S.h y.1 y.2.1) % (S.h * y.2.1)) * S.M * S.B * (S.Pr / y.2.1)
      rw [hh, hM, hB, hPr]
    · rintro ⟨y, hy, z, hz1, hz2, hv⟩
      refine ⟨(cfun S.h y.1 y.2.1, y.2.1, y.2.2), (hYs _).2 ⟨y, hy, rfl⟩, z, hz1, by rw [hC]; exact hz2, ?_⟩
      rw [hv]
      show ((z * y.2.2 * cfun S.h y.1 y.2.1) % (S.h * y.2.1)) * S.M * S.B * (S.Pr / y.2.1) = _
      rw [hh, hM, hB, hPr]

/-- The hypotheses of `famV_eq` hold for the system `toGk` of a formula (`g = 3`, `k = ⌈log_3 B'⌉`,
`Z = P`, `N = 2 C M`): the list `famV x` lists exactly its speeds. -/
theorem toGk_famV_eq {ν : ℕ} {D : CNFData ν} (A : LonelyNPGap2.CNFParams D) (J : Clause ν → ℕ)
    (hJ : ∀ Cl ∈ D.Φ, LonelyNPGap2.ClauseOff D A.C A.M A.h Cl (J Cl)) (x : Inp)
    (hC : Inp.C x = A.C) (hM : Inp.M x = A.M) (hh : Inp.h x = A.h) (hB : Inp.B x = Bp A.C)
    (hPn : (Inp.Ps x).Nodup) (hPs : (Inp.Ps x).toFinset = D.Z)
    (hYs : ∀ t, t ∈ Inp.Ys x ↔ ∃ y ∈ LonelyNPGap2.Yset D J, t = (cfun A.h y.1 y.2.1, y.2.1, y.2.2))
    (v : ℕ) : v ∈ Inp.famV x ↔ v ∈ (A.toGk J hJ).V :=
  famV_eq (A.toGk J hJ) rfl rfl rfl rfl x hC hM hh hB hPn hPs hYs v

end Correct

#print axioms ptime_famV
#print axioms famV_psize
#print axioms famV_eq
#print axioms toGk_famV_eq

end LonelyCxGap
