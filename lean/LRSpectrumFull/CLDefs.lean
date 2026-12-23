/-
# Karp track K2: definitions of `NPtm` and `SerPT` (stage 0), and finite-alphabet packaging of `PT.tm2` / `PTime.tm2`; part of the proof of `lonely_np_complete` (NPComplete.lean)

`NPtm L`: NP for Mathlib's multi-stack machines: a Boolean verifier on pairs `(a, w)`, `w : ℕ` a witness of
at most `(psize a + c)^c` bits, computed by a `TM2ComputableInPolyTime` machine all of whose stack
alphabets are finite.  `SerPT α`: the serialisation `ser (enc a)` is produced by a `PT` function (needed to
write the input into the first stack constraints of the tableau).  The statement contract of the whole K2 track is kept with the development notes.
-/
import LRSpectrumFull.KarpCSP
import LRSpectrumFull.TM2W

namespace LonelyCx

open Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

/-! ## 1. Finite-alphabet packaging -/

/-- `PT.tm2` with the finiteness of every stack alphabet kept (the machine is `bsmTM`, `Γ k = Sym`). -/
theorem PT.tm2_fin {F : D → D} (hF : PT F) :
    ∃ T : TM2ComputableInPolyTime ser ser F, ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨e, rfl⟩ := hF.exists_code
  obtain ⟨c, hc⟩ := compile_spec_noprim e
  have key : ∀ x : D, ∃ n ≤ 11 * (x.size + c) ^ c + 1, StepsTo (tmOf (compile''' e)) n
      ⟨some (lab (compile''' e) 0), none, cfgS (serL [x])⟩
      ⟨none, none, cfgS (serL [e.eval x])⟩ := by
    intro x
    obtain ⟨w, hw, hr⟩ := hc x []
    obtain ⟨n, hn, hs⟩ := sim_runsW (compile'''_no_prim e) hr
    exact ⟨n, by omega, hs⟩
  choose n hn hs using key
  exact ⟨ofSteps (compile''' e) c n hn hs, fun k => inferInstanceAs (Finite Sym)⟩

theorem PTime.tm2_fin {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PTime f) :
    ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
      ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨T, hT⟩ := PT.tm2_fin hF
  exact ⟨{ tm := T.tm, inputAlphabet := T.inputAlphabet, outputAlphabet := T.outputAlphabet
           time := T.time
           outputsFun := fun a => by
             have := T.outputsFun (enc a)
             rw [hFe a] at this
             exact this }, hT⟩

/-! ## 2. The class NPtm -/

/-- **NP for Mathlib multi-stack machines.**  Verifier `R` on `(a, w)`, `w : ℕ` read as a binary numeral
(`ser (enc (a, w)) = P :: ser (enc a) ++ bits w ++ [N]`), computed in polynomial time by a machine `T` with
finite alphabets on EVERY stack; witnesses are all numbers of at most `(psize a + c)^c` bits. -/
def NPtm {α : Type} [Enc α] (L : Set α) : Prop :=
  ∃ (R : α × ℕ → Bool)
    (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R),
    (∀ k, Finite (T.tm.Γ k)) ∧
    ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : ℕ, Nat.size w ≤ (psize a + c) ^ c ∧ R (a, w) = true

/-- `Nat.size w ≤ B` is exactly `w < 2^B`: the witnesses are all binary strings (numerals) of length `≤ B`. -/
theorem size_le_iff_lt (w B : ℕ) : Nat.size w ≤ B ↔ w < 2 ^ B := Nat.size_le

/-- Introduction: a `PTime` verifier with a polynomial witness-length bound gives `NPtm`. -/
theorem NPtm.of_ptime {α : Type} [Enc α] {L : Set α} {R : α × ℕ → Bool} (hR : PTime R) (c : ℕ)
    (h : ∀ a, a ∈ L ↔ ∃ w : ℕ, Nat.size w ≤ (psize a + c) ^ c ∧ R (a, w) = true) : NPtm L := by
  obtain ⟨T, hT⟩ := PTime.tm2_fin hR
  exact ⟨R, T, hT, c, h⟩

/-- Unpacking for the tableau: machine, finiteness, bound. -/
theorem NPtm.exists_machine {α : Type} [Enc α] {L : Set α} (h : NPtm L) :
    ∃ (R : α × ℕ → Bool)
      (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R),
      (∀ k, Finite (T.tm.Γ k)) ∧
      ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : ℕ, w < 2 ^ ((psize a + c) ^ c) ∧ R (a, w) = true := by
  obtain ⟨R, T, hT, c, hc⟩ := h
  exact ⟨R, T, hT, c, fun a => by simp only [hc a, size_le_iff_lt]⟩

theorem NPtm.empty {α : Type} [Enc α] : NPtm (∅ : Set α) :=
  NPtm.of_ptime (R := fun _ => false) (PTime.const' false) 0 fun a => by simp

theorem NPtm.univ {α : Type} [Enc α] : NPtm (Set.univ : Set α) :=
  NPtm.of_ptime (R := fun _ => true) (PTime.const' true) 0 fun a => by
    simp only [Set.mem_univ, true_iff]; exact ⟨0, by simp⟩

/-- Every `PTime` decision problem (witness-free) is in `NPtm`: the verifier ignores `w`. -/
theorem NPtm.of_ptime_decider {α : Type} [Enc α] {L : Set α} {f : α → Bool} (hf : PTime f)
    (h : ∀ a, a ∈ L ↔ f a = true) : NPtm L :=
  NPtm.of_ptime (R := fun x => f x.1) (hf.comp' PTime.fst') 0 fun a => by
    rw [h a]; exact ⟨fun ha => ⟨0, by simp, ha⟩, fun ⟨_, _, ha⟩ => ha⟩

/-! ## 3. The class SerPT -/

/-- Symbol codes (injective). -/
def symCode : Sym → ℕ
  | .P => 0 | .N => 1 | .b0 => 2 | .b1 => 3

/-- The symbols of `ser (enc a)` as naturals. -/
def serCodes {α : Type} [Enc α] (a : α) : List ℕ := (ser (enc a)).map symCode

/-- The instance can be serialised by a `PT` function. -/
class SerPT (α : Type) [Enc α] : Prop where
  ser_pt : PTime (serCodes (α := α))

theorem symCode_injective : Function.Injective symCode := by
  intro a b h; cases a <;> cases b <;> simp_all [symCode]

namespace SerPT

instance : SerPT Unit := ⟨(PTime.const' [1]).of_eq fun _ => rfl⟩

instance : SerPT Bool :=
  ⟨(PTime.ite' (c := fun b : Bool => b) PTime.id' (PTime.const' [3, 1]) (PTime.const' [1])).of_eq
    fun b => by cases b <;> simp [serCodes, ser, bitSym, symCode]⟩

theorem bits_eq (n : ℕ) :
    n.bits = (List.range (Nat.size n)).map (fun i => decide ((n / 2 ^ i) % 2 = 1)) := by
  apply List.ext_getElem
  · simp [Nat.size_eq_bits_len]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth]
    exact (List.getD_eq_getElem _ _ h1).symm

theorem serCodes_nat (n : ℕ) : serCodes n =
    (List.range (Nat.size n)).map (fun i => if (n / 2 ^ i) % 2 = 1 then 3 else 2) ++ [1] := by
  have : serCodes n = (n.bits.map fun b => if b then 3 else 2) ++ [1] := by
    simp [serCodes, ser, symCode, List.map_map, bitSym]
  rw [this, bits_eq, List.map_map]
  congr 1
  apply List.map_congr_left; intro i _
  by_cases h : (n / 2 ^ i) % 2 = 1 <;> simp [h]

theorem ptime_bitcode : PTime (fun x : ℕ × ℕ =>
    if (x.1 / 2 ^ (x.2 - (x.2 - Nat.size x.1))) % 2 = 1 then 3 else 2) := by
  have hk : PTime (fun x : ℕ × ℕ => x.2 - (x.2 - Nat.size x.1)) :=
    PTime.snd'.sub' (PTime.snd'.sub' (PTime.nat_size.comp' PTime.fst'))
  have hb : PolyBdd psize (fun x : ℕ × ℕ => x.2 - (x.2 - Nat.size x.1)) :=
    ⟨1, fun x => by simp only [psize, enc_prod, enc_nat, D.size, pow_one]; omega⟩
  have hp := PTime.nat_pow_bdd (b := fun _ : ℕ × ℕ => 2) (PTime.const' 2) hk hb
  have hc : PTime (fun x : ℕ × ℕ => decide ((x.1 / 2 ^ (x.2 - (x.2 - Nat.size x.1))) % 2 = 1)) :=
    ((PTime.nat_div.comp' (PTime.fst'.pair' hp)).mod' (PTime.const' 2)).beq' (PTime.const' 1)
  exact (PTime.ite' hc (PTime.const' 3) (PTime.const' 2)).of_eq fun x => by simp

instance : SerPT ℕ :=
  ⟨(PTime.list_append.comp' (((PTime.list_map ptime_bitcode).comp'
      (PTime.id'.pair' (PTime.list_range PTime.nat_size
        ⟨1, fun n => by simp only [psize, enc_nat, D.size, pow_one]; omega⟩))).pair' (PTime.const' [1]))).of_eq
    fun n => by
      rw [serCodes_nat]
      congr 1
      apply List.map_congr_left; intro i hi
      have : i < Nat.size n := List.mem_range.1 hi
      have : i - (i - Nat.size n) = i := by omega
      simp [this]⟩

instance {α β : Type} [Enc α] [Enc β] [hα : SerPT α] [hβ : SerPT β] : SerPT (α × β) :=
  ⟨(PTime.cons'.comp' ((PTime.const' (0 : ℕ)).pair'
      (PTime.list_append.comp' ((hα.ser_pt.comp' PTime.fst').pair' (hβ.ser_pt.comp' PTime.snd'))))).of_eq
    fun x => by simp [serCodes, ser, symCode]⟩

theorem serCodes_list {α : Type} [Enc α] (l : List α) :
    serCodes l = (l.flatMap fun a => 0 :: serCodes a) ++ [1] := by
  induction l with
  | nil => simp [serCodes, ser, Enc.enc, encList, symCode]
  | cons a l ih =>
    have : serCodes (a :: l) = 0 :: (serCodes a ++ serCodes l) := by
      simp [serCodes, ser, symCode, Enc.enc, encList]
    rw [this, ih]; simp

instance {α : Type} [Enc α] [hα : SerPT α] : SerPT (List α) :=
  ⟨(PTime.list_append.comp' (((PTime.list_flatMap
      (f := fun x : Unit × α => 0 :: serCodes x.2)
      (PTime.cons'.comp' ((PTime.const' (0 : ℕ)).pair' (hα.ser_pt.comp' PTime.snd')))).comp'
      ((PTime.const' ()).pair' PTime.id')).pair' (PTime.const' [1]))).of_eq
    fun l => by simp [serCodes_list]⟩

end SerPT

end LonelyCx

#print axioms LonelyCx.NPtm.of_ptime
#print axioms LonelyCx.NPtm.empty
#print axioms LonelyCx.SerPT.serCodes_list
