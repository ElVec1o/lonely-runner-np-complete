/-
# The tight NP class `InNPD`: witnesses are binary trees (Stage III, repair of defect D1)

STATUS: tight NP class: witnesses are binary trees; Mathlib's `TM2ComputableInPolyTime` taken as polynomial
time.  Karp reductions: `KarpSS`, `KarpX1`, `KarpCSP`; the chain from NP to LONELY is formalised relative to `NPtm`
(`CLDefs`) in `NPComplete.lean` (`lonely_np_complete`).  NOTE: `InNPD.tm2` uses `PTime.tm2` (TM2U) and does NOT record
that the work-stack alphabets are finite; the machine form of NP is stated for `NPtm` (`lonely_np_complete_tm`), not
for `InNPD.tm2`.

The generic `InNP` of `CxNP` allows an arbitrary witness type with an arbitrary injective encoding, so the set
of valid witness codes need not be decidable and `InNP.tm2` does not express NP.  Here the witness type is
all of `D`, every tree is a legal witness, and the verifier `R : α × D → Bool` is polynomial time.

Main statements.
* `InNPD`, `InNPD.toInNP`, `InNPD.tm2`, `InNPD.of_red`.
* `lonely_inNPD : InNPD LONELY` with verifier reading the witness `d` as the pair `(d.fst.toNat, d.snd.toNat)`.
-/
import LRSpectrumFull.TM2U
import LRSpectrumFull.CxNP
import LRSpectrumFull.TM2V

namespace LonelyCx

open Turing LonelyNP LonelyCx.TM2P

/-- Identity encoding of the witness universe. -/
instance encD : Enc D := ⟨fun d => d, fun _ _ h => h⟩

theorem psize_D (d : D) : psize d = d.size := rfl

/-- Tight NP: witnesses are arbitrary binary trees of polynomial size, the verifier is polynomial time. -/
def InNPD {α : Type} [Enc α] (L : Set α) : Prop :=
  ∃ R : α × D → Bool, PTime R ∧
    ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : D, w.size ≤ (psize a + c) ^ c ∧ R (a, w) = true

theorem InNPD.toInNP {α : Type} [Enc α] {L : Set α} (h : InNPD L) : InNP L := by
  obtain ⟨R, hR, c, hc⟩ := h
  exact ⟨D, encD, R, hR, c, hc⟩

theorem InNPD.tm2 {α : Type} [Enc α] {L : Set α} (h : InNPD L) :
    ∃ R : α × D → Bool,
      Nonempty (TM2ComputableInPolyTime (fun p => ser (enc p)) (fun b => ser (enc b)) R) ∧
      ∃ c : ℕ, ∀ a, a ∈ L ↔ ∃ w : D, w.size ≤ (psize a + c) ^ c ∧ R (a, w) = true := by
  obtain ⟨R, hR, c, hc⟩ := h
  exact ⟨R, PTime.tm2 hR, c, hc⟩

theorem PTime.psizeW {α : Type} [Enc α] : PTime (fun a : α => psize a) :=
  ⟨fun d => D.n d.size, PT.sz, fun _ => rfl⟩

theorem PTime.sizeD {α : Type} [Enc α] : PTime (fun x : α × D => x.2.size) :=
  ⟨fun d => D.n d.snd.size, PT.comp PT.sz PT.snd, fun _ => rfl⟩

theorem PTime.npow {α : Type} [Enc α] {g : α → ℕ} (hg : PTime g) (c : ℕ) :
    PTime (fun a => g a ^ c) := by
  induction c with
  | zero => exact (PTime.const' 1).of_eq fun a => by simp
  | succ k ih => exact (ih.mul' hg).of_eq fun a => by simp [pow_succ]

/-- Closure under `PolyRed`.  The new verifier also checks the witness bound of `B`. -/
theorem InNPD.of_red {α β : Type} [Enc α] [Enc β] {A : Set α} {B : Set β}
    (hr : PolyRed A B) (h : InNPD B) : InNPD A := by
  obtain ⟨f, hf, hfe⟩ := hr
  obtain ⟨R, hR, c, hc⟩ := h
  have hb : PolyBdd psize fun a => (psize (f a) + c) ^ c :=
    PolyBdd.comp (sz' := fun n : ℕ => n) (F := fun n : ℕ => (n + c) ^ c) (G := fun a => psize (f a))
      ⟨c, fun n => le_refl _⟩ hf.psize_le
  obtain ⟨c', hc'⟩ := hb
  have hfx : PTime fun x : α × D => f x.1 := hf.comp' PTime.fst'
  have hbound : PTime fun x : α × D => (psize (f x.1) + c) ^ c :=
    PTime.npow (PTime.psizeW.comp' hfx |>.add' (PTime.const' c)) c
  refine ⟨fun x => R (f x.1, x.2) && decide (x.2.size ≤ (psize (f x.1) + c) ^ c),
    (hR.comp' (hfx.pair' PTime.snd')).and' (PTime.sizeD.ble' hbound), c', fun a => ?_⟩
  rw [hfe a, hc (f a)]
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw.trans (hc' a), by simp [hv, hw]⟩
  · rintro ⟨w, _, hv⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨w, hv.2, hv.1⟩

/-- Decoding a witness tree into a pair of naturals. -/
def decPair (d : D) : ℕ × ℕ := (d.fst.toNat, d.snd.toNat)

theorem decPair_enc (w : ℕ × ℕ) : decPair (enc w) = w := rfl

theorem PTime.decPair : PTime decPair := by
  have hn : PT fun x : D => D.n (x.toNat + 0) :=
    PT.comp PT.add (PT.pair PT.id (PT.const (D.n 0)))
  refine ⟨fun d => D.p (D.n (d.fst.toNat + 0)) (D.n (d.snd.toNat + 0)), ?_, fun d => rfl⟩
  exact PT.pair (PT.comp hn PT.fst) (PT.comp hn PT.snd)

/-- Verifier of `LONELY` on tree witnesses. -/
def checkLonelyD (x : LInst × D) : Bool := checkLonely (x.1, decPair x.2)

theorem PTime.checkLonelyD : PTime checkLonelyD :=
  PTime.checkLonely.comp' (PTime.fst'.pair' (PTime.decPair.comp' PTime.snd'))

/-- **LONELY is in tight NP.**  Witness bound `c = 3`. -/
theorem lonely_inNPD : InNPD LONELY := by
  refine ⟨checkLonelyD, PTime.checkLonelyD, 3, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hc⟩ := checkLonely_complete x hx
    refine ⟨enc w, ?_, by simpa [checkLonelyD, decPair_enc] using hc⟩
    have h1 : (enc w).size = psize w := rfl
    have : (psize x + 3) ^ 3 = psize x ^ 3 + 9 * psize x ^ 2 + 27 * psize x + 27 := by ring
    show psize w ≤ _
    omega
  · rintro ⟨w, _, hc⟩
    exact checkLonely_sound x _ hc

end LonelyCx

#print axioms LonelyCx.InNPD.tm2
#print axioms LonelyCx.lonely_inNPD
#print axioms LonelyCx.InNPD.of_red
