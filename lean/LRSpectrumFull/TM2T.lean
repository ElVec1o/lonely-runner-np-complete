/-
# The pc-indexed TM2 machine of a BSM program and its simulation (Stage III block 4)

STATUS: Stage III block 4; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

For a BSM program `P` the machine `tmOf P` has labels `Lam P = Option (Fin P.length × U)`: `lab P pc` is the
entry label of instruction `pc` (the sink `none` when `pc ≥ P.length`).  `roll`, `dup`, `drop` install the
data fragments of `TM2R` at the labels `(pc, u)`, exit `lab P (pc+1)`; the eight light instructions install
`lightStmt` (one step, `TM2S`); prim and out-of-range labels are the junk statement `halt`.
`sim_step`, `sim_reach`, `sim_runsW`: a prim-free run of weight `W` is simulated in at most `11 W (+1)` TM2 steps.
-/
import LRSpectrumFull.TM2S
import LRSpectrumFull.CxBSM6

namespace LonelyCx
namespace TM2T

open Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2S LonelyCx.BSM

/-- The (instruction-independent) label type of the data fragments. -/
abbrev U : Type := Unit ⊕ (RL ⊕ (RL ⊕ (Unit ⊕ (Unit ⊕ Unit))))

instance : DecidableEq U := by unfold U; infer_instance

instance : Fintype RL := Fintype.ofList [RL.init, RL.test, RL.read] (by intro x; cases x <;> simp)

example : U = (rollFrag 0).L := rfl
example : U = (dupkFrag 0).L := rfl
example : U = dropkFrag.L := rfl

def e0 : U := Sum.inl ()

abbrev Lam (P : List Instr) : Type := Option (Fin P.length × U)

def lab (P : List Instr) (pc : ℕ) : Lam P :=
  if h : pc < P.length then some (⟨pc, h⟩, e0) else none

theorem lab_lt {P : List Instr} {pc : ℕ} (h : pc < P.length) : lab P pc = some (⟨pc, h⟩, e0) := by
  simp [lab, h]

/-- Statement installed at the label `(pc, u)` when instruction `pc` is `i`. -/
def instrStmt (P : List Instr) (pc : Fin P.length) (i : Instr) (u : U) : St (Fin 5) (Lam P) :=
  match i with
  | .roll k => (rollFrag k).body (fun u => some (pc, u)) (lab P (pc.1 + 1)) u
  | .dup k => (dupkFrag k).body (fun u => some (pc, u)) (lab P (pc.1 + 1)) u
  | .drop => dropkFrag.body (fun u => some (pc, u)) (lab P (pc.1 + 1)) u
  | .add => .halt
  | .sub => .halt
  | .mul => .halt
  | .div => .halt
  | .sz => .halt
  | i => lightStmt (fun o => lab P ((pc.1 : ℤ) + o).toNat) i

def tmOf (P : List Instr) : Lam P → St (Fin 5) (Lam P)
  | none => .halt
  | some (pc, u) => match P[pc.1]? with
    | some i => instrStmt P pc i u
    | none => .halt

theorem tmOf_eq {P : List Instr} {pc : Fin P.length} {i : Instr} (u : U) (h : P[pc.1]? = some i) :
    tmOf P (some (pc, u)) = instrStmt P pc i u := by
  show (match P[pc.1]? with | some i => instrStmt P pc i u | none => .halt) = _
  rw [h]

theorem inst_roll {P : List Instr} {pc : Fin P.length} {k : ℕ} (h : P[pc.1]? = some (.roll k)) :
    Inst (tmOf P) (rollFrag k) (fun u => some (pc, u)) (lab P (pc.1 + 1)) :=
  fun u => by rw [tmOf_eq u h]; rfl

theorem inst_dup {P : List Instr} {pc : Fin P.length} {k : ℕ} (h : P[pc.1]? = some (.dup k)) :
    Inst (tmOf P) (dupkFrag k) (fun u => some (pc, u)) (lab P (pc.1 + 1)) :=
  fun u => by rw [tmOf_eq u h]; rfl

theorem inst_drop {P : List Instr} {pc : Fin P.length} (h : P[pc.1]? = some .drop) :
    Inst (tmOf P) dropkFrag (fun u => some (pc, u)) (lab P (pc.1 + 1)) :=
  fun u => by rw [tmOf_eq u h]; rfl

theorem tm_light {P : List Instr} {pc : Fin P.length} {i : Instr} (hl : light i)
    (h : P[pc.1]? = some i) :
    tmOf P (lab P pc.1) = lightStmt (fun o => lab P ((pc.1 : ℤ) + o).toNat) i := by
  rw [lab_lt pc.2, tmOf_eq e0 h]
  cases i <;> simp_all [light, instrStmt]

/-! ## One step -/

theorem eff_off_heavy {i : Instr} {S T : List D} {w : ℕ} {o : ℤ}
    (hi : (∃ k, i = .roll k) ∨ (∃ k, i = .dup k) ∨ i = .drop) (h : i.eff S = some (T, w, o)) : o = 1 := by
  rcases hi with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · cases hd : S.drop k <;> simp_all [Instr.eff]
  · cases hd : S.drop k <;> simp_all [Instr.eff]
  · cases S <;> simp_all [Instr.eff]

theorem sim_light {P : List Instr} {pc : Fin P.length} {i : Instr} (hl : light i)
    (h : P[pc.1]? = some i) {S T : List D} {w : ℕ} {o : ℤ} (heff : i.eff S = some (T, w, o))
    {pc' : ℕ} (hpc : pc' = ((pc.1 : ℤ) + o).toNat) (σ : Option Sym) :
    ∃ n ≤ 11 * w, StepsTo (tmOf P) n ⟨some (lab P pc.1), σ, cfgS (serL S)⟩
      ⟨some (lab P pc'), none, cfgS (serL T)⟩ := by
  have hw := light_w i hl S T w o heff
  refine ⟨1, by omega, ?_⟩
  rw [hpc]
  exact light_step (M := tmOf P) (tg := fun o => lab P ((pc.1 : ℤ) + o).toNat) σ i hl
    (tm_light hl h) S T w o heff

theorem sim_step {P : List Instr} (hP : ∀ i ∈ P, isPrim i = false) {pc pc' : ℕ} {S T : List D} {w : ℕ}
    (h : Step P pc S pc' T w) (σ : Option Sym) :
    ∃ n ≤ 11 * w, StepsTo (tmOf P) n ⟨some (lab P pc), σ, cfgS (serL S)⟩
      ⟨some (lab P pc'), none, cfgS (serL T)⟩ := by
  obtain ⟨i, o, hget, heff, hpc⟩ := h
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 hget).1
  have hprim := hP i (List.mem_of_getElem? hget)
  have hpc' : pc' = ((pc : ℤ) + o).toNat := by omega
  let pcF : Fin P.length := ⟨pc, hlt⟩
  have hget' : P[pcF.1]? = some i := hget
  have hlab : lab P pc = some (pcF, e0) := lab_lt hlt
  cases i with
  | roll k =>
    obtain ⟨n, hn, hr⟩ := roll_eff heff σ
    have ho := eff_off_heavy (Or.inl ⟨k, rfl⟩) heff
    refine ⟨n, hn, ?_⟩
    have := hr _ (tmOf P) _ _ (inst_roll hget')
    have e : lab P pc' = lab P (pc + 1) := by congr 1; omega
    rw [e, hlab]; exact this
  | dup k =>
    obtain ⟨n, hn, hr⟩ := dupk_eff heff σ
    have ho := eff_off_heavy (Or.inr (Or.inl ⟨k, rfl⟩)) heff
    refine ⟨n, hn, ?_⟩
    have := hr _ (tmOf P) _ _ (inst_dup hget')
    have e : lab P pc' = lab P (pc + 1) := by congr 1; omega
    rw [e, hlab]; exact this
  | drop =>
    obtain ⟨n, hn, hr⟩ := drop_eff heff σ
    have ho := eff_off_heavy (Or.inr (Or.inr rfl)) heff
    refine ⟨n, hn, ?_⟩
    have := hr _ (tmOf P) _ _ (inst_drop hget')
    have e : lab P pc' = lab P (pc + 1) := by congr 1; omega
    rw [e, hlab]; exact this
  | halt => simp [Instr.eff] at heff
  | add => simp [isPrim] at hprim
  | sub => simp [isPrim] at hprim
  | mul => simp [isPrim] at hprim
  | div => simp [isPrim] at hprim
  | sz => simp [isPrim] at hprim
  | _ => exact sim_light (by simp [light]) hget' heff hpc' σ

/-! ## Runs -/

theorem sim_reach {P : List Instr} (hP : ∀ i ∈ P, isPrim i = false) {pc pc2 : ℕ} {S S2 : List D}
    {W : ℕ} (h : BSM.Reach P pc S pc2 S2 W) (σ : Option Sym) :
    ∃ n ≤ 11 * W, ∃ σ', StepsTo (tmOf P) n ⟨some (lab P pc), σ, cfgS (serL S)⟩
      ⟨some (lab P pc2), σ', cfgS (serL S2)⟩ := by
  induction h generalizing σ with
  | refl pc S => exact ⟨0, by omega, σ, StepsTo.refl _ _⟩
  | step hs _ ih =>
    obtain ⟨n1, h1, e1⟩ := sim_step hP hs σ
    obtain ⟨n2, h2, σ', e2⟩ := ih none
    exact ⟨n1 + n2, by omega, σ', e1.trans e2⟩

theorem sim_runsW {P : List Instr} (hP : ∀ i ∈ P, isPrim i = false) {S T : List D} {W : ℕ}
    (h : RunsW P S T W) :
    ∃ n ≤ 11 * W + 1, StepsTo (tmOf P) n ⟨some (lab P 0), none, cfgS (serL S)⟩
      ⟨none, none, cfgS (serL T)⟩ := by
  obtain ⟨pc, hr, hget⟩ := h
  obtain ⟨n, hn, σ', e⟩ := sim_reach hP hr none
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 hget).1
  let pcF : Fin P.length := ⟨pc, hlt⟩
  have hM : tmOf P (lab P pc) = lightStmt (fun o => lab P ((pcF.1 : ℤ) + o).toNat) Instr.halt := by
    rw [lab_lt hlt, tmOf_eq e0 hget]; rfl
  exact ⟨n + 1, by omega, e.trans (halt_step (M := tmOf P) σ' hM _)⟩

/-! ## Sanity: label conventions on a tiny program -/

example : lab [Instr.zero, Instr.halt] 1 = some (⟨1, by decide⟩, e0) := by simp [lab]
example : lab [Instr.zero, Instr.halt] 2 = none := by simp [lab]
example : lab [Instr.zero, Instr.halt] (((0 : ℕ) : ℤ) + 1).toNat = lab [Instr.zero, Instr.halt] 1 := by
  simp

instance (P : List Instr) : Fintype (Lam P) := inferInstanceAs (Fintype (Option (Fin P.length × U)))
instance (P : List Instr) : DecidableEq (Lam P) :=
  inferInstanceAs (DecidableEq (Option (Fin P.length × U)))

end TM2T
end LonelyCx

open LonelyCx.TM2T in
#print axioms inst_roll
open LonelyCx.TM2T in
#print axioms sim_step
open LonelyCx.TM2T in
#print axioms sim_reach
open LonelyCx.TM2T in
#print axioms sim_runsW
