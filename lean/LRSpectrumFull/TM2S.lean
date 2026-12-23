/-
# TM2 routine library, part 4: the eight light BSM instructions (Stage III block 3)

STATUS: Stage III block 3; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Over the five stacks `Fin 5`, alphabet `Sym`, local state `Option Sym`.  `lightStmt tg i` is the statement a
pc-indexed machine installs at ONE label for the light instruction `i`; `tg : ℤ → Λ` sends a pc offset `o`
to the label of `pc + o` (offset `1` = next instruction).  Every light statement is ONE `TM2.step` and ends
with `load (fun _ => none)`, so the local state afterwards is exactly `none`.  `light_step` is the canonical
one-step lemma from `cfgS (serL S)` to `cfgS (serL T)` at label `tg o`, `(T, w, o) = Instr.eff i S`.
-/
import LRSpectrumFull.TM2R

namespace LonelyCx
namespace TM2S

open Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.BSM

/-! ## Encoding shape lemmas -/

theorem ser_n_zero : ser (.n 0) = [Sym.N] := by simp [ser]

theorem ser_bit_true (y : ℕ) : ser (.n (Nat.bit true y)) = Sym.b1 :: ser (.n y) := by
  have h : Nat.bit true y ≠ 0 := fun h0 => by simpa using (Nat.bit_eq_zero_iff.mp h0).2
  have e1 : Nat.bit true y % 2 = 1 := by rw [Nat.bit_mod_two]; rfl
  rw [ser_n_pos _ h, if_pos e1, Nat.bit_div_two]

theorem ser_bit_false_pos (y : ℕ) (hy : y ≠ 0) : ser (.n (Nat.bit false y)) = Sym.b0 :: ser (.n y) := by
  have h : Nat.bit false y ≠ 0 := fun h0 => hy (Nat.bit_eq_zero_iff.mp h0).1
  have e1 : ¬ Nat.bit false y % 2 = 1 := by rw [Nat.bit_mod_two]; simp
  rw [ser_n_pos _ h, if_neg e1, Nat.bit_div_two]

/-- Head symbol classification of a serialised value. -/
theorem ser_head_case (v : D) :
    (∃ a b, v = .p a b ∧ ∃ t, ser v = Sym.P :: t) ∨ (v = .n 0 ∧ ser v = [Sym.N]) ∨
    (∃ a, v = .n a ∧ a ≠ 0 ∧ a % 2 = 0 ∧ ∃ t, ser v = Sym.b0 :: t) ∨
    (∃ a, v = .n a ∧ a ≠ 0 ∧ a % 2 = 1 ∧ ∃ t, ser v = Sym.b1 :: t) := by
  cases v with
  | p a b => exact Or.inl ⟨a, b, rfl, ser a ++ ser b, by simp [ser]⟩
  | n a =>
    by_cases h0 : a = 0
    · subst h0; exact Or.inr (Or.inl ⟨rfl, ser_n_zero⟩)
    · by_cases h2 : a % 2 = 1
      · exact Or.inr (Or.inr (Or.inr ⟨a, rfl, h0, h2, ser (.n (a / 2)), by rw [ser_n_pos a h0, if_pos h2]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl, h0, by omega, ser (.n (a / 2)), by rw [ser_n_pos a h0, if_neg h2]⟩))

/-! ## The statements -/

section
variable {Λ : Type}

/-- Common exit: reset the local state, go to the label `tg o`. -/
def fin (tg : ℤ → Λ) (o : ℤ) : St (Fin 5) Λ := .load (fun _ => none) (.goto fun _ => tg o)

/-- The statement of a light instruction (heavy instructions get the junk statement `halt`). -/
def lightStmt (tg : ℤ → Λ) : Instr → St (Fin 5) Λ
  | .zero => .push 0 (fun _ => Sym.N) (fin tg 1)
  | .bit true => .push 0 (fun _ => Sym.b1) (fin tg 1)
  | .bit false => .peek 0 (fun _ h => h)
      (.branch (fun s => decide (s = some Sym.N)) (fin tg 1) (.push 0 (fun _ => Sym.b0) (fin tg 1)))
  | .unbit => .peek 0 (fun _ h => h)
      (.branch (fun s => decide (s = some Sym.N)) (fin tg 1) (.pop 0 (fun _ h => h) (fin tg 1)))
  | .pair => .push 0 (fun _ => Sym.P) (fin tg 1)
  | .unpair => .pop 0 (fun _ h => h) (fin tg 1)
  | .case lz l0 l1 lp => .peek 0 (fun _ h => h)
      (.branch (fun s => decide (s = some Sym.N)) (fin tg lz)
        (.branch (fun s => decide (s = some Sym.b0)) (fin tg l0)
          (.branch (fun s => decide (s = some Sym.b1)) (fin tg l1) (fin tg lp))))
  | .jmp l => fin tg l
  | .halt => .load (fun _ => none) .halt
  | _ => .halt

/-- The eight light instructions. -/
def light : Instr → Prop
  | .zero | .bit _ | .unbit | .pair | .unpair | .case .. | .jmp _ => True
  | _ => False

@[simp] theorem cfgS_zero (X : List Sym) : cfgS X 0 = X := by simp [cfgS]

theorem cfgS_push (a : Sym) (X : List Sym) :
    Function.update (cfgS X) 0 (a :: X) = cfgS (a :: X) := by
  funext k; by_cases h : k = 0
  · subst h; simp [cfgS]
  · simp [cfgS, h]

theorem cfgS_pop (a : Sym) (X : List Sym) :
    Function.update (cfgS (a :: X)) 0 X = cfgS X := by
  funext k; by_cases h : k = 0
  · subst h; simp [cfgS]
  · simp [cfgS, h]

variable {M : Λ → St (Fin 5) Λ} {tg : ℤ → Λ} {l : Λ} (σ : Option Sym)

theorem step_fin (o : ℤ) (X : List Sym) (σ' : Option Sym) :
    TM2.stepAux (fin tg o) σ' (cfgS X) = ⟨some (tg o), none, cfgS X⟩ := by
  simp [fin, TM2.stepAux]

theorem step_of {q : St (Fin 5) Λ} {c : TM2.Cfg (fun _ : Fin 5 => Sym) Λ (Option Sym)} (hM : M l = q)
    (X : List Sym) (h : TM2.stepAux q σ (cfgS X) = c) :
    TM2.step M ⟨some l, σ, cfgS X⟩ = some c := by
  simp [TM2.step, hM, h]

theorem light_step (i : Instr) (hl : light i) (hM : M l = lightStmt tg i) (S T : List D) (w : ℕ) (o : ℤ)
    (h : i.eff S = some (T, w, o)) :
    StepsTo M 1 ⟨some l, σ, cfgS (serL S)⟩ ⟨some (tg o), none, cfgS (serL T)⟩ := by
  apply StepsTo.one
  cases i with
  | zero =>
    simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    apply step_of σ hM
    simp [lightStmt, TM2.stepAux, cfgS_push, step_fin, ser_n_zero]
  | bit b =>
    cases S with
    | nil => simp [Instr.eff] at h
    | cons x r =>
      cases x with
      | p a b' => simp [Instr.eff] at h
      | n y =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        cases b with
        | true =>
          simp only [serL_cons, ser_bit_true, lightStmt]
          simp [TM2.stepAux, cfgS_push, step_fin]
        | false =>
          by_cases hy : y = 0
          · subst hy
            simp [lightStmt, TM2.stepAux, ser_n_zero, step_fin]
          · simp only [serL_cons, ser_bit_false_pos y hy, lightStmt]
            rcases ser_head_case (.n y) with ⟨a, b, hab, _⟩ | ⟨h0, _⟩ | ⟨a, ha, _, _, c, hc⟩ | ⟨a, ha, _, _, c, hc⟩
            · cases hab
            · cases h0; exact absurd rfl hy
            · simp only [D.n.injEq] at ha; subst ha
              simp [TM2.stepAux, hc, cfgS_push, step_fin]
            · simp only [D.n.injEq] at ha; subst ha
              simp [TM2.stepAux, hc, cfgS_push, step_fin]
  | unbit =>
    cases S with
    | nil => simp [Instr.eff] at h
    | cons x r =>
      cases x with
      | p a b' => simp [Instr.eff] at h
      | n y =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        by_cases hy : y = 0
        · subst hy
          simp [lightStmt, TM2.stepAux, ser_n_zero, step_fin]
        · have hs := ser_n_pos y hy
          simp only [serL_cons, lightStmt]
          rw [hs]
          by_cases h2 : y % 2 = 1
          · simp [h2, TM2.stepAux, cfgS_pop, step_fin]
          · simp [h2, TM2.stepAux, cfgS_pop, step_fin]
  | pair =>
    cases S with
    | nil => simp [Instr.eff] at h
    | cons a S' =>
      cases S' with
      | nil => simp [Instr.eff] at h
      | cons b r =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        simp [lightStmt, TM2.stepAux, ser, cfgS_push, step_fin, List.append_assoc]
  | unpair =>
    cases S with
    | nil => simp [Instr.eff] at h
    | cons x r =>
      cases x with
      | n y => simp [Instr.eff] at h
      | p a b =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        simp [lightStmt, TM2.stepAux, ser, cfgS_pop, step_fin, List.append_assoc]
  | case lz l0 l1 lp =>
    cases S with
    | nil => simp [Instr.eff] at h
    | cons x r =>
      cases x with
      | p a b =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        simp [lightStmt, TM2.stepAux, ser, step_fin]
      | n y =>
        simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        apply step_of σ hM
        by_cases hy : y = 0
        · subst hy
          simp [lightStmt, TM2.stepAux, ser_n_zero, step_fin]
        · have hs := ser_n_pos y hy
          simp only [serL_cons, lightStmt]
          rw [hs]
          by_cases h2 : y % 2 = 1
          · simp [h2, hy, TM2.stepAux, step_fin]
          · have h3 : y % 2 = 0 := by omega
            simp [h3, hy, TM2.stepAux, step_fin]
  | jmp l' =>
    simp only [Instr.eff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    apply step_of σ hM
    simp [lightStmt, step_fin]
  | halt => exact absurd hl id
  | dup k => exact absurd hl id
  | roll k => exact absurd hl id
  | drop => exact absurd hl id
  | add => exact absurd hl id
  | sub => exact absurd hl id
  | mul => exact absurd hl id
  | div => exact absurd hl id
  | sz => exact absurd hl id

/-- Light instructions have weight 1, so the one TM2 step is `<= 11 *` the weight. -/
theorem light_w (i : Instr) (hl : light i) (S T : List D) (w : ℕ) (o : ℤ)
    (h : i.eff S = some (T, w, o)) : w = 1 := by
  cases i <;> first | exact absurd hl id | skip
  all_goals
    rcases S with _ | ⟨x, S'⟩ <;> (try rcases x with _ | _) <;> (try rcases S' with _ | ⟨y, r⟩) <;>
      simp [Instr.eff] at h <;> (try omega)

theorem halt_step (hM : M l = lightStmt tg Instr.halt) (X : List Sym) :
    StepsTo M 1 ⟨some l, σ, cfgS X⟩ ⟨none, none, cfgS X⟩ := by
  apply StepsTo.one
  apply step_of σ hM
  simp [lightStmt, TM2.stepAux]

end
end TM2S
end LonelyCx

#print axioms LonelyCx.TM2S.light_step
#print axioms LonelyCx.TM2S.light_w
#print axioms LonelyCx.TM2S.halt_step
#print axioms LonelyCx.TM2S.ser_head_case
#print axioms LonelyCx.TM2S.ser_bit_true
#print axioms LonelyCx.TM2S.ser_bit_false_pos
