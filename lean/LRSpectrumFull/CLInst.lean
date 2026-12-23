/-
# Karp track K2: the tableau instance `tabInst` of a verifier machine as a table-constraint instance, with the soundness and completeness contracts `ClSoundStmt` and `ClCompleteStmt` (proved in CLSound2 and CLComplete2); part of the proof of `lonely_np_complete` (NPComplete.lean)

`tabInst C ac B m : TInst` is the Cook-Levin tableau of a machine `A : TM2ComputableAux Sym Sym` run for `m` steps on the
input stack `P :: ac ++ (witness region of B+1 cells: bits* N blank*)`, as a table-constraint instance (`KarpCSP.TInst`).
All finite codes (stacks, views, cell values) live in the data structure `Codes A` (lists and injections into `ℕ`), so the
generator is a plain composition of `map`/`flatMap`/`range`/`filter` over `m`, `H` and constant tables; `Codes.ofFinite`
supplies a (noncomputable) instance from `Finite.equivFin`, and the test at the end uses a computable one.
Constraint families F1-F10 and the membership contract: `programme/private/competitor_sweeps/LEAN_K6/PROGRESS.md`.
-/
import LRSpectrumFull.CLStep
import LRSpectrumFull.CLDefs
import LRSpectrumFull.KarpCSP

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LonelyCx

open Turing Turing.TM2 LonelyCx.TM2P

/-! ## 1. Variable numbering (tag mod 3, injective by `Nat.pair`) -/

def cvar (t kk i : ℕ) : ℕ := 3 * Nat.pair t (Nat.pair kk i)
def uvar (t : ℕ) : ℕ := 3 * t + 1
def zvar : ℕ := 2
/-- Cell reference: cells at index `≥ H` are the single blank variable `zvar`. -/
def cref (H t kk j : ℕ) : ℕ := if j < H then cvar t kk j else zvar

theorem cvar_inj {t kk i t' kk' i' : ℕ} (h : cvar t kk i = cvar t' kk' i') : t = t' ∧ kk = kk' ∧ i = i' := by
  unfold cvar at h
  have h2 : Nat.pair t (Nat.pair kk i) = Nat.pair t' (Nat.pair kk' i') := by omega
  rw [Nat.pair_eq_pair] at h2
  obtain ⟨rfl, h3⟩ := h2
  rw [Nat.pair_eq_pair] at h3
  exact ⟨rfl, h3⟩

theorem uvar_inj {t t' : ℕ} (h : uvar t = uvar t') : t = t' := by unfold uvar at h; omega
theorem cvar_ne_uvar (t kk i t' : ℕ) : cvar t kk i ≠ uvar t' := by unfold cvar uvar; omega
theorem cvar_ne_zvar (t kk i : ℕ) : cvar t kk i ≠ zvar := by unfold cvar zvar; omega
theorem uvar_ne_zvar (t : ℕ) : uvar t ≠ zvar := by unfold uvar zvar; omega

/-- All lists of length `n` over the finite list `l`. -/
def listsOfLen {α : Type} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => l.flatMap fun a => (listsOfLen l n).map (a :: ·)

theorem mem_listsOfLen {α : Type} (l : List α) (n : ℕ) (xs : List α) :
    xs ∈ listsOfLen l n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ l := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [listsOfLen]
  | succ n ih =>
    cases xs with
    | nil => simp [listsOfLen]
    | cons x xs =>
      simp only [listsOfLen, List.mem_flatMap, List.mem_map, ih, List.cons.injEq, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a, ha, ys, ⟨hl, hy⟩, rfl, rfl⟩; exact ⟨by omega, ha, hy⟩
      · rintro ⟨hl, hx, hy⟩; exact ⟨x, hx, xs, ⟨by omega, hy⟩, rfl, rfl⟩

/-! ## 2. The step table: window of `2d+1` old cells starting at `i' - d` -/

section Generic
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- New cell `j` computed from a view and the window `xs` of old cells starting at `j - d`. -/
def stepVal (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) (j : ℕ) (xs : List (Option (Γ k))) :
    Option (Γ k) :=
  cellNew M u k j (xs.getD (oldIdx M u k j - (j - d)) none)

theorem oldIdx_mem_window (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) (i' : ℕ)
    (hn : nlen M u k ≤ 2 * d) : i' - d ≤ oldIdx M u k i' ∧ oldIdx M u k i' ≤ i' - d + 2 * d := by
  unfold oldIdx; omega

/-- The window entry selected by `stepVal` at the clamped index `min i' (2d)` is the true new cell. -/
theorem stepVal_window (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (S : ∀ k, List (Γ k)) (k : K)
    (i' : ℕ) (hn : nlen M u k ≤ 2 * d) :
    stepVal M u k (min i' (2 * d)) ((List.range (2 * d + 1)).map fun q => cell S k (i' - d + q)) =
      cellNew M u k i' (cell S k (oldIdx M u k i')) := by
  by_cases hlt : i' < nlen M u k
  · have h1 : min i' (2 * d) = i' := by omega
    simp only [stepVal, cellNew, h1, if_pos hlt]
  · have h1 : ¬ min i' (2 * d) < nlen M u k := by omega
    have e1 : oldIdx M u k (min i' (2 * d)) - (min i' (2 * d) - d) = oldIdx M u k i' - (i' - d) := by
      unfold oldIdx; omega
    have hw := oldIdx_mem_window M u k i' hn
    have hr : oldIdx M u k i' - (i' - d) < 2 * d + 1 := by omega
    have e2 : i' - d + (oldIdx M u k i' - (i' - d)) = oldIdx M u k i' := by omega
    simp only [stepVal, cellNew, h1, hlt, if_false, e1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    simp [e2]

end Generic

/-! ## 3. Codes and the generator -/

section Gen
variable (A : TM2ComputableAux Sym Sym)

instance instFintypeΛ (A : TM2ComputableAux Sym Sym) : Fintype A.tm.Λ := A.tm.ΛFin
instance instFintypeK (A : TM2ComputableAux Sym Sym) : Fintype A.tm.K := A.tm.kFin
instance instFintypeσ (A : TM2ComputableAux Sym Sym) : Fintype A.tm.σ := A.tm.σFin

/-- Window depth of the machine. -/
abbrev dA : ℕ := depthOf A.tm.m
/-- The local views of the machine. -/
abbrev V : Type := View A.tm.Γ A.tm.Λ A.tm.σ (dA A)

/-- Finite codes (data only): stack list and numbering, view list and numbering, cell-value lists and numbering.
`Codes.Good` says what makes them a coding; `ccode k none = 0` is the blank. -/
structure Codes where
  ks : List A.tm.K
  kidx : A.tm.K → ℕ
  views : List (V A)
  ucode : V A → ℕ
  opts : ∀ k, List (Option (A.tm.Γ k))
  ccode : ∀ k, Option (A.tm.Γ k) → ℕ

structure Codes.Good {A : TM2ComputableAux Sym Sym} (C : Codes A) : Prop where
  ks_all : ∀ k, k ∈ C.ks
  kidx_inj : Function.Injective C.kidx
  views_all : ∀ u, u ∈ C.views
  ucode_inj : Function.Injective C.ucode
  opts_all : ∀ k x, x ∈ C.opts k
  ccode_inj : ∀ k, Function.Injective (C.ccode k)
  ccode_none : ∀ k, C.ccode k none = 0

variable {A}
variable [DecidableEq A.tm.Λ] [DecidableEq A.tm.σ]

/-- Codes of the input symbols `P, N, b0, b1` (in the order of `symCode`) as cells of stack `k₀`. -/
def Codes.inCodes (C : Codes A) : List ℕ :=
  [Sym.P, Sym.N, Sym.b0, Sym.b1].map fun s => C.ccode A.tm.k₀ (some (A.inputAlphabet.symm s))
def Codes.inC (C : Codes A) (n : ℕ) : ℕ := C.inCodes.getD n 0
/-- Code of an output symbol as a cell of stack `k₁`. -/
def Codes.outC (C : Codes A) (s : Sym) : ℕ := C.ccode A.tm.k₁ (some (A.outputAlphabet.symm s))

theorem Codes.inC_symCode (C : Codes A) (s : Sym) :
    C.inC (symCode s) = C.ccode A.tm.k₀ (some (A.inputAlphabet.symm s)) := by
  cases s <;> rfl

def Codes.pairTab (C : Codes A) : List (List ℕ) :=
  [[C.inC 2, C.inC 2], [C.inC 2, C.inC 3], [C.inC 3, C.inC 2], [C.inC 3, C.inC 3], [C.inC 3, C.inC 1],
    [C.inC 1, 0], [0, 0]]

def Codes.viewTab (C : Codes A) (k : A.tm.K) (i : ℕ) : List (List ℕ) :=
  C.views.map fun u => [C.ucode u, C.ccode k ((u.win k).1[i]?)]

def Codes.ctlTab (C : Codes A) : List (List ℕ) :=
  C.views.flatMap fun u =>
    (C.views.filter fun u' => decide (u'.l = (localStep A.tm.m u).l ∧ u'.var = (localStep A.tm.m u).var)).map
      fun u' => [C.ucode u, C.ucode u']

def Codes.stepTab (C : Codes A) (k : A.tm.K) (j : ℕ) : List (List ℕ) :=
  C.views.flatMap fun u => (listsOfLen (C.opts k) (2 * dA A + 1)).map fun xs =>
    C.ucode u :: (xs.map (C.ccode k) ++ [C.ccode k (stepVal A.tm.m u k j xs)])

/-- F1: the blank variable. -/
def Codes.famZ (_ : Codes A) : TInst := [([zvar], [[0]])]
/-- F2: initial label `main` and state `initialState`. -/
def Codes.famInitView (C : Codes A) : TInst :=
  [([uvar 0], (C.views.filter fun u => decide (u.l = some A.tm.main ∧ u.var = A.tm.initialState)).map
    fun u => [C.ucode u])]
/-- F3: `P :: ac` on the input stack at time 0. -/
def Codes.famInput (C : Codes A) (ac : List ℕ) : TInst :=
  ([cvar 0 (C.kidx A.tm.k₀) 0], [[C.inC 0]]) ::
    (List.range ac.length).map fun i => ([cvar 0 (C.kidx A.tm.k₀) (i + 1)], [[C.inC (ac.getD i 0)]])
/-- F4: the witness region `bits* N blank*` of `B + 1` cells after the instance block of length `s`. -/
def Codes.famWit (C : Codes A) (s B : ℕ) : TInst :=
  ([cvar 0 (C.kidx A.tm.k₀) (s + 1)], [[C.inC 2], [C.inC 3], [C.inC 1]]) ::
    ((List.range B).map fun j =>
      ([cvar 0 (C.kidx A.tm.k₀) (s + 1 + j), cvar 0 (C.kidx A.tm.k₀) (s + 2 + j)], C.pairTab)) ++
    [([cvar 0 (C.kidx A.tm.k₀) (s + 1 + B)], [[C.inC 1], [0]])]
/-- F5: everything else is blank at time 0. -/
def Codes.famBlank (C : Codes A) (H s B : ℕ) : TInst :=
  C.ks.flatMap fun k =>
    ((List.range H).filter fun i => decide (k ≠ A.tm.k₀ ∨ s + B + 2 ≤ i)).map fun i =>
      ([cvar 0 (C.kidx k) i], [[0]])
/-- F6: the view `u_t` agrees with the top `d` cells of every stack. -/
def Codes.famView (C : Codes A) (H m : ℕ) : TInst :=
  (List.range (m + 1)).flatMap fun t => C.ks.flatMap fun k => (List.range (dA A)).map fun i =>
    ([uvar t, cref H t (C.kidx k) i], C.viewTab k i)
/-- F7: label and state of `u_{t+1}` are those produced by `u_t`. -/
def Codes.famCtl (C : Codes A) (m : ℕ) : TInst :=
  let tab := C.ctlTab
  (List.range m).map fun t => ([uvar t, uvar (t + 1)], tab)
/-- F8: new cell `(t+1, k, i')` from the view `u_t` and the `2d+1` old cells starting at `i' - d`. -/
def Codes.famStep (C : Codes A) (H m : ℕ) : TInst :=
  C.ks.flatMap fun k =>
    let tabs := (List.range (2 * dA A + 1)).map (C.stepTab k)
    (List.range m).flatMap fun t => (List.range H).map fun i' =>
      (uvar t :: ((List.range (2 * dA A + 1)).map fun q => cref H t (C.kidx k) (i' - dA A + q)) ++
          [cvar (t + 1) (C.kidx k) i'],
        tabs.getD (min i' (2 * dA A)) [])

theorem Codes.tabs_getD (C : Codes A) (k : A.tm.K) (i' : ℕ) :
    ((List.range (2 * dA A + 1)).map (C.stepTab k)).getD (min i' (2 * dA A)) [] =
      C.stepTab k (min i' (2 * dA A)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp
/-- F9, F10: at time `m` the label is `none`, the state is `initialState`, the output stack holds `[b1, N]`, the others are empty. -/
def Codes.famFinal (C : Codes A) (H m : ℕ) : TInst :=
  ([uvar m], (C.views.filter fun u => decide (u.l = none ∧ u.var = A.tm.initialState)).map fun u => [C.ucode u]) ::
    C.ks.flatMap fun k =>
      if k = A.tm.k₁ then
        [([cref H m (C.kidx k) 0], [[C.outC .b1]]), ([cref H m (C.kidx k) 1], [[C.outC .N]]),
          ([cref H m (C.kidx k) 2], [[0]])]
      else [([cref H m (C.kidx k) 0], [[0]])]

/-- Height bound: input stack `≤ s + B + 2` cells, plus `d` per step. -/
def hgt (A : TM2ComputableAux Sym Sym) (s B m : ℕ) : ℕ := s + B + 2 + m * dA A

/-- THE TABLEAU INSTANCE: `ac = serCodes a` (instance block), `B` witness bits, `m` time bound. -/
def tabInst (C : Codes A) (ac : List ℕ) (B m : ℕ) : TInst :=
  C.famZ ++ C.famInitView ++ C.famInput ac ++ C.famWit ac.length B ++
    C.famBlank (hgt A ac.length B m) ac.length B ++ C.famView (hgt A ac.length B m) m ++ C.famCtl m ++
    C.famStep (hgt A ac.length B m) m ++ C.famFinal (hgt A ac.length B m) m

/-! ## 4. Structural lemma: tuples have the scope's length -/

theorem stepTab_wf (C : Codes A) (k : A.tm.K) (j : ℕ) : ∀ t ∈ C.stepTab k j, t.length = 2 * dA A + 3 := by
  intro t ht
  simp only [Codes.stepTab, List.mem_flatMap, List.mem_map, mem_listsOfLen] at ht
  obtain ⟨u, _, xs, ⟨hl, _⟩, rfl⟩ := ht
  simp [hl]

theorem tabInst_wf (C : Codes A) (ac : List ℕ) (B m : ℕ) :
    ∀ con ∈ tabInst C ac B m, ∀ t ∈ con.2, t.length = con.1.length := by
  intro con hcon t ht
  simp only [tabInst, List.mem_append] at hcon
  rcases hcon with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · simp only [Codes.famZ, List.mem_singleton] at h; subst h; simp at ht; subst ht; rfl
  · simp only [Codes.famInitView, List.mem_singleton] at h; subst h
    simp only [List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; rfl
  · simp only [Codes.famInput, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨i, _, rfl⟩ <;> simp at ht <;> subst ht <;> rfl
  · simp only [Codes.famWit, List.mem_cons, List.mem_map, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with (rfl | ⟨j, _, rfl⟩) | rfl
    · simp at ht; rcases ht with rfl | rfl | rfl <;> rfl
    · simp [Codes.pairTab] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp at ht; rcases ht with rfl | rfl <;> rfl
  · simp only [Codes.famBlank, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, _, i, _, rfl⟩ := h; simp at ht; subst ht; rfl
  · simp only [Codes.famView, List.mem_flatMap, List.mem_map] at h
    obtain ⟨t', _, k, _, i, _, rfl⟩ := h
    simp only [Codes.viewTab, List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; rfl
  · simp only [Codes.famCtl, List.mem_map] at h
    obtain ⟨t', _, rfl⟩ := h
    simp only [Codes.ctlTab, List.mem_flatMap, List.mem_map] at ht; obtain ⟨u, _, u', _, rfl⟩ := ht; rfl
  · simp only [Codes.famStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, _, t', _, i, _, rfl⟩ := h
    simp only [Codes.tabs_getD] at ht
    rw [stepTab_wf C k _ t ht]; simp
  · simp only [Codes.famFinal, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨k, _, hk⟩
    · simp only [List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; rfl
    · split_ifs at hk <;> simp at hk <;> rcases hk with rfl | rfl | rfl <;> simp at ht <;> subst ht <;> rfl

/-! ## 5. Noncomputable codes from finiteness; the membership contract (statements only) -/

end Gen

section Fin

/-- All elements of a finite type, as a list. -/
noncomputable def allList (α : Type) [Finite α] : List α :=
  (List.finRange (Nat.card α)).map (Finite.equivFin α).symm

theorem mem_allList {α : Type} [Finite α] (a : α) : a ∈ allList α :=
  List.mem_map.2 ⟨Finite.equivFin α a, List.mem_finRange _, by simp⟩

noncomputable def Codes.ofFinite (A : TM2ComputableAux Sym Sym) (hfin : ∀ k, Finite (A.tm.Γ k)) : Codes A :=
  haveI := hfin
  { ks := Finset.univ.toList
    kidx := fun k => (Fintype.equivFin A.tm.K k : ℕ)
    views := allList (V A)
    ucode := fun u => (Finite.equivFin (V A) u : ℕ)
    opts := fun k => none :: (allList (A.tm.Γ k)).map some
    ccode := fun k x => match x with
      | none => 0
      | some g => (Finite.equivFin (A.tm.Γ k) g : ℕ) + 1 }

theorem Codes.ofFinite_good (A : TM2ComputableAux Sym Sym) (hfin : ∀ k, Finite (A.tm.Γ k)) :
    (Codes.ofFinite A hfin).Good := by
  haveI := hfin
  refine ⟨fun k => ?_, fun a b h => ?_, fun u => mem_allList u, fun a b h => ?_, fun k x => ?_,
    fun k x y h => ?_, fun k => ?_⟩
  · simp [Codes.ofFinite]
  · exact (Fintype.equivFin A.tm.K).injective (Fin.ext h)
  · exact (Finite.equivFin (V A)).injective (Fin.ext h)
  · cases x
    · simp [Codes.ofFinite]
    · simp [Codes.ofFinite, mem_allList]
  · cases x <;> cases y <;> simp [Codes.ofFinite] at h ⊢
    exact (Finite.equivFin (A.tm.Γ k)).injective (Fin.ext h)
  · simp [Codes.ofFinite]

section Contract
variable {α : Type} [Enc α] {R : α × ℕ → Bool}
  (T : TM2ComputableInPolyTime (fun p : α × ℕ => ser (enc p)) (fun b : Bool => ser (enc b)) R)
  [DecidableEq T.toTM2ComputableAux.tm.Λ] [DecidableEq T.toTM2ComputableAux.tm.σ]

/-- CONTRACT for `CLSound` (proved there, not here). -/
def ClSoundStmt (C : Codes T.toTM2ComputableAux) (a : α) (B m : ℕ) : Prop :=
  C.Good → tabInst C (serCodes a) B m ∈ TCSP → ∃ w : ℕ, Nat.size w ≤ B ∧ R (a, w) = true

/-- CONTRACT for `CLComplete` (proved there, not here): `m` dominates the running time on every admissible input. -/
def ClCompleteStmt (C : Codes T.toTM2ComputableAux) (a : α) (B m : ℕ) : Prop :=
  C.Good → (∀ w : ℕ, Nat.size w ≤ B → T.time.eval (ser (enc (a, w))).length ≤ m) →
    (∃ w : ℕ, Nat.size w ≤ B ∧ R (a, w) = true) → tabInst C (serCodes a) B m ∈ TCSP

end Contract
end Fin

end LonelyCx

#print axioms LonelyCx.stepVal_window
#print axioms LonelyCx.tabInst_wf
#print axioms LonelyCx.Codes.ofFinite_good
#print axioms LonelyCx.cvar_inj
#print axioms LonelyCx.mem_listsOfLen
