/-
# Karp track K2: locality of TM2 steps (one step reads and rewrites only the top cells of every stack), the local rule behind the Cook-Levin tableau; part of the proof of `lonely_np_complete` (NPComplete.lean)

For a statement `q : Turing.TM2.Stmt Γ Λ σ` (arbitrary stack index type `K`, dependent alphabets `Γ : K → Type`) we prove
that one step of a TM2 machine only reads and rewrites the top `d` cells of every stack (`d` = the maximal number of
push/peek/pop nodes on a path of a statement), shifts the rest by an amount fixed by the local view (label, variable, top
`d` cells of every stack), and grows a stack by at most `d`.  `cell_step` is the cell-by-cell form used by the tableau.
Empty stacks: Mathlib's `pop`/`peek` of `[]` give `none`, `tail [] = []`; locality is stated with the hypothesis
`q.depth ≤ (A k).length ∨ R k = []`, which `A k = take d (S k)`, `R k = drop d (S k)` always satisfy.
The statement list of this module is kept with the development notes.
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Set.Finite.List

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Turing
namespace TM2

open Stmt

/-! ## 1. Local view -/

/-- The local view of a configuration: label, variable, and the top `d` cells of every stack. -/
structure View {K : Type} (Γ : K → Type) (Λ σ : Type) (d : ℕ) where
  l : Option Λ
  var : σ
  win : ∀ k, {w : List (Γ k) // w.length ≤ d}

instance View.finite {K : Type} {Γ : K → Type} {Λ σ : Type} {d : ℕ} [Finite K] [∀ k, Finite (Γ k)]
    [Finite Λ] [Finite σ] : Finite (View Γ Λ σ d) := by
  have h : ∀ k, Finite {w : List (Γ k) // w.length ≤ d} := fun k =>
    (List.finite_length_le (Γ k) d).to_subtype
  exact Finite.of_injective
    (fun u : View Γ Λ σ d => ((u.l, u.var, u.win) : Option Λ × σ × ∀ k, {w : List (Γ k) // w.length ≤ d}))
    (by
      intro a b e
      obtain ⟨l, v, w⟩ := a
      obtain ⟨l', v', w'⟩ := b
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rfl)

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of stack-touching statements (push, peek, pop) on the longest path of a statement. -/
def Stmt.depth : Stmt Γ Λ σ → ℕ
  | push _ _ q => q.depth + 1
  | peek _ _ q => q.depth + 1
  | pop _ _ q => q.depth + 1
  | load _ q => q.depth
  | branch _ q₁ q₂ => max q₁.depth q₂.depth
  | goto _ => 0
  | halt => 0

/-- Maximal statement depth of a machine with finitely many labels. -/
def depthOf [Fintype Λ] (M : Λ → Stmt Γ Λ σ) : ℕ := Finset.univ.sup fun l => (M l).depth

theorem depth_le_depthOf [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (l : Λ) : (M l).depth ≤ depthOf M :=
  Finset.le_sup (f := fun l => (M l).depth) (Finset.mem_univ l)

/-- The total one-step map: halting configurations are fixed. -/
def stepT (M : Λ → Stmt Γ Λ σ) (c : Cfg Γ Λ σ) : Cfg Γ Λ σ := (step M c).getD c

theorem stepT_halt (M : Λ → Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (hc : c.l = none) : stepT M c = c := by
  obtain ⟨l, v, S⟩ := c
  simp only at hc
  subst hc
  simp [stepT, step]

theorem iter_eq_of_evals (M : Λ → Stmt Γ Λ σ) :
    ∀ (n : ℕ) (a b : Cfg Γ Λ σ), (flip bind (step M))^[n] (some a) = some b → (stepT M)^[n] a = b := by
  intro n
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih =>
    intro a b h
    rw [Function.iterate_succ_apply] at h ⊢
    cases e : step M a with
    | none =>
      have h0 : (flip bind (step M)) (some a) = none := by simp [flip, e]
      rw [h0] at h
      have hn : ∀ m, (flip bind (step M))^[m] (none : Option (Cfg Γ Λ σ)) = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; simpa [flip] using ihm
      rw [hn] at h
      exact absurd h (by simp)
    | some a' =>
      have h0 : (flip bind (step M)) (some a) = some a' := by simp [flip, e]
      rw [h0] at h
      have hs : stepT M a = a' := by simp [stepT, e]
      rw [hs]
      exact ih a' b h

/-- A run of at most `m` steps into a halting configuration stays there under `stepT`. -/
theorem stepT_iter_halt {M : Λ → Stmt Γ Λ σ} {init h : Cfg Γ Λ σ} {m : ℕ} (hh : h.l = none)
    (e : StateTransition.EvalsToInTime (step M) init (some h) m) :
    ∀ T, m ≤ T → (stepT M)^[T] init = h := by
  intro T hT
  have h1 := iter_eq_of_evals M e.steps init h e.evals_in_steps
  obtain ⟨k, rfl⟩ : ∃ k, T = k + e.steps := ⟨T - e.steps, by have := e.steps_le_m; omega⟩
  rw [Function.iterate_add_apply, h1]
  exact Function.iterate_fixed (stepT_halt M h hh) k

/-! ## 2. Locality of `stepAux` -/

theorem upd_append (A R : ∀ k, List (Γ k)) (k' : K) (X Y : List (Γ k')) (h : X = Y ++ R k') :
    Function.update (fun k => A k ++ R k) k' X = fun k => Function.update A k' Y k ++ R k := by
  funext k
  by_cases hk : k = k'
  · subst hk; simp [h]
  · simp [Function.update_of_ne hk]

theorem head_tail_append {α : Type} (A R : List α) (h : 1 ≤ A.length ∨ R = []) :
    (A ++ R).head? = A.head? ∧ (A ++ R).tail = A.tail ++ R := by
  rcases h with h | h
  · cases A with
    | nil => simp at h
    | cons a as => simp
  · simp [h]

/-- LOCALITY.  If every stack touched by `q` holds at least `q.depth` cells of the window `A`, or has an empty frame `R`,
then running `q` on the stacks `A ++ R` is running it on `A` and appending `R`; and a stack grows by at most `q.depth`. -/
theorem stepAux_local (q : Stmt Γ Λ σ) : ∀ (v : σ) (A R : ∀ k, List (Γ k)),
    (∀ k, q.depth ≤ (A k).length ∨ R k = []) →
    stepAux q v (fun k => A k ++ R k) =
        ⟨(stepAux q v A).l, (stepAux q v A).var, fun k => (stepAux q v A).stk k ++ R k⟩ ∧
      ∀ k, ((stepAux q v A).stk k).length ≤ (A k).length + q.depth := by
  induction q with
  | push k' f q ih =>
    intro v A R h
    have hA : ∀ k, q.depth ≤ ((Function.update A k' (f v :: A k')) k).length ∨ R k = [] := by
      intro k
      rcases h k with h1 | h1
      · left
        simp only [Stmt.depth] at h1
        by_cases hk : k = k'
        · subst hk; simp; omega
        · simp [Function.update_of_ne hk]; omega
      · right; exact h1
    obtain ⟨e1, e2⟩ := ih v _ R hA
    refine ⟨?_, ?_⟩
    · simp only [stepAux]
      rw [upd_append A R k' (f v :: (A k' ++ R k')) (f v :: A k') rfl, e1]
    · intro k
      have := e2 k
      simp only [stepAux, Stmt.depth]
      by_cases hk : k = k'
      · subst hk; simp at this; omega
      · simp [Function.update_of_ne hk] at this; omega
  | peek k' f q ih =>
    intro v A R h
    have hne : 1 ≤ (A k').length ∨ R k' = [] := by
      rcases h k' with h1 | h1
      · left; simp only [Stmt.depth] at h1; omega
      · right; exact h1
    have hht := head_tail_append (A k') (R k') hne
    have hA : ∀ k, q.depth ≤ (A k).length ∨ R k = [] := by
      intro k
      rcases h k with h1 | h1
      · left; simp only [Stmt.depth] at h1; omega
      · right; exact h1
    obtain ⟨e1, e2⟩ := ih (f v (A k').head?) A R hA
    refine ⟨?_, ?_⟩
    · simp only [stepAux]
      rw [hht.1, e1]
    · intro k
      have := e2 k
      simp only [stepAux, Stmt.depth]
      omega
  | pop k' f q ih =>
    intro v A R h
    have hne : 1 ≤ (A k').length ∨ R k' = [] := by
      rcases h k' with h1 | h1
      · left; simp only [Stmt.depth] at h1; omega
      · right; exact h1
    have hht := head_tail_append (A k') (R k') hne
    have hA : ∀ k, q.depth ≤ ((Function.update A k' (A k').tail) k).length ∨ R k = [] := by
      intro k
      rcases h k with h1 | h1
      · left
        simp only [Stmt.depth] at h1
        by_cases hk : k = k'
        · subst hk; simp; omega
        · simp [Function.update_of_ne hk]; omega
      · right; exact h1
    obtain ⟨e1, e2⟩ := ih (f v (A k').head?) _ R hA
    refine ⟨?_, ?_⟩
    · simp only [stepAux]
      rw [hht.1, upd_append A R k' _ _ hht.2, e1]
    · intro k
      have := e2 k
      simp only [stepAux, Stmt.depth]
      by_cases hk : k = k'
      · subst hk; simp at this; omega
      · simp [Function.update_of_ne hk] at this; omega
  | load g q ih =>
    intro v A R h
    have hA : ∀ k, q.depth ≤ (A k).length ∨ R k = [] := by
      intro k
      simpa [Stmt.depth] using h k
    obtain ⟨e1, e2⟩ := ih (g v) A R hA
    exact ⟨by simp only [stepAux]; exact e1, fun k => by simpa [Stmt.depth] using e2 k⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v A R h
    have h1 : ∀ k, q₁.depth ≤ (A k).length ∨ R k = [] := fun k =>
      (h k).imp (fun h' => le_trans (le_max_left _ _) h') id
    have h2 : ∀ k, q₂.depth ≤ (A k).length ∨ R k = [] := fun k =>
      (h k).imp (fun h' => le_trans (le_max_right _ _) h') id
    obtain ⟨e1, e1'⟩ := ih₁ v A R h1
    obtain ⟨e2, e2'⟩ := ih₂ v A R h2
    simp only [stepAux]
    cases f v
    · simp only [cond_false]
      exact ⟨e2, fun k => le_trans (e2' k) (by simp [Stmt.depth])⟩
    · simp only [cond_true]
      exact ⟨e1, fun k => le_trans (e1' k) (by simp [Stmt.depth])⟩
  | goto f =>
    intro v A R h
    exact ⟨rfl, fun k => by simp [stepAux, Stmt.depth]⟩
  | halt =>
    intro v A R h
    exact ⟨rfl, fun k => by simp [stepAux, Stmt.depth]⟩

/-! ## 3. The step through the local view -/

/-- View of a configuration: label, variable, top `d` cells of each stack. -/
def view (d : ℕ) (c : Cfg Γ Λ σ) : View Γ Λ σ d :=
  ⟨c.l, c.var, fun k => ⟨(c.stk k).take d, List.length_take_le _ _⟩⟩

/-- The step on the window only (a halted label leaves the window unchanged). -/
def localStep (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) : Cfg Γ Λ σ :=
  match u.l with
  | none => ⟨none, u.var, fun k => (u.win k).1⟩
  | some l => stepAux (M l) u.var (fun k => (u.win k).1)

/-- Length of the new window of stack `k`. -/
def nlen (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) : ℕ :=
  ((localStep M u).stk k).length

theorem local_hyp (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (l : Λ) (S : ∀ k, List (Γ k)) :
    ∀ k, (M l).depth ≤ ((S k).take d).length ∨ (S k).drop d = [] := by
  intro k
  have := hd l
  by_cases hk : d ≤ (S k).length
  · left; rw [List.length_take]; omega
  · right; apply List.drop_eq_nil_of_le; omega

theorem stepT_eq (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) :
    stepT M c = ⟨(localStep M (view d c)).l, (localStep M (view d c)).var,
      fun k => (localStep M (view d c)).stk k ++ (c.stk k).drop d⟩ := by
  obtain ⟨l, v, S⟩ := c
  have hS : S = fun k => (S k).take d ++ (S k).drop d := funext fun k => (List.take_append_drop d (S k)).symm
  cases l with
  | none =>
    simp only [stepT, step, localStep, view, Option.getD_none]
    exact (congrArg (fun T => (⟨none, v, T⟩ : Cfg Γ Λ σ)) hS)
  | some l =>
    have key := (stepAux_local (M l) v (fun k => (S k).take d) (fun k => (S k).drop d)
      (local_hyp M d hd l S)).1
    have e : stepT M ⟨some l, v, S⟩ = stepAux (M l) v S := by simp [stepT, step]
    rw [e]
    calc stepAux (M l) v S = stepAux (M l) v (fun k => (S k).take d ++ (S k).drop d) :=
          congrArg (stepAux (M l) v) hS
      _ = _ := key

theorem stepT_l (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) :
    (stepT M c).l = (localStep M (view d c)).l := by rw [stepT_eq M d hd c]

theorem stepT_var (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) :
    (stepT M c).var = (localStep M (view d c)).var := by rw [stepT_eq M d hd c]

theorem nlen_le (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) {u : View Γ Λ σ d} (k : K) :
    nlen M u k ≤ 2 * d := by
  obtain ⟨l, v, w⟩ := u
  cases l with
  | none => have := (w k).2; simp [nlen, localStep]; omega
  | some l =>
    have := (stepAux_local (M l) v (fun k => (w k).1) (fun _ => []) (fun k => Or.inr rfl)).2 k
    have h2 := (w k).2
    have h3 := hd l
    simp only [nlen, localStep]
    omega

theorem nlen_view_le (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) (k : K) :
    nlen M (view d c) k ≤ min d (c.stk k).length + d := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [nlen, localStep, view]
  | some l =>
    have := (stepAux_local (M l) v (fun k => (S k).take d) (fun k => (S k).drop d)
      (local_hyp M d hd l S)).2 k
    have h3 := hd l
    simp only [nlen, localStep, view]
    rw [List.length_take] at this
    omega

/-- Height bound: a step grows every stack by at most `d`. -/
theorem height_step (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + d := by
  rw [stepT_eq M d hd c]
  have := nlen_view_le M d hd c k
  simp only [nlen] at this
  simp only [List.length_append, List.length_drop]
  omega

/-! ## 4. Cells -/

/-- Cell `i` of stack `k`, counted from the top. -/
def cell (S : ∀ k, List (Γ k)) (k : K) (i : ℕ) : Option (Γ k) := (S k)[i]?

/-- The old index read when the new cell `i'` lies beyond the new window. -/
def oldIdx (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) (i' : ℕ) : ℕ :=
  i' - nlen M u k + d

/-- New cell `i'` of stack `k`: from the new window, or else the old cell `x` at `oldIdx`. -/
def cellNew (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) (i' : ℕ) (x : Option (Γ k)) :
    Option (Γ k) :=
  if i' < nlen M u k then ((localStep M u).stk k)[i']? else x

/-- CELL FORMULA: the new cell `i'` of stack `k` is a function of the local view and one old cell. -/
theorem cell_step (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) (c : Cfg Γ Λ σ) (k : K) (i' : ℕ) :
    cell (stepT M c).stk k i' =
      cellNew M (view d c) k i' (cell c.stk k (oldIdx M (view d c) k i')) := by
  rw [cell, stepT_eq M d hd c]
  simp only [cellNew, cell, oldIdx, nlen]
  by_cases h : i' < ((localStep M (view d c)).stk k).length
  · rw [if_pos h, List.getElem?_append_left h]
  · rw [if_neg h, List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1
    omega

theorem oldIdx_bounds (M : Λ → Stmt Γ Λ σ) (d : ℕ) (hd : ∀ l, (M l).depth ≤ d) {u : View Γ Λ σ d} (k : K)
    (i' : ℕ) : oldIdx M u k i' ≤ i' + d ∧ (2 * d ≤ i' → i' - d ≤ oldIdx M u k i') := by
  have := nlen_le M d hd (u := u) k
  unfold oldIdx
  omega

theorem oldIdx_ge (M : Λ → Stmt Γ Λ σ) {d : ℕ} (u : View Γ Λ σ d) (k : K) (i' : ℕ) :
    d ≤ oldIdx M u k i' := by
  unfold oldIdx; omega

theorem view_cell (d : ℕ) (c : Cfg Γ Λ σ) (k : K) (i : ℕ) (h : i < d) :
    ((view d c).win k).1[i]? = cell c.stk k i := by
  simp [view, cell, List.getElem?_take, h]

/-- The view is determined by label, variable and the cells `i < d`. -/
theorem view_eq_of_cells (d : ℕ) (c : Cfg Γ Λ σ) (u : View Γ Λ σ d) (hl : u.l = c.l) (hv : u.var = c.var)
    (h : ∀ k i, i < d → (u.win k).1[i]? = cell c.stk k i) : u = view d c := by
  obtain ⟨l, v, w⟩ := u
  simp only at hl hv
  subst hl hv
  simp only [view, View.mk.injEq, true_and]
  funext k
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d
  · rw [h k i hi]; simp [cell, List.getElem?_take, hi]
  · have h2 := (w k).2
    rw [List.getElem?_eq_none (by omega)]
    simp [List.getElem?_take, hi]

/-! ## 5. Corollaries for a machine with finitely many labels -/

theorem cell_step_depthOf [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (k : K) (i' : ℕ) :
    cell (stepT M c).stk k i' =
      cellNew M (view (depthOf M) c) k i' (cell c.stk k (oldIdx M (view (depthOf M) c) k i')) :=
  cell_step M (depthOf M) (depth_le_depthOf M) c k i'

theorem height_step_depthOf [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + depthOf M :=
  height_step M (depthOf M) (depth_le_depthOf M) c k

/-! ## 6. Concrete check on a two-stack machine (short and empty stacks included) -/

namespace Test

abbrev G (_ : Fin 2) : Type := Bool

/-- push `true` on stack 0, pop stack 1 (discarding), then loop. Depth 2. -/
def M0 : Unit → Stmt G Unit Unit
  | () => push 0 (fun _ => true) (pop 1 (fun _ _ => ()) (goto fun _ => ()))

def c0 : Cfg G Unit Unit := ⟨some (), (), fun k => if k = 0 then [false, true] else [true, false, false]⟩
def c1 : Cfg G Unit Unit := ⟨some (), (), fun k => if k = 0 then [] else []⟩
def c2 : Cfg G Unit Unit := ⟨none, (), fun k => if k = 0 then [true] else [false]⟩

example : (stepT M0 c0).stk 0 = [true, false, true] := by decide
example : (stepT M0 c0).stk 1 = [false, false] := by decide
example : (stepT M0 c1).stk 0 = [true] := by decide

/-- `cell_step` evaluated on all cells `i' < 7` of both stacks, window sizes `d = 2` and `d = 3`. -/
example : ∀ k : Fin 2, ∀ i' < 7, cell (stepT M0 c0).stk k i' =
    cellNew M0 (view 2 c0) k i' (cell c0.stk k (oldIdx M0 (view 2 c0) k i')) := by decide
example : ∀ k : Fin 2, ∀ i' < 7, cell (stepT M0 c0).stk k i' =
    cellNew M0 (view 3 c0) k i' (cell c0.stk k (oldIdx M0 (view 3 c0) k i')) := by decide
example : ∀ k : Fin 2, ∀ i' < 7, cell (stepT M0 c1).stk k i' =
    cellNew M0 (view 3 c1) k i' (cell c1.stk k (oldIdx M0 (view 3 c1) k i')) := by decide
example : ∀ k : Fin 2, ∀ i' < 7, cell (stepT M0 c2).stk k i' =
    cellNew M0 (view 2 c2) k i' (cell c2.stk k (oldIdx M0 (view 2 c2) k i')) := by decide

/-- and the instance of the theorem itself -/
example : ∀ k : Fin 2, ∀ i', cell (stepT M0 c0).stk k i' =
    cellNew M0 (view 2 c0) k i' (cell c0.stk k (oldIdx M0 (view 2 c0) k i')) :=
  fun k i' => cell_step M0 2 (fun l => by cases l; decide) c0 k i'

end Test

end TM2
end Turing

open Turing.TM2 in
#print axioms stepAux_local
open Turing.TM2 in
#print axioms stepT_iter_halt
open Turing.TM2 in
#print axioms cell_step
open Turing.TM2 in
#print axioms height_step
open Turing.TM2 in
#print axioms view_eq_of_cells
open Turing.TM2 in
#print axioms View.finite
