/-
# TM2 routine library, part 1: counted fragments, sequencing, read and unload (Stage III block 1)

STATUS: Stage III block 1; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

A *fragment* is a label graph over Mathlib's `TM2.Stmt` (one alphabet `Sym` on every stack, local
state `Option Sym`) whose body is parametrised by an embedding of its labels into a larger machine and
by an exit label.  `Inst M f emb exit` says that `M` contains `f` at `emb` with exit `exit`.
`Reach f k σ S σ' S'` says: in every machine containing `f`, from entry (state `σ`, stacks `S`) exactly
`k` TM2 steps lead to the exit label (state `σ'`, stacks `S'`).  `Reach.seq` composes two fragments:
the counts ADD and there are ZERO glue steps (the last step of `f` is a `goto` to the entry of `g`).
`haltFrag` costs exactly one step and resets the local state, which is the halting convention
(`Halts`, `Halts.run`).

Generic fragments (destination LISTS): `readFrag a d ds` pops one whole encoded value off `a` and pushes
every symbol on every stack of `ds` (reversed), counter on `d`: `2 |ser v| + 2` steps.
`unloadFrag src ds` empties `src` onto every stack of `ds`: `|src| + 1` steps.
-/
import LRSpectrumFull.TM2P

namespace LonelyCx
namespace TM2Q

open Turing LonelyCx.TM2P

/-- Statements over the one alphabet `Sym`, local state `Option Sym`. -/
abbrev St (K Λ : Type) := TM2.Stmt (fun _ : K => Sym) Λ (Option Sym)

/-- A fragment: labels `L`, entry, body parametrised by the label embedding and the exit label. -/
structure Frag (K : Type) where
  L : Type
  entry : L
  body : {Λ : Type} → (L → Λ) → Λ → L → St K Λ

/-- `f` is installed in `M` at the labels `emb f.L` with exit label `exit`. -/
def Inst {K Λ : Type} (M : Λ → St K Λ) (f : Frag K) (emb : f.L → Λ) (exit : Λ) : Prop :=
  ∀ l, M (emb l) = f.body emb exit l

/-- Sequential composition: the exit of `f` is the entry of `g`. -/
def seqFrag {K : Type} (f g : Frag K) : Frag K where
  L := f.L ⊕ g.L
  entry := Sum.inl f.entry
  body := fun {_} emb exit l => match l with
    | Sum.inl l => f.body (fun x => emb (Sum.inl x)) (emb (Sum.inr g.entry)) l
    | Sum.inr l => g.body (fun x => emb (Sum.inr x)) exit l

/-- The halting fragment: one step, resets the local state, halts. -/
def haltFrag {K : Type} : Frag K where
  L := Unit
  entry := ()
  body := fun {_} _ _ _ => TM2.Stmt.load (fun _ => none) TM2.Stmt.halt

section
variable {K : Type} [DecidableEq K]

/-- Exact counted specification of a fragment (exit at label `exit`). -/
def Reach (f : Frag K) (k : ℕ) (σ : Option Sym) (S : K → List Sym) (σ' : Option Sym)
    (S' : K → List Sym) : Prop :=
  ∀ (Λ : Type) (M : Λ → St K Λ) (emb : f.L → Λ) (exit : Λ), Inst M f emb exit →
    StepsTo M k ⟨some (emb f.entry), σ, S⟩ ⟨some exit, σ', S'⟩

/-- Counted specification of a fragment that ends in `halt` (label `none`). -/
def Halts (f : Frag K) (k : ℕ) (σ : Option Sym) (S S' : K → List Sym) : Prop :=
  ∀ (Λ : Type) (M : Λ → St K Λ) (emb : f.L → Λ) (exit : Λ), Inst M f emb exit →
    StepsTo M k ⟨some (emb f.entry), σ, S⟩ ⟨none, none, S'⟩

theorem Reach.cast {f : Frag K} {k k' : ℕ} {σ σ' S S'} (h : Reach f k σ S σ' S') (e : k = k') :
    Reach f k' σ S σ' S' := e ▸ h

/-- Sequencing: counts add, no glue step. -/
theorem Reach.seq {f g : Frag K} {k₁ k₂ : ℕ} {σ σ' σ'' : Option Sym} {S S' S'' : K → List Sym}
    (hf : Reach f k₁ σ S σ' S') (hg : Reach g k₂ σ' S' σ'' S'') :
    Reach (seqFrag f g) (k₁ + k₂) σ S σ'' S'' := by
  intro Λ M emb exit hI
  have h1 : Inst M f (fun x => emb (Sum.inl x)) (emb (Sum.inr g.entry)) := fun l => hI (Sum.inl l)
  have h2 : Inst M g (fun x => emb (Sum.inr x)) exit := fun l => hI (Sum.inr l)
  exact (hf _ M _ _ h1).trans (hg _ M _ _ h2)

theorem Reach.seq_halts {f g : Frag K} {k₁ k₂ : ℕ} {σ σ' : Option Sym} {S S' S'' : K → List Sym}
    (hf : Reach f k₁ σ S σ' S') (hg : Halts g k₂ σ' S' S'') :
    Halts (seqFrag f g) (k₁ + k₂) σ S S'' := by
  intro Λ M emb exit hI
  have h1 : Inst M f (fun x => emb (Sum.inl x)) (emb (Sum.inr g.entry)) := fun l => hI (Sum.inl l)
  have h2 : Inst M g (fun x => emb (Sum.inr x)) exit := fun l => hI (Sum.inr l)
  exact (hf _ M _ _ h1).trans (hg _ M _ _ h2)

theorem Halts.cast {f : Frag K} {k k' : ℕ} {σ S S'} (h : Halts f k σ S S') (e : k = k') :
    Halts f k' σ S S' := e ▸ h

/-- A halting fragment as a standalone machine on its own labels. -/
theorem Halts.run {f : Frag K} {k : ℕ} {σ S S'} (h : Halts f k σ S S') :
    StepsTo (f.body id f.entry) k ⟨some f.entry, σ, S⟩ ⟨none, none, S'⟩ :=
  h _ (f.body id f.entry) id f.entry (fun _ => rfl)

theorem step_some {Λ : Type} (M : Λ → St K Λ) (l : Λ) (v : Option Sym) (S : K → List Sym) :
    TM2.step M ⟨some l, v, S⟩ = some (TM2.stepAux (M l) v S) := rfl

theorem one_at {Λ : Type} {M : Λ → St K Λ} {l : Λ} {s : St K Λ} {v : Option Sym} {S : K → List Sym}
    {c' : TM2.Cfg (fun _ : K => Sym) Λ (Option Sym)}
    (hM : M l = s) (h : TM2.stepAux s v S = c') : StepsTo M 1 ⟨some l, v, S⟩ c' :=
  StepsTo.one (by rw [step_some, hM, h])

/-- The halting convention: exactly one step, local state reset to `none`, stacks untouched. -/
theorem haltFrag_halts (σ : Option Sym) (S : K → List Sym) : Halts (haltFrag (K := K)) 1 σ S S := by
  intro Λ M emb exit hI
  exact one_at (hI ()) (by simp [haltFrag, TM2.stepAux])

/-! ## Pushing a symbol on a list of stacks -/

/-- Push the current local state (as a symbol) on every stack of `ds`. -/
def pushAll {Λ : Type} (ds : List K) (t : St K Λ) : St K Λ :=
  ds.foldr (fun k t => TM2.Stmt.push k (fun s => s.getD Sym.N) t) t

/-- Indicator form: `x` is pushed on every stack of `ds`. -/
def pushesF (ds : List K) (x : Sym) (S : K → List Sym) : K → List Sym :=
  fun k => if k ∈ ds then x :: S k else S k

theorem pushesF_nil (x : Sym) (S : K → List Sym) : pushesF [] x S = S := by
  funext k; simp [pushesF]

theorem stepAux_pushAll {Λ : Type} (ds : List K) (hn : ds.Nodup) (t : St K Λ) (v : Option Sym)
    (S : K → List Sym) :
    TM2.stepAux (pushAll ds t) v S = TM2.stepAux t v (pushesF ds (v.getD Sym.N) S) := by
  induction ds generalizing S with
  | nil => simp [pushAll, pushesF_nil]
  | cons k rest ih =>
    obtain ⟨hk, hr⟩ := List.nodup_cons.1 hn
    have e : pushAll (k :: rest) t
        = TM2.Stmt.push k (fun s => s.getD Sym.N) (pushAll rest t) := rfl
    rw [e]
    simp only [TM2.stepAux]
    rw [ih hr]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [pushesF, hk]
    · simp [pushesF, hj]

/-! ## The read fragment -/

inductive RL | init | test | read
  deriving DecidableEq

/-- Read one encoded value off `a`: every symbol is pushed on each stack of `ds`; the unary counter of
pending subtrees lives on `d`.  Exits when the counter is empty. -/
def readFrag (a d : K) (ds : List K) : Frag K where
  L := RL
  entry := RL.init
  body := fun {_} emb exit l => match l with
    | RL.init => TM2.Stmt.push d (fun _ => Sym.P) (TM2.Stmt.goto fun _ => emb RL.test)
    | RL.test => TM2.Stmt.peek d (fun _ h => h)
        (TM2.Stmt.branch (fun s => s.isSome) (TM2.Stmt.goto fun _ => emb RL.read)
          (TM2.Stmt.goto fun _ => exit))
    | RL.read => TM2.Stmt.pop a (fun _ h => h)
        (pushAll ds
          (TM2.Stmt.branch (fun s => decide (s = some Sym.P))
            (TM2.Stmt.push d (fun _ => Sym.P) (TM2.Stmt.goto fun _ => emb RL.test))
            (TM2.Stmt.branch (fun s => decide (s = some Sym.N))
              (TM2.Stmt.pop d (fun s _ => s) (TM2.Stmt.goto fun _ => emb RL.test))
              (TM2.Stmt.goto fun _ => emb RL.test))))

/-- Stacks after reading one symbol `s`. -/
def rdF (a d : K) (ds : List K) (s : Sym) (A E : List Sym) (S : K → List Sym) : K → List Sym :=
  fun k => if k = a then A else if k = d then E else if k ∈ ds then s :: S k else S k

/-- Stacks after reading the whole list `W` (as symbols). -/
def rdFin (a d : K) (ds : List K) (R W : List Sym) (S : K → List Sym) : K → List Sym :=
  fun k => if k = a then R else if k = d then [] else if k ∈ ds then W.reverse ++ S k else S k

theorem rdFin_rdF (a d : K) (ds : List K) (R W : List Sym) (s : Sym) (A E : List Sym)
    (S : K → List Sym) :
    rdFin a d ds R W (rdF a d ds s A E S) = rdFin a d ds R (s :: W) S := by
  funext k
  by_cases h1 : k = a
  · subst h1; simp [rdFin]
  · by_cases h2 : k = d
    · subst h2; simp [rdFin, h1]
    · by_cases h3 : k ∈ ds
      · simp [rdFin, rdF, h1, h2, h3]
      · simp [rdFin, rdF, h1, h2, h3]

theorem rdFin_upd {a d : K} {ds : List K} (hd : d ∉ ds) (R W : List Sym) (S : K → List Sym)
    (X : List Sym) : rdFin a d ds R W (Function.update S d X) = rdFin a d ds R W S := by
  funext k
  by_cases h1 : k = a
  · subst h1; simp [rdFin]
  · by_cases h2 : k = d
    · subst h2; simp [rdFin, h1]
    · by_cases h3 : k ∈ ds
      · simp [rdFin, h1, h2, h3, Function.update_of_ne h2]
      · simp [rdFin, h1, h2, h3, Function.update_of_ne h2]

section readlemmas
variable {Λ : Type} {M : Λ → St K Λ} {emb : RL → Λ} {exit : Λ} {a d : K} {ds : List K}

theorem r_init (hI : Inst M (readFrag a d ds) emb exit) (σ : Option Sym) (S : K → List Sym) :
    StepsTo M 1 ⟨some (emb RL.init), σ, S⟩
      ⟨some (emb RL.test), σ, Function.update S d (Sym.P :: S d)⟩ :=
  one_at (hI RL.init) (by simp [readFrag, TM2.stepAux])

theorem r_test_none (hI : Inst M (readFrag a d ds) emb exit) (σ : Option Sym) (S : K → List Sym)
    (hS : S d = []) :
    StepsTo M 1 ⟨some (emb RL.test), σ, S⟩ ⟨some exit, none, S⟩ :=
  one_at (hI RL.test) (by simp [readFrag, TM2.stepAux, hS])

theorem r_test_some (hI : Inst M (readFrag a d ds) emb exit) (σ : Option Sym) (S : K → List Sym)
    (e : Sym) (E : List Sym) (hS : S d = e :: E) :
    StepsTo M 1 ⟨some (emb RL.test), σ, S⟩ ⟨some (emb RL.read), some e, S⟩ :=
  one_at (hI RL.test) (by simp [readFrag, TM2.stepAux, hS])

theorem r_read (hI : Inst M (readFrag a d ds) emb exit) (hn : ds.Nodup) (ha : a ∉ ds)
    (hd : d ∉ ds) (had : a ≠ d) (σ : Option Sym) (S : K → List Sym) (s : Sym) (A' E : List Sym)
    (hSa : S a = s :: A') (hSd : S d = E) :
    StepsTo M 1 ⟨some (emb RL.read), σ, S⟩
      ⟨some (emb RL.test), some s, rdF a d ds s A' (dE s E) S⟩ := by
  have had' : d ≠ a := had.symm
  refine one_at (hI RL.read) ?_
  cases s <;>
  · simp [readFrag, TM2.stepAux, stepAux_pushAll _ hn, hSa, hSd, pushesF, dE, Function.update_of_ne had',
      Function.update_of_ne had, hd]
    funext k
    by_cases h1 : k = a
    · subst h1; simp [rdF, pushesF, ha, hd, had, had', hSd]
    · by_cases h2 : k = d
      · subst h2; simp [rdF, pushesF, h1, ha, hd, had, had', hSd]
      · by_cases h3 : k ∈ ds
        · simp [rdF, pushesF, h1, h2, h3, ha, hd, had, had', hSd]
        · simp [rdF, pushesF, h1, h2, h3, ha, hd, had, had', hSd]

theorem read_loop (hI : Inst M (readFrag a d ds) emb exit) (hn : ds.Nodup) (ha : a ∉ ds) (hd : d ∉ ds)
    (had : a ≠ d) :
    ∀ (n : ℕ) (ws : List D) (R : List Sym) (σ : Option Sym) (S : K → List Sym),
      (serL ws).length = n → S a = serL ws ++ R → S d = List.replicate ws.length Sym.P →
      StepsTo M (2 * n + 1) ⟨some (emb RL.test), σ, S⟩
        ⟨some exit, none, rdFin a d ds R (serL ws) S⟩ := by
  intro n
  induction n with
  | zero =>
    intro ws R σ S hn0 hSa hSd
    cases ws with
    | nil =>
      have h := r_test_none hI σ S (by simpa using hSd)
      have e : rdFin a d ds R (serL []) S = S := by
        funext k
        by_cases h1 : k = a
        · subst h1; simp [rdFin, hSa]
        · by_cases h2 : k = d
          · subst h2; simp [rdFin, h1, hSd]
          · simp [rdFin, h1, h2]
      rw [e]; simpa using h
    | cons v ws => rw [serL_adv] at hn0; simp at hn0
  | succ m ih =>
    intro ws R σ S hnm hSa hSd
    cases ws with
    | nil => simp at hnm
    | cons v ws =>
      have hE := adv_E v ws
      have hs := serL_adv v ws
      generalize adv v ws = p at hE hs
      obtain ⟨s, ws2⟩ := p
      simp only at hE hs
      rw [hs] at hnm hSa
      have hlen : (serL ws2).length = m := by simpa using hnm
      have hSa' : S a = s :: (serL ws2 ++ R) := by simpa using hSa
      have hSd' : S d = Sym.P :: List.replicate ws.length Sym.P := by
        simpa [List.replicate_succ] using hSd
      have hE' : dE s (Sym.P :: List.replicate ws.length Sym.P) = List.replicate ws2.length Sym.P := by
        rw [← List.replicate_succ]; exact hE
      have h1 := r_test_some hI σ S Sym.P (List.replicate ws.length Sym.P) hSd'
      have h2 := r_read hI hn ha hd had (some Sym.P) S s (serL ws2 ++ R) _ hSa' hSd'
      rw [hE'] at h2
      have h3 := ih ws2 R (some s)
        (rdF a d ds s (serL ws2 ++ R) (List.replicate ws2.length Sym.P) S) hlen (by simp [rdF]) (by simp [rdF, had.symm])
      rw [rdFin_rdF, ← hs] at h3
      have e : 2 * (m + 1) + 1 = 1 + (1 + (2 * m + 1)) := by omega
      rw [e]
      exact h1.trans (h2.trans h3)

end readlemmas

/-- Reading one whole encoded value: `2 |ser v| + 2` steps. -/
theorem read_reach {a d : K} {ds : List K} (hn : ds.Nodup) (ha : a ∉ ds) (hd : d ∉ ds) (had : a ≠ d)
    (v : D) (R : List Sym) (σ : Option Sym) (S : K → List Sym)
    (hSa : S a = ser v ++ R) (hSd : S d = []) :
    Reach (readFrag a d ds) (2 * (ser v).length + 2) σ S none
      (rdFin a d ds R (ser v) S) := by
  intro Λ M emb exit hI
  have h1 := r_init hI σ S
  rw [hSd] at h1
  have h2 := read_loop hI hn ha hd had (ser v).length [v] R σ (Function.update S d [Sym.P]) (by simp)
    (by simpa [Function.update_of_ne had] using hSa) (by simp)
  rw [rdFin_upd hd] at h2
  simp only [serL_cons, serL_nil, List.append_nil] at h2
  have e : 2 * (ser v).length + 2 = 1 + (2 * (ser v).length + 1) := by omega
  rw [e]
  exact h1.trans h2

/-! ## The unload fragment -/

/-- Pop `src` until empty, pushing every symbol on each stack of `ds`. -/
def unloadFrag (src : K) (ds : List K) : Frag K where
  L := Unit
  entry := ()
  body := fun {_} emb exit _ => TM2.Stmt.pop src (fun _ h => h)
    (TM2.Stmt.branch (fun s => s.isSome) (pushAll ds (TM2.Stmt.goto fun _ => emb ()))
      (TM2.Stmt.goto fun _ => exit))

def unFin (src : K) (ds : List K) (C : List Sym) (S : K → List Sym) : K → List Sym :=
  fun k => if k = src then [] else if k ∈ ds then C.reverse ++ S k else S k

section unloadlemmas
variable {Λ : Type} {M : Λ → St K Λ} {emb : Unit → Λ} {exit : Λ} {src : K} {ds : List K}

theorem u_none (hI : Inst M (unloadFrag src ds) emb exit) (σ : Option Sym) (S : K → List Sym)
    (hS : S src = []) :
    StepsTo M 1 ⟨some (emb ()), σ, S⟩ ⟨some exit, none, S⟩ := by
  have e : Function.update S src ([] : List Sym) = S := by
    funext k
    by_cases h : k = src
    · subst h; simp [hS]
    · simp [h]
  exact one_at (hI ()) (by simp [unloadFrag, TM2.stepAux, hS, e])

theorem u_some (hI : Inst M (unloadFrag src ds) emb exit) (hn : ds.Nodup) (σ : Option Sym)
    (S : K → List Sym) (x : Sym) (C' : List Sym) (hS : S src = x :: C') :
    StepsTo M 1 ⟨some (emb ()), σ, S⟩
      ⟨some (emb ()), some x, pushesF ds x (Function.update S src C')⟩ :=
  one_at (hI ()) (by simp [unloadFrag, TM2.stepAux, stepAux_pushAll _ hn, hS])

theorem unload_loop (hI : Inst M (unloadFrag src ds) emb exit) (hn : ds.Nodup) (hs : src ∉ ds) :
    ∀ (C : List Sym) (σ : Option Sym) (S : K → List Sym), S src = C →
      StepsTo M (C.length + 1) ⟨some (emb ()), σ, S⟩ ⟨some exit, none, unFin src ds C S⟩ := by
  intro C
  induction C with
  | nil =>
    intro σ S hS
    have h := u_none hI σ S hS
    have e : unFin src ds [] S = S := by
      funext k
      by_cases h1 : k = src
      · subst h1; simp [unFin, hS]
      · simp [unFin, h1]
    rw [e]; simpa using h
  | cons x C ih =>
    intro σ S hS
    have h1 := u_some hI hn σ S x C hS
    have h2 := ih (some x) (pushesF ds x (Function.update S src C)) (by simp [pushesF, hs])
    have key : unFin src ds C (pushesF ds x (Function.update S src C)) = unFin src ds (x :: C) S := by
      funext k
      by_cases h1 : k = src
      · subst h1; simp [unFin]
      · by_cases h2 : k ∈ ds
        · simp [unFin, pushesF, h1, h2]
        · simp [unFin, pushesF, h1, h2]
    rw [key] at h2
    have e : (x :: C).length + 1 = 1 + (C.length + 1) := by simp; omega
    rw [e]
    exact h1.trans h2

end unloadlemmas

/-- Unloading: `|C| + 1` steps. -/
theorem unload_reach {src : K} {ds : List K} (hn : ds.Nodup) (hs : src ∉ ds) (σ : Option Sym)
    (S : K → List Sym) (C : List Sym) (hS : S src = C) :
    Reach (unloadFrag src ds) (C.length + 1) σ S none (unFin src ds C S) := by
  intro Λ M emb exit hI
  exact unload_loop hI hn hs C σ S hS

end

end TM2Q
end LonelyCx
