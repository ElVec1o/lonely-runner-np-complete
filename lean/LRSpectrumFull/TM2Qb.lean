/-
# TM2 routine library, part 2: move, drop, dup as counted fragments (Stage III block 1)

STATUS: Stage III block 1; part of the Stage III development: the final statements PT.tm2, PTime.tm2, InNP.tm2 against Mathlib's Turing.TM2ComputableInPolyTime are in TM2U.lean; Mathlib's definition is taken as the meaning of polynomial time; single-tape simulation and Karp reductions are not formalised.

Built from the generic `readFrag` / `unloadFrag` of `TM2Q`:

* `moveFrag a b c d` (= read a d [c] ; unload c [b]): moves one encoded value from `a` to `b`;
  EXACTLY `3 |ser v| + 3` steps, the same count as the pilot `TM2P.move_steps`.
* `dropFrag a c d` (= read a d [c] ; unload c []): pops one encoded value off `a` and discards it;
  exactly `3 |ser v| + 3` steps.
* `dupFrag a c d e` (= read a d [c, e] ; unload c [a] ; unload e [a]): `a = ser v ++ R` becomes
  `a = ser v ++ ser v ++ R`; exactly `4 |ser v| + 4` steps; scratch stacks `c d e` empty before AND after.

Every statement is for an arbitrary entry local state `σ` and arbitrary stacks `S`; the exit state is
`none`; the final stacks are `Function.update` of `S` on the named stacks, so every other stack is
unchanged.  The `*_halts` corollaries append `haltFrag` (one more step; the halting convention).
-/
import LRSpectrumFull.TM2Q

namespace LonelyCx
namespace TM2Q

open Turing LonelyCx.TM2P

section
variable {K : Type} [DecidableEq K]

def moveFrag (a b c d : K) : Frag K := seqFrag (readFrag a d [c]) (unloadFrag c [b])

def dropFrag (a c d : K) : Frag K := seqFrag (readFrag a d [c]) (unloadFrag c [])

def dupFrag (a c d e : K) : Frag K :=
  seqFrag (readFrag a d [c, e]) (seqFrag (unloadFrag c [a]) (unloadFrag e [a]))

/-- Move one encoded value from `a` to `b`: exactly `3 |ser v| + 3` steps. -/
theorem move_reach {a b c d : K} (h : Distinct a b c d) (v : D) (R : List Sym) (σ : Option Sym)
    (S : K → List Sym) (hSa : S a = ser v ++ R) (hSc : S c = []) (hSd : S d = []) :
    Reach (moveFrag a b c d) (3 * (ser v).length + 3) σ S none
      (Function.update (Function.update S a R) b (ser v ++ S b)) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  have hr := read_reach (ds := [c]) (by simp) (by simpa using hac) (by simpa using hcd.symm) had
    v R σ S hSa hSd
  have hc : rdFin a d [c] R (ser v) S c = (ser v).reverse := by
    simp [rdFin, hac.symm, hcd, hSc]
  have hu := unload_reach (src := c) (ds := [b]) (by simp) (by simpa using hbc.symm) none
    (rdFin a d [c] R (ser v) S) _ hc
  have hs := hr.seq hu
  have e : unFin c [b] (ser v).reverse (rdFin a d [c] R (ser v) S)
      = Function.update (Function.update S a R) b (ser v ++ S b) := by
    funext k
    by_cases h1 : k = c
    · subst h1; simp [unFin, hSc, hab, hac.symm, hbc.symm]
    · by_cases h2 : k = a
      · subst h2; simp [unFin, rdFin, h1, hab, had, hac]
      · by_cases h3 : k = b
        · subst h3; simp [unFin, rdFin, h1, h2, hbd, hbd.symm]
        · by_cases h4 : k = d
          · subst h4; simp [unFin, rdFin, h1, h2, h3, hSd]
          · simp [unFin, rdFin, h1, h2, h3, h4]
  rw [e] at hs
  exact hs.cast (by simp; omega)

/-- Drop (discard) one encoded value from `a`: exactly `3 |ser v| + 3` steps. -/
theorem drop_reach {a c d : K} (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (v : D) (R : List Sym)
    (σ : Option Sym) (S : K → List Sym) (hSa : S a = ser v ++ R) (hSc : S c = [])
    (hSd : S d = []) :
    Reach (dropFrag a c d) (3 * (ser v).length + 3) σ S none (Function.update S a R) := by
  have hr := read_reach (ds := [c]) (by simp) (by simpa using hac) (by simpa using hcd.symm) had
    v R σ S hSa hSd
  have hc : rdFin a d [c] R (ser v) S c = (ser v).reverse := by
    simp [rdFin, hac.symm, hcd, hSc]
  have hu := unload_reach (src := c) (ds := []) (by simp) (by simp) none
    (rdFin a d [c] R (ser v) S) _ hc
  have hs := hr.seq hu
  have e : unFin c [] (ser v).reverse (rdFin a d [c] R (ser v) S) = Function.update S a R := by
    funext k
    by_cases h1 : k = c
    · subst h1; simp [unFin, hSc, hac.symm]
    · by_cases h2 : k = a
      · subst h2; simp [unFin, rdFin, h1]
      · by_cases h4 : k = d
        · subst h4; simp [unFin, rdFin, h1, h2, hSd]
        · simp [unFin, rdFin, h1, h2, h4]
  rw [e] at hs
  exact hs.cast (by simp; omega)

/-- Duplicate the encoded value on top of `a`: exactly `4 |ser v| + 4` steps; the scratch stacks
`c d e` must be empty before and are empty after. -/
theorem dup_reach {a c d e : K} (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) (v : D) (R : List Sym) (σ : Option Sym) (S : K → List Sym)
    (hSa : S a = ser v ++ R) (hSc : S c = []) (hSd : S d = []) (hSe : S e = []) :
    Reach (dupFrag a c d e) (4 * (ser v).length + 4) σ S none
      (Function.update S a (ser v ++ (ser v ++ R))) := by
  have hr := read_reach (ds := [c, e]) (by simp [hce]) (by simp [hac, hae])
    (by simp [hcd.symm, hde]) had v R σ S hSa hSd
  have hc : rdFin a d [c, e] R (ser v) S c = (ser v).reverse := by
    simp [rdFin, hac.symm, hcd, hSc]
  have he : rdFin a d [c, e] R (ser v) S e = (ser v).reverse := by
    simp [rdFin, hae.symm, hde.symm, hSe]
  have hu1 := unload_reach (src := c) (ds := [a]) (by simp) (by simpa using hac.symm) none
    (rdFin a d [c, e] R (ser v) S) _ hc
  have he2 : unFin c [a] (ser v).reverse (rdFin a d [c, e] R (ser v) S) e = (ser v).reverse := by
    simp [unFin, hce.symm, hae.symm, he]
  have hu2 := unload_reach (src := e) (ds := [a]) (by simp) (by simpa using hae.symm) none
    (unFin c [a] (ser v).reverse (rdFin a d [c, e] R (ser v) S)) _ he2
  have hs := hr.seq (hu1.seq hu2)
  have eq : unFin e [a] (ser v).reverse
        (unFin c [a] (ser v).reverse (rdFin a d [c, e] R (ser v) S))
      = Function.update S a (ser v ++ (ser v ++ R)) := by
    funext k
    by_cases h1 : k = e
    · subst h1; simp [unFin, hSe, hae.symm]
    · by_cases h2 : k = c
      · subst h2; simp [unFin, h1, hSc, hac.symm]
      · by_cases h3 : k = a
        · subst h3; simp [unFin, rdFin, h1, h2, hSa]
        · by_cases h4 : k = d
          · subst h4; simp [unFin, rdFin, h1, h2, h3, hSd]
          · simp [unFin, rdFin, h1, h2, h3, h4]
  rw [eq] at hs
  exact hs.cast (by simp; omega)

/-! ## With the halting convention -/

theorem move_halts {a b c d : K} (h : Distinct a b c d) (v : D) (R : List Sym) (σ : Option Sym)
    (S : K → List Sym) (hSa : S a = ser v ++ R) (hSc : S c = []) (hSd : S d = []) :
    Halts (seqFrag (moveFrag a b c d) haltFrag) (3 * (ser v).length + 3 + 1) σ S
      (Function.update (Function.update S a R) b (ser v ++ S b)) :=
  (move_reach h v R σ S hSa hSc hSd).seq_halts (haltFrag_halts none _)

theorem drop_halts {a c d : K} (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (v : D) (R : List Sym)
    (σ : Option Sym) (S : K → List Sym) (hSa : S a = ser v ++ R) (hSc : S c = [])
    (hSd : S d = []) :
    Halts (seqFrag (dropFrag a c d) haltFrag) (3 * (ser v).length + 3 + 1) σ S
      (Function.update S a R) :=
  (drop_reach hac had hcd v R σ S hSa hSc hSd).seq_halts (haltFrag_halts none _)

theorem dup_halts {a c d e : K} (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) (v : D) (R : List Sym) (σ : Option Sym) (S : K → List Sym)
    (hSa : S a = ser v ++ R) (hSc : S c = []) (hSd : S d = []) (hSe : S e = []) :
    Halts (seqFrag (dupFrag a c d e) haltFrag) (4 * (ser v).length + 4 + 1) σ S
      (Function.update S a (ser v ++ (ser v ++ R))) :=
  (dup_reach hac had hae hcd hce hde v R σ S hSa hSc hSd hSe).seq_halts (haltFrag_halts none _)

/-- As a standalone machine (labels `(RL ⊕ Unit) ⊕ ...`), `dup` then halt: exact count and the
halted configuration (label `none`, local state `none`). -/
theorem dup_run {a c d e : K} (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) (v : D) (R : List Sym) (σ : Option Sym) (S : K → List Sym)
    (hSa : S a = ser v ++ R) (hSc : S c = []) (hSd : S d = []) (hSe : S e = []) :
    StepsTo ((seqFrag (dupFrag a c d e) haltFrag).body id (seqFrag (dupFrag a c d e) haltFrag).entry)
      (4 * (ser v).length + 4 + 1)
      ⟨some (seqFrag (dupFrag a c d e) haltFrag).entry, σ, S⟩
      ⟨none, none, Function.update S a (ser v ++ (ser v ++ R))⟩ :=
  (dup_halts hac had hae hcd hce hde v R σ S hSa hSc hSd hSe).run

end

end TM2Q
end LonelyCx

open LonelyCx.TM2Q in
#print axioms move_reach
open LonelyCx.TM2Q in
#print axioms drop_reach
open LonelyCx.TM2Q in
#print axioms dup_reach
open LonelyCx.TM2Q in
#print axioms dup_run
