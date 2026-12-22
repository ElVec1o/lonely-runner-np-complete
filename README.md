# Deciding loneliness is NP-complete

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.0.1 (version 1.0.0 was released 2026-12-22, DOI 10.5281/zenodo.25525018). Not peer reviewed.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

## Abstract

For a finite set V of positive integers ("speeds") let ML(V) be the largest value of min over v in V of the
distance from t*v to the nearest integer, taken over all real t. The Lonely Runner Conjecture says
ML(V) >= 1/(|V|+1). The paper studies the decision problem LONELY: given V in binary and a rational delta, is
ML(V) >= delta? It shows that LONELY is in NP and is NP-complete for every fixed rational delta in (0, 1/2)
(polynomial at delta = 1/2), that the same holds for the strict question ML(V) > delta, that hardness persists
for thresholds shrinking like |V|^(-gamma), gamma < 1, that distinguishing ML(V) >= delta from ML(V) < delta' is
NP-hard in a range of thresholds (so ML cannot be approximated within a factor below 5/3 unless P = NP), and, by a
separate reduction from 3-SAT, that for every fixed rational c > 1 the question "is ML(V) >= c/(|V|+1)?" is
NP-complete. Under SETH the classical O(n^2 max V) algorithm cannot be improved in its dependence on max V
(for fixed c > 1); a good time is found in polynomial time for delta <= 1/(2n) (search version, with a TFNP
statement under the conjecture); and a barrier proposition limits the clock method to c = 1 + Omega(1/log(bit length)).
All hardness is of the weak kind: the problem is solvable in time polynomial in |V|, max V and the
bit length of delta. Nothing here bears on the truth of the conjecture. The paper is in `paper/`.

## What is proved and what is not

Version 1.0.1 adds a third Lean file, `LonelyNPRegime.lean` (1311 lines), for the section of the paper on thresholds
c/(n+1). The scope statements below describe the Lean files; the paper's section "Formal verification" is
authoritative and may be worded differently.

Machine-checked in Lean 4 with Mathlib (no `sorry`, no `native_decide`, no added axiom; every main theorem depends on
exactly `propext`, `Classical.choice`, `Quot.sound`, except `RSys.div_forms`, which uses `propext` and `Quot.sound`):

- `LonelyNP.lean` (2149 lines) and `LonelyNPSharp.lean` (1713 lines): the combinatorial core of the NP-membership
  (`lonely_endpoint`, `lonely_of_endpoint`, `lonely_iff_verify`), the block and chain lemmas, and the correctness of
  the PARTITION reduction in its closed and strict forms for every rational delta in (0,1/2) (`reduction_all_delta`,
  `strict_all_delta`; the strict form for the scaled instance q*a_i).
- `LonelyNPRegime.lean` (1311 lines, new in 1.0.1): the clock lemma (`clock_lemma`); the core proposition for a system
  of incongruences, completeness with an explicit time (`RSys.regime_complete_N`, `RSys.regime_complete`), soundness
  (`RSys.regime_sound`), the equivalence at 1/M and at the threshold 1/M - 1/M^3 (`RSys.regime_iff`,
  `RSys.regime_iff_dstar`), the upper bound ML(V) <= 1/M without a supremum (`RSys.not_lonely_above`), the agreement
  of the integer-division forms of the speeds with the division-free forms used in the definitions
  (`RSys.div_forms`); the 3-SAT passage for clauses of arbitrary width, with the width-3 case as a special case
  (`CNFData.sat_iff_solves`, `CNFData.cnf_regime`), stated with explicit size hypotheses on the primes and moduli; and the
  consistency of padding (`RSys.pad_complete`, `RSys.pad_sound`, `RSys.pad_iff`).

Not formalised (paper proofs, reviewed by hand and tested by exact computation, not machine-checked):

- Everything of complexity-theoretic nature: polynomial-time computability of the constructed sets, polynomial size and
  bit-length bounds, NP membership and NP-hardness as complexity-class statements, the corollaries (Turing reductions,
  coNP). No cost model is used in Lean; only the combinatorial equivalences are checked.
- The gap and shrinking-threshold theorems, the single chain lemma on the wider window, Theorem F (fine-grained
  optimality), the search and TFNP propositions and the barrier proposition.
- For the section on thresholds c/(n+1): the choice of h and of the constants and the existence of the primes, the size
  requirements, the count |V|+1 = cM and the padding count, the theorem as a complexity statement, the corollary parts
  and the remark on covering systems (the dictionary itself is `RSys.regime_iff_dstar`). The 3-SAT passage in Lean takes
  any admissible choice of primes; a lemma tying it to a concrete choice is not in the file.
- Anything in the paper added after these files were written (see the paper for the complete list).

The exact checks in `checks/` are finite tests of all-parameter statements; they are not proofs.

## Contents

- `lean/` : Lean 4 sources (`LonelyRunnerNP/LonelyNP.lean`, `LonelyRunnerNP/LonelyNPSharp.lean`,
  `LonelyRunnerNP/LonelyNPRegime.lean`),
  `CheckAxioms.lean`, `lakefile.toml`, `lean-toolchain` (Lean v4.30.0), `lake-manifest.json` (Mathlib v4.30.0).
- `checks/` : Rust sources of the exact checks behind the computational section; `checks/README.md`.
- `paper/` : the paper.
- `build-record/` : logs of the clean check of 1.0.0 (compiler output, axioms, peak memory), `CHANGES.txt`;
  `build-record/v1.0.1/` : the same for 1.0.1 (four modules).
- `scripts/check_lean.sh` : recompile the Lean files with raw `lean`.
- `SHA256SUMS` : checksums of all files.

## Rebuilding the Lean files

Needs Lean v4.30.0 (via `elan`, from `lean/lean-toolchain`) and Mathlib at tag v4.30.0 with built oleans.
One Lean process needs about 3.5 GB (measured peak in version 1.0.1: see `build-record/v1.0.1/SUMMARY.txt`; about 3.4 GB for each of the first two files).

Either `cd lean && lake exe cache get && lake build LonelyRunnerNP` (one Lean worker per core is started by
default; on a small machine build the two modules one after the other, `lake build LonelyRunnerNP.LonelyNP`
first, then `LonelyNPSharp`, then `LonelyNPRegime`), or, with an existing Mathlib project `PROJ`, `scripts/check_lean.sh PROJ`, which compiles
`LonelyNP`, `LonelyNPSharp`, `LonelyNPRegime` and `CheckAxioms` in sequence with raw `lean`. The expected output of
`CheckAxioms.lean` is, for every listed theorem, `depends on axioms: [propext, Classical.choice, Quot.sound]`;
the recorded run is in `build-record/axioms.out`. The three source files are copies of files of a larger
development tree; the only changes are import lines (see `build-record/CHANGES.txt`).

## Running the checks

See `checks/README.md`. Short form: `rustc -O -C overflow-checks=on checks/<dir>/<file>.rs` for the single-file
programs, `cargo build --release --offline` in `checks/exact_bignum` (needs the four `num-*` crates).

## AI disclosure

Anthropic's Claude models were used for much of the work: constructions and write-ups of proofs, line-by-line
review runs, the Lean 4 files, the Rust checks, and literature and bibliographic checks (with the limits stated
in the paper). No AI system is an author. The author directed the work, selected the results and takes
responsibility for the text and the code. The proofs have not been refereed; only the parts listed above have
been machine-checked.

## Citation and version history

- 1.0.0, 2026-12-22: archived release, https://doi.org/10.5281/zenodo.25525018.
- 1.0.1, 2026-12-22: adds `LonelyNPRegime.lean`, further exact checks, and the revised paper (fine-grained optimality, search version, barrier). Version DOI: https://doi.org/10.5281/zenodo.25526944 (concept DOI for all versions: https://doi.org/10.5281/zenodo.25525017).

Concept DOI for all versions: https://doi.org/10.5281/zenodo.25525017. See `CITATION.cff`.
No priority claim is made.
