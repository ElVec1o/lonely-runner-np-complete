# Deciding loneliness is NP-complete

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.1.0 (earlier versions: 1.0.0 and 1.0.1, both 2026-12-22). Not peer reviewed.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

## Abstract

For a finite set V of positive integers let ML(V) = max over real t of min over v in V of the distance from tv to
the nearest integer; the Lonely Runner Conjecture asserts ML(V) >= 1/(|V|+1). With binary speeds, deciding
ML(V) >= delta is in NP, and NP-complete for every fixed rational delta in (0,1/2), also strictly, and for
thresholds 1/ceil(|V|^gamma), gamma < 1; at delta = 1/2 it is in P. Deciding whether ML(V) = delta, with delta
part of the input, is DP-complete. Unless P = NP, ML cannot be approximated within any constant factor, nor within
the factor |V|^(1/5-epsilon), and gaps between thresholds in (1/4,1/2) are NP-hard (additive error below 1/8).
Hardness persists for pairwise coprime speeds and thresholds in (3/8,1/2). It is weak: a pseudo-polynomial
algorithm exists. Nothing here bears on the truth of the conjecture. The correctness of the reduction behind the
fixed-threshold hardness (not its complexity bounds) is machine-checked in Lean 4. The paper is in `paper/`.

## What is proved and what is not

The paper's section "Formal verification" is authoritative; the summary below follows it. Three Lean files are in
this repository, all unchanged since version 1.0.1. No file contains `sorry` or `native_decide`, none adds an axiom;
the theorems named in the paper depend exactly on `propext`, `Classical.choice`, `Quot.sound`
(except `RSys.div_forms` in `LonelyNPRegime.lean`, which uses `propext` and `Quot.sound`).

Machine-checked in Lean 4 with Mathlib:

- `LonelyNP.lean` (2149 lines) and `LonelyNPSharp.lean` (1713 lines): the combinatorial core of the NP-membership
  (`lonely_endpoint`, `lonely_of_endpoint`, `lonely_iff_verify`), the block and chain lemmas on the range
  1/(K+2) <= delta < 1/(K+1), and the correctness of the PARTITION reduction in its closed and strict forms for every
  rational delta in (0,1/2) (`reduction_all_delta`; `strict_all_delta`, for the scaled instance q*a_i).
- `LonelyNPRegime.lean` (1311 lines): belongs to the companion paper on the conjecture scale (thresholds c/(n+1)),
  which is in preparation; it stays in this repository for continuity with version 1.0.1. Paper A uses only two
  results of it as ingredients, the clock lemma (`clock_lemma`) and the dictionary for systems of incongruences
  (`RSys.regime_complete_N`, `RSys.regime_complete`, `RSys.regime_sound`) with the 3-SAT passage
  (`CNFData.sat_iff_solves`). None of the statements of the sections on exact values, inapproximability and coprime
  speeds is itself formalised.

Not formalised (paper proofs, reviewed line by line by a second run and tested by exact computation, not
machine-checked):

- Everything of complexity-theoretic nature: polynomial-time computability of the constructed sets, size and
  bit-length bounds, NP membership, NP-, coNP- and DP-hardness and DP-membership as complexity-class statements, and
  all corollaries. No cost model is used in Lean; only combinatorial equivalences are checked.
- The chain lemma as a single lemma on the wider window 1/(K+3) < delta < 1/(K+1) (Lean has the two-lemma form on
  1/(K+2) <= delta < 1/(K+1)); the literal strict version with T = q(A+1) and unscaled a_i (the scaled form is
  formalised); the closed-form depths; the shrinking-threshold theorem; the gap theorem and its corollary.
- Everything of the sections on DP-completeness, inapproximability (long clock, the gap on (1/4,1/2), amplification)
  and pairwise coprime speeds, including the imported Label Cover theorem.
- The remarks (pseudo-polynomial bound, delta = 1/2, shifted version, fixed n, parameterisations, all starting
  configurations).

The exact checks in `checks/` are finite tests of all-parameter statements; they are not proofs, and their "no"
answers are exhaustive searches that are validated but not certified. The paper lists in its appendix what was not
run (for example the real parameters of the polynomial-size inapproximability construction and the real coprime
reduction are out of reach of any exact decider).

## Contents

- `lean/` : Lean 4 sources (`LonelyRunnerNP/LonelyNP.lean`, `LonelyRunnerNP/LonelyNPSharp.lean`,
  `LonelyRunnerNP/LonelyNPRegime.lean`), `CheckAxioms.lean`, `lakefile.toml`, `lean-toolchain` (Lean v4.30.0),
  `lake-manifest.json` (Mathlib v4.30.0).
- `checks/` : Rust sources of the exact checks and a few small logs; `checks/README.md` maps each program to the
  statement of the paper it supports. New in 1.1.0: the programs for the exact-value, inapproximability, coprime-speeds,
  closed-form-depth and all-starting-configurations statements.
- `paper/` : the paper (`paper.tex`, `paper.pdf`, 38 pages); `paper/archive/paper_v1.0.1.pdf` is the paper of version 1.0.1.
- `build-record/` : logs of the clean checks of 1.0.0 and 1.0.1 (compiler output, axioms, peak memory), `CHANGES.txt`.
  The Lean files were not rebuilt for 1.1.0 because they are byte-identical to those of 1.0.1.
- `scripts/check_lean.sh` : recompile the Lean files with raw `lean`.
- `SHA256SUMS` : checksums of all files.

## Rebuilding the Lean files

Needs Lean v4.30.0 (via `elan`, from `lean/lean-toolchain`) and Mathlib at tag v4.30.0 with built oleans.
One Lean process needs about 3.5 GB (measured peak in version 1.0.1: see `build-record/v1.0.1/SUMMARY.txt`).

Either `cd lean && lake exe cache get && lake build LonelyRunnerNP` (one Lean worker per core is started by
default; on a small machine build the modules one after the other, `lake build LonelyRunnerNP.LonelyNP` first, then
`LonelyNPSharp`, then `LonelyNPRegime`), or, with an existing Mathlib project `PROJ`, `scripts/check_lean.sh PROJ`,
which compiles `LonelyNP`, `LonelyNPSharp`, `LonelyNPRegime` and `CheckAxioms` in sequence with raw `lean`. The expected
output of `CheckAxioms.lean` is, for every listed theorem, `depends on axioms: [propext, Classical.choice, Quot.sound]`;
the recorded run is in `build-record/axioms.out`. The source files are copies of files of a larger development tree;
the only changes are import lines (see `build-record/CHANGES.txt`).

## Running the checks

See `checks/README.md`. Short form: `rustc -O -C overflow-checks=on checks/<dir>/<file>.rs` for the single-file
programs; `cargo build --release --offline` in `checks/exact_bignum`, `checks/revised_constructions/part` (needs the
four `num-*` crates) and `rustc -O -C overflow-checks=on checks/revised_constructions_review/src/main.rs` (multi-module).

## AI disclosure

Anthropic's Claude models were used for much of the work: constructions and write-ups of proofs, line-by-line review
runs, the Lean 4 files, the Rust checks, and literature and bibliographic checks (with the limits stated in the
paper). No AI system is an author. The author, Vico Bonfioli, directed the work, selected the results and takes
responsibility for the text and the code. The proofs have not been refereed by a human referee; only the parts listed
above have been machine-checked.

## Citation and version history

- 1.0.0, 2026-12-22: https://doi.org/10.5281/zenodo.25525018 (`LonelyNP.lean`, `LonelyNPSharp.lean`, first paper).
- 1.0.1, 2026-12-22: https://doi.org/10.5281/zenodo.25526944 (adds `LonelyNPRegime.lean`, further exact checks, revised paper).
- 1.1.0 (this release): Paper A, 38 pages, with title "Deciding loneliness is NP-complete: exact values,
  inapproximability and coprime speeds": DP-completeness of the exact value, inapproximability within every constant
  and within n^(1/5-epsilon), the gap on (1/4,1/2), pairwise coprime speeds, closed-form depths and further revisions of
  the constructions; new exact checks (see `checks/README.md`). DOI to be added after archiving.

Concept DOI for all versions: https://doi.org/10.5281/zenodo.25525017. See `CITATION.cff`.
No priority claim is made.
