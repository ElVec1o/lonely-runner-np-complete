# Deciding loneliness is NP-complete

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.0.0, 2026-12-23. Not peer reviewed.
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
NP-complete. All hardness is of the weak kind: the problem is solvable in time polynomial in |V|, max V and the
bit length of delta. Nothing here bears on the truth of the conjecture. The paper is in `paper/` (to be added
before release).

## What is proved and what is not

The paper's section "Formal verification" states the scope as follows (quoted from `paper/paper.tex`):

> Part of the argument has been checked in Lean 4 with Mathlib. The section on thresholds c/(n+1)
> (Section regime: Lemma clock, Proposition regime, Theorem regime, Corollary regime and the remarks) is not
> formalised in Lean; none of the files below contains any of it. The Lean work is in two files of the same
> project: `LonelyNP.lean` (2149 lines, importing Mathlib only) and `LonelyNPSharp.lean` (1713 lines, importing
> Mathlib and `LonelyNP`; it extends the first file and does not edit it). Neither file contains `sorry` or
> `native_decide`, and neither adds an axiom; both were built with `lake` in the development project, and both compile, together with a small file of `#print axioms` commands, with the plain `lean` compiler from a clean standalone copy (the `lakefile` of this repository was not run).

and

> What is not formalised. (i) Everything of complexity-theoretic nature: polynomial-time computability of V,
> polynomial size and bit-length bounds, NP membership and NP-hardness as complexity-class statements, the
> corollaries (Turing reductions, coNP); no cost model is used, only the combinatorial equivalences are
> machine-checked. (ii) [the single chain lemma on the window 1/(K+3) < delta < 1/(K+1)] ... (viii) Everything
> in Section regime ... no Lean statement about the 3-SAT reduction exists.

In short, the Lean files prove the combinatorial core: the NP-membership core (`lonely_endpoint`,
`lonely_of_endpoint`, `lonely_iff_verify`), the block and chain lemmas, and the correctness of the PARTITION reduction in its closed
and strict forms for every rational delta in (0,1/2) (`reduction_all_delta`, `strict_all_delta`; the strict form
for the scaled instance q*a_i). The complexity-class statements, the gap and shrinking-threshold theorems, the
single chain lemma on the wider window, and the whole 3-SAT reduction at thresholds c/(|V|+1) are paper proofs,
reviewed by hand and tested by exact computation, not machine-checked. The exact checks are finite tests of
all-parameter statements; they are not proofs. See the paper for the complete list.

## Contents

- `lean/` : Lean 4 sources (`LonelyRunnerNP/LonelyNP.lean`, `LonelyRunnerNP/LonelyNPSharp.lean`),
  `CheckAxioms.lean`, `lakefile.toml`, `lean-toolchain` (Lean v4.30.0), `lake-manifest.json` (Mathlib v4.30.0).
- `checks/` : Rust sources of the exact checks behind the computational section; `checks/README.md`.
- `paper/` : the paper (placeholder until release).
- `build-record/` : logs of the clean check (compiler output, axioms, peak memory), `CHANGES.txt`.
- `scripts/check_lean.sh` : recompile the Lean files with raw `lean`.
- `SHA256SUMS` : checksums of all files.

## Rebuilding the Lean files

Needs Lean v4.30.0 (via `elan`, from `lean/lean-toolchain`) and Mathlib at tag v4.30.0 with built oleans.
One Lean process needs about 3.5 GB (measured peak: 3.4 GB for each of the two files).

Either `cd lean && lake exe cache get && lake build LonelyRunnerNP` (one Lean worker per core is started by
default; on a small machine build the two modules one after the other, `lake build LonelyRunnerNP.LonelyNP`
first), or, with an existing Mathlib project `PROJ`, `scripts/check_lean.sh PROJ`, which compiles
`LonelyNP`, `LonelyNPSharp` and `CheckAxioms` in sequence with raw `lean`. The expected output of
`CheckAxioms.lean` is, for every listed theorem, `depends on axioms: [propext, Classical.choice, Quot.sound]`;
the recorded run is in `build-record/axioms.out`. The two source files are copies of files of a larger
development tree; the only change is one import line (see `build-record/CHANGES.txt`).

## Running the checks

See `checks/README.md`. Short form: `rustc -O -C overflow-checks=on checks/<dir>/<file>.rs` for the single-file
programs, `cargo build --release --offline` in `checks/exact_bignum` (needs the four `num-*` crates).

## AI disclosure

Anthropic's Claude models were used for much of the work: constructions and write-ups of proofs, line-by-line
review runs, the Lean 4 files, the Rust checks, and literature and bibliographic checks (with the limits stated
in the paper). No AI system is an author. The author directed the work, selected the results and takes
responsibility for the text and the code. The proofs have not been refereed; only the parts listed above have
been machine-checked.

## Citation

Archived release v1.0.0: https://doi.org/10.5281/zenodo.25525018 (concept DOI for all versions: https://doi.org/10.5281/zenodo.25525017). See `CITATION.cff`.
to be confirmed. No priority claim is made.
