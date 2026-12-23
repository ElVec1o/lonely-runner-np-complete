# Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.2.1 (2026-12-23). Earlier versions: 1.0.0, 1.0.1 and 1.2.0 (all 2026-12-22).
Not peer reviewed; no human referee has read these papers. Licence: code Apache-2.0, papers and text CC-BY-4.0 (see `LICENSE.md`).

## What this archive is

For a finite set V of positive integers let ML(V) = max over real t of min over v in V of the distance from tv to the
nearest integer; the Lonely Runner Conjecture asserts ML(V) >= 1/(|V|+1). The archive holds two long papers on the
computational complexity of deciding ML(V) >= delta with binary speeds, the Lean 4 sources that check part of the arguments,
the Rust programs and logs of exact computational checks, and two index files. Nothing here bears on the truth of the
conjecture. The long papers are archived long versions; short papers will follow as separate repositories.

- Paper A (`paper/long-A.pdf`, 69 pages): NP-completeness for every fixed rational delta in (0,1/2), also strict and for
  thresholds 1/ceil(|V|^gamma); DP-completeness of the exact value; inapproximability; gaps in (1/4,1/2); pairwise coprime
  speeds; a Pi_2-hardness result for all starting positions modulo a result of Haviv and Regev. The hardness is weak: a
  pseudo-polynomial algorithm exists.
- Paper B (`paper/long-B.pdf`, 64 pages): thresholds at the scale of the conjecture, a search version, pinned instances and
  windows, and the spectrum near the bound.

## Structure

- `paper/` : `long-A.tex`, `long-A.pdf`, `long-B.tex`, `long-B.pdf`; `archive/paper_v1.0.1.pdf` is the paper of version 1.0.1.
- `lean/` : the Lean 4 project. `lean/LRSpectrumFull/` holds 53 files (52 modules and `AxiomAudit.lean`), `lean/LRSpectrumFull.lean`
  imports all of them, `CheckAxioms.lean` is the `#print axioms` file of version 1.0.x, `lakefile.toml`, `lean-toolchain`
  (Lean v4.30.0) and `lake-manifest.json` (Mathlib v4.30.0). The Lean files are byte-identical to the files of the development tree; three comment lines
  (`LonelyNPPin.lean` lines 623 and 1073, `CxRed.lean` line 662) are historic comments naming internal review runs; code unchanged.
- `checks/` : Rust sources of the exact checks and small logs; `checks/README.md` says what each program checks.
- `RESULTS.md` : one row per numbered statement of the two papers with its hypotheses, status, imports, location and related work.
  `PROVENANCE.md` : how the results were produced and checked, run by run, what was not run, and what was not read.
- `build-record/` : logs of the clean checks of 1.0.0 and 1.0.1 and `CHANGES.txt`. `scripts/check_lean.sh`, `scripts/set_release_date.sh` (release bookkeeping), `SHA256SUMS`.

## The 53 Lean files (`lean/LRSpectrumFull/`, line counts by `wc -l`)

| File | Lines |
|---|---|
| `AxiomAudit.lean` | 94 |
| `CxBSM.lean` | 368 |
| `CxBSM2.lean` | 345 |
| `CxBSM3.lean` | 321 |
| `CxBSM3b.lean` | 447 |
| `CxBSM3c.lean` | 400 |
| `CxBSM4.lean` | 357 |
| `CxBSM4b.lean` | 140 |
| `CxCore.lean` | 975 |
| `CxCost.lean` | 309 |
| `CxGap.lean` | 703 |
| `CxGap2.lean` | 308 |
| `CxGap3.lean` | 615 |
| `CxGap4.lean` | 388 |
| `CxGap5.lean` | 279 |
| `CxGap5b.lean` | 297 |
| `CxGap5c.lean` | 208 |
| `CxGap5d.lean` | 434 |
| `CxGapExp.lean` | 230 |
| `CxLib.lean` | 249 |
| `CxNP.lean` | 429 |
| `CxRed.lean` | 713 |
| `LonelyNP.lean` | 2149 |
| `LonelyNPCert10.lean` | 283 |
| `LonelyNPCert10Data.lean` | 835 |
| `LonelyNPCnf.lean` | 147 |
| `LonelyNPCnf2.lean` | 191 |
| `LonelyNPCop110.lean` | 33 |
| `LonelyNPCoprime.lean` | 715 |
| `LonelyNPDP.lean` | 657 |
| `LonelyNPDP2.lean` | 938 |
| `LonelyNPFixed.lean` | 176 |
| `LonelyNPGap.lean` | 1295 |
| `LonelyNPGap2.lean` | 1016 |
| `LonelyNPHunter.lean` | 170 |
| `LonelyNPHunter2.lean` | 337 |
| `LonelyNPHunter3.lean` | 128 |
| `LonelyNPHunter4.lean` | 220 |
| `LonelyNPNS.lean` | 397 |
| `LonelyNPNS2.lean` | 541 |
| `LonelyNPNS2b.lean` | 400 |
| `LonelyNPNS2c.lean` | 346 |
| `LonelyNPPin.lean` | 1229 |
| `LonelyNPReg2.lean` | 330 |
| `LonelyNPReg2b.lean` | 509 |
| `LonelyNPRegime.lean` | 1311 |
| `LonelyNPSearch.lean` | 112 |
| `LonelyNPSearch2.lean` | 443 |
| `LonelyNPSharp.lean` | 1713 |
| `LonelyNPWide.lean` | 641 |
| `LonelyNPWindow.lean` | 306 |
| `LonelySpec.lean` | 435 |
| `LonelySpec2.lean` | 214 |
| total (53 files) | 26826 |

## Checking the Lean files and the audit

Needs Lean v4.30.0 (via `elan`, from `lean/lean-toolchain`) and Mathlib at tag v4.30.0 with built oleans. One Lean process of
this project was measured at 4 to 10 GB (single module builds up to 10.2 GB); do not run a bare `lake build` on a small machine.

1. Build the modules one after the other, in dependency order, for instance `cd lean && lake build LRSpectrumFull.LonelyNP`, then
   the next module, and so on, or with an existing Mathlib project `PROJ` run `scripts/check_lean.sh PROJ` (raw `lean`, one
   process at a time, in dependency order).
2. Run the audit from `lean/`: `lake env lean LRSpectrumFull/AxiomAudit.lean`. The file takes every theorem declared in each of 52
   modules and asks the kernel for its axioms; it fails to compile if any theorem depends on an axiom other than `propext`,
   `Classical.choice`, `Quot.sound` (in particular on `sorryAx` or a `native_decide` axiom). The recorded run covers 52 modules and
   3,692 theorem constants (kernel constants declared as theorems in the 52 modules, including auxiliary and generated theorems; about 1,250 of them are written as `theorem` or `lemma` in the sources). Negative control: a scratch theorem proved by `sorry` and one proved by
   `native_decide` are rejected.
3. No file contains `sorry`, none declares an axiom, `native_decide` appears only in comments and docstrings, never in code.

What Lean checks, and what it does not, is stated in the Lean sections of the papers and in `RESULTS.md`. In short: the correctness of the
reductions at the level of the predicate "some real t has distance at least delta from the integers for every speed", and, in an explicit
function algebra `PT` that stands in for polynomial time, polynomial-time maps. The soundness of `PT` on Turing machines and Karp's
theorem are not formalised. Everything else is a paper proof reviewed by a second AI run with exact code, or a finite computation.

The Lean files of versions 1.2.0 and 1.2.1 were built module by module in the development project; the standalone compilation of the
archive layout was not repeated (the import lines were checked by reading them). The Lean files of 1.0.0 and 1.0.1 are in
`lean/LRSpectrumFull/` as development copies; compared with the copies of 1.0.1 only the import lines differ.

## Running the checks

See `checks/README.md`. Short form: `rustc -O -C overflow-checks=on checks/<dir>/<file>.rs` for the single-file programs; `cargo build --release --offline`
in the directories with a `Cargo.toml`. The exact checks are finite tests of all-parameter statements, not proofs; their "no" answers are
exhaustive searches that are validated but not certified.

## AI disclosure

Anthropic's Claude models were used for much of the work: constructions and write-ups of proofs, line-by-line review runs, the Lean 4 files, the
Rust checks, and literature and bibliographic checks (with the limits stated in the papers). No AI system is an author. The author, Vico
Bonfioli, directed the work, selected the results and takes responsibility for the text and the code. The proofs have not been refereed by a
human referee; only the parts listed in `RESULTS.md` have been machine-checked.

## Citation and DOI chain

- Concept DOI (all versions): https://doi.org/10.5281/zenodo.25525017
- 1.0.0: https://doi.org/10.5281/zenodo.25525018
- 1.0.1: https://doi.org/10.5281/zenodo.25526944
- 1.2.0 (2026-12-22 UTC): version DOI 10.5281/zenodo.25546805. (An intermediate state numbered 1.1.0 was not archived; its content is in 1.2.0.)
- 1.2.1 (this release, 2026-12-23): corrections and the fold-in of further Lean files; the version DOI is assigned by Zenodo at deposit and is listed under the concept DOI. Changes: the credit and framing of the spectrum statements of Paper B and of `RESULTS.md` were corrected. The values 5/33 (six speeds, {1,5,6,11,16,17}), 3/23 (seven speeds, {1,2,3,4,5,7,18}), 5/37, 9/65 and the classifications of the sets with ML < 1/n for n = 4,...,7 are in print (Jain-Kravitz, Cordella, Yi-Gill-Kim-Bu, Fan-Sun); in this archive the exhaustive windows (as computed data, including n = 8), the exact Lean certification of the two values and the denominator lemma in its uniform form are ours, and no priority is claimed. No theorem of 1.2.0 and no check program was changed. Further, sixteen Lean files finished after the 1.2.0 assembly are added (the existence of the fixed data for every rational c>1, the certificate row 1/10 with its pairwise coprime corollary, the tree-corrected existence bound with the discrete correctness of the dyadic search, a cost semantics and a stack machine for the function algebra PT); the audit file now covers 52 modules and 3,692 theorem constants; the function algebra remains a stand-in, Turing-machine soundness is not formalised. See "Corrections in v1.2.1" in `RESULTS.md` and `build-record/CHANGES.txt`.

See `CITATION.cff`. No priority claim is made.
