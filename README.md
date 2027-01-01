# Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.4.4 (2027-01-01). Earlier versions: 1.0.0, 1.0.1 and 1.2.0 (all 2026-12-22), 1.2.1, 1.3.0 and 1.4.0 (all 2026-12-23), 1.4.1, 1.4.2 and 1.4.3 (2026-12-24).
Not peer reviewed; no human referee has read these papers. Licence: code Apache-2.0, papers and text CC-BY-4.0 (see `LICENSE.md`).

## What this archive is

For a finite set V of positive integers let ML(V) = max over real t of min over v in V of the distance from tv to the
nearest integer; the Lonely Runner Conjecture asserts ML(V) >= 1/(|V|+1). The archive holds two long papers on the
computational complexity of deciding ML(V) >= delta with binary speeds, the Lean 4 sources that check part of the arguments,
the Rust programs and logs of exact computational checks, and two index files. Nothing here bears on the truth of the
conjecture. The long papers are archived long versions; short papers will follow as separate repositories.

- Paper A (`paper/long-A.pdf`, 74 pages): NP-completeness for every fixed rational delta in (0,1/2), also strict and for
  thresholds 1/ceil(|V|^gamma); DP-completeness of the exact value; inapproximability; gaps in (1/4,1/2); pairwise coprime
  speeds; a Pi_2-hardness result for all starting positions modulo a result of Haviv and Regev. The hardness is weak: a
  pseudo-polynomial algorithm exists.
- Paper B (`paper/long-B.pdf`, 64 pages): thresholds at the scale of the conjecture, a search version, pinned instances and
  windows, and the spectrum near the bound.

## Structure

- `paper/` : `long-A.tex`, `long-A.pdf`, `long-B.tex`, `long-B.pdf`; `archive/paper_v1.0.1.pdf` is the paper of version 1.0.1.
- `lean/` : the Lean 4 project. `lean/LRSpectrumFull/` holds 89 files (88 modules and `AxiomAudit.lean`), `lean/LRSpectrumFull.lean`
  imports all of them, `CheckAxioms.lean` is the `#print axioms` file of version 1.0.x, `lakefile.toml`, `lean-toolchain`
  (Lean v4.30.0) and `lake-manifest.json` (Mathlib v4.30.0). The Lean files are byte-identical to the files of the development tree (in 1.3.0 two comment passages of `CxCore.lean` were corrected, see the citation chain below); three comment lines
  (`LonelyNPPin.lean` lines 623 and 1073, `CxRed.lean` line 662) are historic comments naming internal review runs; code unchanged.
- `checks/` : Rust sources of the exact checks and small logs; `checks/README.md` says what each program checks.
- `RESULTS.md` : one row per numbered statement of the two papers with its hypotheses, status, imports, location and related work.
  `PROVENANCE.md` : how the results were produced and checked, run by run, what was not run, and what was not read.
- `clean_build/` : the record of the clean-copy build of the archive layout (tag v1.4.0), added in 1.4.1: README with the claim and its limits, the driver as run, the ledger, the audit output and the negative controls. Since 1.4.4 also `CI_RECORD.md` and `ci_record_modules.tsv`: the record of the GitHub CI rebuild of the 88 modules (lake route), with what it does not cover.
- `build-record/` : logs of the clean checks of 1.0.0 and 1.0.1 and `CHANGES.txt`. `scripts/check_lean.sh`, `scripts/set_release_date.sh` (release bookkeeping), `SHA256SUMS`.

## The 89 Lean files (`lean/LRSpectrumFull/`, line counts by `wc -l`)

| File | Lines |
|---|---|
| `AxiomAudit.lean` | 130 |
| `CLComplete.lean` | 198 |
| `CLComplete2.lean` | 243 |
| `CLDefs.lean` | 179 |
| `CLInst.lean` | 322 |
| `CLInst2.lean` | 97 |
| `CLPTime.lean` | 320 |
| `CLSound.lean` | 331 |
| `CLSound2.lean` | 226 |
| `CLStep.lean` | 427 |
| `CxBSM.lean` | 368 |
| `CxBSM2.lean` | 345 |
| `CxBSM3.lean` | 321 |
| `CxBSM3b.lean` | 447 |
| `CxBSM3c.lean` | 400 |
| `CxBSM4.lean` | 357 |
| `CxBSM4b.lean` | 140 |
| `CxBSM5.lean` | 261 |
| `CxBSM5b.lean` | 213 |
| `CxBSM5c.lean` | 207 |
| `CxBSM5d.lean` | 315 |
| `CxBSM5e.lean` | 161 |
| `CxBSM6.lean` | 233 |
| `CxBSM7.lean` | 372 |
| `CxBSM7b.lean` | 294 |
| `CxBSM7c.lean` | 355 |
| `CxBSM8.lean` | 148 |
| `CxBSM8b.lean` | 241 |
| `CxBSM8c.lean` | 299 |
| `CxBSM9.lean` | 121 |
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
| `KarpCSP.lean` | 653 |
| `KarpSS.lean` | 163 |
| `KarpX1.lean` | 275 |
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
| `NPComplete.lean` | 219 |
| `TM2P.lean` | 219 |
| `TM2Pb.lean` | 159 |
| `TM2Q.lean` | 372 |
| `TM2Qb.lean` | 169 |
| `TM2R.lean` | 261 |
| `TM2S.lean` | 242 |
| `TM2T.lean` | 190 |
| `TM2U.lean` | 116 |
| `TM2V.lean` | 42 |
| `TM2W.lean` | 116 |
| total (89 files) | 35621 |

## Checking the Lean files and the audit

Needs Lean v4.30.0 (via `elan`, from `lean/lean-toolchain`) and Mathlib at tag v4.30.0 with built oleans. One Lean process of
this project was measured at 4 to 10 GB (single module builds up to 10.2 GB); do not run a bare `lake build` on a small machine.

1. Build the modules one after the other, in dependency order, for instance `cd lean && lake build LRSpectrumFull.LonelyNP`, then
   the next module, and so on, or with an existing Mathlib project `PROJ` run `scripts/check_lean.sh PROJ` (raw `lean`, one
   process at a time, in dependency order).
2. Run the audit from `lean/`: `lake env lean LRSpectrumFull/AxiomAudit.lean`. The file takes every theorem declared in each of 88
   modules and asks the kernel for its axioms; it fails to compile if any theorem depends on an axiom other than `propext`,
   `Classical.choice`, `Quot.sound` (in particular on `sorryAx` or a `native_decide` axiom). The recorded run covers 88 modules and
   5,215 theorem constants (kernel constants declared as theorems in the 88 modules, including auxiliary and generated theorems; 1,743 of them are written as `theorem` or `lemma` at the start of a line in the sources). Negative control: a scratch theorem proved by `sorry` and one proved by
   `native_decide` are rejected.
3. No file contains `sorry`, none declares an axiom, `native_decide` appears only in comments and docstrings, never in code.

What Lean checks, and what it does not, is stated in the Lean sections of the papers and in `RESULTS.md`. In short: the correctness of the
reductions at the level of the predicate "some real t has distance at least delta from the integers for every speed", and, in an explicit
function algebra `PT` that stands in for polynomial time, polynomial-time maps. Since 1.3.0 the stack machine BSM into which `PT` compiles is simulated by a pc-indexed multi-stack machine of Mathlib's `Turing.TM2` (five stacks over a four-letter alphabet, input and output on one stack). Every function `F` in `PT` is computed in polynomial time by such a machine in the sense of Mathlib's `Turing.TM2ComputableInPolyTime` (theorem `PT.tm2`; the input is the binary serialisation `ser` of the tree, the polynomial bounds the number of Mathlib TM2 steps until the machine halts with exactly the output; a run of BSM weight W costs at most 11 W + 1 steps). Consequently every map proved to be in `PTime`, including the reductions, is polynomial-time computable in Mathlib's sense on the binary encodings (`ser` composed with `enc`) of its arguments (`PTime.tm2`), and the verifier `checkLonely` is polynomial-time computable in that sense with witness bound (s+3)^3, hence LONELY is in NP in this model (`LonelyCx.lonely_np_tm2`). Mathlib's definition is taken as the meaning of polynomial time; the polynomial is existential (degree and constants are not stated). Only the direction from `PT` to multi-stack machines is proved. Since 1.4.0 the chain from the machine class to LONELY is formalised as well. LONELY is NP-complete relative to the class `NPtm` of languages with a verifier that is polynomial-time on Mathlib's multi-stack Turing machines (finite alphabets, polynomial witness length): membership (`lonely_npTm`) and hardness for every language of a type with a polynomial-time serialisation (SerPT; lists of bits and of naturals are examples) (`lonely_np_complete`) are machine-checked, the hardness reduction being the composition tableau -> TCSP -> EXACT-ONE -> SUBSET-SUM -> PARTITION -> LONELY (`CLStep` to `CLPTime`, `KarpCSP`, `KarpX1`, `KarpSS`, `CxRed`); the same holds for LONELY with a fixed threshold at every rational delta in (0,1/2) (`lonelyδ_np_complete`; membership holds for every rational delta > 0, hardness for rational delta in (0,1/2)); for languages of lists of bits and of naturals the statement needs no side condition (`lonely_np_complete_bool`, `lonely_np_complete_nat`). `NPtm` is NP on Mathlib's multi-stack machines with finite alphabets: a Boolean verifier on pairs (input, witness number) computed by a `TM2ComputableInPolyTime` machine, witnesses of at most `(psize a + c)^c` bits; the side condition `SerPT` says that the serialisation of the instances is produced by a `PT` function; the instances are binary trees serialised over four letters. Nothing is cited for the chain from `NPtm` to LONELY beyond Mathlib's definitions. Related work, not used in the chain: formalisations of the Cook-Levin theorem exist in Coq (Gäher and Kunze, ITP 2021), in Isabelle/HOL (Balbach, Archive of Formal Proofs, 2023) and, in Lean 4, in the library Complexitylib (SamuelSchlesinger, on Mathlib, Cook-Levin and NP-completeness of SAT and 3-SAT over multi-tape Turing machines). The chain in this archive is relative to NPtm on Mathlib's TM2ComputableInPolyTime (Spelier and van Gent) and has not been compared with Complexitylib; web pages and abstracts only were read (2026-12-24). SUBSET-SUM, PARTITION, EXACT-ONE and TCSP are shown NP-hard in this sense (hardness only, not membership); 3-SAT is a source problem of the chain (`sat3_polyRed_LONELY`) and its own NP-hardness is not formalised; EXACT-ONE is the variant with multiplicity (a row such as [v,v] or an empty row is never satisfiable). The class `InNPD` of `TM2W` (every binary tree is a legal witness; `lonely_inNPD`, `InNPD.tm2`, `InNPD.of_red`) replaces the generic `InNP`, whose witness type is arbitrary and which is not claimed to mean NP in general. Not claimed: single-tape machines (the simulation of multi-stack machines by single-tape machines is not formalised), independence of the encoding, strong NP-hardness (LONELY has a pseudo-polynomial decider), the converse direction (every function computable in polynomial time in Mathlib's sense lies in `PT`), the textbook equality NPtm = NP. The reduction is non-uniform in the machine: Lean proves that a reduction exists for every `NPtm` language and does not extract it as a program from the verifier. `InNPD.tm2` does not record that the work-stack alphabets are finite; the finite-alphabet machine form is stated for `NPtm` (`lonely_np_complete_tm`). The headers of some earlier modules (`CxRed`, `CxNP`, `TM2P` to `TM2T`, the `CxBSM` family) record the state when they were written and are superseded by `PT.tm2` (`TM2U`) and `lonely_np_complete` (status note in `NPComplete.lean`). Everything else is a paper proof reviewed by a second AI run with exact code, or a finite computation.

The Lean files of versions 1.2.0, 1.2.1, 1.3.0 and 1.4.0 were built module by module in the development project. Clean build of the
archive layout (tag v1.4.0, commit 28e4696): passed on 2026-12-24, run by the author. A fresh `git archive` of the tag (all 484 lines
of `SHA256SUMS` verified), Lean 4.30.0 and prebuilt Mathlib v4.30.0 packages used read-only, the 88 modules plus `CheckAxioms` and
`AxiomAudit` compiled one module per process with the commands of `scripts/check_lean.sh` (no `lake build`), 70 minutes; `AxiomAudit`
reported 88 modules and 5,215 theorem constants, standard axioms only; negative controls (a `sorry` theorem, a `native_decide`
theorem, a misspelled module) are rejected by the audit. Not covered: Mathlib was not rebuilt, the Lean toolchain is trusted, the
`lake build` route and manifest resolution from scratch were not exercised, the run is by the author and not independent, and the
script's commands were run one by one rather than the script file itself. The record is in `clean_build/` (version 1.4.1 adds only
this record and documentation changes). Since 1.4.4 a second record, `clean_build/CI_RECORD.md`, covers the lake route: the 88 modules of this archive (sources byte-identical to the sources built there, Lean 4.30.0 and the Mathlib revisions of `lean/lake-manifest.json`, Mathlib from the official cache) were compiled from scratch on GitHub CI on 2026-12-31 and 2027-01-01, each by a named single-module `lake build` inside the author's development project (Tier A, run 52995069267, a composite of two runs; Tier A2, run 53091692028), and a per-module sweep of 11,440 constants reached only `propext`, `Classical.choice` and `Quot.sound`; the CI helper repository is private, so runs and artifact hashes are recorded only; not covered there: this archive's `CheckAxioms`, `AxiomAudit` and root file, a `lake build` of this layout, and the development-tree modules listed in `CI_RECORD.md`. The Lean files of 1.0.0 and 1.0.1 are in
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
- 1.2.1 (2026-12-23): version DOI 10.5281/zenodo.25549988; corrections and the fold-in of further Lean files. Changes: the credit and framing of the spectrum statements of Paper B and of `RESULTS.md` were corrected. The values 5/33 (six speeds, {1,5,6,11,16,17}), 3/23 (seven speeds, {1,2,3,4,5,7,18}), 5/37, 9/65 and the classifications of the sets with ML < 1/n for n = 4,...,7 are in print (Jain-Kravitz, Cordella, Yi-Gill-Kim-Bu, Fan-Sun); in this archive the exhaustive windows (as computed data, including n = 8), the exact Lean certification of the two values and the denominator lemma in its uniform form are ours, and no priority is claimed. No theorem of 1.2.0 and no check program was changed. Further, sixteen Lean files finished after the 1.2.0 assembly are added (the existence of the fixed data for every rational c>1, the certificate row 1/10 with its pairwise coprime corollary, the tree-corrected existence bound with the discrete correctness of the dyadic search, a cost semantics and a stack machine for the function algebra PT); the audit file now covers 52 modules and 3,692 theorem constants; the function algebra is a stand-in at that version. See "Corrections in v1.2.1" in `RESULTS.md` and `build-record/CHANGES.txt`.
- 1.3.0 (2026-12-23): version DOI 10.5281/zenodo.25571870. Changes: twenty-two Lean files finished after the 1.2.1 assembly are added (CxBSM5 to CxBSM9: bit programs for the five arithmetic instructions of the stack machine BSM and the compiler of all of the function algebra `PT` without weighted arithmetic instructions; TM2P to TM2V: a pc-indexed multi-stack machine in Mathlib's `Turing.TM2` that simulates BSM with at most 11 W + 1 steps for a run of weight W; every function in `PT` and every `PTime` function is polynomial-time computable on a multi-stack machine in Mathlib's `TM2ComputableInPolyTime` sense on the binary encodings of its arguments; the verifier of LONELY is, with witness bound (s+3)^3, so LONELY is in NP in this model); the audit file now covers 74 modules and 4,616 theorem constants (75 files, 31,838 lines). Mathlib's definition is taken as the meaning of polynomial time and the polynomial is existential. Not formalised: the simulation of multi-stack machines by single-tape machines, Karp's theorem and the hardness of PARTITION in Lean, the converse direction, the equality with the textbook classes P and NP in general (the statement on Karp's theorem and the hardness of PARTITION was superseded in 1.4.0, see below). No theorem or check program of 1.2.1 was changed. Correction of comments in a file of earlier versions: the header and one docstring of `CxCore.lean` in versions 1.0.x to 1.2.1 state that the Turing-machine statement for PT is not formalised; in 1.3.0 these two passages point to `PT.tm2` (`TM2U.lean`). Only comments changed; the line count of the file (975) and every declaration are unchanged. See "Changes in v1.3.0" in `RESULTS.md` and `build-record/CHANGES.txt`.
- 1.4.0 (2026-12-23): version DOI 10.5281/zenodo.25582620. Changes: fourteen Lean files finished after the 1.3.0 assembly are added (`TM2W`: the class `InNPD` with tree witnesses and `lonely_inNPD`; `KarpSS`, `KarpX1`, `KarpCSP`: the reductions SUBSET-SUM to PARTITION, EXACT-ONE to SUBSET-SUM, TCSP to EXACT-ONE and 3-SAT to TCSP, each polynomial time in the function algebra `PT`, with the composites to LONELY; `CLDefs`, `CLStep`, `CLInst`, `CLInst2`, `CLSound`, `CLSound2`, `CLComplete`, `CLComplete2`, `CLPTime`: the class `NPtm`, the locality of a step of a Mathlib `TM2` machine, the tableau instance of a verifier machine with its soundness, completeness and polynomial-time generator; `NPComplete`: membership of LONELY in `NPtm` and the hardness and completeness theorems); the audit file now covers 88 modules and 5,215 theorem constants (89 files, 35,621 lines; the 14 added files have 3,769 lines). LONELY is NP-complete relative to the class `NPtm` of languages with a verifier that is polynomial-time on Mathlib's multi-stack Turing machines (finite alphabets, polynomial witness length), for every language of a type with a polynomial-time serialisation (SerPT; lists of bits and of naturals are examples); the same holds for LONELY with a fixed threshold at every rational delta in (0,1/2) (membership holds for every rational delta > 0, hardness for rational delta in (0,1/2)). Not claimed: single-tape machines, independence of the encoding, strong NP-hardness, the converse direction, the textbook equality NPtm = NP, and no priority. The 74 modules of 1.3.0 are byte-identical to their 1.3.0 copies; no theorem or check program of earlier versions was changed. Corrections: the date column of three rows of `RESULTS.md` (NP-1T4 to NP-1T6) carried an unfilled date placeholder in 1.3.0 (the date is 2026-12-23); the figure "about 1,250" for the number of declarations written as `theorem` or `lemma` could not be reproduced and is replaced by the count 1,743 (89 files). See "Changes in v1.4.0" in `RESULTS.md` and `build-record/CHANGES.txt`.
- 1.4.1 (2026-12-24): documentation only; version DOI 10.5281/zenodo.25597100. Changes: the record of the clean-copy build of the archive layout of tag v1.4.0 (folder `clean_build/`), and the sentences of `README.md`, `PROVENANCE.md`, `build-record/CHANGES.txt` and the build-status passages of both papers (`paper/long-A.tex`, `paper/long-B.tex`, one added sentence each; `long-A.pdf` and `long-B.pdf` recompiled, 74 and 64 pages) that said the archive layout had not been compiled from a clean copy. The 89 Lean files and the scripts are byte-identical to those of 1.4.0; no theorem, check program or number was changed. The 1.3.0 tag and its Zenodo record still carry the unfilled date placeholders in rows NP-1T4 to NP-1T6 of `RESULTS.md` (disclosed under 1.4.0 above). See "Changes in v1.4.1" in `RESULTS.md` and `build-record/CHANGES.txt`.
- 1.4.2 (2026-12-24): documentation only; version DOI 10.5281/zenodo.25599637. Changes: the related-work note on formalisations of the Cook-Levin theorem (Coq, Isabelle/HOL, Lean 4 Complexitylib) added to `README.md`, `PROVENANCE.md`, `RESULTS.md`, `build-record/CHANGES.txt`, `.zenodo.json` and `paper/long-A.tex`; `paper/long-B.tex` and `paper/long-A.tex` now say that the paper is archived with version 1.4.0 of the repository "and later versions" (`long-A.pdf` and `long-B.pdf` recompiled, 74 and 64 pages); a pointer to the companion paper P6 (below). The 89 Lean files and the scripts are byte-identical to those of 1.4.0; no theorem, check program or number was changed. See "Changes in v1.4.2" in `RESULTS.md` and `build-record/CHANGES.txt`.
- 1.4.3 (2026-12-24): version DOI 10.5281/zenodo.25602685; documentation only; corrects statements of paper/long-B.tex (Remark on reading for reductions to Strict, Remark on the gap gamma(n), Remark on the family tau_r, Question on the regime) that were outdated against our earlier paper A1 (doi 10.5281/zenodo.24531020; Lean sources doi 10.5281/zenodo.24531012): the tightness of {1,...,a-1,a+1,2a} (tight iff 6 divides a, for every a>=2; was stated as computed data for 4<=a<=72 and as an observation), the value 3/(3n+2) and the properness of LONELY[tau_0] in Strict for every n with 6 | n-1 and 5 not dividing n-1 (was stated for n=6,7 only), and liminf n^2*gamma(n)=0 (was: no conjecture for gamma(n)); A1 and Goddyn-Wong added to the bibliography; PROVENANCE.md and RESULTS.md (rows CB-5, SV-3, DL-3) noted accordingly; long-B.pdf recompiled (64 pages). No claim added; the Lean files and scripts are byte-identical to 1.4.0.
- 1.4.4 (this release, 2027-01-01): documentation only; the version DOI is assigned by Zenodo at deposit. Changes: the folder `clean_build/` gains `CI_RECORD.md` and `ci_record_modules.tsv` (record of the rebuild of the 88 modules on GitHub CI on 2026-12-31 and 2027-01-01, see the paragraph on Lean builds above), and the build-status passages of `README.md`, `PROVENANCE.md`, `RESULTS.md` and `build-record/CHANGES.txt`. The 89 Lean files and the scripts are byte-identical to those of 1.4.0; the papers and PDFs are unchanged from 1.4.3 (their build-status sentences describe the clean-copy run of 1.4.1 and are supplemented, not replaced, by the CI record); no theorem, check program or number was changed. See "Changes in v1.4.4" in `RESULTS.md` and `build-record/CHANGES.txt`.

Companion paper P6: a paper about the Lean formalisation of this chain, relative to NPtm; not peer reviewed (repository https://github.com/ElVec1o/lonely-runner-lean-formalisation, version DOI 10.5281/zenodo.25599223, concept DOI 10.5281/zenodo.25599222).

See `CITATION.cff`. No priority claim is made.
