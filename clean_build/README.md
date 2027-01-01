# Record of the clean-copy build of the archive layout (tag v1.4.0)

This folder records one run. It was added in version 1.4.1; no Lean file and no script of version 1.4.0 was changed.

## Claim

Clean build of the archive layout (tag v1.4.0, commit 28e4696): passed on 2026-12-24, run by the author. A fresh `git archive` of
the tag (all 484 lines of `SHA256SUMS` verified), Lean 4.30.0 and prebuilt Mathlib v4.30.0 packages used read-only, the 88 modules
plus `CheckAxioms` and `AxiomAudit` compiled one module per process with the commands of `scripts/check_lean.sh` (no `lake build`),
70 minutes. `AxiomAudit` reported 88 modules and 5,215 theorem constants, standard axioms only. Negative controls (a `sorry`
theorem, a `native_decide` theorem, a misspelled module) are rejected by the audit.

## Not covered

- Mathlib and its dependencies were not rebuilt; their oleans were built locally from the stated revisions and are trusted.
- The Lean toolchain and kernel are trusted.
- The `lake build` / `lake env lean` route of the README, manifest resolution from scratch and the upstream Mathlib cache were not exercised.
  (Added in 1.4.4: a `lake build` route was exercised on GitHub CI for the 88 modules, on sources of the development project that are byte-identical to these; see `CI_RECORD.md`. This record of the clean-copy run itself is unchanged.)
- The run was made by the author on the author's machine; it is not independent.
- The commands of `scripts/check_lean.sh` were run one by one, not the script file itself. Same command lines and order; the
  differences are the olean output directory (`<WORK>/out` instead of `out/oleans`) and that each module ran in its own
  memory-guarded process (a watchdog at 12,000 MB, `nice`).
- Peak resident memory of `LonelyNPCoprime` was 9,663 MB, near the guard.

## What was run

1. `git rev-parse v1.4.0^{commit}` gave 28e4696c7f8d4353f26bf186a424c14b2c808fe5. `git archive v1.4.0 | tar -x -C <WORK>/src`, then
   `shasum -a 256 -c --quiet SHA256SUMS` inside `<WORK>/src` (all 484 lines OK), then the tree was made read-only.
2. The Mathlib project directory `<WORK>/mlproj/.lake/packages` pointed (symbolic link) at a local set of built packages. All nine
   package revisions equalled the revisions in `lean/lake-manifest.json` (mathlib c5ea00351c28, batteries 32dc18cde368, aesop
   558915ae105b, Qq a6e6c34c4ef1, proofwidgets a84b3e2475d5, plausible a456461b368b, importGraph 515cf9d0c00e, LeanSearchClient
   c5d5b8fe6e51, Cli 6b907cf12b2e).
3. `driver.sh` (as run; see placeholders below) takes the module order from the shipped `scripts/check_lean.sh` (88 entries), and for
   each module runs `lean --root=. -o <WORK>/out/<Module>.olean <Module>.lean` from `<WORK>/src/lean`, with
   `LEAN_PATH` = the output directory followed by the nine package `.lake/build/lib/lean` directories. It refuses to start if any
   other entry of the path contains `LRSpectrumFull`. `CheckAxioms` and `AxiomAudit` are the last two jobs.
4. Success rule per job: exit code 0, a fresh olean, no `error` in the output, no watchdog kill. `ledger.tsv` has one row per job
   (module, attempt, start and end as Unix times, exit, peak memory in MB, olean size, olean SHA-256, source SHA-256): 90 rows, all
   exit 0 at attempt 1, no retries.
5. Result: 88 modules, `CheckAxioms` and `AxiomAudit` compiled; wall time 70 minutes (first start to last end). `AxiomAudit_output.txt`
   has one line per module (88 lines; the theorem counts sum to 5,215). `CheckAxioms_output.txt` has 31 lines, each listing only
   `propext`, `Classical.choice`, `Quot.sound` (or `propext`, `Quot.sound`).
6. Negative controls (`negative_controls/`): `NegSorry` (`theorem negS : (1:Nat)=1 := sorry`) and `NegND`
   (`theorem negN : 2+2=4 := by native_decide`) compile; the audit code copied from `AxiomAudit.lean` then fails on them
   (`negS depends on sorryAx`; `negN depends on negN._native.native_decide.ax_1_1`: in Lean 4.30 `native_decide` adds a per-theorem
   axiom, which the audit rejects because it is not in the allow-list) and on a module name that is not imported. `result.txt` gives the exit
   codes (0, 0, then 1 for each of the four audit files); `audit_outputs.txt` the messages.

## How to repeat

Prepare a directory `<WORK>`, extract the tag as in step 1 into `<WORK>/src`, provide `<WORK>/mlproj/.lake/packages` with built packages
at the manifest revisions, and run `driver.sh`. Simpler: `scripts/check_lean.sh <PROJ>` from the repository root does the same
compilation in one script, without the per-process guard.

## Placeholders in the files of this folder

`driver.sh` and `negative_controls/run_neg.sh` are the scripts as run, with these replacements only: `<WORK>` for the working
directory of the run, `<TOOLCHAIN_BIN>` for the `bin` folder of the Lean v4.30.0 toolchain, `<GATE>` for a small shell script of the
author that waits for free memory and kills a job above 12,000 MB (memory guard only; it does not change what `lean` computes and is not
part of this archive). No other file of this folder contains a private path.
