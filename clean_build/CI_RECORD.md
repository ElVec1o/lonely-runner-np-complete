# Record of the GitHub CI rebuild (added in version 1.4.4)

This file records what was compiled on GitHub CI, by whom, with which results and what was not covered. It is documentation only:
no Lean file and no script of version 1.4.0 was changed (the 89 files of `lean/` and the files of `scripts/` are byte-identical to
those of tag v1.4.0). The CI runs were made on the development tree of the author's project, not on this archive layout.

## Claim

The 88 Lean modules of this archive were compiled from scratch on GitHub CI (GitHub-hosted runner with 16 GB of memory), each module by a named
single-module `lake build`, with the toolchain of `lean/lean-toolchain` (Lean 4.30.0) and the Mathlib revisions of
`lean/lake-manifest.json` (the two files are byte-identical to those used in the CI project; Mathlib came from the official cache
and was not rebuilt). All 88 modules are among the 515 modules of the Tier A run; their sources are byte-identical to the sources
built in CI (sha256 per module in `ci_record_modules.tsv`, compared by `cmp` against the CI source copy). In the Tier A2 run the same 88
modules were up to date, and their olean files are byte-identical to those of Tier A (same sha256, `ci_record_modules.tsv`).
A per-module sweep (one `lean` process per module, `Lean.collectAxioms` on every constant) over the 637 modules of Tier A2,
which include the 88, listed 11,440 constants and reached only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`, no
other axiom, 0 offenders. A scan of the source text of the 637 files (comments and strings removed) found no `sorry`,
`native_decide`, `axiom` or `ofReduceBool`. This supplements the clean-copy build of `clean_build/README.md` (tag v1.4.0, no `lake build`,
by the author's machine) with a `lake build` route on a machine that is not the author's.

## Runs

The CI helper repository (`ElVec1o/lrc-dev-tier-a-ci`) is private; the runs and the artifacts are recorded here by identifier and hash only.

| Tier | Run | Result | Content |
|---|---|---|---|
| A, run 1 | 52888870071 | chunk 1 green (158 modules, 55 min); chunk 2 built 19 modules, then the unsplit `Delta2Seam23C` reached the 340-minute job limit and was cancelled | first 177 modules (artifact kept) |
| A, run 2 | 52939452888 | five chained build jobs green (338 modules in split form); its own `verify` job failed (a whole-list import is impossible, see below) | remaining modules |
| A, verify | 52995069267 | success (20 min), after a first failed attempt (52991632086: a script bug, 8 modules that import no Mathlib lacked `import Lean`) | freshness gate, axiom sweep, theorem audit |
| A2 | 53091692028 | success at the first attempt, 78 minutes wall | incremental rebuild on the Tier A artifact, 171 modules compiled, 637 fresh in total |

Tier A is therefore a composite of runs 52888870071 and 52939452888 on the same sources, not one uninterrupted run, and Tier A2 is
an incremental run on an artifact of Tier A, not a run from scratch. Tier A: 515 modules (508 modules of the development tree, with
`Delta2Seam23C` replaced by seven shards and a stub), module build time 33,450 s (9.3 h), about 13.5 job-hours including the cancelled
chunk and the failed verifies, peak resident memory 14.6 GB. Tier A2: 49 modules rebuilt (they are, or import, a module that had
been edited) and 122 added, module build time 37.6 min, 1.3 job-hours, peak 13.2 GB. Of the 49 rebuilt modules 46 have olean files
byte-identical to those of Tier A (`WallMinor`, `JkFormTriples`, `ScaleInvariance` differ, none is a module of this archive).

| Check | Tier A (run 52995069267) | Tier A2 (run 53091692028) |
|---|---|---|
| modules | 515 | 637 |
| freshness gate `lake build --no-build` on all named targets | all up to date (8,989 jobs) | all up to date (9,111 jobs) |
| source scan | 515 files, 0 flags | 637 files, 0 flags |
| axiom sweep, constants | 10,037 | 11,440 |
| offenders (axioms other than the three standard ones, `sorryAx`) | 0 | 0 |
| theorem-list audit | 205 requested, 205 answered, 0 non-standard | 217 requested, 217 answered, 0 non-standard |

Artifacts (kept locally, hash-verified against the values reported by CI): `oleans-tierA.tar.zst` (543 MB) sha256
`61f844979864a30c23ac982e1c9ba91dc04bae001a174c00aa2d089da808c578`; `oleans-tierA2.tar.zst` (585 MB) sha256
`76b8a75e214cc0697b57183db0cc970fa7a5c712068f43478ead30e099d56fcb`. Per-module olean hashes of the 88 modules of this archive:
`ci_record_modules.tsv`.

## What the numbers mean for this archive

- The sweep counts constants of all 637 modules, not the 5,215 theorem constants of `AxiomAudit` for the 88 modules of this archive;
  the two numbers are not comparable and were not reconciled. `AxiomAudit` and `CheckAxioms` of this archive were not run in CI
  (the CI project has its own audit files).
- The 88 modules import only each other and Mathlib (checked on the import lines); in CI they were built inside the larger project, with the same module names.

## Not covered

1. Tier B: `Delta5.WorstTime.{S6,S7,S7R,Light}` and the 40 modules that import them. None is in this archive.
2. Four modules of the development tree that each need 20,000 to 37,000 certificate modules that were not built: `Delta5.N7.Main`,
   `Delta5.NdFin.Bridge`, `Delta5.X9Final`, `Delta5.X9Final36`. The final N_7, N_d and X9 theorems have no lake-fresh CI compile. None is in this archive.
3. The development-tree root `LRSpectrumFull.lean` (and the root of this archive, `lean/LRSpectrumFull.lean`, and the archive's `CheckAxioms`
   and `AxiomAudit`) were not built in CI. The development-tree root cannot be one environment: `lt_gap` is declared in both `KravitzStrict` and
   `Spectrum3`, both of which ship verbatim in public repositories.
4. `Delta2Seam23C` was compiled in CI only in a split form (seven shards and a stub); the development-tree file is unsplit. It is not in this archive.
5. Fidelity of the Lean statements to the informal theorems, and the module-level audit, were not checked in CI.
6. Mathlib and the toolchain were not rebuilt (official cache); the run is by the author, using a CI service, and is not independent.

## Defects of the development tree found by this pass (stated as found)

- Before the pass, 140 modules of the development tree (among them `Delta2Seam23C` and many `Delta2*` modules) had no olean file there;
  `Delta2Seam23C` ran out of memory in the development tree. No module of this archive is among them.
- Two theorems named `LRSpectrumFull.pair_dichotomy` were declared, in `WallMinor` and in `Delta2CubePair`, so the two modules could not be imported together.
  In the development tree the `WallMinor` one was renamed `wallMinor_pair_dichotomy`, and `jkFormTriples_mD_jkForm_le_D_vtriple`,
  `scaleInvariance_ML_smul` and `scaleInvariance_gap_smul` were renamed as well; these changes are not in any released archive. No module of this archive is affected.
- `lt_gap` is declared in both `KravitzStrict` and `Spectrum3` (not renamed; see item 3 above).
- The dev-tree sweep scripts imported all modules at once, which fails for the reasons above; the CI sweep is per module.
