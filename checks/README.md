# Exact checks

All programs use exact integer or rational arithmetic (i128 with checked operations, or arbitrary precision
in `exact_bignum`); an overflow aborts the run and such instances are reported as not run. No floating point
decides anything. Each source file starts with a header comment naming its role. Binaries and large logs are
not included; `logs/` holds small representative output files.

Build (single files): `rustc -O -C overflow-checks=on <file>.rs -o <name>`.
Build (`exact_bignum`): `cd exact_bignum && cargo build --release --offline` (crates `num-bigint`, `num-integer`,
`num-traits`, `num-rational` must be in the local cargo registry; drop `--offline` to fetch them). Binaries:
`exact` (main), `spec`, `hit`, `fam`. Usage of each program: see the header comment and the argument parsing at
the top of `main`. The seat scripts that ran the full sweeps are not included.

| Directory | Program | Role, and the statement of the paper it supports (section "Computational checks") |
|---|---|---|
| `first_decider/np2.rs` | first decider and generators (modes `lemma`, `selftest`, `red`, `gap`) | block/chain lemmas of the earlier version on complete grids; the reduction at the exact constants; gap instances; self-tests against brute force |
| `independent_check_1/chk.rs` | independent checker written by a reviewing run: exact decider, reduction generator, lemma grid tester, gap generator | independent confirmation of the same items (108 reduction instances at the exact constants and the lemma grids) |
| `exact_bignum/` | arbitrary-precision decider for block-shaped speed sets, small-n spectrum (`spec`), hitting-set search (`hit`), two-parameter families (`fam`) | reduction at the exact constants (6040 instances, K <= 30, m <= 12), gap instances at the exact kappa; uses neither the chain lemma nor the completeness proofs |
| `chain_lemma_check/chk.rs` | independent exact check of the chain lemma on its whole window | Lemma "Chain" on 1/(K+3) < delta < 1/(K+1): in-window and beyond-window grids and controls |
| `regime_checks/reg.rs` | exact checks of the 3-SAT reduction at thresholds c/(n+1) | Proposition and Theorem on thresholds c/(n+1) (core proposition and end-to-end instances) |
| `independent_check_regime/rv.rs` | own exact decider and CNF generators by the reviewing run | independent check of the thresholds c/(n+1) statements (523 core-proposition checks, 34 end-to-end runs) |

Small logs in `logs/` (the prefix is the program directory): `first_decider_gap2.out` (gap instances), `independent_check_1_red3.out`
(reduction, m = 3), `regime_checks_run6.out` (3-SAT instances), `exact_bignum_main2.out` (exact-constant batches),
`chain_lemma_check_small.out`, `chain_lemma_check_full.out`, `chain_lemma_check_full2.out` (chain lemma grids and controls), `independent_check_regime_cnf3.out` (CNF runs).
These are excerpts; the numbers quoted in the paper come from the complete runs. A pass of a grid check is a
statement about the tested parameters only.
