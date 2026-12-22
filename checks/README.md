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
| `fine_grained_checks/check_f.rs` | one program, exact (u128 with checked operations, own bignum for sums of fractions; floating point only in the size table A2, which is labelled approximate): A1 prime supply, A2 size table, A3 block-grouped 3-SAT encoding end to end on small formulas; B dyadic search; C barrier proposition | the fine-grained statements on the thresholds c/(n+1) (block-grouped encoding, prime supply, size chain), the search version for delta <= 1/(2n) and the barrier proposition; usage `check_f [seed]` |
| `search_barrier_checks/search.rs` | independent exact test of the dyadic search (i128 fractions, checked operations, no floating point): all small sets, random sets, explicit ratio sets, controls | search version at delta <= 1/(2n), including the endpoint delta = 1/(2n) |
| `search_barrier_checks/bar.rs` | independent exact test of the barrier proposition and its corollary (exact integers and rationals) | counts of bad units per speed, hypothesis sum U/phi < 1, sharpness sets |
| `search_barrier_checks/enc.rs` | independent exact test of the block-grouped encoding end to end, with controls, padding and the size chain | block lemma and encoding, ML decided at 1/M and at 1/M - 1/M^3 |

Small logs in `logs/` (the prefix is the program directory): `first_decider_gap2.out` (gap instances), `independent_check_1_red3.out`
(reduction, m = 3), `regime_checks_run6.out` (3-SAT instances), `exact_bignum_main2.out` (exact-constant batches),
`chain_lemma_check_small.out`, `chain_lemma_check_full.out`, `chain_lemma_check_full2.out` (chain lemma grids and controls), `independent_check_regime_cnf3.out` (CNF runs).
These are excerpts; the numbers quoted in the paper come from the complete runs. A pass of a grid check is a
statement about the tested parameters only.

Added in 1.0.1: logs `fine_grained_checks/logs/check_f_run1.out` (seed 20261222, last line `ALL CHECKS PASS`) and
`search_barrier_checks/logs/{search,bar3,enc2}.out`. Build the single files with
`rustc -O -C overflow-checks=on <file>.rs -o <name>`. The row-to-statement mapping for these four programs is taken from
the reports of the runs that wrote them and refers to the draft of the paper; check it against the final paper. The
checks are finite tests; the search and barrier tests use i128 (no bignum), so large speeds occur only with a common
factor, and the encoding tests stop at 32 variables. As for the earlier programs, a pass is a statement about the
tested parameters only.

## Added in 1.1.0 (checks behind Paper A, version 1.1.0)

The mapping below uses the section names and the appendix "Computational checks" of the 38-page paper
(`paper/paper.pdf`). Programs written by the run that wrote the construction are listed first in each pair, the
independent re-implementation by the reviewing run second; the reviewing programs share no code with the first ones.
All programs: exact integers (i128 or u128 with checked operations, overflow aborts the run; `part078` uses
arbitrary-precision integers), no floating point in any decision. Build single files with
`rustc -O -C overflow-checks=on <file>.rs -o <name>` (the multi-module programs from the directory named: `main.rs`
or `src/main.rs` pulls in its sibling modules). Binaries and the scripts that ran the sweeps are not included; the usage
(modes and arguments) is in the header comment and in the argument parsing of each `main`. The logs are small excerpts;
the numbers in the paper come from the complete runs.

| Directory | Program(s) | Statement of the paper it supports (appendix paragraph) |
|---|---|---|
| `dp_exact_value/` | `dp.rs`: interval-sweep decider (exact closed set of good times, classified empty / points / interval) and the candidate-enumeration decider of the NP section, on the extended systems | Exact value, Section "DP-completeness": Proposition on three-valued systems, first run (value classes ML = 1/M, ML = beta, ML < beta; controls) |
| `dp_exact_value_review/` | `main.rs` (own decider and generator; modes `selftest`, `small`, `coupled`), `loglog.rs` (integer bookkeeping of sizes for the log log statement) | Exact value, second run: ML({1..n}) = 1/(n+1) self-tests, dilated-clock random sets, all four satisfiable/unsatisfiable combinations at M = 11, 23, 33, 36; coupled clause at M = 36 |
| `long_clock_gap/` | `gapc.rs` (exact tests of the long-clock layered-exclusion gap construction), `poly.rs` (brute-force classification of the maps f on {+-1}^k satisfying the antipodal and square relations) | Inapproximability, Section "Inapproximability within every constant and n^(1/5-eps)": Proposition on the long-clock gap (C = 2, 3, 4, 5), Lemma on the long clock, Lemma on the polynomial maps |
| `long_clock_gap_review/` | `d86.rs` (modes `gap`, `enumgap`, `lemma1`, `poly`, `amp`) | Same statements by the independent run; also Section "Large thresholds: the gap (1/4,1/2)": Proposition on the odd partition gap (81 instances, 358 vectors) and on amplification (2273 pairs) |
| `all_starting_configs/` | `d083.rs` (modes `shifts2`, `shifts3`, `shifts4`, `transfer`, `lift`): exact values of ML over all starting configurations at rational shifts, with grid upper bounds and Lipschitz lower bounds | Remark on all starting configurations: table of triples and quadruples, two-speed formula; also the first run of the lifting and transfer tests of Section "Pairwise coprime speeds" |
| `coprime_review/` | `main.rs` + `bits.rs` + `shifts.rs` (modes `lift`, `schain`, `transfer`, `toy`, `bits`, `shifts2`, `shifts3`, `shifts4`, `a3`, `geo`) | Pairwise coprime speeds: Lemma on the lift (20 000 pairs), Lemma on the chain (50 210 grid points), transfer (1500 systems), toy reductions (291 instances), bit lengths of the full reduction; re-evaluation of the all-starting-configurations table |
| `revised_constructions/` | `d078.rs` (structured lemma-free decider and size tables), `part/` (the arbitrary-precision decider `part078` as a Cargo project, with the closed-form-depth assertions) | Closed-form depths (Lemma on depths and the gap section): 5976 + 106 instances and 570 gap instances against the definitions by minimality; the same programs also test the revised explicit-parameter constructions of the thresholds c/(n+1), which belong to the companion paper (in preparation) |
| `revised_constructions_review/` | `src/main.rs` with `depths.rs`, `sizes.rs`, `sec8.rs`, `thmf.rs`, `runs.rs`, `util.rs` (modes `depths`, `gap`, `validate`, `sec8`, `thmf`, `primes`, `sizes`) | Closed-form depths: 2 017 514 parameter sets and 400 000 gap cases compared with the definitions by minimality, with controls; the modes `sec8`, `thmf`, `primes`, `sizes` test the thresholds c/(n+1) constructions of the companion paper and are not used by Paper A |
| `final_checks_paperA/` | `d095.rs` (modes `depths`, `depths0`, `gapdepths`, `reduce`, `gap`, `example`, `chain`, `longclock`, `lift`) | Final cross-checks of Paper A: closed-form depths, the all-delta reduction at several thresholds, the chain lemma on its window and its sharpness, the long-clock lemma, the lifting lemma, with controls |

Logs (each directory `logs/`, a few KB per file): the file names give the mode and the parameters. They are
excerpts; a pass of a grid check is a statement about the tested parameters only. The paper's appendix states for every
test what was not run (for example the real parameters of the polynomial-size inapproximability construction, the
sharp-endpoint gap control at the exact kappa, and the end-to-end decision of the real coprime reduction), and that the
answers "no" of the deciders are exhaustive searches that are validated but not certified.

## Added in 1.2.0 (checks behind the long versions of Paper A and Paper B)

All programs: exact integer arithmetic (i64, i128 or u128 with overflow checks on; a failed check aborts), no floating
point in any decision (floating point appears only in printing). Build single files with
`rustc -O -C overflow-checks=on <file>.rs -o <name>`; the directories with a `Cargo.toml` build with `cargo build --release --offline`
(no external crates). Usage (modes and arguments) is in the header comment and the argument parsing of each `main`.
Binaries, run scripts and watcher files are not included; `logs/` holds the small output files (`*.out`) of the runs.
Programs written by the run that derived a statement are listed first in each group; the reviewing runs wrote their own
code from the definitions, and share no code with them unless stated. A pass of a finite check is a statement about the
tested parameters only. The mapping below is taken from the reports of the runs; it refers to the statements of the long
papers by content, not by number.

| Directory | Program(s) | What it checks |
|---|---|---|
| `pinned_anchor_check/` | `pinned.rs` | Paper B, pinned instances: the anchor {1,...,a-1, 2a} has exactly two maximisers, the pinning lemma, the reduction at the threshold 2/(2a+1)-type values and the refined clock barrier, with controls |
| `pinned_anchor_review/` | `rv.rs`, `ub.rs` | independent re-implementation: pinning lemma for a = 4..60, the pinned reduction with three deciders agreeing on small instances, controls that must fail, and the bound on units in a short initial segment (215,760 exact cases) |
| `window_check/` | `window.rs` | Paper B, windows: pinned instances as systems of incongruences (one speed realises any residue class), kill-set sizes, small-case decisions of the covering criterion |
| `window_review/` | `window_review.rs` | independent exact code for the window statements, with failing controls |
| `per_state_survivors/` | `surv.rs`, `killer.rs` | Paper A, per-state families (exponent 1/2): survivors of the per-state reference families at idealised states, and which families kill the states that are not natural |
| `per_state_tests/` | `ns.rs`, `lem.rs`, `full.rs`, `cert.rs` | independent tests of the natural-states hypothesis (207 runs, C = 2..64), brute force of the reference-step and offset lemmas, the full per-state reduction at toy size with an exact interval-refinement decider, and the classes killed by the reference families |
| `per_state_theorem/` | `full_reference.rs`, `nsk.rs` | the enlarged reference set (u = kh + c') for which the natural-states statement becomes a theorem, exact survivor sets, toy end-to-end instances with the shorter clock |
| `per_state_theorem_review/` | `ns_review.rs` | review run of the previous item: residue collapse (exhaustive over coprime cases), survivor counts, the failure for K = 5, toy instances |
| `per_state_paper_review/` | `review.rs` | review of the per-state subsection as written: exhaustive survivor checks, size tables, yes-instance decisions at small parameters |
| `coprime_shifts_construction/` | `coprime.rs` | Paper A, pairwise coprime speeds below 3/8: pinning certificates, the transfer on real pairwise coprime lifted sets (550 sets), controls |
| `coprime_shifts_review/` | `review.rs`, `basem_check.py`, `certificates.txt`, `P_*.txt` | independent verification of the certificates (exact rational arithmetic; the certificate sets of the rows at 1/10 and of the gap pair are in the text files); `basem_check.py` is a short exact re-check of the divisibility lemma (Python, integers and fractions, seconds) |
| `pi2_construction/` | `pi2.rs` | Paper A, all starting positions: the matrix construction behind the Pi_2 reduction, rows nonzero and distinct up to sign, exact kernel, bound on the constant, 700 lattices, exact covering radii in a small case |
| `pi2_paperA_check/` | `pi2_paperA.rs` | the same checks as inserted in the paper, plus the exponent refinement on 200 Haviv-Regev-type lattices |
| `pi2_review/` | `review.rs` | review run: 450 identity checks of the Haviv-Regev form, 400 graph-to-matrix checks, 60 formula-versus-grid checks |
| `spectrum_gap/` | `main.rs`, `Cargo.toml` | Paper B, spectrum near the bound: exact search over sets of n = 4..8 speeds (values above 1/(n+1) that break the 2/(2n+1) pattern for n = 6, 7), merging and denominator lemmas on data |
| `spectrum_gap_review/` | `main.rs` | independent decider confirming the window tables and the two counterexample sets of the previous item |
| `spectrum_extension/` | `main.rs`, `Cargo.toml` | exact comparison of two relative spectra in codimension 2 over the tori tested (2,225,259 tori) |
| `spectrum_extension_review/` | `main.rs`, `Cargo.toml` | independent exact review of the previous item (595,333 matrices for the line statement) |
| `referee_checks_paperB_first/` | `main.rs`, `Cargo.toml` | referee checks of Paper B: window tables, tight-set counts, families, pinning and the one-speed law, re-derived from the definitions |
| `referee_checks_paperB_second/` | `main.rs`, `Cargo.toml` | a second referee pass over Paper B: numbers quoted in the text, Table counts, pinning and kill classes |

The Lean files do not depend on any of these programs. The paper appendices list what was not run.
