# PROVENANCE: how the results in this archive were produced and checked

This file records, run by run and block by block, how Paper A ("Deciding loneliness is NP-complete: exact values, inapproximability and coprime speeds"), Paper B ("Loneliness at the scale of the Lonely Runner Conjecture: hardness above the bound, search near half of it"), the Lean 4 files and the Rust checks were produced. It complements RESULTS.md, which lists the results and their status. The counts in Section 3 are copied from the appendices of the two papers; they are counts of the runs named there and nothing more.

## 1. How the work was produced

**Authorship.** The author is Vico Bonfioli. The author directed the work, selected the results and takes responsibility for the text. No AI system is listed as an author.

**AI assistance.** The statements, constructions, proofs, Lean files, Rust programs and drafts were produced with the assistance of AI language models (Anthropic's Claude models), in separate runs of three kinds:

1. *Theory runs.* A run derived a construction or a proof and wrote it up. Paper A and Paper B were assembled from the write-ups of such runs by editing runs.
2. *Independent referee runs.* For each part, a run other than the one that derived it read the proofs line by line, wrote its own exact-arithmetic programs (Rust, integer arithmetic with checked overflow, arbitrary precision where numbers do not fit) and tested the statements, including controls that must fail and do. These runs are not human referees.
3. *Lean runs.* Lean 4 files were written and built by separate runs, one file or group of files at a time (Section 4). The twenty-two files added in 1.3.0 (CxBSM5 to CxBSM9, TM2P to TM2V) were written by such runs and built module by module in the development project; no independent referee run of the kind in item 2 is recorded for them in this index.

Further runs searched the literature, read the cited papers that could be obtained, and checked bibliographic data against arXiv and publisher records. The reading limits are in Section 5.

**Statements by part, as in the disclosure sections of the papers.**

- Paper A: the constructions and drafts, the Lean files and the Rust programs were produced by Claude runs. The per-state material (exponent 1/2) was reviewed by one independent instance, which also wrote exhaustive code of its own; one lemma of that part (the offsets with one multiplier per family) was re-derived there only at the level of the algebra. The all-starting-positions theorem was re-derived by hand by one referee instance and checked by exact computations; other instances read the papers of Haviv-Regev and of Deppert-Jansen-Klein and re-derived the constants by hand. The other results of Paper A were each reviewed line by line by an instance other than the one that derived them. The statements on the shifted conjecture rest on a reading of the two cited papers; the proofs of their counterexamples were not re-derived.
- Paper B: several runs produced the constructions, proofs, Lean files and write-ups of the individual parts; for each part a separate run reviewed it line by line, wrote independent Rust programs and exact tests, and searched the literature. One part, the remark on the other Kravitz anchors in the section on pinned instances, was not independently reviewed.
- The version of the repository deposited as v1.0.1 (2026-12-22) states: one run produced the proofs of the fine-grained theorem, its block-grouped encoding lemma, the search proposition, the TFNP proposition and the barrier proposition together with their exact tests; a separate hostile reviewing run re-proved and tested them and found five gaps of wording or formulation, since corrected; an advisory run proposed the packaging; an editing run assembled that version.

**What the reviews found** (as recorded in the papers). In one case a review showed that a proposed gap certificate would have required the Label Cover theorem (it was replaced); in another that an auxiliary claim on sum-free sets was false (it was removed); in a third that one statement on zonotopes needed a qualifier (added). For Paper B the reviews found gaps of wording, a few out-of-date or incorrect remarks and one false sentence, all corrected or removed. The formalisation found no false statement, but recorded missing side conditions and corrections (for example that the bounds of the long-clock construction need p_i not dividing M, that the speeds of one Lean system have exponential size so that size bounds were proved for a short-clock variant, and that an earlier Lean form of the natural-states theorem required survival for more steps than the proof controls).

## 2. Blocks of the work and what checked them

| block | produced by | checked by | counts and limits are in |
|---|---|---|---|
| Reduction from PARTITION at every fixed threshold, strict and shrinking versions, gap theorem, chain lemma | theory runs | line-by-line referee runs with own exact code; Lean (correctness of the reduction and chain lemma); a second, independent check of the chain lemma | Section 3.1 (Paper A), Section 4 |
| DP-completeness of the exact value | theory run | referee run with two exact deciders; Lean at the level of the predicate | Section 3.1, Section 4 |
| Long clock, offsets, exponents 1/3 and 1/2, Label Cover gap | theory runs | referee runs (one for the per-state part) with exhaustive code; Lean for the exponent 1/3 and per-state systems at the level of the predicate; the exponent-1/2 theorem and the Label Cover part by hand only | Section 3.1, Section 4 |
| Pairwise coprime speeds | theory runs | referee run with exact tests of each lemma; Lean for the lifting, the transfer and the certificates (the row 1/10 since 1.2.1) | Section 3.1, Section 4 |
| All starting positions, Pi_2 | theory run | one referee run re-derived the theorem by hand and checked it by exact computation; not formalised | Section 3.1, Section 5 |
| Thresholds c/(n+1), 1+A/loglog n, pinned anchors, window theorem, clock barrier | theory runs | referee runs with independent Rust programs; Lean for the dictionary, the regime theorem (for every rational c>1 without the fixed-data hypothesis since 1.2.1), the pinning lemma and the gadget; the ETH statements, the sharp barrier and the window algorithms by hand only | Section 3.2, Section 4 |
| Fine-grained complexity, deterministic search | theory runs | hostile referee run (five wording gaps found, corrected); Lean for the discrete correctness of the search and, since 1.2.1, for the tree-corrected existence bound and the dyadic correctness below delta*_n (no running times, no exact prefix formula) | Section 3.2, Section 4 |
| Strict question, added speeds, spectrum, denominator lemma | theory runs | referee runs with exact enumeration in windows; Lean for the two window values, the denominator lemma and the one-sided extension bound | Section 3.2, Section 4 |
| Bit programs for the stack machine, its simulation on a Mathlib TM2 machine, PT and PTime and the verifier of LONELY as TM2ComputableInPolyTime (1.3.0) | Lean runs | Lean (module by module build in the development project, axiom audit over 74 modules); relative to Mathlib's definition as the meaning of polynomial time on multi-stack machines; no single-tape simulation, no Karp theorem in Lean | Section 4 |

## 3. Checking steps and counts, as stated in the appendices

### 3.1 Paper A (summary table of the exact tests)

| what was tested | scale and outcome |
|---|---|
| Block and chain lemmas, range 1/(K+2) <= delta < 1/(K+1) | complete grids, two checks, 126 and 209 cases, no mismatch |
| Chain lemma on its window 1/(K+3) < delta < 1/(K+1) | exact set equality, 3200 cases in one check and 1008 + 687 in an independent check, no mismatch; fails at and beyond the window |
| Reduction from PARTITION at the exact constants | 6040 instances with an arbitrary-precision decider, K <= 30, up to 12 items, no disagreement with brute-force PARTITION; earlier deciders 120 + 108 instances |
| Closed-form depths | 2,017,514 parameter sets and 400,000 gap cases against the definitions by minimality, no mismatch; boundary cases hit |
| Gap construction | 812 instances at the exact constants, no disagreement |
| Exact value (DP-completeness) | 24 and 16 instances of the extended systems in two checks (M from 11 to 36) in the predicted value class, 30 controls deviate; the full width-3 reduction is not testable |
| Long clock | exact ML of no- and yes-instances for C = 2, 3, 4, 5, no-instances below 1/(CM), controls deviate; the real parameters of the exponent-1/3 theorem are out of reach |
| Offset exclusions | four toy configurations with q > M at the predicted values, controls deviate except one; counting lemma checked by exact enumeration up to q = 107113; the regime of the exponent-1/3 theorem is out of reach |
| Per-state families (exponent 1/2) | natural-states theorem tested by exhaustion over all states in two programs, no non-natural survivor, controls fail; 5 toy instances of the per-state reduction with C <= 5, M in {8, 64} (outside the regime C >= 4, M = 64), controls deviate; the full reduction in the regime is not decided |
| Odd partition gap and amplification | 81 instances of the odd-gap proposition (completeness side; soundness side on 358 vectors), 2273 exact cases of the amplification proposition |
| Coprime speeds | lifting 20,000 of 20,000; chain lemma 50,210 grid points, 0 violations; 291 toy instances; the real reduction not decided |
| Pinning certificates | certificates checked exactly by two methods; lifting 20,000 of 20,000; 9134 transfer instances, 0 violations; the real reduction not decided |
| All starting configurations | 15 triples and 3 quadruples by two checks; relation bound on 112 sets and universality on 60 matrices, no violation |
| Reduction of the lattice-to-ML_forall proposition | lattice identity, kernel, rows, c_B <= T and distinct speeds on 700 lattices (T a multiple of det G) and on 200 lattices of the Haviv-Regev form (T a multiple of 3), no failure; exact mu_infinity for c <= 4; controls fire |

Further counts from the appendix of Paper A: one exact decider was validated against an independent maximum-loneliness routine on 9 control sets and 3000 random sets, and a second decider against brute force on 4000 random sets, with no mismatch; a recursive interval-refinement decider (closed and strict versions) against brute force on 5606 random instances (1 to 5 speeds; 4340 yes), with no mismatch, and the same decider with the wrong strictness disagreed on 228 of them; the arbitrary-precision decider against brute force on 3400 random block-shaped instances (6800 decisions, largest speed 1.5 * 10^6), 0 mismatches, the wrong strictness disagreeing in 156 decisions.

### 3.2 Paper B (summary table of the exact tests)

| what was tested | scale and outcome |
|---|---|
| Dictionary (systems of incongruences) on random systems | 700 and 523 systems, no disagreement |
| Construction of the c/(n+1) theorem at the explicit h | 252 instances built, n+1 = cM and distinct speeds in all; 236 decided at 1/M and 70 at 1/M - 1/M^3, all agree |
| Lemma on enough small primes | sieve: the bound on pi(2^j) for j <= 28, p_k < 4(k+6)^2 for k <= 2.4 * 10^6 |
| Encoding of the fine-grained theorem | 406 and 150 formulas, solution count equals satisfying assignments; 370 and 119 decided, all agree |
| Search propositions | 68810 and 7991 instances (below 1/(2n)); 141570 runs of the forest-based search, no failure |
| Barrier proposition | 6000 and 4000 random sets, no failure |
| Section on the strict question | from 354 to 3 * 10^7 exact cases per statement, no failure |
| Pinning lemma and pinned theorem | pinning for 4 <= a <= 150 and 4 <= a <= 60; 256 clause sets at three variables in two runs, 800 and 400 random formulas at four variables, no mismatch; controls fail |
| Units-in-a-short-segment lemma | 215,760 exact cases, no violation |
| Section on the window | from 3000 to 120,000 exact cases per statement, no failure; controls fail |
| Dilated-anchor corollary and remark | 30,109 barrier instances, 0 violations; tightness of {1,...,a-1,a+1,2a} computed for 4 <= a <= 72 |
| Type I alternative, pairwise-estimator limit, degree-three remark | arithmetic on 7002 sets; 4912 pair measures; 97,584 accepted halving runs, no failure |
| Spectrum windows | ML on all primitive sets in the windows of the spectrum table (6.55 * 10^7 sets, n = 3,...,8); 5/33 and 3/23 by two deciders; denominator bound, 0 violations; controls fail |

Further counts from the appendix of Paper B: one of two Rust deciders was validated against brute force on 4000 random instances (1 to 5 speeds up to 40, 3228 yes) with no mismatch, and with the threshold changed it disagreed on 357 of them; the second on 1500 random small instances with no mismatch (changed threshold: 135 disagreements).

### 3.3 What the appendices state was not run

Both papers list, under "Not run", the cases that were out of reach or not attempted; they should be read with the tables above. In brief: for Paper A, the chain lemma beyond K = 40 (depth 10) in one check and K = 12 (depth 6) in the independent check; the exact-constant reduction beyond 12 items and K = 30; the gap reduction beyond m = 4 items and some larger parameters (stopped for time); the real regime of the long-clock, offset, per-state and coprime reductions (instances with C >= 8 or M of order 10^3 and beyond were not decided; the per-state whole instances decided have C < 4 or M < 64 except one); the full width-3 exact-value reduction; the row 1/10 of the certificates in Lean; the sketch of Pi_2 membership. For Paper B: the regime theorem beyond five variables or h > 11025, the regime c close to 1; the fine-grained asymptotics beyond the size chain; the pinned instances at the size the theorem requires; the ETH statements; Kravitz anchors for s >= 7 or a > 60; the census beyond speed 63; the argument of Hu-Jing behind the Type I proposition. The answers "no" of all deciders are exhaustive searches that are validated but not certified.

## 4. Lean

- **Files.** The archive contains 74 Lean modules (the files of Paper A, those of Paper B, and the later modules LonelyNPCnf, LonelyNPCnf2, CxGap2 to CxGap5d, LonelySpec2, CxGapExp, LonelyNPFixed, LonelyNPCert10Data, LonelyNPCert10, LonelyNPCop110, LonelyNPHunter to LonelyNPHunter4, CxCost, CxBSM to CxBSM4b, and, since 1.3.0, CxBSM5 to CxBSM9 and TM2P to TM2V), plus the audit file, in `lean/LRSpectrumFull/` (75 files). Toolchain: Lean 4.30.0 with Mathlib at the tag v4.30.0 (commit c5ea00351c28e24afc9f0f84379aa41082b1188f).
- **Build status as stated in the papers.** Three files (LonelyNP, LonelyNPSharp, LonelyNPRegime) were built with lake in the development project and compile, together with a small file of #print axioms commands, with the plain lean compiler from a clean standalone copy (the lakefile of the standalone repository was not run). The other files, including the sixteen files added in 1.2.1 (LonelyNPFixed, LonelyNPCert10Data, LonelyNPCert10, LonelyNPCop110, LonelyNPHunter to LonelyNPHunter4, CxCost, CxBSM to CxBSM4b) and the twenty-two files added in 1.3.0 (CxBSM5 to CxBSM9, TM2P to TM2V), were built with lake in the development project, one module at a time; the standalone compilation, and a build in the layout of this archive, were not repeated for them.
- **Axioms.** For the named theorems the papers report that #print axioms gives only propext, Classical.choice and Quot.sound (for two named theorems, propext and Quot.sound). The audit file checks every theorem of 74 modules with Lean.collectAxioms and fails to compile otherwise; the last run recorded 4,616 theorem constants (kernel constants declared as theorems in the 74 modules, including auxiliary and generated theorems; about 1,250 of them are written as `theorem` or `lemma` in the sources); a scratch theorem proved by sorry and one proved by native_decide are rejected. In 1.3.0 two comment passages of CxCore.lean (published in earlier versions) were corrected: they said that the Turing-machine statement for PT is not formalised and now point to PT.tm2 in TM2U.lean; only comments changed. A text search of the 75 files finds no sorry and no use of native_decide (the word appears only in comments and docstrings, never in code). No file declares an axiom.
- **What Lean covers.** The correctness of the reductions at the level of the predicate "some real t has distance at least delta from the integers for every speed" and statements of arithmetic and combinatorial content. Polynomial time is formalised as membership in an explicit function algebra PT of 19 constructors, which stands in for polynomial time; a cost semantics for PT (CxCost, a cost definition and not a machine) and a stack machine BSM with a compiler for all of PT (CxBSM to CxBSM4b) are in Lean since 1.2.1. Since 1.3.0 the stack machine BSM into which PT compiles is simulated by a pc-indexed multi-stack machine of Mathlib's Turing.TM2 (five stacks over a four-letter alphabet, input and output on one stack). Every function F in PT is computed in polynomial time by such a machine in the sense of Mathlib's Turing.TM2ComputableInPolyTime (theorem PT.tm2; the input is the binary serialisation ser of the tree, the polynomial bounds the number of Mathlib TM2 steps until the machine halts with exactly the output; a run of BSM weight W costs at most 11 W + 1 steps). Consequently every map proved to be in PTime, including the reductions, is polynomial-time computable in Mathlib's sense on the binary encodings (ser composed with enc) of its arguments (PTime.tm2), and the verifier checkLonely is polynomial-time computable in that sense with witness bound (s+3)^3, hence LONELY is in NP in this model (LonelyCx.lonely_np_tm2). Mathlib's definition is taken as the meaning of polynomial time; the polynomial is existential (degree and constants are not stated). Only the direction from PT to multi-stack machines is proved. Not formalised: the simulation of multi-stack machines by single-tape machines; Karp's theorem and the NP-hardness of PARTITION and 3-SAT (cited); the converse direction; the generic InNP of CxNP allows arbitrary witness types and is not claimed to mean NP in general (InNP.tm2 is not used for the membership of LONELY in NP). The papers list, for each family, what is not in Lean.
- **Not rerun for this index.** The index (RESULTS.md) was prepared by reading the papers and by a text search of the Lean sources for each cited name; no Lean build or audit was run in preparing it; the audit figures come from the recorded runs of the development project.

## 5. What was not done

- No human referee has read or refereed these papers, the Lean files or the programs. The reviews described above were done by AI runs.
- The following sources were not read in full, as stated in the related-work sections of the papers: Lagarias 1985 (abstract only; no open-access copy found); Stockmeyer-Meyer 1973 and the attribution of problem AN2 of Garey-Johnson (known from secondary sources only); Rossner-Seifert and Eisenbrand-Rothvoss (bibliographic data and titles only; the latter is described through the Deppert-Jansen-Klein paper); Kral'-Nejedly (cited as read by Haviv-Regev, not read by us). Guruswami-Micciancio-Regev, Bennett-Ly and Dinur were seen at abstract level only; the argument of Hu-Jing (unrefereed preprint) was not verified. Giri-Kravitz was read in the arXiv version, not the printed version. Haviv-Regev (journal version), Deppert-Jansen-Klein (arXiv version) and Fan-Sun (arXiv v2) were read in full. Added in 1.2.1: Cordella (arXiv 2609.03444 v2) and Yi-Gill-Kim-Bu (arXiv 2610.40694 v3) were read at the level of statements and tables, not line by line; Jain-Kravitz (arXiv 2411.12684) was not read for the spectrum statements, and its Theorem 1.5, Section 6 and journal reference are quoted as reported by Yi-Gill-Kim-Bu.
- The literature searches (generic queries over 2021 to 2026) were not exhaustive. The papers state that they make no claim of priority, and nothing in this archive is a claim about the literature.
- The Pi_2 theorem is proved modulo imported results; the Label Cover part is proved modulo the Label Cover theorem; the ETH and SETH statements are conditional.
- The running times of the deterministic search, the window algorithms and the ETH statements are proved on paper only (no Lean); the existence bound and the discrete correctness of the search below delta*_n are in Lean since 1.2.1.
- A full independent human check of the computations was not performed; the exact tests are finite tests that do not replace the proofs.

## 6. Licence and authorship

- Author: Vico Bonfioli. Copyright (c) 2026 Vico Bonfioli.
- AI assistance is disclosed in Section 1 and in the disclosure sections of the papers; no AI system is an author.
- Licences, as in the repository: code (Lean 4 sources, Rust sources, shell scripts) under Apache License 2.0; paper and text (including this file and RESULTS.md) under Creative Commons Attribution 4.0 International. The Lean sources depend on Mathlib (Apache-2.0), obtained by lake and not included.
- Not peer reviewed.
