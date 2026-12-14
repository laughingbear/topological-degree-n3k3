# Batch 20 cold review — outcome register (P423 at N = 12, P427, P426, P424; 2026-12-13, 08:47 PT, Opus 5.5)

**Note added 10:08 PT (not a review outcome):** §3's route, "(D-end) on every even N ≥ 14", is **dead as stated**. Fable's P428 found four chirotopes at N = 12 where (D-end) fails at both ends, and P430 confirmed them exactly with independent code (`claude/results/topdeg-P428-run-of-six-lemma-and-Dend-counterexample-2026-12-13.md`, header). (E_LP) itself is unaffected: Φ = 64/3 ≤ 25 on them. The surviving target is (SPLIT): some end has ℓ_e + Φ(γ_e) ≤ B(n). Both are unreviewed, for batch 21.

This register wins over the P423, P424, P426 and P427 records.
- Report: `claude/results/topdeg-batch20-coldreview-REPORT-2026-12-13.md` (= `math-lab/REPORT-batch20-referee-2026-12-13.md`, SHA256 49921ccb…2b33).
- Referee code and logs: `math-lab/referee-batch20-2026-12-13.zip` (1ad73e91…705c), unpacked in `math-lab/referee-batch20/` (its MANIFEST of 131 files checks). `PKG=<unpacked package> sh run_all.sh` reruns it.
- Package reviewed: `batch20-review-2026-12-13-pkg.zip` (d2c3b4a0…4431). P425 was not in it.
- Prereg outcome entry: `math-lab/g1arch/prereg11.txt`, 08:47 PT.

## 0. Headline
- **Nothing refuted.**
- **R1\* at k = 5 is PROVED (computer-assisted): Φ_true ≤ 25 for every generic planar path with N = 12.** (E_LP) holds for every uniform rank-3 chirotope on 12 labels. The proof is the referee's own route:
  - own CNF (`enc20`, colex variables), own totalizer, own block packing, own exact LP (`lp20`: rational dual certificate and rational primal point, 0 inexact), CaDiCaL 1.9.5;
  - **levels:** 36,114 hard tables, equal as a set to P423's (same sorted-set sha 5e19485a…fc25); the 16 level formulas and the stopping formula Σy ≥ 42 are UNSAT, **all 17 proofs verified by drat-trim**;
  - **all 36,114 hard tables** by certificate classes: 1,683,979 classes, max 24, **per-table max equal to P423's on 36,114/36,114**; the 181 group formulas are UNSAT, **all verified by drat-trim**;
  - full chirotope enumeration of 1,227 tables (all 506 with U ≥ 36, index 2568, 720 random): 658,592 chirotopes, per-table max equal to P423's on 1,227/1,227; 507 per-table completeness proofs verified.
  - It uses only N = 12: no Lemma-3 induction, no other N.
- **P423 is a second route.** It agrees on the hard set and on every per-table maximum.
- **E7 is closed at N = 12.** The H = table half: P427 (903 tables) and the referee's share (90 tables). The block-disjointness half: P423's own phase 1 rerun with the assertions, no failure, with the same block counts and the same hard set.
- **R1\* at k = 4 no longer rests on the batch-19 referee's own checker.** The referee re-derived it with every UNSAT checked by drat-trim: 10 level proofs, 793 per-table proofs, 28,649 chirotopes, max 15.
- **Single-route items left:** only the reviewed setting (batches 15–19) and the necessity of the 3-term GP conditions. Both computations were written by Claude models: the independence is of code, encoding, solver version and checker, not of authorship.

## 1. Verdicts
| claim | verdict |
|---|---|
| 0, the (D-end) induction reading | CONFIRMED, sharpened (§3) |
| 1a, phase 1: 36,114 hard tables; cloud = PC as a set | CONFIRMED |
| 1b, phase 2: every index once, 0 failures, max 24, max by U | CONFIRMED (the class count 1,737,572 is P423's own partition: confirmed as a tally; the referee's partition has 1,683,979) |
| 1c, (E_LP) on 12 labels, hence R1\* at k = 5 | **CONFIRMED (computer-assisted)** |
| 1d, the "still unchecked" list | superseded: every item closed |
| 2, P427 | CONFIRMED |
| 3, P426 | CONFIRMED by reading (not rerun) |
| 4a, P424a single-cell integrality | CONFIRMED for m = 4…9; **cells have length ≤ 6: PROVED** |
| 4b, P424b (D-end) on the hard N = 10 set | CONFIRMED exactly on 6,609 chirotopes, including all 2,076 zero-margin ones (float error ≤ 3.3·10⁻⁷) |
| 5, P425 | NOT CHECKED (not in the batch) |
| 6, process | CONFIRMED WITH FIXES (F3–F5) |
| "(D-end) via R_small" | **NOT PROVED** (§3) |

## 2. Errors (correction headers added to the records)
- **F1** P423 record, Results: the raw sha f4bf008d… is the **cloud** file. The PC file, whose order the table indices use, is ae175a77…; PC index 2568 is cloud index 4659. Say "PC index" wherever an index is quoted.
- **F2** P423 record, Caveats: "class blocking and the block clause not checked by a referee" is stale (batch 19 §5 and batch 20 both checked them).
- **F3** prereg P423 RESULT: the 21:38 entry's predictions were not reported. P2 "completes within 8 h (35 %)": met in wall time, but with 4 parallel parts, not one process. P3 "no LP bound > 25 (80 %)": MET.
- **F4** P424 record, P424a: "those lengths do not occur anyway" was stated on evidence only (now proved). The preregistered cell-length check (N = 8 set via lib420) was replaced by random configurations from an unshipped cell; m = 9…12 were not run (m = 9 now run; m ≥ 10 irrelevant).
- **F5** P424 record, P424b: the prereg said exact Φ_LP; floats were used. This should have been marked as a deviation. No effect.
- **F6** P424 record, P424b "Reading": "Fable's both-ends failures at N = 7, 8 must lie on block-certified tables" is **wrong at N = 8**. Both ends work exactly on all 28,985 chirotopes with U ≥ 10; any PH6 failure at N = 8 must have U ≤ 9, where (D-end) is not needed. (P425 S8 showed the same.)
- **F7** CLAIMS 4a: "evidence that m ≤ 6" is now proved.
- *Clarification:* the value 24 is reached on 7 tables, all U = 26: PC indices 821, 1265, 2566, 2567, 2568, 3637, 3638. P423's summary names only the first one met.

## 3. (D-end): what is proved, and where it stops
- **The reading is correct, and sharper:** since R1\* at k needs only N = 2k + 2, **(D-end) on every even N ≥ 14, plus (E_LP) at N = 12, gives R1\* for every k**, hence Bihan's constant 1/8 at n = 4. Odd N and N ≤ 12 are not needed. B(n) − B(n−2) = n − 2 for all n ≥ 2.
- **Lemma E (end restriction), PROVED.** For an end e, let E_e be the crossing pairs whose 4-set meets the two end vertices D_e, a_e = |E_e|, ℓ_e the max over Q(γ) of the end terms, and b_e the most disjoint full Lemma-G blocks inside E_e. Then **Φ(γ) − Φ(γ_e) ≤ ℓ_e ≤ a_e − 2b_e.**
  - Proof idea: 6-sets avoiding D_e have the same cells in γ and γ_e, so Q(γ) projects into Q(γ_e), and the objective splits into the minor's part plus the end terms.
  - Corollary: R_small works whenever min(a_L, a_R) ≤ n − 2; and (D-end) holds for the whole table whenever min_e(a_e − 2b_e) ≤ n − 2.
- **Where it stops:**
  - On the hard tables, Lemma E settles 15/28 at N = 8, 556/793 at N = 10, 0/22 at N = 11 and **25,005/36,114 (69 %) at N = 12**. Every other table misses by exactly 1, except **204 N = 12 tables that miss by 2**. The typical failure: a_L = a_R = n − 1 and no band block.
  - Non-block rows (type-A rows that are not 2×2 blocks; chained type-B half-rows) close most of the gap, but they depend on the chirotope, so no table-only argument can give them.
  - **End-only arguments cannot suffice.** At N = 8, chirotope 0xa9654c75463ec6 (U = 10, Φ = 6) has ℓ_L = ℓ_R = 6 > n − 2 = 5 at both ends, yet dL = dR = 4, because Φ(γ_L) = Φ(γ_R) = 2. Some cases need the minor's LP value. Every such case seen has Φ(γ) ≤ B(n) − 3.
  - Rejected alternatives: one-vertex deletion (budget ⌈(n−2)/2⌉) and deleting {0, n} both fail often from N = 10.
- **The referee's suggested target:** if a_e − 2b_e ≥ n − 1 at both ends, then either a non-block band row (in a 6-set meeting D_e) cuts ℓ_e to n − 2, or the minor has slack: Φ(γ_e) ≤ B(n−2) − (ℓ_e − (n−2)). First the excess-1 case: a band with n − 1 pairs and no full block contains one binding non-block row (a half-row pair, or a 6-cell row through {0,1,2}), or else forces one unit of slack in the minor.

## 4. What this changes
- **k = 4 and k = 5 are settled (computer-assisted, reviewed):** R1\* at V = 11 and V = 13 (V = 2k + 3), with the batch-15 reduction. Addenda 30–31 are out of date: they need an erratum and the new results (k = 4, k = 5), **on Bear's go only**.
- **Next computations, candidates:**
  - **N = 14 (k = 6) by the same route.** Size it first: N = 12 took 10 min (levels) + 55 min (classes) on 2 cores in the referee's run; N = 14 is much larger (more triples, U up to about 60).
  - **Lemma E as a filter at N = 14:** tables with min_e(a_e − 2b_e) ≤ n − 2 need only (E_LP) at N = 12, which is now proved. Only the rest need the LP.
  - P425 (end rules on block-certified tables) goes to batch 21, with the referee's Lemma E and excess analysis as context.
- **Proof route:** (D-end) on even N via Lemma E plus a non-block-row or minor-slack lemma for the excess-1 and excess-2 bands (§3). A Fable brief is the natural next step.
