# Batch 22 cold review — outcome register (P433 Fable; P431, P432, P434, P435 Opus; 2026-12-13, 15:19 PT, Opus 5.5)

This register wins over the P431–P435 records.
**Correction (batch 23 E6, 16:17 PT):** "realisable" below means the chirotope, not the pattern. (FB) fails for real heights only at N = 11 (`0x152a…`) and N = 12; C_max has no real counterexample (the 69 have no lifting).
- Report: `math-lab/REPORT-batch22-referee-2026-12-13.md` (sha a7cd1fd9…ba98); project copy `claude/results/topdeg-batch22-coldreview-REPORT-2026-12-13.md`.
- Referee code and logs: `math-lab/referee-batch22-2026-12-13.zip` (295c5875…c597), unpacked in `math-lab/referee-batch22/`. `sh run_all.sh [stage]` reruns it; it needs only python3 + numpy + scipy + python-sat.
- Spot check: `item2_types.py` rerun (Theorem S check PASS, output identical) and `item1_cex.py` rerun (11 records, identical apart from timing).
- Package reviewed: `batch22-review-2026-12-13-pkg.zip` (52f665c1…b84e), with the prompt's addendum on the N = 9 C_max counterexample.
- Reviewer: Opus 5.5 in a fresh context. For P431, P432, P434 and P435 this is a cold read by the same model, not an independent model. All items marked OWN were recomputed with the referee's own code (`rlib22`, `enc22`).
- Prereg outcome entry: `math-lab/g1arch/prereg11.txt`, 15:19 PT.

## 0. Headline
- **Nothing that was proved before is affected.** The proved range is still R1\* at k ≤ 5 ((E_LP) at N ≤ 12).
- **Newly PROVED (computer-assisted):**
  - **Theorem S:** the signed conic family C_t is free with U = k², for every k and t. The referee redid the type argument abstractly: 448 six-set types plus 16 domino types, a finite check that does not depend on N. Freeness was also confirmed by its own exact LP for N ≤ 16. So saturated chirotopes exist at every k.
  - **Lemma R7:** eight table-only gadgets on 7 consecutive labels, each saving 2. The completeness claim is correct as scoped (gadgets certified inside 6- or 7-label windows).
- **Refuted, also for real planar paths:**
  - **(FB)**, at N = 11, 12, 13. It holds at N ≤ 10 (the referee's own complete runs).
  - **One-sided (FB), (DEG1), (DEG2)**, at N = 7, 7, 8.
  - **C_max**, at N = 9: 69 free violators, all in the core case of P433's step (κ = 3, x_L = 2, x_R = 0, over a tight C_max(7) minor). There are none among free chirotopes at N = 10 or 11 (complete). The step cannot be closed there; no constant-slack, corner-corrected or one-end variant closes it either.
- **Classification of saturated chirotopes, and no gap at U = B(n):** confirmed for k ≤ 5 by three independent codes (P431/P432, P433, referee). At k = 6 (N = 14) it rests on P433's single class-blocking run, which the referee found sound by reading but did not rerun.
- **The U = B(n) + 1 reduction** (a_e = n − 1) is right. The case a_L, a_R ≥ n is open and needs more than the classification.
- **The referee's judgement:** there is no live inductive hypothesis at present. The end-minor route (Lemma E) has now failed in five forms: (D-end), (PEEL), (LOCAL), (FB) and C_max.

## 1. Verdicts
| claim | verdict |
|---|---|
| 1a (FB) false at N = 11, 12, 13; holds at N ≤ 10 | **CONFIRMED** (OWN; realisable) |
| 1b one-sided (FB), (DEG1), (DEG2) false | **CONFIRMED** (OWN; realisable) |
| 1c C_t, table T_t, U = k² | **CONFIRMED** (paper + OWN, N ≤ 24) |
| 1d Theorem S | **CONFIRMED — PROVED** (computer-assisted; N-independent type check) |
| 1e classification k ≤ 6 | **CONFIRMED for k ≤ 5** (OWN); k = 6 sound by reading, NOT rerun |
| 1f no gap at U = B(n); rigidity | **CONFIRMED for N ≤ 12** (at N = 8 every non-free one saves ≥ 2); N = 14 not rerun; rigidity confirmed at N = 8, not rerun at N = 10 |
| 1g U = B(n) + 1 reduction | **CONFIRMED WITH FIXES** (E1) |
| 1h C_max | step algebra **CONFIRMED** (E5 wording); **C_max REFUTED** at N = 9; N ≤ 8 runs CONFIRMED (min margin 1; tight cases with K = τ exist) |
| 1i Lemma R7 | **CONFIRMED — PROVED**; packing counts exact (2/84, 348/2,561, 16/326) |
| 1j lev433 | soundness **CONFIRMED** by reading; runs not rerun |
| 2 P435 | **CONFIRMED** |
| 3a, 3b P431 | **CONFIRMED** (counts 55/795 and 1,123/177,449 reproduced) |
| 4a P432 | **CONFIRMED** (19,673 tables; 5 = C_t; own complete run) |
| 5a, 5b P434 | **CONFIRMED** by reading plus the control; 5c estimate fairly labelled |
| 6 process | **CONFIRMED WITH FIXES** (E3; P431's placeholder checksum, disclosed; NOTE 6 prediction now failed) |

## 2. Errors (none affects anything proved; correction header added to the P433 record)
- **E1.** P433 §3.4, RESULT T2b and CLAIMS 1g: the last row at each N (t = k − 1 of the N-level family, run on N − 2 labels) is −C_0, not a family member. At N ≤ 12 it duplicates t = 0, and every genuine member was run, so the result stands. **At N = 14 only C_0 was checked**; "the two outer members" is wrong.
- **E2.** P433 §3.1, §4 item 1 and §7 step 4: "the free case of C_max survives where (FB) fails" is false at N = 9.
- **E3.** `jobs433.cmd` lacks the command lines of the ext433 runs at N = 8 and 10, which ran before NOTE 2.
- **E4.** P433 §3.5: the "partial N = 9 run" covered only levels K ≥ 23; the failures are at K = 19.
- **E5.** P433 §2.3: "holds if x_R ≤ 2 − κ (through R)" is sufficient only when x_L + 2 − κ ≥ 0. Harmless.
- **E6.** Cell S6 prints η = −ι; the record's formula gives +ι for the vector chirotope. These are two sign conventions, and the record is right.

## 3. P436 (Opus, not in the batch) against the referee
- P436 ran the exact C_max check at N = 9 over **all** chirotopes, not only free ones. It completed on both machines and found **exactly 69 violators** (PC 33, Instabox 36, no overlap).
- That set **equals** the referee's 69 free violators. So at N = 9 every C_max violation is free.
- N = 10, so far: 0 violations in every finished cube. The PC's 75 cubes are complete; the Instabox's run is in progress, and the PC is helping with 42 of its cubes. Record to follow.

## 4. What this changes; the referee's suggested route
- **Proved range unchanged:** R1\* at k ≤ 5.
- **New proved facts:** Theorem S (saturated chirotopes exist at every k) and Lemma R7.
- **Proof route for every k:** no live inductive hypothesis. Still true but unproved: "free ⟹ U ≤ B(n)", (SPLIT), the classification for every k, and the gap and rigidity statements.
- **The referee's three suggestions:**
  1. **(E_LP) at N = 14 by computation** (R1\* at k = 6): P434's levels with blocks + R6 + **R7** gadget clauses, Lemma E′ band clauses, and **class blocking with local LP certificates** (translate / mirror / negation), with an exact LP only on what survives. P434 is on hold as the backup plan.
  2. **A non-end induction.** Every success so far has been a finite local certificate (G, R6, R7, cells) or an explicit global ±1 point (Theorem S), which suggests a direct dual construction. First describe the chirotopes with Φ = B(n) − 1; then test whether the N ≤ 12 dual certificates come from a bounded set of window types ("local certificate covering"), provable by a finite type argument like Theorem S.
  3. **Complete data at N = 9, 10 before proposing any new slack function:** max(Φ + ℓ_e − τ), split by (U, a_L, a_R, corner count). The free part is done (N = 9: 69; N = 7, 8, 10, 11: none).
