# Batch 23 cold review — outcome register (P437 Fable step-back; 2026-12-13, 16:17 PT, Opus 5.5)

Wins over the P437 record. Report: `math-lab/REPORT-batch23-referee-2026-12-13.md` (3b4b4888…3e83); code, logs, DRAT: `math-lab/referee-batch23-2026-12-13.tar.gz` (4c4095ca…9848). Reviewer: fresh Opus sub-agent (same model family, not independent). Full report not copied here (project size cap).

## Verdicts
- **T1** (vertex deletion): CONFIRMED (OWN on (DEG2) and 8 of the 69; rest from logs). NOTE 1's KILL correction is right: only the uniform-budget step is excluded.
- **T2** (truly free): CONFIRMED (OWN), all 8. Heights recomputed exactly; the 3 Gordan certificates (supports 8, 11, 7) exact.
- **PH1** (no lifting): CONFIRMED (OWN). Encoding is a correct necessary condition; independent re-encoding agrees on all 90. **Every UNSAT (69 C_max, 2 FB) is refuted by unit propagation over 5–24 GP relations**; drat-trim VERIFIED on 4 (2 rerun by Claude).
- **PH2/PH3**: CONFIRMED (OWN), certified. Φ_OM = 9 on the 69 (best minor 7); P428 masks Φ_OM = 20 (LP 64/3), lifting-level (D-end) holds.
- **PH4**: CONFIRMED (OWN); minimal UNSAT label sets identical (36 at 7 labels, 33 at 8).
- **§1.5**: CONFIRMED WITH FIXES. C_max at the lifting level holds for N ≤ 8 unconditionally; at N = 9 conditional on P436 (unreviewed). (FB)/(D-end) fail for real heights at N = 11, 12 (depends only on T2).
- **§2–§3**: CONFIRMED WITH FIXES (E2, E3). §3 B recursion gives n²/4 + O(n log n); whether Cor. 28.10(c) tolerates that error is NOT CHECKED.
- Process: post-hoc labels precede runs; predictions match logs.

## Errors
- E1 §1.6: the 8-label gadgets need only 6 forced pairs (5 individually necessary), not "seven".
- E2 §2.3: "no cheap vertex at odd N" rests on the single (DEG2) N = 7 case; all 98 odd-N S4 instances have one.
- E3 §3 C: band bound is (a+1)b/4 + c_a, not /2 (constants 1/6, 3/20, 1/7 stand).
- E4: §1.5 also uses batch-17 item 2c (Q's rows valid on liftings; 0 violations in 2.72 M checks) and batch-22's complete runs.
- E5: ph2/ph3 logs print shortened masks.
- **E6 (corrects batch 22):** (FB) is false for real heights only at N = 11 (`0x152a…`) and N = 12; the N = 13 and `0xad4a…` masks have no lifting. C_max has no real counterexample. Batch 22's "realisable" meant the chirotope, not the pattern.

## What this changes
- Addendum 34 must state E6 (its LP-scoped wording is right; add the real-height facts).
- Next (referee and P437 agree): hand lemma from the two 7-label propagation proofs, then "Lemma OM7"; cold review of P436 for N = 9.
