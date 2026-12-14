# Batch 25 cold review — outcome register (P442 Fable, P441 + P440 Opus; 2026-12-14, 10:26 PT, Opus 5.5)

Wins over the P440, P441 and P442 records. Reviewer: fresh Opus window (same model family, not independent). Full report: math-lab/REPORT-batch25-referee-2026-12-14.md; referee code and logs: math-lab/referee-batch25-2026-12-14.zip.

## Banked (computer-assisted; two independent encodings; DRAT-checked)
- **Phi_OM <= B(n) for every chirotope at N <= 14.** At N = 14 (B = 36): referee's own CNF UNSAT (cadical153 1,697 s; kissat404 991 s); P442's xcheck CNF rebuilt byte for byte (sha f268ba4b…5615a7ec), glucose4 proof regenerated (7,597,931 lines), drat-trim s VERIFIED.
- **Hence R1\* at k = 6 (V = 15)**, LP-free: real heights give liftings, and X(S) = iota*eta pair by pair, so Phi_true <= Phi_OM <= 36 for every generic planar path of 14 vectors (referee §3). New; the proved range was k <= 5. The degree reading (deg <= D(15) = 21) uses P346 L1/L2, not rechecked by this referee.
- **C_max at the lifting level (hence for real paths) for every chirotope at N <= 13**: every query UNSAT in two encodings, each with a drat-trim-verified proof (N = 13 QL a = 11, 12: referee's own encoding, plus P443's xcheck proofs).
- P443 (UNREVIEWED, one encoding for the QL part): C_max(14) heavy-end queries QL a = 12 (912 s), a = 13 (1,858 s), a = 14..21 all UNSAT, so C_max at the lifting level holds at N = 14 too, pending a second encoding / DRAT.

## Refuted
- **The S-rule (A + Z <= 2(n − 2)) is FALSE for real paths.** Exact integer witnesses at N = 10 (A + Z = 15 and 16 > 14) and N = 11 (17 > 16); 242 of the 281 S-rule hit chirotopes have exact real counterexamples (the other 39 are undecided, not refuted). Opus rechecked the three witnesses with separate exact code: all violate. The S-rule is out as an inductive hypothesis.

## Errors
- **E1 (critical; Opus's code).** `p439real.real_check` (lines 40–45) appends an exact `realisable` 'yes' to `certs` and blocks the pattern when `heights_lp`'s rounded point fails — which it always does at |G| ~ 1e4. So stage R could never report a real counterexample. Every P440/P441 "lifting-level only" / "fake" verdict is VOID. Correction headers added to both records (math-lab). Any other `real_check` "no" without a logged certificate must be rechecked before use.
- E2/E3: P440's "first explicit fake patterns" and "A + Z <= 14 on 270 real paths", P441/P442/brief "257 S-rule hits, all fake" — false.
- E4: P441 Instabox: the 34 complete cubes hold 1,440,053 models (not 3,004,150); 0 violations either way.
- E5 (cosmetic) NOTE 3 restart time 14:47:18Z; E6: P442 T2e ran the plain (stronger) form, not the preregistered necessary-violator form, undisclosed; E7: "superset" should read "exactly the uniform chirotopes".
- E8: prediction outcomes reversed by E1 — P441 "real S-rule counterexample (10 %)" MET; "all four survive at the real level (80 %)" FAILED; P440 "attained by real heights on some realisation (35 %)" MET.

## Verdicts
A1, A2, A3, A6, A7 CONFIRMED (OWN); A4 CONFIRMED (OWN) N <= 12; A5 CONFIRMED (reading + own derivation); A8 in part; A9, B3 CONFIRMED WITH FIXES; B1 CONFIRMED (reading + logs), K2 wrong; **B2 REFUTED**; C1 realisable CONFIRMED, "no height pattern" REFUTED; C2 CONFIRMED (logs); D1 YES.

## Do not build on
Any P440/P441 "no real heights" verdict; P441's K2 control; P442 §6's sentence on the S-rule; any earlier `real_check`-based "fake" verdict until rechecked.

## Status of the candidates
C_max: still the candidate for all N; unaffected by E1. R-end, (V2): unaffected. S-rule: dead.
