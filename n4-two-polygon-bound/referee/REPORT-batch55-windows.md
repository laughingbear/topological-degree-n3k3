> Excerpt from the batch-55 cold review: Items 2-4 (window maxima, the real (4,4) window, literature) and the error list. Item 1
> (V = 21) is in the fortieth addendum's referee folder.

# Batch 55 cold review: V = 21 (P508), window maxima (P529/P530), real (4,4) window (P531), literature (P532)

Referee: cold, own code, cloud container (2 cores, nice 19). No downloads; pysat 1.9.dev27 (bundled CaDiCaL 1.5.3).
Working folder /home/claude/batch55/work (scripts kept, see end).

## Summary

| Item | Claim | Verdict |
|---|---|---|
| 1 | max \|deg\| on C(21,4) = 45 (G(21), K = 46, 16 cubes UNSAT + DRAT) | **CONFIRMED** (provenance, CNF, cubes, exhaustiveness, variable meaning, and logs all check out). DRAT checks were run on the project's machines and the proofs were deleted, so the certificates cannot be re-checked by a third party (E3). |
| 2 | mu(7,7) = 31; (8,8): K = 39 SAT, K = 42 UNSAT pending | **CONFIRMED** (CNF sha identical, drat-trim log s VERIFIED with matching header, K = 31 SAT re-solved, model checked independently). (8,8) recorded: K = 39 SAT reproduced. |
| 3 | Real (4,4) window reaches 11 | **CONFIRMED** (both configurations: all 330 4-subsets nonzero; sum 11 recomputed with Fractions by a direct linear solve) |
| 4 | No published stick-link bound better than mn/2; 3mn/8 "appears new" | **CONFIRMED WITH FIXES** (mn/2 is the trivial projection bound; the hedge is adequate but should be kept, see E7) |

No critical errors. One moderate point: E3, about the standard of evidence for Item 1, not about correctness. The rest are minor.

## Item 2: window maxima
- `python3 window_sat.py 7 7 32 dump` gives sha `61bb5a9f…3f3ce8`, equal to `window_cnf_shas.txt`. The header `p cnf 11156 2988052` matches the drat-trim log ("11156 variables and 2988052 clauses"), which ends with **s VERIFIED** (854.6 s, 40,925 core clauses). (4,4) K12, (8,8) K39 and (8,8) K42 also have matching shas.
- K = 31 at (7,7): SAT (1.4 s). Checked independently (`check_model.py`, own GP and window code): 0 violations of all 3-term GP relations, window sum exactly 31. So mu(7,7) = 31 (UNSAT side by DRAT). K = 32 re-solved here as well: **UNSAT in 620 s** (pysat CaDiCaL 1.5.3, solver only), which agrees with the DRAT-verified result.
- The encoder logic was re-read: the four indicator variables per pair are correct (s = +1 with uval ±1 means u or −u in the open cone, M = +1; s = −1 means M = −1), and the counter bound K + #neg is correct.
- (8,8): K = 39 SAT reproduced (3.4 s), model GP-valid, sum 39. So mu(8,8) ≥ 39 and 39/128 > 3/10, as recorded. K = 42 UNSAT is pending DRAT (`window_8_8_K42.check.log` is empty), and K = 40, 41 are open. **Recorded, not reviewed.**
- mu(4,4) = 11 reproduced (K11 SAT with a GP-valid model summing to 11; K12 UNSAT).
- **E4** (minor, cosmetic): `p530/results.log` gives `solve=-3s` for window_4_5_K15, a timestamp artefact. The verified flag is unaffected.

## Item 3: real (4,4) window
`p531_check.py` uses its own Fraction arithmetic and finds the cone membership by **solving the linear system** for u, independently of the Cramer-sign test. For models 59 and 60:
- all C(11,4) = 330 minors are nonzero;
- Σ M over the 16 edge pairs = 11 in both. 11 entries are +1 and 5 are 0; the pattern is the same in both models.

This equals the abstract maximum mu(4,4) = 11, so the real maximum at (4,4) is 11, and windows of size 4 give at best 11/64. **CONFIRMED.**

## Item 4: literature (P532)
- **mn/2 is the trivial projection bound.** In a generic projection, two sticks from different components cross at most once. lk equals the signed number of crossings where the first component passes over the second, and it also equals the signed number where it passes under. So |lk| ≤ (number of crossings)/2 ≤ mn/2. Hsu's lk < mn/2 (P524) is this bound with a small refinement.
- The 3mn/8 bound (Wedge Lemma plus averaging over 2 × 2 cyclic windows) is a genuine but modest improvement. The sharp constant is believed to be 1/4: Hsu's stated goal, and torus-link doubles reach about mn/4.
- The record's "appears not to be in the literature found, fuller search (MathSciNet-level) needed" is appropriately hedged. **E7** (minor): any write-up should
  1. say "we did not find" rather than "new";
  2. present it as an improvement of the trivial projection bound mn/2, with 1/4 as the conjectured constant;
  3. before claiming novelty, check the weaving-pattern literature (Pach–Pollack–Welzl 1993, which Fable cited from memory and which is unverified). Local "2 × 2 over/under" obstructions for lines and segments are exactly what that literature studies, so a 2 × 2 sign lemma for sticks may already be there in another language. Also check stick-number papers for links (Adams et al., Jin 1997, McCabe, Huh–Oh, Calvo, Negami).

  The search was web only (no MathSciNet/zbMATH), so the wording should stay hedged.

## Errors
- **E1** (minor): enc.txt is described as "the encoder"; it is the A39 enc.py with comments removed. It is functionally identical (identical AST and identical CNF) but not byte-identical.
- **E2** (minor, record): the P508 launch entry says the PC was excluded (disk) and assigns the p-cubes to cloud and Simular lanes. A PC/WSL lane then runs pmmm/pmmp/ppmm/ppmp from 16:07:47, and no entry records that reassignment or what became of the cloud and Simular lanes. The final tally (line 77) is consistent with the logs.
- **E3** (moderate, evidence standard): the V = 21 DRAT proofs were deleted after the authors' own checks, and only one-line summaries remain, so no independent re-check is possible (unlike A39 V = 17, 19). The result stands, and the wording should say so.
- **E4** (minor): `solve=-3s` timestamp artefact in p530 results.log.
- **E5** (minor): the last two Instabox drat-trim checks are much faster than the others. Probably load; noted only.
- **E6** (minor, record): line 77 cites "exhaustiveness checked on the Instabox copies" but lists no Instabox shas. They are now supplied (`instabox_audit.txt`) and match.
- **E7** (minor): Item 4 wording, see above.

## Scripts (in /home/claude/batch55/work)
`astcmp.py` (encoder AST comparison), `gen.sh` (base CNF), `mkcubes.py` (copy of mkcubes.txt), `audit.py` (cube hashes), `cube_shas.txt`, `smallV.py`, `v21_realcheck.py` + `.log` (V = 21 real-chirotope checks), `win/solve77.py`, `win/solvekk.py`, `win/check_model.py` (independent GP and window-sum checker), `win/model*.json`, `win/solve77_K32.log`, `p531_check.py`. Large CNFs (base_a39.cnf, base_pc.cnf, cubes/) can be deleted.
