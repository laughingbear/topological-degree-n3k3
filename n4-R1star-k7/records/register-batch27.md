# Batch 27 cold review: outcome register (2026-12-15)

The referee was a cold subagent (Claude Opus 5.5, no prior context) with its own encoding. Its report is `../referee/REPORT-batch27-referee.md`;
its code and logs are `../referee/referee-batch27-2026-12-15.tgz`. Its package held CLAIMS C1–C4 and verbatim excerpts of Addendum 35;
the excerpts were supplied for its second pass.

**Nothing refuted. R1\* at k = 7 (V = 17) is CONFIRMED.**

## Verdicts
- **C1, QB0 is sound: CONFIRMED.**
  - **Code reading:**
    - the GP clauses are complete;
    - the crossing selector and the term sign are right;
    - the `sum_ge` / `path_le` bounds point the right way;
    - the lemma clauses are implied, including the new domino pairs across the gap and the end ears.
  - **Normalisation:** χ(012) = + (by reorienting ∞) is a true symmetry, and it is the only normalisation in the counted CNF.
  - **Own encoding:** it imports nothing from the package.
    - It matches brute force at N = 5 and 6 (3,840 and 3,486,720 pairs).
    - Threshold tables of 250 cells at each N show 0 mismatches.
    - It agrees with QB0 on 60 random instances at N = 7–10.
    - It gives the same verdicts on QB0 at N = 10, 12 and 14.
- **C2, the N = 16 run: CONFIRMED.**
  - The rebuilt CNF sha256 equals 0e24f5a4…a528, and its clauses are identical to `p457.build`.
  - The loader feeds every clause, the cube variables are right, and the 64 masks cover every case.
  - From the raw logs: masks 0..63 are all UNSAT, none SAT.
  - **Re-solved by the referee:** cubes 55 and 63 with this code, and cubes 0, 55 and 63 with its own encoding. All UNSAT.
  - **Referee's glucose4 DRAT proofs, all s VERIFIED:**

    | instance | proof lines |
    |---|---|
    | QB0 N = 12 | 171,876 |
    | QB0 N = 14 | 4,647,258 |
    | N = 16 cube 55 | 5,515,881 |
- **C3, gates: CONFIRMED.**
- **Item 4, the chain to R1\* at k = 7: CONFIRMED.**
  - The lifting sum and X(path) are the same quantity.
  - B(n) = Σ⌈(j−2)/2⌉ = ⌊(n−1)²/4⌋ (checked for n = 3..20).
  - The 14-label lemma comes from **Theorem 35.1, proof step 1** (QB(14) UNSAT, which covers non-realisable χ), not from the statement
    of 35.1.
  - k = 7 ⇔ V = 17 ⇔ N = 16. The proof of Lemma 35.5 was read and is correct.
- **C4, errata to an internal record (P453): CONFIRMED WITH FIXES.** The fixes were applied to that record. They do not concern this
  addendum.

## Errors (all minor; none affects the result)
| error | what it is | status |
|---|---|---|
| E1 | The P461 median counted cube 36 twice; it is 2,329 s, not 2,338 s | fixed |
| E2 | That the laptop built the same CNF rests on a tool-printed sha in an unshipped log | accepted evidence gap. The build is deterministic, and the referee re-solved laptop cubes 55 and 63 |
| E3 | The N = 16 positive-control model was not shipped | accepted evidence gap |
| E4 | The P457 prereg cites Theorem 35.3 for the lemma; it must be 35.1, proof step 1 | fixed in the records and the addendum |
| E5 | The counted run had no proof files | accepted evidence gap. The referee made a DRAT proof for cube 55; the P462 proofs (Remark 36.4) are unreviewed |

## Not checked
- the 59 N = 16 cubes not re-solved;
- the unused `sym` / `card` options;
- the laptop's duplicate run of cube 37;
- the P462 proofs.
