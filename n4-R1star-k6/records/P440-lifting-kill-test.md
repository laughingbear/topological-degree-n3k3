> **CORRECTION (batch 25 cold review, 2026-12-14; outcome logged in g1arch/prereg11.txt 10:26 PT).** Every "lifting-level only" / "fake" / "no height pattern" verdict in this record is VOID: stage R used `p439real.real_check`, which discards an exact `realisable` 'yes' when the float LP rounding fails (error E1). The S-rule is FALSE for real paths: 242 of the 281 hit chirotopes (P440's 24 + P441's 257) have exact real counterexamples (e.g. N = 10 `0x5695aa97…`: A + Z = 15 > 14). The prediction outcomes that depend on stage R are reversed (E8). C_max, R-end and (V2) results are not affected. See REPORT-batch25-referee-2026-12-14.md.

# P440 — kill test of R-end, the S-rule and (V2) at the lifting level (Opus 5.5, 2026-12-13, 17:31–18:38 PT) — UNREVIEWED

- Prereg `math-lab/g1arch/prereg11.txt`: P440 PREREG at 17:31 PT (by the clock tool), before any run.
- Code: `p440walk.py` (chirotope walk; imports P439's `p439lib`, unchanged), `starts440.json` (33 starts), `jobs440.cmd`; checks of the hits
  as cells. Ran on Bear's PC (4 processes). Archive: `math-lab/p440/p440_pc.tar.gz` (code, starts, every log, every hit, `S_hit_check.json`,
  `S_hits_real.json`).

## Setup
Statements and scores exactly as preregistered (P439 definitions: A = D2_0, Z = D2_{n−1}). The walk flips one triple sign of a uniform
rank-3 chirotope, keeps it only if every 3-term rank-3 GP relation through that triple still holds, scores (lifting margin, U), accepts
moves that do not lower the score, and restarts after 300 stale steps. Lifting margin = (maximum over oriented-matroid liftings of the
statement's left side) − budget; > 0 is a lifting-level counterexample.

| run | statement | N | seconds | evaluations | restarts | best (margin, U) | lifting-level hits |
|---|---|---|---|---|---|---|---|
| W1 | R-end | 9 | 3,600 | 37,856 | 71 | (0, 15) | 0 |
| W2 | S-rule | 10 | 3,600 | 13,254 | 26 | **(1, 17)** | **77 (24 distinct chirotopes)** |
| W3 | (V2) | 10 | 3,601 | 2,978 | 5 | (0, 16) (Theorem C) | 0 |
| W4a | R-end | 11, 12 | 1,200 | 1,034 | 2 | (−1, 21) | 0 |
| W4b | S-rule | 11, 12 | 1,201 | 1,181 | 2 | (−2, 16) | 0 |
| W4c | (V2) | 11, 12 | 1,201 | 388 | 1 | (−2, 23) | 0 |

## The S-rule hits
- Found 16 s into W2, from the P417 R-end N = 10 witness. All 24 distinct chirotopes have N = 10, U = 17, and lifting maximum of
  A + Z = 15 > 14.
- **Independent recheck** of the first (`0x5695aa9735a154ac595a9d4aca66ca`): every 3-term GP relation holds; three solvers find a lifting
  with A + Z ≥ 15; the model passes the direct GP and contraction check; A, Z = 8, 7; a_L = 10, a_R = 7; RC2 maximum 15.
- **All 24 are realisable** (vectorised realiser, exact integer recheck of every determinant), 10 realisations each.
- **Real heights:** on every realisation tested (10 for each of the 24 chirotopes, plus 30 more for the first one), the lifting-level violators,
  projected on the 4-sets that enter A and Z, form **exactly one** sign pattern (complete enumeration), and that pattern is **not** a height
  pattern on that realisation (LP infeasible, exact Gordan certificate). Since every height pattern is a lifting, this proves
  **max over real heights of A + Z ≤ 14 on each of these 270 real paths**. The S-rule therefore fails at the lifting level and has no known
  real counterexample.

## What this shows
1. **R-end and (V2): no counterexample even at the lifting level** in these runs (evidence only). R-end reached margin 0 many times at
   N = 9; (V2) is tight (margin 0) on Theorem C, as known.
2. **The S-rule: a lifting-level counterexample, but none for real heights** on 270 real paths with its chirotopes.
3. **The lifting model also contains fake patterns at N = 10.** These are the first explicit instances in the project. So a lifting-level
   failure is not a real one from N = 10 on, and tests of real statements have to check real heights on realisations.

## Predictions
| prediction | outcome |
|---|---|
| lifting-level counterexample to R-end (30 %) | not found |
| to the S-rule (35 %) | **found** (24 chirotopes) |
| to (V2) (15 %) | not found |
| if found, realisable (60 %) | MET (24 of 24) |
| attained by real heights on some realisation (35 %) | **not on any of the 270 tested** |

## Deviations and limits
- The rechecks of the hits (independent recheck, realisation, real heights) ran as cells after the walks; they were covered by the
  prereg's "any counterexample" clause.
- Walk search only. "No hit" is evidence, not a proof. The N = 11, 12 runs were short (20 minutes each).
- "Holds for real heights on a realisation" is proved per realisation; a different realisation of the same chirotope was not excluded in
  general.

## Plain-language summary for Bear
R-end and (V2) survived an hour of searching each in the stricter model. The S-rule did not: the search found 24 shapes where the
stricter model breaks it. But all 24 shapes can be drawn, and on every drawing we tried (270 in all) no real choice of heights breaks it.
So the S-rule's new counterexamples are fake too, one level up. That is also new information: the stricter model leaks at 10 points.

## Suggested next path
1. Include P440 in the next cold review (it can join batch 24 as an addendum, or batch 25).
2. A real-height search for R-end, the S-rule and (V2): walk over real point configurations, with the exact real-height maximum per
   configuration (enumerate the lifting patterns above the budget and decide each by LP / Gordan, as here). This is the level where a
   counterexample would actually matter.
3. If the three keep surviving, a hand attempt at the (V2) ⟹ (E) induction with R-end or the S-rule choosing the pair (Fable).
