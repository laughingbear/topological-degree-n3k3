# P423: level-stratified exhaustive (E_LP) at N = 9, 10, 11, 12 (Opus 5.5, 2026-12-12) — UNREVIEWED

Prereg: `prereg11-P419-P423.txt`, entries "P423" (21:38 PT) and "P423 N = 11 RESULT and N = 12 phase-2 plan" (21:53 PT).
Process slip, stated first in the 21:38 entry: the N = 9 and N = 10 controls and the N = 11 run were started before that entry was written.
Code and logs: `math-lab/p423/p423_cloud_2026-12-12.tar.xz` (sha256 4af7a050…9e49); in this package `tree/p423/cloud/` (cloud runs) and `tree/p423/pc/` (the N = 12 phase-2 drivers).

## Question
Does (E_LP) — max over the LP polytope Q of X ≤ B(n) — hold for every uniform rank-3 chirotope on N labels, N = 9 … 12? By Lemma 3 (batch 18, proved), (E_LP) at all N ≤ 2k+2 gives R1\* at k. N = 12 is k = 5.

## Method (`t423.py N`)
- SAT encoding of chirotopes on N labels (`b422.py`, own encoding from P422: 3-term Grassmann–Plücker, χ(012) = +1), with one variable y_p per pair p telling whether p is a crossing pair.
- **Phase 1, levels.** For u = B + 1 upward: cardinality Σ y = u exactly (sequential counter). For each crossing table T found:
  - need = ⌈(u − B)/2⌉. If T holds `need` crossing-disjoint full 2×2 blocks (MILP packing), the table is safe for every chirotope with that table: each block is a Lemma-G gadget (batch 17, proved), its row bounds the block's four terms of X by 2 on Q, so X ≤ U − 2ν ≤ B on Q. Add the clause "not all 4·need y's of these blocks" (it removes every table containing them).
  - Otherwise T is a **hard table**: block T exactly and keep it.
  - A level ends at UNSAT; when Σ y = u is UNSAT at once, an "at least u" check decides whether any table with U ≥ u is left.
- **Phase 2, hard tables.** Enumerate the chirotopes on each hard table (assumptions = the table). For each one, solve the LP exactly as Lemma 2 needs: dual y rounded to rationals, bound = 2Σy + ‖c − Σ y a‖₁ (valid for any y ≥ 0). Then block every chirotope that agrees on all triples of the 6-sets whose cells carry a row with y > 0 (clause conditioned on the table): the rows, the objective and the residual are the same on all of them, so the same certificate holds. If a bound exceeds B, only that chirotope is blocked and a failure is logged.

## Results
| N | B(n) | hard tables (by U) | classes certified | max exact LP | failures | time |
|---|---|---|---|---|---|---|
| 9 | 12 | 0 | 0 | — | 0 | 0 s |
| 10 | 16 | 793 (17:411 18:15 19:241 20:30 21:63 22:11 23:17 24:4 25:1) | 9,564 | 15 | 0 | 77 s |
| 11 | 20 | 22 (all U = 21) | 754 | 15 | 0 | 32 s |
| 12 | 25 | 36,114 (phase 1; below) | phase 2 running at shipping time | — | — | phase 1 11 min |

- N = 9 and N = 10 match P421 and P422: 0 hard tables at N = 9; 793 at N = 10.
- N = 11 matches P421's 22 hard tables at U = 21. P421 had already certified (E_LP) at N = 11; this is a second route (shared encoding with P422, not with P421).
- N = 12 hard tables by U: 26:11392, 27:327, 28:10732, 29:609, 30:7047, 31:740, 32:3149, 33:476, 34:994, 35:142, 36:335, 37:69, 38:77, 39:20, 40:4, 41:1. No table has U ≥ 42.
  - `out/t423_12_hard.json`: raw sha256 f4bf008d…7e3f; sorted-set sha256 5e19485a…fc25.

## N = 12 phase 2 (running overnight when this package was built)
- On Bear's PC (4 cores): `t423p1.py 12` (phase 1 again, as a reproduction; compared by sorted-set sha), then `t423c.py 12 4 R` for R = 0..3.
  - `t423c.py` is `t423b.py` plus a checkpoint (one JSON line per finished table). The maths is unchanged; `pc/` holds both and the diff.
  - Supervisor `sup423.py`, up to 7 restarts per part.
- Prediction (prereg, 70 %): every class certified ≤ 25, so (E_LP) holds at N = 12, hence R1\* at k = 5, subject to review.
- The N = 12 phase-2 result is **not part of this batch**; it will follow separately. Review the method on N ≤ 11 and the N = 12 phase-1 output.

## Caveats
- All results are UNREVIEWED.
- The soundness of the block clause (phase 1) and of class blocking (phase 2) is argued above, not checked by a referee.
- The SAT encoding was validated only at N = 5, 6 (192 and 11,904, P422) and by agreement with P421 at N = 9, 10, 11.
- No proof log for the UNSAT answers.
