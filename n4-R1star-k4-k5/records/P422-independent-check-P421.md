# P422 — independent check of Fable's P421: (E_LP), hence (E), for every chirotope on 9 and 10 labels reproduces with own code, so R1\* at k = 4 (V = 11) now rests on two independent computations (2026-12-12, 21:13–21:25 PT, Opus 5.5) — UNREVIEWED

- Prereg `prereg11-P419-P423.txt`: P422 at 21:13, NOTE 1 at 21:19, RESULT at 21:25.
- Code and logs: `math-lab/p422/p422_code_logs.tar.xz` (SHA256 `30c2749f…1c6b`); in this package `tree/p422/`. Ran in the cloud container (python-sat 1.9.dev27, cadical153).
- Part (e) ran on the PC: `p420/e422.py`, `p420/out/e422.log` (in `tree/p420/`).
- **Independence:** own SAT encoding (written for P422, class `Enc` in `b422.py`), own cardinality choice, own Lemma-G block check, own LP (`lib420`). Fable's files were used only as data (table lists, chirotope strings, vectors).

## Results
| check | P421 | P422 (own) |
|---|---|---|
| encoding: chirotopes at N = 5, 6 (χ(012) = +) | 192, 11,904 | **192, 11,904** |
| N = 9 tables with U > 12 | 2,639 | **2,639, equal as sets** (2 s) |
| N = 9 tables with U ≥ 15, against a **non-SAT** enumeration (P420's DFS extender, exhaustive for U ≥ 15) | 180 | **180, equal as sets**; all 659 tables of P420's U ≥ 13 share lie in the list |
| N = 9 hard tables (fewer than `need` disjoint full 2 × 2 blocks) | 0 | **0** |
| N = 10 tables with U > 16 | 49,147 | **49,147, equal as sets** (118 s) |
| N = 10 hard tables | 793 | **793** |
| N = 10 chirotopes of the hard tables | 28,649 | **28,649** |
| max exact LP bound on them (B(9) = 16) | ≤ 16 | **15** (LP > 16 on 0) |
| chirotopes where A/B packing falls short | 1 | **1, the same chirotope** |
| the counterexample: realisable, U = 17, 0 gadgets, LP 15 | yes | **yes** |

**Wording fix to P421 §6.** The counterexample's crossing table is 15 of the 16 pairs with j − i even ((2, 8) is missing) plus (1, 8) and (2, 9). It is not "all 16 plus (1, 8)". P421's own arc display shows the right table.

## Verdict
- **(E_LP), hence (E), holds for every uniform rank-3 chirotope on 9 and 10 labels.** This rests on two independent SAT encodings and LP codes, and at N = 9 also on a non-SAT enumeration for U ≥ 15.
- With the proved chain (E) ⟹ R1\* (batches 15, 16, 18), **R1\* holds at k = 4, i.e. V = 11.**
- **What it still rests on:**
  - the 3-term Grassmann–Plücker characterisation of uniform rank-3 chirotopes;
  - the solvers' UNSAT answers (no proof log kept by either side);
  - Lemma G and the exact LP certificates.
- **Not checked here:** P421's N = 11 run (P423 later re-did N = 11 by another route; records/5) and P421's (P_gen) / (D-end) statistics.
