# Referee files — cold review of the Universal Gluing / Run Theorem bundle (ug-review-2026-12-04.zip)

Everything here was written and run by the referee (Claude Fable 5.1, cold session; nothing but the bundle and the published addendum 17 was read).
Machine: 2 cores, Python 3.13, python-sat 1.9.dev25 (CaDiCaL 1.9.5, Glucose 4, MiniSat 2.2). The report is `REPORT-UG-coldreview-2026-12-04.md`.

| file | what it does | log |
|---|---|---|
| `refenc.py` | the referee's own encoder, written from CLAIMS §0 (slots, twist, (R), GP from the Grassmann–Plücker identity, windows, families T and G) | — |
| `t1_clauses.py` | on the CODE's clause sets (`tp.py`): A. tp (NOR unset / NOR=1) = refenc (T / G) as clause sets, 6 shapes; B. NOR=1 drops exactly the 2·#R5 five-literal (R) clauses and nothing else; C. step (iii): clauses(G(A_i)) ⊆ clauses(T(U)), 8 partitions incl. touching, interleaved, wrapping, reversed; D. step (iv): the GP clause set is mapped to itself by the reorientation of every single point and of 50 random point sets, the (R) set by none; E. step (ii): the twist split is exact on 145 125 slot evaluations of 3000 random χ | `logs/t1_clauses.{log,json}` |
| `t2_glue.py` | numerical attack on Lemma UG, exact values: max_T(U), each piece's twisted maximum over T(U), max_G(piece); V = 9, 11 | `logs/t2_glue.jsonl`, `.log` |
| `t2b_glue.py` | same for heavier shapes: piece maxima exact; for U the refutation test is one UNSAT call ("S_U ≥ UG bound + 1"); exact max_T(U) only within a 90 s cap (Glucose), otherwise the proven upper bound K is reported | `logs/t2b_glue.jsonl`, `.log` |
| `rerun/run_verify.sh` | the README's four `verifyB.py` commands (NOR=1) rerun unchanged | `rerun/rerun_G*.{json,log}` |
| `t3_chain.py` | independent rebuild of every chain table (L, W, R) of every case in the cover files with refenc (CaDiCaL, V = 19 and 21) compared entry by entry with `chaingen2.tables`, plus the referee's own max-plus period check against the target and the "target − 1" control | `logs/t3_*.{json,log}` |
| `t4_gmax.py` | exact maxima over G (direct attack on the full instance, no cubes/cover): pair, 3-, 4-, 5-block at V = 9…19; T maxima of the 5- and 6-block at V = 13, 15 | `logs/t4_gmax.{jsonl,log}` |
| `t5_fix.py` | FIX range of the fixed model in G over the FULL range −n_fix..n_fix (two totalizers), three solvers, V = 21 and 25 | `logs/t5_fix_G*.json` |
| `t6_margins.py`, `t6b_margins_variants.py` | the arithmetic of §4 by dynamic programming: savings, every k ≥ 3 splits into 3/4/5, the k*(b) table, R2 examples; variants with parts 1, 2 allowed and without G5 | `logs/t6*.{log,json}` |
| `t7_shift.py` | shift invariance for G: exact equality of GP clause sets and of the slot literal tuples under x ↦ x + t (wrapping shifts included), and equal maxima of rotated runs | `logs/t7_shift.{log,json}` |
| `t8_single.py` | Lemma 1: one fan, no relations, 7 twists per V, V = 9…21: max = b, no two consecutive equal non-zero slots, and r1(j) is literally r0(j+1) | `logs/t8_single.{log,json}` |
| `t9_cover.py` | coverage of the KEPT cases: solver-free enumeration for G2/G3/G4 (2, 32, 32 768 sign vectors, FIX histograms), SAT with two solvers for G5 at V = 21, 25 | `logs/t9_cover.{log,json}` |

Run everything from this folder with `python3 -I <script> …` (paths to the bundle are hard-coded as `/home/claude/ug-pkg/ug-review-2026-12-04/`).
