# P432 — the saturated chirotopes at N = 12 are exactly the conjectured block-flip family (Opus 5.5, 2026-12-13, 11:13–11:26 PT) — UNREVIEWED

- Prereg `prereg11-P431-P435.txt`: P432 (11:13), RESULT (11:26).
- Archive `math-lab/p432/p432_code_logs.tar.xz` (sha256 5b233c69…35b6); shipped unpacked as `tree/p432/`: `p432.py`, `stage0.log`, `stage2.log`, `sum432.txt`, `tab{8,10,12}.json`, `run{8,10,12}.jsonl`, `jobs432.cmd`, `b422.py`, `p420/lib420.py`.
- Where: Bear's PC (Claude Science kernel, 4 processes). Code: own `p432.py`, plus P422's `b422.py` and P420's `lib420.py`.

## Question
A chirotope is **saturated** if it is free (Φ = U) with U = B(n). P431 found exactly k of them at N = 2k + 2 for k = 2, 3, 4, all on one family of tables. Does the family continue at N = 12 (k = 5)?

## Method
- **SAT enumeration** of all crossing tables with U = B(n) that contain no Lemma-G block and no R6 gadget. A table with one cannot be free (Lemma G; Lemma R6).
- **On each table, every chirotope** is tested for "free": the point η = ι on the crossing sets must be feasible in Q.
  - First, **propagation with provenance.** A row that cannot reach |sum| ≤ 2 shows the chirotope is not free; so does a forced value that is contradicted later.
  - The 6-sets used then define a **class**: every chirotope of the table that agrees on all triples inside them. Its positive 4-sets, cells, rows and ι there are the same, so it is not free either. The whole class is blocked at once (`p432.py`, `propagate` / `free_test`).
  - Otherwise: a lib420 certificate below U means not free. An exactly checked rational feasible point means free. Anything else is undecided.
- χ(012) = + throughout, so the counts are up to global sign.
- **Control:** N = 8 and N = 10 reproduce P431's saturated chirotopes exactly (3 and 4, the same masks). N = 10 took 10 s on 4 processes; P431 took 1,415 s on one.

## Results
| N | k | gadget-free tables | solver calls | saturated | undecided | time |
|---|---|---|---|---|---|---|
| 8 | 3 | 55 | 241 | 3 (= P431) | 0 | 1 s |
| 10 | 4 | 1,123 | 4,403 | 4 (= P431) | 0 | 10 s |
| 12 | 5 | 19,673 | 78,921 | **5** | 0 | 661 s |

- At N = 12, every table index was done exactly once. 78,916 chirotope classes were shown not free by propagation, 0 needed an LP certificate, and 5 are free.
- **The 5 saturated tables are exactly the conjectured family** (`sum432.txt`): the checkerboard, and for t = 1…4 the checkerboard with the parity flipped on rows i ≤ 2t × columns j ≥ 2t + 2; one chirotope on each table.
- Predictions: Stage 0 passes (90 %) MET; complete within 4 h (45 %) MET; exactly 5, on exactly the conjectured tables (60 %) MET; 0 undecided (85 %) MET.
- Deviation: the separate sizing stage was skipped, because the N = 10 control showed the run would take minutes.
- Process slip: the first Stage-2 launch ran in the wrong working folder of a fresh kernel and did nothing; logged as `void_stage2_wrong_cwd.log`, then relaunched.

## Statement (evidence at k = 2, 3, 4, 5; not proved here)
> **Saturation conjecture.** For N = 2k + 2, the uniform rank-3 chirotopes with Φ = U = k² are, up to global sign, exactly k: one on each table of the block-flip family T_t (t = 0, …, k − 1).

P433 (this batch) describes them as a signed conic family, proves them free for every k, and extends the count to N = 14.
