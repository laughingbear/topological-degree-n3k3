# P431 — the (D-end) counterexamples are realisable; saturated chirotopes at N = 6, 8, 10 form one family (Opus 5.5, 2026-12-13, 10:13–10:47 PT) — UNREVIEWED

- Prereg `prereg11-P431-P435.txt`: P431 (10:13), RESULT (10:47) and a correction line (the RESULT first carried a placeholder checksum; the real one is below).
- Archive `math-lab/p431/p431_code_logs.tar.xz` (sha256 5d28f32f…a683); shipped unpacked as `tree/p431/`: `p431a.py`, `p431b.py`, the logs, `sat{6,8,10}.jsonl`, `jobs431.cmd`, `b422.py`, `p420/lib420.py`.
- Where: the cloud container. Code: own drivers plus P420's `lib420.py` and P422's `b422.py` (not the batch-20 referee's code).
- Not in the batch-21 package, which was built before this ran. The integer vectors were added to the batch-21 prompt, and the batch-21 referee confirmed them (register §0).

## (A) All four (D-end) counterexamples of P428 are realisable
- **Method.** Hinge-loss descent on normalised vectors in R³ from random starts. A hit counts only after rounding to integer coordinates and checking all 220 determinant signs exactly.
- **Positive control.** The sign mask of 12 random vectors was realised in 6 s.
- **Result.** Each of the four masks was realised within 1 s by integer vectors with |coordinates| ≤ 1000 (vectors in `p431a_verify.log`). An independent cell recomputed all 220 determinants from the integer vectors: none is zero, and the mask equals the target on all four.
- **So (D-end) fails for real generic planar paths at N = 12**, not just for abstract chirotopes. (E_LP) is unaffected: Φ = 64/3 ≤ 25 on them.

## (B) Saturated chirotopes (Φ = U = B(n))
- **Method.** Complete enumeration at level U = B(n). SAT clauses forbid every Lemma-G block and every R6 gadget, since a table containing one saves at least 2 and cannot be free. On each remaining table, every chirotope was enumerated (χ(012) = +, so counts are up to global sign).
- **Free test.** Not free if lib420's certificate is below U. Free only with an exactly checked rational point η = ι on the crossing sets. Undecided: 0.

| N | k | gadget-free tables | chirotopes tested | saturated | time |
|---|---|---|---|---|---|
| 6 | 2 | 4 | 5 | **2** (control, = P428) | 0 s |
| 8 | 3 | 55 | 795 | **3** (control, = P428) | 3 s |
| 10 | 4 | 1,123 | 177,449 | **4** | 1,415 s |
| 12 | 5 | not run (N = 10 took over 5 min, as preregistered) | | | |

**The pattern** (`p431b_tables.log`): at N = 2k + 2 there are exactly k saturated chirotopes, one per table:
- the **checkerboard** table {(i, j): j − i even};
- for t = 1, …, k − 1, the checkerboard with the parity **flipped on the block** rows i ≤ 2t, columns j ≥ 2t + 2.

Observed at N = 6, 8, 10 only. **Conjecture:** the same k-member family at every N = 2k + 2.

Predictions: (A) at least one realised (55 %): MET; all four (35 %): MET. (B) controls (90 %): MET; N = 10 between 1 and 20 (60 %): MET; the checkerboard carries one at N = 10 (60 %): MET.
