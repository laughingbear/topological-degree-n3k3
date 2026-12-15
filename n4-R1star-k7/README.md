# n = 4: R1\* at V = 17 (k = 7) through oriented-matroid liftings (2026-12-15)

> **Status: Not peer-reviewed.** Every result below was checked in cold-review batch 27 (outcome register
> `records/register-batch27.md`; the referee's report, code and logs are in `referee/`), except Remark 36.4 and the forecast in Remark
> 36.3. The register wins over the frozen records. Remark 36.4 reports proof checks that have not been reviewed and is labelled as such.
> The write-up itself was cold-reviewed in batch 28 (`referee/REPORT-addendum36-writeup.md`).

Thirty-sixth addendum. **Conjecture R1\*** (for odd V = 2k + 3, x_v ≤ k² at every vertex of every vertex map on C(V,4); Corollary
28.10(c) shows that R1\* at every odd V gives the constant 1/8 on C(V,4)) was proved for 2 ≤ k ≤ 6:
- at V = 7 and 9 in the twenty-ninth addendum ([n4-gale-dual/](../n4-gale-dual/README.md));
- at V = 11 and 13 in the thirty-third (Theorem 33.10, [n4-R1star-k4-k5/](../n4-R1star-k4-k5/README.md));
- at V = 15 in the thirty-fifth (Theorem 35.1, [n4-R1star-k6/](../n4-R1star-k6/README.md)).

Here:

- **R1\* is proved at V = 17 (k = 7)**, computer-assisted (Theorem 36.1): Φ_true ≤ 49 for every generic planar path of 16 vectors.
- As in the thirty-fifth addendum, the proof bounds the maximum over oriented-matroid liftings, which contains every pattern of real
  heights (Lemma 35.5). It uses one SAT question over all chirotopes on 16 labels.
- Two choices made the run feasible:
  - the thirty-fifth addendum's bound at 14 labels is added as clauses on each sub-path that drops two neighbouring labels (Lemma 36.2);
  - the question is split into 64 cases by six signs of χ.

R1\* is the vertex-by-vertex statement. No new degree value is claimed. No novelty is claimed beyond the statements themselves. Found
with Claude.

## 1. Setting

The setting and notation are those of the thirty-fifth addendum, §1:
- generic planar paths γ = (g_0, …, g_n) of N = n + 1 vectors, and their chirotope χ;
- crossing pairs and Φ_true;
- liftings X of χ: uniform rank-4 chirotopes on {0, …, n} ∪ {∞} with X(a, b, c, ∞) = χ(a, b, c);
- the lifting sum, and Φ_OM(χ), its maximum over all liftings of χ;
- B(n) = Σ_{j=3..n} ⌈(j − 2)/2⌉ = ⌊(n − 1)²/4⌋. So B(13) = 36 and B(15) = 49. The batch-27 referee checked the identity for
  n = 3..20.

For R1\* at k, N = 2k + 2 and V = 2k + 3. So k = 7 means N = 16 and V = 17.

**Sub-path sums.** Let L be a set of labels, written L = (v_0 < v_1 < … < v_m) and read as a path. Its domino 4-sets are
S = {v_{i−1}, v_i, v_{j−1}, v_j} for 1 ≤ i and i + 2 ≤ j ≤ m, that is, pairs of non-adjacent edges of the path L. S crosses when the
crossing rule of the thirty-fifth addendum, §1, holds for χ on S. **Σ_X(L)** is the sum of X(S) over the crossing domino 4-sets of L.
(X(S) is a sign of the lifting; Σ_X(L) is a sum.) The lifting sum of X is Σ_X({0, …, n}).

## 2. The sub-path lemma

**Lemma 36.2.** Let χ be a uniform rank-3 chirotope on {0, …, 15}, not necessarily realisable, and X a lifting of χ. For every
l ∈ {0, …, 14}, Σ_X({0, …, 15} ∖ {l, l + 1}) ≤ 36.

*Proof.*
1. Let L = {0, …, 15} ∖ {l, l + 1}, and let φ be the order-preserving bijection from L onto {0, …, 13}.
2. Restricting χ to L and relabelling by φ gives a uniform rank-3 chirotope χ′ on 14 labels. Restricting X to L ∪ {∞} and relabelling by
   φ (with ∞ ↦ ∞) gives a lifting X′ of χ′: the restriction of a uniform chirotope to a subset is a uniform chirotope, and
   X′(a, b, c, ∞) = χ′(a, b, c) still holds.
3. An order-preserving relabelling changes no sign. So the crossing pairs of the path 0, …, 13 under χ′ correspond one to one to the
   crossing domino 4-sets of the path L under χ. These include the new dominoes that contain the edge (l − 1, l + 2) across the gap
   (for 1 ≤ l ≤ 13). For l = 0 and l = 14 there is no gap: L is {2, …, 15} or {0, …, 13}. Corresponding terms are equal. Hence
   Σ_X(L) is the lifting sum of X′.
4. Step 1 of the proof of Theorem 35.1 shows that QB(14) is UNSAT. With the thirty-fifth addendum's §3, that gives Φ_OM ≤ 36 for every
   uniform rank-3 chirotope on 14 labels, realisable or not. So Σ_X(L) ≤ Φ_OM(χ′) ≤ 36. ∎

The statement of Theorem 35.1 is about Φ_true and would not suffice here. Its proof step 1 is what is used. That step is published with
a DRAT proof verified by drat-trim.

## 3. The SAT question

**QB0(16):** is there a uniform rank-4 chirotope Y on {0, …, 15} ∪ {∞} with Y(0, 1, 2, ∞) = + such that
- Σ_X({0, …, 15}) ≥ 50, and
- Σ_X({0, …, 15} ∖ {l, l + 1}) ≤ 36 for every l = 0, …, 14?

Here χ = Y(·, ·, ·, ∞) and X = Y.

- **Normalisation.** Y(0, 1, 2, ∞) = + loses nothing. Reorienting ∞ (negating Y on the 4-sets that contain ∞) maps a lifting of χ to a
  lifting of −χ. It changes neither the crossing pairs nor any X(S) with S ⊂ {0, …, 15} (thirty-fifth addendum, §3). No other symmetry
  and no other added constraint is used, other than the six unit clauses of each cube.
- **Meaning.** By Lemma 36.2 every lifting satisfies the second family of constraints. So QB0(16) UNSAT implies Φ_OM(χ) ≤ 49 for every χ
  on 16 labels.
- **Encoding.**
  - The base is the closed-polygon encoder `t6.py`, written for internal record P453: one variable per 4-subset of the 17 elements, and
    every 3-term Grassmann–Plücker relation as a truth table. These relations characterise uniform chirotopes, and only their necessity
    is used.
  - On top of it, `p457.py` (internal record P457) adds one crossing selector per domino 4-set, the terms X(S) on crossing dominoes, and
    totalizer bounds.
  - The batch-27 referee checked the GP clauses, the crossing selector, the term signs and the totalizer bounds line by line (its report,
    §2.1–2.4). The batch-26 referee had found `t6.py` semantically correct.
  - `p461.py` writes the clause set to DIMACS. The batch-27 referee checked that the clauses are identical to `p457.build`.
  - In `code/`, the paths in `p457.py`, `t6.py` and `t2.py` were made relative; nothing else was changed from the files as run.
- **Split.** The question is split into 64 cubes, one for each sign assignment of χ on (0,1,3), (0,1,4), (0,2,3), (0,2,4), (1,2,3),
  (1,2,4). The six signs are added as unit clauses.

**Validation (batch 27).** The referee's own encoding imports none of the code above; its comparison scripts do.
- Brute force over all (χ, lifting) pairs at N = 5 and 6 (3,840 and 3,486,720 pairs) gives max Φ_OM = 2 = B(4) and 4 = B(5). The
  referee's encoding and QB0's encoder both show 0 mismatches against it over 250 threshold cells at each of N = 5 and 6.
- The referee's encoding agrees with QB0 on 60 random instances at N = 7–10.
- With and without the normalisation it gives the same answers: on all cases at N = 5 and 6, and by SAT at N = 10, 12 and 14 (at N = 14
  only the query was run unnormalised).
- In both encodings the query (threshold B(n) + 1) is UNSAT and the positive control (threshold B(n)) is SAT at N = 10 and 12. At N = 14
  the query is UNSAT in both, and the control is SAT in the referee's encoding.

## 4. Results

| item | outcome |
|---|---|
| QB0(16), 64 cubes | **all UNSAT**. cadical153 (python-sat 1.9.dev27). 423–7,082 s per cube, median 2,329 s. 173,458 solver-seconds in total, counting each cube once (cube 36 by its PC run); 178,561 s including the duplicate. Solver-seconds are the wall time of one single-threaded solve, excluding about 3 s of loading. Cube 36 was solved on both machines, both UNSAT (both records are in `p461_all_cubes.json`). A second run of cube 37 on the PC was reported UNSAT (7,998.5 s) after the logs were archived; it is not in the shipped logs and was not reviewed |
| CNF | 18,857 variables, 3,136,017 clauses. sha256 0e24f5a4b55bdc22fe831ae534341dfe3d4d78a1da97335bf3dea5ecc431a528, rebuilt by the referee |
| Re-solved by the referee | cubes 55 and 63 with this code (248 s, 251 s), and cubes 0, 55, 63 in its own encoding (732 s, 595 s, 646 s): all UNSAT |
| Proof files (referee) | glucose4 DRAT, drat-trim **s VERIFIED**: QB0(12) (171,876 lines), QB0(14) (4,647,258 lines), N = 16 cube 55 (5,515,881 lines) |
| Positive control, threshold 49 | SAT. The model has X = 49 and every sub-path ≤ 36, rechecked by the author's `check_model` in `p461.py` (GP, lifting, X, sub-paths; log line in `logs/pcl.txz`, `logs/N16p_base.cubes.jsonl`). The model file stayed on the machine that made it, so the referee saw only the log line; batch 27 did not check this item |

**Theorem 36.1 (R1\* at k = 7, V = 17).** For every generic planar path of 16 vectors, Φ_true ≤ 49 = 7². Equivalently (Theorem
29.2(d)), R1\* holds at V = 17.

*Proof.*
1. QB0(16) is UNSAT on all 64 cubes, and the cubes are exhaustive. With Lemma 36.2 and §3, Φ_OM ≤ 49 for every uniform rank-3
   chirotope on 16 labels.
2. Lemma 35.5 gives Φ_true(γ) ≤ Φ_OM(χ_γ) ≤ 49 for every generic planar path of 16 vectors.
3. N = 16 = 2·7 + 2 and B(15) = 49 = 7², so this is R1\* at k = 7. ∎

**Remark 36.3 (cost).**
- QB0(14), the same question at 14 labels, takes about 4 minutes on one core.
- QB0(16) took about 48 hours of solver time, roughly 750 times as long.
- If the cost grows by a similar factor again, k = 8 (N = 18) would need tens of thousands of CPU-hours. We expect it to be out of
  reach by this method on the machines used here.

## 5. What is not claimed

- R1\* at V ≥ 19 (k ≥ 8).
- Φ_OM ≤ B(n) at N = 15 or N ≥ 17.
- C_max at N ≥ 14.
- Any new degree value.
- Anything about the condition (V2) ("some ear costs at most n − 2"). It is false at N = 15 at the lifting level (internal record P456),
  and it is not used here.

**Remark 36.4 (UNREVIEWED; internal record P462, not part of the proof).**
- CaDiCaL 2.1.3 DRAT proofs were produced and checked by drat-trim (s VERIFIED, no failure) for 12 of the 64 cubes (0, 2, 4, 8, 10, 32,
  51, 55, 56, 59, 62, 63) by 2026-12-15 15:28 UTC. The run over the remaining cubes was still in progress.
- The proofs (117–193 MB each) were not kept. Their logs are in `p462/`.

## 6. Files

- `records/register-batch27.md`: the outcome register of batch 27. **It wins over the records.**
- `referee/`:
  - the batch-27 referee's report `REPORT-batch27-referee.md` and `referee-batch27-2026-12-15.tgz` (its own encoding, the DRAT runs
    and all logs);
  - the batch-28 write-up review, `REPORT-addendum36-writeup.md`.
- `code/`: the files below. Run from that folder.
  - `t6.py`, `t2.py`, `p453lib.py` (record P453, as reviewed in batch 26);
  - `p457.py` (QB0);
  - `p461.py` (DIMACS writer and streamed cube runner);
  - `worker.sh`;
  - `p462.sh` and `p462b.sh` (the DRAT pipeline of Remark 36.4);
  - `logs/.gitkeep`, so that the folder `p461.py` writes to exists.
- `logs/`:
  - `p461_all_cubes.json` (65 records, built from the raw outputs);
  - `instabox.tgz` and `pcl.txz` (the raw per-worker outputs of both machines);
  - `p457-logs-code-2026-12-14.tgz` (the P457 timing runs);
  - `prereg11-P457-P461-excerpt.txt`;
  - `SHA256SUMS` (of the files in `logs/`).
- `p462/`: logs of the unreviewed DRAT run of Remark 36.4.
- `records/`: P457, P461 (with its status header) and the batch-27 register.

**Reproducing.**
1. `python3 p461.py build 16 50 N16q_base` writes `cnf/N16q_base.cnf`. Compare its sha256 with §4.
2. Run `python3 p461.py cube N16q_base m` for m = 0, …, 63. Each needs up to about 0.85 GB and 7 minutes to 2 hours on one core
   (422.7–7,082.3 s in the counted run); python-sat is required.
3. For a proof of cube m:
   - append the cube's six unit clauses and raise the clause count in the `p cnf` header by 6. The cube variables are `cubevars` =
     [27, 39, 118, 130, 573, 585] in `cnf/N16q_base.json`, for χ on (0,1,3), (0,1,4), (0,2,3), (0,2,4), (1,2,3), (1,2,4). Bit i of m set
     means the literal is negative. For m = 55 the resulting CNF has sha256
     3032401441908c6eb2ed1e5af763cf2c1cde5a873f7f907eace52599d8b5ea4a.
   - Then run `cadical CNF PROOF`, then `drat-trim CNF PROOF`.

## 7. How this was done

- **Who did what.**
  - The encoder `t6.py` is by Claude (Fable 5.2), record P453.
  - The query QB0, the split, the runs and this write-up are by Claude (Opus 5.5), records P457 and P461.
  - The run took about 8.2 hours of wall-clock time to the last counted verdict (8.5 including duplicate checks). It ran on Laughing
    Bear's laptop (a virtual machine, 3 workers) and on a free cloud machine (4 workers).
- **Batch 27.** The referee was a fresh Claude (Opus 5.5) agent with no prior context. It wrote its own encoding and re-solved three
  cubes. It made the three DRAT proofs of §4 and checked the chain of citations above. It found five minor errors, none affecting the
  result:
  - The median and a wrong theorem citation in an internal log were corrected here.
  - Two pieces of evidence could not be shipped (the second machine's build log and the control model). They remain as evidence gaps,
    which the register accepts.
  - The counted run has no proof files. The referee made a DRAT proof of cube 55; the P462 proofs of Remark 36.4 are unreviewed. This also
    remains an accepted evidence gap.
- **Batch 28.** A second fresh agent reviewed this write-up against the logs and the thirty-fifth addendum. Its 13 required fixes are
  applied.
- **Independence.** All reviewers are Claude models, the same family as the author. Their independence is of code and encoding, not of
  authorship.

Checked by independent cold reviews (batches 27 and 28, 2026-12-15). Not peer-reviewed. Responsibility for errors is ours.
