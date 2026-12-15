# Batch 28 cold review: write-up of Addendum 36 (R1\* at k = 7, V = 17)

Referee: fresh Claude (Opus 5.5) agent, 2026-12-15. Package: `/home/claude/review28/`. All work is in
`/home/claude/review28/referee/`: the batch-27 tgz unpacked in `x/`, `logs/instabox.tgz` in `ib/`, `logs/pcl.txz` in `pcl/`. The per-cube
statistics were recomputed from `logs/p461_all_cubes.json` in a recorded Python cell, run `run_v9qbrzsg2sbnk8e2q2em0hbekq`.

## Verdict: CONFIRMED WITH FIXES

The mathematics is right. Lemma 36.2, §3 and Theorem 36.1 give R1\* at V = 17 from the batch-27-confirmed computation and the
published Addendum 35, and the proof cites the right step ("Theorem 35.1, proof step 1", together with §3). No claim of the result is
wrong. But the draft has these problems, and they must be fixed before it is published:
- one number is wrong (2.2 hours; it should be about 2.0);
- one evidence claim goes beyond the shipped logs (the second run of cube 37);
- the list of errors "all corrected" includes some that were not corrected;
- one notation clash (X(·) on 4-sets) and two imprecise proof sentences;
- the Files section does not match the package, and an empty `code/logs/` folder will not survive git.

## 1. What was recomputed / checked

### Numbers (from `logs/p461_all_cubes.json` and the logs)

| item | draft | found | ok? |
|---|---|---|---|
| records, masks | 65 records | 65 records, masks exactly 0..63, all `sat: false`, all tag N16q_base; instabox 38, pc 27 | yes |
| duplicates | "Cubes 36 and 37 were solved on two machines" | the JSON has a duplicate only for **36** (instabox 5,103.7 s, pc 5,054.7 s). The pc duplicate of 37 has `slotpc3 start 37` and no end in `pcl/logs/N16q_base.status`. Its UNSAT (7,998.5 s) appears only in the prereg "P461 ADDENDUM" line | **no** (R2) |
| min / max | 423–7,082 s | 422.7 / 7,082.3 s (cube 37) | yes |
| median | 2,329 s | 2,329.05 s (64 cubes; the same whichever copy of cube 36 is used) | yes |
| total | 173,458 CPU-s | 173,457.7 if cube 36 is counted by its **pc** copy; 173,506.7 by its first (instabox) copy, which is the convention the batch-27 referee used for the median; 178,561.4 with duplicates | yes, convention unstated (R3) |
| "CPU-s" | | `solve_s` is `time.time()` wall time of a single-threaded solve, excluding load (~3 s each) | wording (O) |
| 48 CPU-hours | | 173,458 / 3,600 = 48.18 | yes |
| "roughly 750 times" | QB0(14) ≈ 4 min | 173,458 / 231.6 s (P461 streamed N = 14) = 749; / 240 = 723; / 203.4 (referee) = 853 | fair |
| per-cube time in Reproducing | "7 minutes to 2.2 hours" | 422.7 s = 7.0 min; 7,082.3 s = **1.97 h** | **no** (R1) |
| memory | "about 0.75 GB" | peak 756 MB in the counted run; referee reruns 820 / 839 MB; build 810 MB | ok; "up to about 0.85 GB" is safer (O) |
| wall clock | "about 8.5 hours" | first start 04:48:22 UTC; last counted verdict 13:02:20 (cube 37, instabox); last shipped record 13:05:34; pc dup of 37 13:20:56 (not shipped). So 8.2 h to the last counted verdict, 8.5 h including the duplicate checks | acceptable (O) |
| CNF | 18,857 vars, 3,136,017 clauses, sha 0e24f5a4…a528 | the same in the batch-27 `build16.log`, `cnf16_sha.log` and the instabox `build16.log`; cubevars [27, 39, 118, 130, 573, 585] | yes |
| referee reruns | 55, 63: 248 s, 251 s; own 0, 55, 63: 732, 595, 646 s | 248.0, 250.8; 732.2, 594.9, 645.7 (logs in tgz) | yes |
| DRAT lines | 171,876 / 4,647,258 / 5,515,881, s VERIFIED | `proof_lines` 171,876 / 4,647,258 / 5,515,881; all three logs end `s VERIFIED` (the "deleted clause does not occur" warnings are harmless) | yes |
| brute force | 3,840 and 3,486,720 pairs; maxima 2 and 4 | `brute.log`: n_pairs 3,840 / 3,486,720; phi_max 2 / 4 (= B(4), B(5)) | yes |
| threshold table | "a 250-cell table" | `validate_small.log`: 250 cells **at each** of N = 5 and 6, 0 mismatches for own_norm, own_all and their encoding | wording (O) |
| 60 random instances N = 7–10 | | report §3.1 | yes |
| normalised = unnormalised at N = 5, 6, 10, 12, 14 | | report §2.5, §3.2 (at N = 14 only the query was run unnormalised) | yes |
| gates (control SAT / query UNSAT at N = 10, 12; N = 14 query UNSAT both, control SAT own) | | report §3.2 | yes |
| positive control | SAT, X = 49, sub-paths ≤ 36 | `pcl/logs/N16p_base.cubes.jsonl`: mask −1, sat true, X 49, maxsub 36, recheck "GP+lifting+X+subpaths OK", 4,605.1 s. The recheck is the author's `check_model` in `p461.py`, not an independent one | yes, attribute (R4) |
| B identity n = 3..20 | | `B_identity.log` | yes |
| SHA256SUMS | | instabox.tgz, pcl.txz, p461_all_cubes.json and code/p461.py match. But the file lists `p461-N16-QB0-logs-code-2026-12-15.tgz` (not in the package) and `pc/pcl.txz` (the file is at `logs/pcl.txz`), so `sha256sum -c` fails on 2 of 5 lines | **no** (R9) |

### Logic
- **Lemma 36.2.** The statement and its use are correct. Restricting χ to L and X to L ∪ {∞} gives a uniform chirotope and a lifting.
  The crossing test of a 4-set depends only on χ on that set and its order. The domino pairs of the 14-label path include every pair
  that uses the new edge (l − 1, l + 2), and none that use the removed edges. The end cases are trivial: for l = 0, L = {2..15}, and for
  l = 14, L = {0..13}, there is no new edge, and the sub-path is a plain translate or prefix. Step 4 correctly needs Φ_OM at 14 labels for
  **non-realisable** χ, which is what QB(14) UNSAT with §3 gives ("QB(N) UNSAT ⇔ Φ_OM ≤ B(n) for every χ on N labels"). The statement of
  Theorem 35.1 (Φ_true) would not do, as the draft says. Three imprecisions remain (R5, R6, R7).
- **QB0 UNSAT ⇒ Φ_OM ≤ 49.** Correct. Take a lifting with sum ≥ 50. If χ(012) = −, reorient ∞ (this keeps every X(S) with ∞ ∉ S
  and every crossing, by the Addendum 35 §3 excerpt). The result satisfies GP, the unit, constraint (a), and by Lemma 36.2 all 15
  constraints (b). Its signs on the six cube triples put it in exactly one cube, which is then SAT. Contradiction. GP is used only as a
  necessary condition, which is the right direction.
- **Theorem 36.1.** Correct. N = 16 = 2·7 + 2, n = 15, B(15) = 49 = 7², and the lemma bound is B(13) = 36. Lemma 35.5 (read in the
  excerpt) gives Φ_true ≤ Φ_OM for every generic planar path. By the §1 excerpt, R1\* at k *is* the statement Φ_true ≤ k² for N = 2k + 2
  (Theorem 29.2(d)). So "R1\* at V = 17" is exactly what the bound gives, no more.

### Overclaiming
- "No new degree value", the not-claimed list, "no novelty beyond the statements" and the Remark 36.4 label: fair.
- Overclaims or unsupported claims:
  - the status sentence "Every statement below is taken from the outcome register" (R8);
  - "five minor errors, all corrected here" (R10);
  - "Cubes 36 and 37 were solved on two machines" (R2);
  - "The question became tractable for two reasons" (R11): a causal claim with no baseline in the package;
  - "k = 8 … is out of reach" (R12): stated as a fact, but it is a forecast;
  - "The batch-26 referee checked that this encoder is semantically correct": I cannot check this (the batch-26 report is not in this
    package). The batch-27 report §2.1–2.4 checked the same GP clauses line by line, so cite that instead or as well (O).

## 2. Required fixes

**R1 (wrong number).** §6 Reproducing, step 2.
- Current: "Each needs about 0.75 GB and 7 minutes to 2.2 hours on one core; python-sat is required."
- Replace: "Each needs up to about 0.85 GB and 7 minutes to 2 hours on one core (422.7–7,082.3 s in the counted run); python-sat is
  required."

**R2 (evidence beyond the shipped logs).** §4 table, first row.
- Current: "Cubes 36 and 37 were solved on two machines, both UNSAT"
- Replace: "Cube 36 was solved on both machines, both UNSAT (both records in `p461_all_cubes.json`). A second run of cube 37 on the PC
  was reported UNSAT (7,998.5 s) after the logs were archived; it is not in the shipped logs and was not reviewed."

**R3 (convention for the total).** §4 table, first row.
- Current: "median 2,329 s, 173,458 CPU-s in total."
- Replace: "median 2,329 s and 173,458 solver-seconds in total, counting each cube once (cube 36 by its PC run); 178,561 s including the
  duplicate."

**R4 (who rechecked the control).** §4 table, row "Positive control".
- Current: "the model has X = 49 and every sub-path ≤ 36, rechecked against GP and by direct recount. The referee did not see the model
  file, which stayed on the machine that made it"
- Replace: "the model has X = 49 and every sub-path ≤ 36, rechecked by the author's `check_model` in `p461.py` (GP, lifting, X,
  sub-paths; log line in `logs/pcl.txz`, `logs/N16p_base.cubes.jsonl`). The model file stayed on the machine that made it, so the referee
  saw only the log line (this check is NOT CHECKED in batch 27)."

**R5 (notation clash: X(·) on 4-sets).** In §1, X(S) for a 4-set S is a sign of the chirotope, while X(L) for a label set L is a lifting
sum. For |L| = 4 these differ (for L = {0, 1, 2, 3}, X(L) is X(0123) if 0123 crosses, else 0). §3 also writes "X(0, …, 15)" with no braces.
- Current (§1): "For a set L of labels, listed in increasing order as a path, **X(L)** is the lifting sum of that path."
- Replace with a separate symbol, for example: "For a set L of labels, listed in increasing order as a path, **Σ_X(L)** is the lifting
  sum of that path." Then use Σ_X throughout:
  - Lemma 36.2: "Σ_X({0, …, 15} ∖ {l, l + 1}) ≤ 36";
  - proof steps 3 and 4;
  - §3: "Σ_X({0, …, 15}) ≥ 50" and "Σ_X({0, …, 15} ∖ {l, l + 1}) ≤ 36";
  - Lemma 36.2's "X(L) ≤ Φ_OM(χ′)".

**R6 (domino definition is vague).** §1.
- Current: "Its domino 4-sets are formed from consecutive elements of L, crossing is judged by χ restricted to L, and the term of a
  crossing domino S is X(S)."
- Replace: "Write L = (v_0 < v_1 < … < v_m). Its domino 4-sets are S = {v_{i−1}, v_i, v_{j−1}, v_j} for 1 ≤ i, i + 2 ≤ j ≤ m, that is, two
  non-adjacent edges of the path L. S crosses when the crossing rule of the thirty-fifth addendum, §1, holds for χ on S. The term of a
  crossing S is X(S)."

**R7 (proof wording: relabelling, and "the new domino").** Lemma 36.2, proof steps 2 and 3.
- Step 2, current: "Restricting X to L ∪ {∞} gives a lifting X′ of χ′:"
- Step 2, replace: "Restricting X to L ∪ {∞} and relabelling by φ (with ∞ ↦ ∞) gives a lifting X′ of χ′:"
  (As written, X′ lives on L ∪ {∞} while χ′ lives on {0, …, 13}.)
- Step 3, current: "including the new domino across the gap and the end cases l = 0 and l = 14."
- Step 3, replace: "including the new dominoes that contain the edge (l − 1, l + 2) across the gap (for 1 ≤ l ≤ 13). For l = 0 and
  l = 14 there is no gap: L is {2, …, 15} or {0, …, 13}."
  (There are several new dominoes, one for each edge of L not adjacent to (l − 1, l + 2), not one.)

**R8 (status sentence overclaims its source).** The top box.
- Current: "Every statement below is taken from the outcome register of cold-review batch 27 (`records/register-batch27.md`; …). The
  register wins over the frozen records."
- Replace: "Every result below was checked in cold-review batch 27 (outcome register `records/register-batch27.md`; …), except Remark
  36.4 and the forecast in Remark 36.3. The register wins over the frozen records."
  (Remark 36.3's forecast, the P462 sizes and the batch-26 claim about t6.py are not in the register.)

**R9 (the Files section does not match the package).** See §4 below for the full list. The ones that block publishing are:
- `code/p462.sh` and `code/p462b.sh` are missing.
- `p462/` is cited in Remark 36.4 but neither present nor listed in §6. Add a line to §6: "`p462/`: logs of the unreviewed DRAT run of
  Remark 36.4."
- `records/` (P457, P461, register-batch27.md) is missing.
- The referee report is named `REPORT-batch27-referee.md`, not `REPORT-batch27-referee-2026-12-15.md`. Either rename the file or change
  the text.
- `logs/prereg-excerpt.txt` is actually `logs/prereg11-P457-P461-excerpt.txt`.
- `logs/SHA256SUMS` lists `p461-N16-QB0-logs-code-2026-12-15.tgz` (absent) and `pc/pcl.txz` (wrong path). Regenerate it from the
  published `logs/`: `cd logs && sha256sum * > SHA256SUMS`, then remove its self-line.
- `code/logs/` is an empty folder in the package, and git does not keep empty folders. `p461.py cube` appends to `logs/<tag>.cubes.jsonl`
  without creating the folder, so in a fresh clone each cube run will print its verdict and then crash with FileNotFoundError. Fix it in
  one of two ways:
  - add `code/logs/.gitkeep`; or
  - add to Reproducing step 2: "Run `mkdir -p logs` in `code/` first."
  `p461.py build` does create `cnf/`.

**R10 ("all corrected" is not true).** §7, Batch 27.
- Current: "It found five minor errors, all corrected here, none affecting the result:"
- Replace: "It found five minor errors, none affecting the result. The median and the citation were corrected here. The two unshipped
  pieces of evidence and the lack of proof files remain, as evidence gaps that the register accepts:"
  - Also change the last sub-bullet from "no proof files in the counted run." to: "no proof files in the counted run (the referee made a
    DRAT proof of cube 55; the P462 proofs of Remark 36.4 are unreviewed)."

**R11 (unsupported causal claim).** Opening, third bullet.
- Current: "The question became tractable for two reasons:"
- Replace: "Two choices made the run feasible:"
  (The package has no N = 16 run without the lemma clauses or without the split, and the split mainly parallelises. If the author has a
  baseline, cite it instead.)

**R12 (forecast stated as fact).** Remark 36.3, third bullet.
- Current: "At this rate, k = 8 (N = 18) is out of reach by this method on the machines used here."
- Replace: "If the cost grows by a similar factor again, k = 8 (N = 18) would need tens of thousands of CPU-hours. We expect it to be
  out of reach by this method on the machines used here."

**R13 (Remark 36.4: "exist").** The proofs were deleted, so they do not "exist".
- Remark 36.4, current: "CaDiCaL 2.1.3 DRAT proofs, checked by drat-trim (s VERIFIED, no failure), exist for ⟦…⟧."
- Replace: "CaDiCaL 2.1.3 DRAT proofs were produced and checked by drat-trim (s VERIFIED, no failure) for ⟦count; cubes⟧."
- Status box, current: "Remark 36.4 reports proof files that have not been reviewed"
- Replace: "Remark 36.4 reports proof checks that have not been reviewed"
- Fill the ⟦…⟧ placeholder with the final count and time, and remove the double brackets, before publishing.

## 3. Remark 36.4 labelling

The heading "(UNREVIEWED; internal record P462, not part of the proof)" is clear, and Theorem 36.1's proof does not cite it. Two
suggestions:
- Put the remark after §5, or in its own short § "Further evidence (unreviewed)", so that it does not sit inside "Results" right after
  the proof.
- Make sure §7's E5 bullet does not read as if P462 fixed E5 (see R10).

## 4. Files: present / missing / misnamed (for assembling the folder)

| draft §6 item | in package? |
|---|---|
| `records/register-batch27.md` | missing (added at publish) |
| `referee/REPORT-batch27-referee-2026-12-15.md` | **misnamed**: package has `REPORT-batch27-referee.md` (identical to the copy inside the tgz) |
| `referee/referee-batch27-2026-12-15.tgz` | present (at the top level; move it into `referee/`). It contains `__pycache__/*.pyc` (Python 3.13 bytecode): suggest dropping it |
| `code/t6.py, t2.py, p453lib.py, p457.py, p461.py, worker.sh` | present. p461.py sha f92a0921…57b3 matches SHA256SUMS |
| `code/p462.sh`, `code/p462b.sh` | **missing** |
| `code/logs/` | present but empty (R9) |
| `logs/p461_all_cubes.json` | present, sha matches |
| `logs/instabox.tgz`, `logs/pcl.txz` | present, sha matches |
| `logs/SHA256SUMS` | present, but 2 stale lines (R9) |
| `logs/prereg-excerpt.txt` | **misnamed**: `logs/prereg11-P457-P461-excerpt.txt` |
| `logs/p457-logs-code-2026-12-14.tgz` | present but **not listed** in §6: list it or drop it |
| `records/` (P457, P461 with status header) | missing (added at publish) |
| `p462/` | missing, and not listed in §6 (R9) |

## 5. Optional suggestions
1. §4 "CPU-s": call it "solver seconds" (wall time of one single-threaded process, excluding about 3 s load).
2. §7 "about 8.5 hours": "about 8.2 hours to the last counted verdict (8.5 including duplicate checks)".
3. Validation: write "0 mismatches over 250 threshold cells at each of N = 5 and 6". Also, "its maxima of Φ_OM are 2 and 4" is
   ambiguous; write "brute force gives max Φ_OM = 2 = B(4) and 4 = B(5)".
4. "The referee wrote its own encoding and imported none of the code above" → "The referee's own encoding imports none of the code
   above (its comparison scripts do)."
5. Encoding bullet: cite the batch-27 report §2.1–2.4 (in this repo) for the GP, selector, term and totalizer check, in addition to or
   instead of batch 26.
6. Reproducing step 3: give the cube variables explicitly. They are `cubevars` = [27, 39, 118, 130, 573, 585] in `cnf/N16q_base.json`,
   for χ on (0,1,3), (0,1,4), (0,2,3), (0,2,4), (1,2,3), (1,2,4). Also say "and raise the clause count in the `p cnf` header by 6". You
   could give the cube-55 CNF sha (3032401441908c6eb2ed1e5af763cf2c1cde5a873f7f907eace52599d8b5ea4a) as a check.
7. §5: replace "Φ_OM ≤ B(n) at odd N ≥ 15" with "Φ_OM ≤ B(n) at N = 15 or N ≥ 17". As written, the list does not disclaim Φ_OM at
   even N ≥ 18, and R1\* at V ≥ 19 is only the weaker Φ_true statement.
8. Opening: "proved for k ≤ 6", but the list starts at V = 7 (k = 2). Say "2 ≤ k ≤ 6", or say where k = 1 is covered.
9. §3 Normalisation: "No other symmetry and no other added constraint is used" → add "(other than the six unit clauses of each cube)".
10. Note that `code/p457.py` has paths made relative and is otherwise as run (as batch 27's CLAIMS says).
11. Closing line: say that the write-up itself was cold-reviewed in batch 28, if that register is published.

## 6. Not checked
- Theorem 29.2(d), Corollary 28.10(c), and the history claims (Addenda 29, 33, 35 and the V values proved there). The excerpts give
  only §§1–4 of Addendum 35. I took the Addendum 35 excerpts as verbatim.
- The batch-26 claim that t6.py is "semantically correct" (the batch-26 report is not in this package). Whether `t6.py`, `t2.py` and
  `p453lib.py` are byte-identical to the batch-26 versions.
- Remark 36.4 / P462: the proof counts, the sizes "117–193 MB", the CaDiCaL version and the p462 scripts (none shipped).
- The PC duplicate of cube 37 and the PC CNF sha (prereg text only).
- I re-ran no solver. I trusted the batch-27 logs for the reruns, DRAT and validation numbers, and read the values from those logs
  directly.
- The links `../n4-gale-dual/` etc. and `records/register-batch27.md` (not in the package).
