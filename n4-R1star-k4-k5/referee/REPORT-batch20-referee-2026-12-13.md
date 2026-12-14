# Referee report — batch 20 (P423 at N = 12, P427, P426, P424), 2026-12-13

Package: `batch20-review-2026-12-13-pkg.zip`, SHA256 `d2c3b4a00f478cd13c39613ea30bb555189c75415940d82013f1c44d98724431` (computed here; compare it with the value sent with the file). All 134 files in `MANIFEST.sha256` pass.

Referee code and logs: `referee-batch20-2026-12-13.zip`. From the unpacked zip, `PKG=<unpacked package> sh run_all.sh` reruns everything in any folder, or `sh run_all.sh <stage>` runs one stage. It needs python3 with numpy, scipy and python-sat, plus gcc and git; drat-trim is cloned and built into `tools/`.

**Where it ran:** the Anthropic cloud container (2 cores, 7 GB; python 3.13, python-sat 1.9.dev27, scipy 1.18.1, numpy 2.5.3). Bear's laptop was busy with P425, so I did not use it.

**What is my own code.** Everything marked OWN was computed with code written for this review, in `code/`:
- `om20.py`: chirotope, crossing pairs, cells, rows. The cells are built in the dual picture (complement pairs must form one cycle graph).
- `enc20.py`: CNF with colex triple variables (unlike the lex order of b422 and enc19), plus an own totalizer.
- `lp20.py`: exact LP, giving a rational dual certificate and a rational primal point.
- `levels20.py`, `hard20.py`, `hard20c.py`, `dend20.py`, `band20.py`, `cell20.py`, `validate20.py`.
- The SAT solver is CaDiCaL **1.9.5** (pysat `cadical195`). P423 used 1.5.3.
- **The proof checker is drat-trim** (third party): github.com/marijnheule/drat-trim, commit `2e3b2dc0…`, source SHA256 `d834b649…`, the same as P426's.

No package code was imported. The package was used only as data: hard-table JSON, P423 and P427 checkpoints, P424b's JSONL. The only exceptions are two runs of package drivers that the prompt asks for: the P427 share, and P423 phase 1 with an added E7 assertion.

---

## 0. Headline

- **Nothing in the batch is refuted.** Every number I rechecked reproduces, with my own code (own CNF, own totalizer, own packing, own exact LP), CaDiCaL 1.9.5, and drat-trim as the only proof checker.
- **N = 12, levels (item 1): done in full.**
  - My level-stratified enumeration gives **36,114 hard tables, EQUAL AS A SET** to P423's (cloud and PC).
  - All 16 level formulas and the stopping formula are UNSAT with **drat-trim-VERIFIED** proofs: 17 proofs, 737 MB, 10 min to enumerate and 12 min to prove on 2 cores.
- **N = 12, LP part (item 2): done in full, not just on a sample.**
  - **Sample:** 1,227 tables (all 506 with U ≥ 36, index 2568, and 720 random) with **every** chirotope enumerated (658,592) and each certified exactly. The per-table exact max equals P423's on **1,227/1,227**, and S1's 507 completeness proofs are VERIFIED.
  - **All 36,114 tables** by my own class route: 1,683,979 classes; max **24** (on 7 tables, all U = 26); per-table max equal to P423's on **36,114/36,114**; **181/181 group proofs VERIFIED** by drat-trim.
- **"R1\* at k = 5" (Φ_true ≤ 25 for every generic planar path with N = 12) is PROVED (computer-assisted)**, by two independent computations, every UNSAT of mine checked by drat-trim (§9).
- **E7 is fully closed at N = 12:**
  - H = table: P427 (903 tables) plus my rerun of another share (90 tables).
  - Block disjointness: P423's phase 1 rerun with the assertions (no failure), and the set equality.
- **R1\* at k = 4 no longer depends on the batch-19 referee's own checker:** an own N = 10 route (levels, 793 per-table lists, 28,649 chirotopes) is fully drat-trim-checked (§5).
- **P424:**
  - **4a CONFIRMED**, and "cells have length ≤ 6" is now **proved**, both exhaustively on 6 labels and on paper.
  - **4b CONFIRMED** exactly, on 6,609 chirotopes including all 2,076 zero-margin ones.
- **(D-end):**
  - The CLAIMS-0 reading is correct (§6a). Only even N ≥ 14 is needed.
  - "(D-end) via R_small" is **not proved**. I prove an end-restriction lemma that settles R_small whenever min(a_L, a_R) ≤ n − 2, and every table whose end band has enough Lemma-G blocks (69 % of the hard N = 12 tables).
  - The rest misses by exactly 1 (by 2 on 204 tables at N = 12). Some cases provably need the minor's LP value, not just the end (§6c).
- **Errors:** wording, process and a wrong inference in records/2 (§9, F1–F7). None changes a result.

---

## 1. Item 1 (OWN) — N = 12, the level part

**Sizing.** I sized levels 39–41 and the stopping formula first. Each took under a second, including a drat-trim check.

The whole level run then took **10 minutes on 2 cores**:
- the slowest level was u = 28 (311 s);
- each level formula was then re-solved from scratch with proof output;
- drat-trim checked every proof (737 MB in total, 692 s of checking).

So the full claim was feasible here and was done in full. Nothing in item 1 is left unchecked.

**Encoding** (`enc20.py`):
- One variable per triple, in colex order (true means χ = +), with χ(012) = +.
- 3-term GP: for every x and every 4-set {a<b<c<d} not containing x, the three signed products are not all equal. This is a necessary condition only.
- y_p ↔ "the four Cramer coefficients of S_p are equal".
- Own totalizer with full equivalence: out(k) ↔ Σy ≥ k. Level u adds the units out(u) and ¬out(u+1).

**Validation** (`logs/validate20.log`). Every model's crossing set was recomputed by `om20` and equals the y's.
- Counts: 192 chirotopes at N = 5 and 11,904 at N = 6; 17,882 at N = 7 with U ≥ 5; 28,985 at N = 8 with U ≥ 10. All as expected.
- Exact levels at N = 8: 10:116, 11:17, 12:5, 13:1 = 139 tables. This checks both directions of the totalizer.
- Random real configurations (N = 8 and N = 12) satisfy every clause.
- On every 4-set of those configurations, positivity computed from an SVD null vector (a code path independent of the Cramer formula) equals om20's.

**Level route** (`levels20.py`, P423's idea re-implemented):
- Level u enumerates the tables with exactly u crossing pairs.
- A table with at least need(u) crossing-disjoint full 2×2 blocks (j ≥ i + 3) gives the clause ¬(all y of `need` blocks). The maximum packing is my own exact branch-and-bound, and fullness and disjointness are asserted.
- Any other table is hard and gets the exact blocking clause.
- Each level's final formula, and the stopping formula Σy ≥ 42, were re-solved from scratch with proof output and checked by drat-trim:

| level | need | my block clauses | hard tables | enumeration | formula clauses | re-solve | DRAT size | lemmas | drat-trim |
|---|---|---|---|---|---|---|---|---|---|
| u = 26 | 1 | 28 | 11392 | 180 s | 77985 | 176.1 s | 118.0 MB | 698549 | **VERIFIED** (91.8 s) |
| u = 27 | 1 | 27 | 327 | 33 s | 66919 | 16.6 s | 20.2 MB | 164223 | **VERIFIED** (9.2 s) |
| u = 28 | 2 | 237 | 10732 | 311 s | 77534 | 219.2 s | 181.7 MB | 1018435 | **VERIFIED** (184.5 s) |
| u = 29 | 2 | 153 | 609 | 111 s | 67327 | 89.7 s | 99.8 MB | 614994 | **VERIFIED** (115.8 s) |
| u = 30 | 3 | 494 | 7047 | 197 s | 74106 | 135.6 s | 164.7 MB | 917381 | **VERIFIED** (206.1 s) |
| u = 31 | 3 | 266 | 740 | 79 s | 67571 | 35.0 s | 58.1 MB | 398097 | **VERIFIED** (32.4 s) |
| u = 32 | 4 | 490 | 3149 | 49 s | 70204 | 26.5 s | 51.4 MB | 300067 | **VERIFIED** (32.1 s) |
| u = 33 | 4 | 241 | 476 | 39 s | 67282 | 9.9 s | 21.2 MB | 162503 | **VERIFIED** (7.9 s) |
| u = 34 | 5 | 247 | 994 | 14 s | 67806 | 6.6 s | 10.4 MB | 71130 | **VERIFIED** (5.9 s) |
| u = 35 | 5 | 117 | 142 | 8 s | 66824 | 2.2 s | 5.4 MB | 48866 | **VERIFIED** (3.0 s) |
| u = 36 | 6 | 65 | 335 | 4 s | 66965 | 1.4 s | 3.0 MB | 26255 | **VERIFIED** (1.1 s) |
| u = 37 | 6 | 31 | 69 | 2 s | 66665 | 1.2 s | 1.2 MB | 13320 | **VERIFIED** (1.0 s) |
| u = 38 | 7 | 7 | 77 | 2 s | 66649 | 0.3 s | 0.5 MB | 6845 | **VERIFIED** (0.3 s) |
| u = 39 | 7 | 1 | 20 | 1 s | 66586 | 0.5 s | 0.4 MB | 6146 | **VERIFIED** (0.4 s) |
| u = 40 | 8 | 1 | 4 | 0 s | 66570 | 0.1 s | 0.1 MB | 2229 | **VERIFIED** (0.1 s) |
| u = 41 | 8 | 0 | 1 | 0 s | 66566 | 0.1 s | 0.1 MB | 2011 | **VERIFIED** (0.3 s) |
| Σy ≥ 42 (stop) | | | | | 66564 | 0.1 s | 0.1 MB | 1764 | **VERIFIED** (0.3 s) |

**Result** (`logs/collect12.log`):
- **36,114 hard tables**, by U 26:11392, 27:327, 28:10732, 29:609, 30:7047, 31:740, 32:3149, 33:476, 34:994, 35:142, 36:335, 37:69, 38:77, 39:20, 40:4, 41:1.
- **EQUAL AS A SET** to `run/p423/final/out/t423_12_hard.json` (PC) and to the cloud file: 0 only-mine, 0 only-theirs.
- My sorted-set sha256 is `5e19485a…fc25`, the same as P423's.
- Level by level, my block-clause counts differ from P423's (for example u = 28: 237 against PC 232 and cloud 239). This is expected, since the chosen packings differ. The hard counts are identical at every level.
- 17 UNSATs (levels 26–41 and Σy ≥ 42), all **s VERIFIED by drat-trim**.

**Soundness of the route.** The level-u formula is base CNF + "exactly u" + the added clauses. Every chirotope with χ(012) = + and U = u satisfies base + "exactly u", taking the totalizer outputs at their defined values. So UNSAT means each such chirotope violates an added clause:
- either its table contains `need` disjoint full blocks, which Lemma G certifies;
- or its table is listed.

Every listed table really is hard: my exact packing found fewer than need blocks. So the hard set is determined exactly.

**Same check at N = 8, 10, 11, own route:**
- N = 8: 28 hard tables, as P421.
- N = 10: 793 hard tables, equal as a set to P423's and P424b's. All 9 level formulas and the stopping formula Σy ≥ 26 are drat-trim VERIFIED (`logs/proof_levels10.log`).
- N = 11: 22 hard tables, equal as a set to P423's.

**What item 1 settles:**
- The phase-1 part of 1d.1 is closed.
- The block-disjointness half of E7 (1d.3) can no longer matter for phase 1. If an overlapping-block clause had removed a hard table, that table would be missing from P423's list, and the lists are equal.

---

## 2. Item 2 (OWN) — N = 12, the LP part

**Own exact LP** (`lp20.py`):
- Cells come from the chirotope (`om20`). Rows: every 4 members of a cell in cyclic order, coefficients (+1, −1, +1, −1), both signs.
- HiGHS supplies the floats. The duals are rounded to rationals, and the Lemma-2 bound 2Σy + ‖c − Σ y a‖₁ is evaluated in Fractions.
- A rational primal point is also rounded and checked exactly against every row and the box. **The value is called exact only when the primal objective equals the certificate.** This held on every LP in this review: 0 inexact.

### 2a. The sample, every chirotope enumerated (`hard20.py`)

**Selection** (`select20.py`, fixed seed, chosen before any sample LP):
- S1 = all 506 tables with U ≥ 36, plus PC index 2568.
- S2 = 720 tables drawn uniformly from the other 35,607 with `random.Random(20261213)`, about 2 %.

**Method.** For each table, I enumerate **every** chirotope (χ(012) = +) whose crossing set is exactly that table: own CNF + units y = T, with a full 220-literal blocking clause per chirotope. Each chirotope's crossing set is recomputed and must equal T.

Every chirotope then gets an exact certificate ≤ L, where L is the largest exact LP value met on that table:
- either a cached certificate of the table, with its rows re-validated on this chirotope's own cells and the bound recomputed with this chirotope's ι;
- or a fresh own LP.

So L is the table's **exact maximum**.

| set | tables | chirotopes | LP calls | max | per-table max vs P423's shipped value |
|---|---|---|---|---|---|
| S1 (U ≥ 36, plus 2568) | 507 | 204,001 | 595 | **24** (only on table 2568) | **equal on 507/507** |
| S2 (random) | 720 | 454,591 | 846 | 22 | **equal on 720/720** |

- **Table 2568** carries exactly **one** chirotope (χ(012) = +): `0xaaad52ba…ab52a`, the claimed one. Its exact LP value is **24**: a rational dual certificate and an exact primal point both give 24.
- **The U ≥ 36 maxima by U** are 36:21, 37:21, 38:108/5, 39:21, 40:20, 41:21. These are exactly P423's.
- **Per-table completeness proofs:**
  - **S1: all 507 per-table formulas are UNSAT with drat-trim-VERIFIED proofs.** The largest is 388 MB, for table 35618 with 25,103 chirotopes; checking took 131 s.
  - **S2:** the per-chirotope completeness proofs were **not** made. The S2 tables include 47,157-chirotope tables, whose full-enumeration proofs would be several hundred MB to GBs each. Completeness of every table, S2 included, is proved instead by the class route in §2b (181 drat-trim-checked group proofs).
- A per-table max equal to P423's on all 1,227 sampled tables is a sharp test of P423's class blocking. A class that wrongly hid a larger value would show up here as "own > P423". It never did.

### 2b. All 36,114 tables, by certificate classes (`hard20c.py`)

**Method.** The 36,114 tables (PC order) are split into 181 groups of 200. For each group there is one solver holding:
- my base CNF;
- an auxiliary t_k for each table, with (OR t_k) and t_k → (y = T_k);
- the class clauses added during the run.

For each table (assumption t_k), the chirotopes are enumerated **class by class**:
- The class representative's crossing set is recomputed and must equal T_k.
- The representative is certified exactly, with an exact bound ≤ L (the table's largest exact LP value so far): by a cached certificate re-validated on its own cells, or by a fresh own LP.
- Then its class is blocked: (¬t_k ∨ some triple inside the certificate's 6-sets differs).

**Why classes are sound** (re-derived, not taken from P423). A chirotope with the same table that agrees on every triple inside those 6-sets has:
- the same positive 4-subsets there, hence the same cells, cyclic orders and rows;
- the same ι on the crossing sets there;
- residual |ι| = 1 on every other crossing set.

So its exact bound is identical. Every member's value is ≤ L, and L is attained exactly, so L is the table's exact maximum.

**Completeness.** After all t_k are exhausted, the group formula is UNSAT. I re-solved each one from scratch with proof output and checked it with drat-trim.

**Results** (`logs/hard20c_all.summary`, `logs/cmp_all12.log`, `logs/proof_groups12.log`):
- **All 36,114 tables**, each exactly once (indices = range(36114)).
- **1,683,979 classes**. This is my own partition, so it differs from P423's 1,737,572, as expected. 42,497 LP calls, **0 inexact**.
- **Every certificate ≤ 25; overall max 24.**
- Max by U: 26:24, 27:21, 28:22, 29:23, 30:22, 31:21, 32:22, 33:21, 34:22, 35:21, 36:21, 37:21, 38:108/5, 39:21, 40:20, 41:21. **Identical to CLAIMS 1b.**
- **The per-table exact maximum equals P423's per-table max on 36,114 / 36,114 tables.**
- **181/181 group formulas UNSAT, all s VERIFIED by drat-trim.** 7.08 GB of DRAT in total; the largest proof is 770 MB (group 130, 71,811 classes); 1,390 s of checking in total.
- Run time: about 55 min of wall time on 2 cores, with the proofs checked alongside. The first 21 groups ran before a 4× speed-up of the certificate check (integer arithmetic, table lookups); the speed-up was validated to give identical classes, LP calls and maxima on a 40-table test.
- **The value 24 is reached on 7 tables, all with U = 26:** PC indices 821, 1265, 2566, 2567, **2568**, 3637, 3638. P423's own checkpoints show the same 7. Its summary names only the first one met, so "the table holding the maximum" (prompt item 2) is one of seven. This is not an error in the claim, which states only the value.

This is a complete second computation of phase 2. It is independent of P423's code, encoding, LP, solver version and checker, and every UNSAT in it is checked by drat-trim.

---

## 3. Item 3 — P423 phase 2 by reading

**Is the code the batch-19-reviewed method?** Yes.
- `t423b.py` is `t423.py`'s phase 2, verbatim. The only differences: it reads `out/t423_N_hard.json` instead of computing it, takes the table share k % P == R, and logs every 200 tables instead of 50.
- `t423c.py` = `t423b.py` + a checkpoint (`diff_t423b_t423c.txt` is complete and correct). The checkpoint carries:
  - the global index kg;
  - a skip of tables already in the JSONL;
  - one fsync'd JSON line per finished table (chi, calls, max, mask, U, bad).

  The maths is untouched.
- `t423p1.py` = `t423.py` + `sys.exit` after the JSON dump.
- The copies in `final/`, `pc/` and `cloud/` are byte-identical where they should be. b422 and lib420 are identical in `cloud/` and `final/`.

**The reviewed elements, one by one:**
- **Class blocking.** The clause negates the current value of every triple inside the certificate's 6-sets (`used6`) and adds the negated table assumptions, so it is conditioned on the table. There is one solver per part. This is unchanged and sound (batch-19 §5c). The H = table identity it rests on is now asserted on 903 + 90 tables (P427, item 4). My per-chirotope crossing recomputation on 1,227 tables and the equal per-table maxima also back it.
- **Rounding of y.** `limit_denominator(2000)`, clipped at 0, then evaluated exactly. This is valid for any y ≥ 0.
- **Failures logged.** A bound above B is logged with `***`, counted in `bad`, written to the checkpoint, and blocks only that chirotope.
- **"Every index done exactly once"** (`s423c.py`). It reads every line of the four JSONLs, asserts k % P == R, and counts how often each k is seen. It reports missing = 0 and twice = 0 only if every index 0…36113 appears exactly once.
- **My own re-tally** of the raw JSONL (`tally20.py`, `logs/tally_p423_p427.log`) gives the same: 36,114 indices, each once; 1,737,572 classes = calls; bad 0; max 24 at k = 2568 on the claimed χ. The max-by-U list equals CLAIMS 1b.
- **Restarts.** `sup423.log` shows one attempt per part, all rc 0. A restarted part would redo an unfinished table from scratch with a fresh solver, which is harmless.

**Is the missing block-disjointness assertion (E7, second half) a real gap?** No.
- In phase 1 the blocks come from `milp` with row constraints A·x ≤ 1 (one row per crossing pair) and binary x. Two overlapping blocks with x > 0.5 would violate a row by about 1, far beyond HiGHS's tolerances.
- A MILP failure would make `r.x` None and crash, not mislead.
- More to the point, the effect on the result is now excluded: P423's hard set equals my proved-complete set exactly (item 1). A table wrongly removed by an overlapping-block clause would be missing from it.
- **Recheck with the assertion** (`logs/p423_phase1_E7patch.stdout`, diff `logs/E7_patch.diff`). This is P423's own `t423p1.py` with asserts that every chosen block is full, has j ≥ i + 3, and is pairwise disjoint, and that the `need` blocks used cover 4·need distinct pairs. **Result: it ran to the end with no AssertionError** (07:50–08:09, under load). Every one of the 2,590 block certificates used in phase 1 was checked to be full, to have j ≥ i + 3, and to be pairwise disjoint. The block counts per level equal the cloud log's exactly: 28, 28, 239, 150, 490, 289, 519, 234, 247, 152, 77, 36, 8, 2, 1, 0. The hard set is the same 36,114 tables (sorted-set sha256 `5e19485a…`). **The E7 second half is CLOSED for N = 12 phase 1.**

---

## 4. Item 4 — P427

**By reading.** `t423e.py` = `t423c.py` + two lines: `Tset` (the table's pairs) and `Hset = sorted((S[1], S[3]) for S in H)`. Since H's keys are the domino sets (i−1, i, j−1, j), this is (i, j). Then `assert len(H) == sum(tab) and Hset == Tset`.
- The assertion is placed right after `structure()`, before the LP branch. It therefore runs on every class representative, including any that would take the `len(H) <= B` branch.
- It is run with plain `python` (no `-O`). Its own log and checkpoint names keep it apart from P423's.

**From the shipped files:**
- 903 tables, exactly the indices k % 40 == 0.
- 31,199 classes; bad 0; max 22.
- Per-table max equal to P423's on 903/903.

**Rerun of a different share** (`python3 t423e.py 12 400 200`, package code, `logs/p427_share_check.log`):
- 90 tables, 3,247 classes, no AssertionError, bad 0, max 22.
- Per-table max equal to P423's shipped values on **90/90**.

**Verdict: CONFIRMED.** As CLAIMS 2 says, it covers only the first half of E7. The second half is settled by item 1 above.

---

## 5. Item 5 — P426, and what k = 4 rests on

**records/3 and `run/p426`:**
- The logs show s VERIFIED for N = 8, 9, 10.
- The core counts are internally consistent (N = 10: 60,750 of 71,072 clauses, 210,081 of 276,096 lemmas, 0 RAT, 63.2 s).
- The six regenerated sha256s equal the referee's `logs/proof_files.sha256`.
- The drat-trim source sha (`d834b649…`) is the one I built.
- drat-trim counts 276,096 lemmas where drat19 counted 276,065. This is a counting convention between the two checkers, not a problem.
- I did not rerun drat-trim on `final_N10`; it was not needed (next point). **CONFIRMED by reading.**

**Does any UNSAT that R1\* at k = 4 rests on still depend only on drat19?**
- Before this review: yes. The 793 per-table chirotope-list proofs at N = 10 were checked only by the batch-19 referee's drat19. The level proofs were drat19-only too, but k = 4 does not use them.
- **Now: no.** I re-derived k = 4 by an independent route, with every UNSAT checked by drat-trim:
  - own CNF and own levels 17–25 + stop 26 (10 proofs VERIFIED);
  - 793 hard tables, equal as a set;
  - all **28,649** chirotopes enumerated per table, with 793 per-table completeness proofs, **all VERIFIED by drat-trim** (`logs/proof_hard10.log`);
  - an own exact certificate on every chirotope: **max 15** ≤ 16, 921 LP calls, all exact.
- So R1\* at k = 4 no longer rests on drat19 anywhere. The referee's own per-table and level proofs remain drat19-only, but nothing needs them now. drat19 also had a negative test, so even before this the risk was low.

---

## 6. Item 6 — (D-end) as a proof route

### 6a. The reading in CLAIMS 0 is correct

Let γ be a chirotope on N labels, n = N − 1. Take e = L, so γ_e is γ restricted to the labels 2…N−1 and relabelled in order.

1. **The minor is in the class.** γ_e is a uniform rank-3 chirotope on N − 2 labels, since the 3-term GP relations are local to 5 labels. Its sign on a sorted triple is γ's sign on the corresponding triple. So (E_LP) at N − 2 applies: Φ(γ_e) ≤ B(n − 2).
2. **If U ≤ B(n):** X(η) = Σ ι η ≤ U ≤ B(n) on the box, so there is nothing to show. This is why (D-end) is only needed for U > B(n).
3. **If U > B(n):** (D-end) gives an e with Φ(γ) ≤ Φ(γ_e) + n − 2 ≤ B(n − 2) + n − 2 = B(n). Here B(n) − B(n−2) = ⌈(n−2)/2⌉ + ⌈(n−3)/2⌉ = n − 2 for every n ≥ 2 (check by parity; n = 3: 1 − 0, n = 4: 2 − 0).

**Base cases.** Induction in steps of 2 needs (E_LP) at two consecutive sizes. (E_LP) is trivial at N ≤ 4, because U ≤ B(n) there (N = 4 has the single pair (1, 3) and B(3) = 1). It is proved at 7–11 (batches 18–19), and at 12 if this batch is accepted.

**A sharper consequence.** Since R1\* at k needs only N = 2k + 2 (the direct route), **(D-end) on even N ≥ 14, plus (E_LP) at N = 12, gives R1\* for every k.** Odd N and N ≤ 12 are not needed. Reading confirmed, with this sharpening.

### 6b. P424b's data, rechecked with an own exact LP (`logs/cmp_p424b.log`)

**Sample: 6,609 of the 28,649 hard N = 10 chirotopes.** I enumerated them myself (§5). It consists of the first 4,237 in my order, **every** chirotope that P424b's floats put at zero margin at one end or at min(dL, dR) > 6.3, and 1,000 random others.

**Values are exact.** Φ(γ), Φ(γ_L) and Φ(γ_R) all have dual = primal; 6,609/6,609 are exact.

**Comparison with P424b:**
- All 6,609 masks are present in P424b's file, with the same a_L, a_R.
- The largest gap between P424b's float and my exact value is **3.3·10⁻⁷**, over dL, dR and Φ.
- **Both ends satisfy (D-end) exactly on all 6,609.**
- **Zero margin at one end (d = 7 exactly) on exactly the 2,076 that P424b flagged.** The exact and float classifications agree on every sampled chirotope.
- The largest min(dL, dR) is **19/3**, on `0x55ab5168cd4ae97354b46697353338`, as P424b says. The smallest is 3.

**Verdict on 4b: CONFIRMED** on the sample, which includes every borderline case. This also agrees with the batch-19 referee's exact full run (margin ≥ 2/3, both ends).

### 6c. Toward a paper proof of "(D-end) via R_small"

**What I can prove.** Fix e ∈ {L, R}. Define:
- D_L = {0, 1} and D_R = {n−1, n};
- E_e = the crossing pairs with S_p ∩ D_e ≠ ∅;
- a_e = |E_e|;
- ℓ_e = max over Q(γ) of Σ_{p∈E_e} ι_p η_{S_p} (the local LP);
- b_e = the largest number of disjoint full Lemma-G blocks made only of pairs in E_e.

On the left these are the blocks {(1,j),(2,j),(1,j+1),(2,j+1)}, j ≥ 4. On the right they are {(i,n−1),(i+1,n−1),(i,n),(i+1,n)}, i ≤ n−4.

> **Lemma E (end restriction).** Φ(γ) − Φ(γ_e) ≤ ℓ_e ≤ a_e − 2b_e.
>
> *Proof.*
> - **E_e is exactly the end pairs.** S_p = {i−1, i, j−1, j} with j−1 ≥ i+1 ≥ 2, so S_p meets {0,1} iff i ≤ 2, i.e. the "two end arcs" of the CLAIMS. Symmetrically, S_p meets {n−1, n} iff j ≥ n − 1.
> - **Q(γ) projects into Q(γ_e).** A 6-set avoiding D_e has the same positive 4-subsets in γ and γ_e: positivity of a 4-set depends only on χ on its own triples, and the relabelling keeps order. Hence it has the same cell and cyclic order. So every row of Q(γ_e) is a row of Q(γ), and the projection π (forgetting the 4-sets that meet D_e) maps Q(γ) into Q(γ_e).
> - **The objective splits.** The crossing pairs of γ_e are exactly those of γ outside E_e, with the same ι. So X_γ(η) = X_{γ_e}(πη) + Σ_{E_e} ι η. Taking the max over Q(γ) gives Φ(γ) ≤ Φ(γ_e) + ℓ_e.
> - **The block bound.** Each band block is a Lemma-G row whose coefficients are ι on its four sets, so it contributes ≤ 2. Each other end pair contributes ≤ 1. Hence ℓ_e ≤ a_e − 2b_e. ∎

**Corollary.** R_small (by a_e) works whenever min(a_L, a_R) ≤ n − 2. More generally, whenever min_e(a_e − 2b_e) ≤ n − 2, (D-end) holds at that end **for every chirotope with that crossing table**. In that case (E_LP) at N − 2 gives Φ ≤ B(n) with no LP at all.

**Where it breaks.**

1. **The trivial case is rare at small N.** At N = 8, 28,199 of the 28,985 chirotopes with U ≥ 10 have min(a_L, a_R) ≥ n − 1 = 6 (`logs/dend20_caseB8.log`, `logs/dend20_all8.log`). This is the generic situation, not a corner case: max a_e = 2n − 5 is close to n − 1 there.

2. **The table-only criterion (Lemma E with blocks) on the hard tables** (`logs/band20.log`; block-certified tables need no end argument):

   | N | hard tables | pass min_e(a_e − 2b_e) ≤ n−2 | fail by excess 1 | fail by excess 2 |
   |---|---|---|---|---|
   | 8 | 28 | 15 | 13 | 0 |
   | 10 | 793 | 556 | 237 | 0 |
   | 11 | 22 | 0 | 22 | 0 |
   | 12 | 36,114 | 25,005 | 10,905 | 204 |

   So at N = 12, Lemma E alone settles 69 % of the hard tables, given (E_LP) at N = 10. The rest miss by exactly 1, except 204 tables at N = 12 that miss by 2. The typical failure is a_L = a_R = n − 1 with no band block: the end band holds exactly n − 1 crossing pairs, and no two consecutive j lie in both rows 1 and 2.

3. **Rows beyond full blocks (chirotope-dependent gadgets) close most of the remaining gap, but not all of it.**
   - **N = 10 hard sample (6,609).** The local LP gives ℓ_e ≤ n − 2 at some R_small end on all 6,609. It gives it at every R_small end (both ends on a tie) on 4,589.
     - Where the local LP beats Lemma E on a band-failing chirotope, its dual certificate uses non-block rows: one row with four end members whose coefficients equal ι (a type-A gadget that is not a 2×2 block), or two or three half-rows (three end members plus one non-crossing set) chained through non-crossing sets (type B).
     - So the band savings are chirotope-dependent. A table-only argument cannot give them.
   - **N = 8 (all 28,985 with U ≥ 10, `logs/dend20_all8.log`).** The R_small end has ℓ_e > n − 2 on 25 chirotopes. On one, `0xa9654c75463ec6` (U = 10, Φ = 6, a_L = a_R = 6, ℓ_L = ℓ_R = 6), **both** ends do, yet dL = dR = 4, because Φ(γ_L) = Φ(γ_R) = 2.
   - So **no argument that bounds the end terms on their own, by any end rule, can prove (D-end)**. Some cases need the minor's LP value, i.e. the end coupled with the interior.
   - Every such case seen has Φ(γ) ≤ 6 = B(7) − 3, so (E_LP) itself has a lot of slack there.
4. **Exact (D-end) at N = 8.** On all 28,985 chirotopes with U ≥ 10:
   - **both ends satisfy (D-end)**;
   - the min(dL, dR) histogram is 2:76, 3:14,038, 4:14,678, 9/2:112, 5:81;
   - 107 have zero margin at one end.

   This contradicts records/2's reading that Fable's PH6 both-ends failures at N = 8 "must lie on tables certified by blocks". At N = 8 there is no both-ends failure among chirotopes with U > B(7). Those PH6 cases must have U ≤ 9, where (D-end) is not needed, or use another definition. P425's S8 RESULT (not under review) already reported the same numbers.

**What would still close the induction. Tested alternatives:**
- **(D1): delete one outer vertex, budget B(n) − B(n−1) = ⌈(n−2)/2⌉, inducting through all N.** Fails often: at N = 10 it held on only 5,821 of the 6,609 sampled. Not a candidate.
- **Deleting {0, n} (budget n − 2).** Also fails often: 5,528/6,609. It never helps where both two-vertex ends fail, because there are no such cases.
- **Single outer vertex at N = 8:** (D1) holds on all 28,985, and deleting {0, n} on 28,981. So the failures appear only from N = 10 on.
- **The promising shape** is a split by how close Φ is to B(n):
  - either some end has ℓ_e ≤ n − 2, which needs only the end band (Lemma E);
  - or Φ(γ) is already far below B(n). In every observed failure of the local route, Φ(γ) ≤ B(n) − 3.

  Concretely, I would try to prove: *if a_e − 2b_e ≥ n − 1 at both ends, then either a band row in a 6-set meeting D_e (not a full block) cuts ℓ_e to n − 2, or Φ(γ_e) ≤ B(n−2) − (ℓ_e − (n−2))*. The second alternative is a strict form of (E_LP) on the minor. Since all failures at N ≤ 11 have excess exactly 1, the first target is the excess-1 case: show that a band with n − 1 pairs and no full block always contains one binding non-block row (a "half-row" pair or a 6-cell row through {0,1,2}), or else forces one unit of slack in the minor.
- I did not prove it. As stated, **"(D-end) via R_small" is NOT PROVED.** It holds on every chirotope tested, but it reduces exactly to the excess-1 (and at N = 12, excess-2) end bands described above.

---

## 7. Item 7 — P424a (`cell20.py`, `logs/cell20.log`, OWN)

**Single-cell integrality**, m = 4…9, objectives {−1,0,1}^m ∖ 0:
- The ±1 points of C_m (found by checking every row, not assumed) equal the ≤ 2-cyclic-change patterns at every m (Lemma 1 rechecked).
- Every LP is decided exactly.

| m | rows | ±1 points | objectives | fractional | first fractional |
|---|---|---|---|---|---|
| 4 | 1 | 14 | 80 | 0 | — |
| 5 | 5 | 22 | 242 | 0 | — |
| 6 | 15 | 32 | 728 | **2** | c = (−1,1,−1,1,−1,1), point (0,1,0,1,0,1), value 3 > 2 |
| 7 | 35 | 44 | 2,186 | 28 | value 4 > 3 |
| 8 | 70 | 58 | 6,560 | 202 | value 5 > 4 |
| 9 | 126 | 74 | 19,682 | 1,056 | c = (−1,−1,−1,−1,1,−1,1,−1,1), value 6 > 5 |

All agree with P424a and with the SELFTEST m = 9 line. **4a: CONFIRMED** for m = 4…9. m = 10…12 are irrelevant (next point).

**Cells longer than 6 cannot occur. This is now PROVED, two ways:**

1. **Exhaustive.** Every cell is the restriction to a 6-set, and every uniform rank-3 chirotope on 6 labels satisfies 3-term GP. My CNF lists all **11,904** of them with χ(012) = +; the sign flip does not change positive 4-sets.
   - The number of positive 4-subsets is 0 (5,952 chirotopes), 3 (2,400), 4 (2,700), 5 (792) or 6 (60).
   - Every nonempty cell is ONE cycle under "share 3 labels" (asserted).
2. **On paper (duality).**
   - A positive 4-circuit S of the 6-element OM M is a positive cocircuit of the dual M\*, also rank 3 on 6 elements, whose zero set is the pair W∖S.
   - A positive cocircuit forces M\* to be acyclic: a positive circuit would have to be orthogonal to it, hence lie inside a 2-element zero set, which is impossible.
   - Rank-3 OMs on ≤ 8 elements are realisable, so M\* is an affine configuration of 6 points in general position. Its positive cocircuits are the convex-hull edges.
   - Hence the cell size is h ∈ {3,4,5,6}, or 0 if M\* is not acyclic. Hull edges sharing a vertex correspond to 4-sets sharing 3 labels, so the cell is one cycle: the hull polygon. This is also why `om20` builds cells from complement pairs.

So records/2's "those lengths do not occur anyway" is true. When written it was only evidence, and the record half-says so.

---

## 8. Item 8 — process (records vs `prereg11-P423-P428.txt`)

- **P423, N = 12 phase-2 plan (21:53) vs what ran.**
  - S1, S2 and S3 ran as planned: t423p1 (set equal, MET) and t423c with 4 parts. The diffs are archived, and the supervisor log matches NOTE 1 (S2 start 06:06:58 UTC).
  - The RESULT (05:00) reports the 70 % plan prediction as MET, which is correct.
  - **Misreporting by omission:** the 21:38 entry's own predictions were never reported:
    - **P2** "N = 12 completes within 8 h (35 %)": in fact MET in wall time, but with 4 parallel parts, not the "single process" the entry described;
    - **P3** "no LP bound > 25 (80 %)": MET.
  - Running P425 (NOTE 5) and P424b (NOTE 1) beside P423 only cost time.
- **P424.**
  - NOTE 1 (22:13) moved P424b earlier, before any P424b result (22:35). Proper.
  - **Deviations not flagged as such:**
    1. The prereg said "compute **exact** Phi_LP"; P424b used float LP values. records/2 says "float", but does not call it a deviation from the prereg. My exact recheck (6b) shows the deviation changed nothing.
    2. P424a's prereg planned m = 4…12 (exhaustive to 9, random 10…12) and "cell lengths … (N = 8 chirotope set via lib420)". The run did m = 4…8. The cell lengths came from random 6-vector configurations in a separate notebook cell whose code is not shipped. This is disclosed in the RESULT and in SELFTEST. Both gaps are now closed (§7).
- **P426.**
  - The 22:44 entry said the clone had been "done just before this entry, no computation yet".
  - NOTE 1 (22:45): the build was refused by the safety gate, and was not attempted another way.
  - NOTE 2 (22:48): Bear's go; it ran at 05:15–05:21 as planned.
  - Proper. The predictions (80 %, 95 %) are reported correctly.
- **P427.** It ran as preregistered: P = 40, R = 0, started only after P423's RESULT (NOTE 1 at 05:00), which is the plan's condition. The prediction is reported correctly.
- **No prediction is misreported as met.** The only defect is P423's unreported P2 and P3.

---

## 9. Verdicts, errors, and the k = 5 question

| claim | verdict | basis |
|---|---|---|
| 0, the (D-end) induction reading | **CONFIRMED** | §6a. Sharper: (D-end) on even N ≥ 14 plus (E_LP) at 12 gives R1\* for every k. |
| 1a, phase 1: 36,114 hard tables, by U; cloud = PC as a set | **CONFIRMED** | Own encoding, totalizer and packing. 17 level/stop UNSATs, all drat-trim VERIFIED. Equal as a set, same sorted-set sha. |
| 1b, phase 2: every index once; 0 failures; max 24 on the stated χ (index 2568); max by U | **CONFIRMED** | Reading (§3); own re-tally of the checkpoints; own exact recheck of every table (§2b) and full chirotope enumeration of 1,227 tables (§2a). The class count 1,737,572 is P423's own partition: confirmed as a tally, not reproduced (mine differs, as expected). |
| 1c, (E_LP) on 12 labels, hence R1\* at k = 5 | **CONFIRMED** (computer-assisted) | Own route: levels (§1) + classes on all 36,114 tables (§2b), every UNSAT drat-trim-checked, every certificate exact. It agrees table by table with P423. |
| 1d, "still unchecked" list | superseded | (1) is closed by §1 and §2b; (2) by own LP; (3) by §1/§3; (4) by own encoding. |
| 2, P427 | **CONFIRMED** | Reading; shipped data 903/903; rerun share 90/90. |
| 3, P426 | **CONFIRMED** (by reading; not rerun) | Logs and sha256s consistent; same drat-trim source. k = 4 now has a drat-trim-only route (§5). |
| 4a, P424a single-cell integrality | **CONFIRMED** (m = 4…9, own) | "m ≤ 6" upgraded from evidence to **proved** (§7). |
| 4b, P424b (D-end) on the hard N = 10 set | **CONFIRMED** (exact, on 6,609 chirotopes incl. all 2,076 zero-margin ones) | Float error ≤ 3.3·10⁻⁷. |
| 5, P425 | NOT CHECKED (not in this batch) | Its S8 numbers coincide with my own exact N = 8 run (§6c.4). |
| 6, process | **CONFIRMED WITH FIXES** | F3, F4, F5 below. |
| "(D-end) via R_small" (prompt 6c) | **NOT PROVED** | Holds on everything tested; reduced by Lemma E to excess-1 (excess ≤ 2 at N = 12) end bands; the local route provably cannot work alone (§6c). |

**Errors and fixes (location → fix):**
- **F1** records/1, Results (N = 12 row and the sha line): "`out/t423_12_hard.json`: raw sha256 f4bf008d…" is the **cloud** file. The file whose order the table indices use (PC, shipped in `final/out/`) has raw sha256 `ae175a77…`, and the PC's index 2568 is index 4659 in the cloud file. Say "PC index" wherever an index is quoted.
- **F2** records/1, Caveats: "The soundness of class blocking and of the block clause … has not been checked by a referee" is stale. Batch 19 §5(a), (c) checked both, and this review rechecks both by independent code.
- **F3** prereg P423 RESULT (05:00): the 21:38 entry's predictions are not reported.
  - **P2** "N = 12 completes within 8 h (35 %)": MET in wall time, but with 4 parallel parts, not the single process the entry describes. Report it as "met with a changed setup".
  - **P3** (80 %): MET.
- **F4** records/2 P424a, and its prereg.
  - "those lengths do not occur anyway" was stated as fact on evidence only. It is true (now proved, §7).
  - The preregistered cell-length check (N = 8 set via lib420) was replaced by random 6-vector configurations from an unshipped notebook cell.
  - m = 9…12 were not run. m = 9 is now run (§7); m ≥ 10 is irrelevant.
- **F5** records/2 P424b vs prereg: the prereg said "compute exact Phi_LP"; floats were used. This should have been marked as a deviation. No effect (§6b).
- **F6** records/2 P424b, "Reading": "Fable found both-ends (D-end) failing at N = 7 and 8 … must therefore lie on tables that are certified by blocks". This is **wrong at N = 8**: both ends work exactly on all 28,985 chirotopes with U ≥ 10 (§6c.4), including the block-certified ones. Any N = 8 both-ends failure in PH6 must have U ≤ 9. P425 S8 already showed this, and records/2 should be corrected.
- **F7** CLAIMS 4a, "(evidence that m ≤ 6…)": now proved, both exhaustively and on paper.
- *Clarification:* CLAIMS 1b names one maximiser (index 2568). The value 24 is attained on 7 tables (821, 1265, 2566, 2567, 2568, 3637, 3638; all U = 26), both in P423's checkpoints and in mine.
- *Not an error:* P426's lemma count (276,096 in drat-trim) vs drat19's 276,065 is a counting convention between the two checkers.

**Is "R1\* at k = 5" (Φ_true ≤ 25 for every generic planar path with N = 12) proved?**

**PROVED (computer-assisted), and now by two independent computations.**

It rests on:
1. the reviewed setting: batch 15 (model, R1\* ⟺ Φ_true ≤ k²), batch 16 (Φ_true ≤ Φ_edge), Lemma 1 (⟹), Lemma G, the direct route (N = 2k + 2 alone), and the global sign flip;
2. the **necessity** of the 3-term GP conditions;
3. my CNF (`enc20`), validated by counts, a two-way totalizer check and real configurations;
4. **17 UNSATs** for the levels u = 26…41 and Σy ≥ 42 at N = 12;
5. **181 UNSATs** for the class enumeration of all 36,114 hard tables.

   Each of these 198 UNSATs was proved by CaDiCaL 1.9.5 and **checked by drat-trim**.
6. Lemma G for the block-certified tables;
7. **1,683,979 exact Lemma-2 certificates** (own LP, each equal to an exact rational primal value where an LP was run; re-validated row by row where reused), max **24 ≤ 25**, together with the class-soundness argument (§2b).

Neither the Lemma-3 induction nor any N other than 12 is used.

**P423's own computation is a second route**: b422 + lib420 + CaDiCaL 1.5.3, without proofs, and now with the E7 assertions rechecked. It agrees with mine on the hard set and on every per-table maximum.

**What remains single-route:** only the reviewed setting (items 1–2). Both codes were written by Claude models: the independence is of code, encoding, solver version and proof checker, not of authorship.

