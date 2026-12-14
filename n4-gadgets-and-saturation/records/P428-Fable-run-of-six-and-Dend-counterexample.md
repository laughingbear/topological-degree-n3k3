# P428 — the excess-1 end bands: a run-of-six lemma (proved), Lemma E′, and exact counterexamples to (D-end) and to every end-band peeling (2026-12-13, 09:02–09:45 PT, Fable 5.2) — UNREVIEWED

**P430 spot check (Opus 5.5, 10:07 PT; prereg P430; `math-lab/p430/p430_spotcheck_P428.tar.xz`, fa6edfb7…647e).** Done with our own P420/P422 code (lib420, b422), not the referee's om20/lp20 that this round used. Not a cold review.
- **§4.3 confirmed:** on all four chirotopes, Φ(γ) = 64/3 exactly (exact primal point = certificate). Φ(γ_L), Φ(γ_R) are exactly as listed, so d_L, d_R > 9 at both ends. All four satisfy every 3-term GP clause (they are uniform rank-3 chirotopes; realisability still untested).
- **§2.1 confirmed:** of 11,904 chirotopes on 6 labels, G1, G2, block, G2′, G1′ all cross on 12, 12, 60, 12, 12. In every case they form one alternating row of the cell of {0…5} with coefficients equal to ι. The five corner pairs never all cross; (1,3), (1,4), (2,4) never all cross.

**Status: UNREVIEWED. Nothing here has been cold-reviewed.** The counterexample to (D-end) changes the proof route in the batch-20 register (§3 there), so it should be reviewed before anything is built on it.

- Brief: `claude/fable-brief-P428-Dend-excess-band-2026-12-13.md`.
- Prereg: `math-lab/g1arch/prereg11.txt`, P428 entry at 09:02, NOTES 1–6, RESULT at 09:45.
- Archive: `math-lab/p428/`.
  - `p428_code_logs_out.tar.xz` (SHA256 `4830e072537c743364ea7c2661c98463795ed5dcee90f350d336bb1b43ed7626`): code, logs, all JSONL outputs.
  - `p428_cells.ipynb` (`da792460…49db`): every cell with its output. `logs/jobs428.cmd` lists every cell and command line.
- Where it ran: this session's cloud container (2 cores, about 75 minutes of wall time). Bear's laptop was used for file copies only.
- Code: the referee's `om20.py`, `lp20.py`, `enc20.py`, `dend20.py`, copied unchanged (sha256 in the prereg). Own code: `p428lib.py`, `k428.py`, the notebook cells.
- Every LP value below is exact: the rational dual certificate equals an exactly feasible rational primal point.
- **Post-hoc:** only T1–T4 and K1–K4 were preregistered at 09:02. W1–W10 were designed after seeing earlier results; each was labelled in a NOTE before it ran.

## 0. Headline
1. **(D-end) itself is false at N = 12.** On 4 sampled chirotopes with U > B(11), Φ(γ) − Φ(γ_e) > n − 2 at **both** ends. Φ(γ) ≤ 25 still holds on them. The referee's own `dend20.analyse` gives the same values.
2. **Proved: a run-of-six lemma.** Four new table-only gadgets on six consecutive labels, of the same kind as Lemma G. With them:
   - Lemma E′ (end restriction with the corner gadget) settles 93 % of the hard N = 12 tables (Lemma E: 69 %);
   - a table-only packing certifies 22/22 hard tables at N = 11 and 33,553/36,114 at N = 12, with no LP.
3. **No end-band argument can work, in any peeling order.** At N = 12, 30 chirotopes have no saving in any end band at any stage of any peeling (one or two vertices at a time), yet Φ ≤ 252/13 < 25.
4. **What survives every test: (SPLIT).** Some end has ℓ_e + Φ(γ_e) ≤ B(n). It holds on every hard chirotope at N = 8, 10, 11 and on everything sampled at N = 12. It is not proved for general n.
5. **No proof of the induction step.** The split lemma, the excess-1 case and a strengthened hypothesis with a proved step were not obtained.

## 1. Definitions
As in the brief: n = N − 1, B = B(n), e ∈ {L, R}, γ_e the two-vertex end minor, E_e the end pairs, a_e = |E_e|, ℓ_e the local LP, b_e the band blocks.

| name | statement |
|---|---|
| (LOCAL) | some end has ℓ_e ≤ n − 2 |
| (SPLIT) | some end has ℓ_e + Φ(γ_e) ≤ B(n) |
| (PEEL) | Ψ(γ) ≤ B(n), where Ψ(γ) = min_e [ℓ_e(γ) + Ψ(γ_e)] and Ψ = Φ for N ≤ 4 |
| (SUB) | Φ(γ; T′) ≤ B(n) for every sub-table T′ (objective ι on T′ only) |
| free | Φ(γ) = U (no saving at all) |
| saturated | free and U = B(n) |

By Lemma E, Φ ≤ Ψ, and (LOCAL) ⟹ (SPLIT) ⟹ Φ(γ) ≤ B(n), given (E_LP) at N − 2. Ψ uses only end LPs.

## 2. What is proved

### 2.1 Run-of-six lemma
Let γ be a uniform rank-3 chirotope on labels 0…n, and 0 ≤ a ≤ n − 5. Write "ij" for the pair (a + i, a + j).

> **Lemma R6.** If the four pairs of one of
> G1 = {13, 14, 15, 25}, G2 = {13, 15, 24, 25}, G2′ = {14, 15, 24, 35}, G1′ = {14, 15, 25, 35}
> all cross, then their four sets are one alternating row of the cell of {a, …, a + 5}, with coefficients equal to ι. So Σ ι η ≤ 2 over the four, for every chirotope with those pairs crossing.

- The fifth such 4-set is the Lemma-G block {14, 15, 24, 25}.
- G1′, G2′ are the mirror images of G1, G2.
- Of the 15 four-subsets of the six pairs: 5 are table-only gadgets, 6 never all cross, 4 depend on the chirotope (value 2 on some, 4 on others).

*Proof.* The four sets lie in W = {a, …, a + 5}. The cell of W, its cyclic order and ι on those sets depend only on the restriction of γ to W, which is a uniform rank-3 chirotope on 6 labels. A global sign flip negates ι and keeps the cell, and Q is symmetric under η → −η. So it is enough to check the 11,904 chirotopes on 6 labels with χ(012) = +. ∎

Checks (`cell9`, `cell17`):
- by the exact LP: value 2 on every chirotope containing the gadget (12, 12, 60, 12, 12 chirotopes);
- **without any LP:** `om20.row_valid` confirms the single alternating row with coefficients ι, and `om20.cert_bound` gives U − 2, on all of them.

### 2.2 Corner lemma and Lemma E′
> **Corner lemma.** At most 4 of the 5 pairs (1,3), (1,4), (1,5), (2,4), (2,5) cross. If 4 cross, they are G1, G2 or the block, and the end LP on them is exactly 2.

This is Lemma R6 at a = 0, plus the count: no chirotope on 6 labels has all 5 (`cell5`, `cell17`). In fact (1,3), (1,4), (2,4) never all cross.

> **Lemma E′.** ℓ_e ≤ a_e − 2b′_e, where b′_e is the largest number of disjoint band blocks and corner gadgets (G1 or G2 on columns 3–5 at the left end; their mirrors at the right end).

Proof: as Lemma E; each gadget is a row with coefficients ι on four end pairs.

Hard tables that the table-only end criterion leaves unsettled (`logs/w4_bandprime.log`):

| N | hard tables | left by Lemma E | left by Lemma E′ |
|---|---|---|---|
| 8 | 28 | 13 | **0** |
| 10 | 793 | 237 | **60** |
| 11 | 22 | 22 | **6** |
| 12 | 36,114 | 11,109 (204 excess 2) | **2,484** (6 excess 2) |

So, given (E_LP) at N − 2, Lemma E′ alone proves Φ ≤ B(n) on 93.1 % of the hard N = 12 tables.

### 2.3 Table-only packing with run-of-six gadgets
A table with need(U) disjoint gadgets (blocks, or G1, G2, G1′, G2′ at any shift a) has Φ ≤ B(n) for all its chirotopes. Exact packing (`scipy.optimize.milp`, disjointness re-asserted; `logs/w6b_packing.log`):

| N | hard tables (blocks only) | certified once R6 gadgets are added | still hard |
|---|---|---|---|
| 10 | 793 | 709 | 84 |
| 11 | 22 | **22** | **0** |
| 12 | 36,114 | 33,553 | 2,561 (2 short by 2) |

- **(E_LP) at N = 11 then needs no LP and no chirotope list**, given the level enumeration.
- For N = 14 this should cut the LP part by a large factor. The gadgets can also go into the level formulas' blocking clauses.

### 2.4 Small facts
- **Excess-1 reduction.** If (E_LP) holds at N − 2 and some end has ℓ_e ≤ n − 1, then Φ(γ) ≤ B(n) unless Φ(γ_e) > B(n − 2) − 1.
- **Free is inherited by end minors.** If Φ(γ) = U, the optimal η has ι η = 1 on every crossing set, and its projection gives Φ(γ_e) = U(γ_e).
- **Saturated chirotopes are very few** (`cell12`, `cell14`): exactly 2 at N = 6 and exactly 3 at N = 8, up to global sign.
  - N = 6 tables: {13, 15, 24, 35} (the checkerboard) and {13, 14, 25, 35}.
  - N = 8: three tables, one of them the checkerboard. 110,074 chirotopes have U = 9; none with U ≥ 10 has Φ = 9.

## 3. Task 1 — which rows the end LP uses
Sets: the chirotopes whose table fails Lemma E (93 at N = 8; 3,533 of the 6,609 at N = 10), at every R_small end (186 and 6,499 end LPs).

| | N = 8 | N = 10 |
|---|---|---|
| ends with ℓ_e ≤ n − 2 | 138 | 4,479 |
| ends with ℓ_e > n − 2 | 48 | 2,020 |
| certificates that are integral (all y = 1) | 138 | 4,479 |
| one 4-end row, not a block | 78 | 2,685 |
| two half-rows | 58 | 267 |
| two half-rows + one link row | 0 | 1,140 |
| block + two half-rows | 0 | 377 |
| 4-end row + block(s) | 2 | 10 |

- **Every non-block 4-end row sits in the corner 6-set {0, …, 5}** (mirror {n − 5, …, n}): 80 of 80 and 2,695 of 2,695. Its cell has 5 or 6 members. These are the corner gadgets of §2.2, which is why they turned out to be table-only.
- **Half-rows** have 3 end members with coefficient ι and one non-crossing set. The non-crossing sets are always of two forms:
  - {0, 1, 2, x}: vertex x against the first two arcs;
  - {0, 1, a, b}: arc 1 against the chord a–b that shortcuts arcs a + 1 … b.
- **Link rows** have 2 end members and 2 such non-crossing sets, and join two half-rows. A chain saves 2 on 6 or 8 end pairs.
- A chain often spans the whole band: its 6-sets cover all 10 labels on 1,517 of the 1,784 half-row certificates at N = 10, and only 8 labels on 267.
- **Half-row chains depend on the chirotope** (W5): for {13, 14, 15, 16, 17, 27} and for {13, 14, 25, 16, 17, 27} there is an 8-label chirotope with all six crossing and LP value 6.
- Caveat: LP duals are not unique; these are the classes of the certificate HiGHS returned.

## 4. Kill tests (exact)

### 4.1 Where each set comes from
- N = 8: all 28,985 with U ≥ 10 (referee's exact file; Ψ own).
- N = 10: the referee's 6,609 sample; plus **every** chirotope (3,979) of the 60 tables that Lemma E′ leaves.
- N = 11: **every** chirotope (1,386) of the 6 tables Lemma E′ leaves; 1,484 from the other 16.
- N = 12, preregistered: 40 random excess-1 tables (713 chirotopes) and all 204 excess-2 tables (828).
- N = 12, post-hoc W7: the 2,478 excess-1 tables Lemma E′ leaves, up to 3 chirotopes each (6,907); the 6 excess-2 ones, up to 50 each (300).
- Samples "per table" are the first SAT models, so they are biased towards similar chirotopes.

### 4.2 Results

| statement | N = 8 | N = 10 | N = 11 | N = 12 |
|---|---|---|---|---|
| (SPLIT) | holds, 28,985; margin ≥ 1 | holds on all hard chirotopes; margin ≥ 1 | holds on all hard chirotopes; margin ≥ 7/2 | holds on all sampled; margin ≥ 1 |
| (LOCAL) | fails on 1 | fails on exactly 1 hard chirotope | holds on all hard chirotopes | fails on 41 of 713 (prereg) and 1,582 of 6,907 (W7) |
| (PEEL) | holds; Ψ = 9 on 2 | holds on 6,609 + 3,979; Ψ ≤ 15 | holds; Ψ ≤ 19 | holds on the prereg sample; **fails on 30 of 6,907** |
| (D-end), some end | holds | holds | holds | **fails on 4 of 6,907** |
| (SUB) | **fails** | — | — | — |

"All hard chirotopes" at N = 10 and 11 means: the tables Lemma E′ settles, by proof, plus the complete enumeration of the others.

### 4.3 The (D-end) counterexamples (N = 12, n − 2 = 9)
| χ | U | Φ(γ) | Φ(γ_L) | Φ(γ_R) | d_L | d_R |
|---|---|---|---|---|---|---|
| `0xaa95c535a9f0e751d652b078caaab55a7352b078ca74b9968c6ccca` | 26 | 64/3 | 11 | 12 | 31/3 | 28/3 |
| `0xaa95c535a9f0e751d652b078caaad4da7352b078ca7cf9964c6ccca` | 26 | 64/3 | 11 | 12 | 31/3 | 28/3 |
| `0xaa95c535a9f0e7519652b078caaab45a7352b078ca74b9960c6ccca` | 26 | 64/3 | 11 | 12 | 31/3 | 28/3 |
| `0xaa954d35a9b0e755ba52b068caaaf4da7352b268ca7cf9960c6ccca` | 28 | 64/3 | 12 | 12 | 28/3 | 28/3 |

- Table of the first three (W7 index 818): (1,3) (1,4) (1,5) (1,6) (1,8) (1,9) (1,10) (1,11) (2,6) (2,9) (2,11) (3,6) (3,7) (3,9) (3,11) (4,7) (4,11) (5,7) (5,9) (5,10) (5,11) (6,8) (7,9) (7,10) (7,11) (8,11).
- Rechecked (`cell21`): each Φ has a Lemma-2 certificate re-evaluated on the chirotope's own cells, equal to an exact primal point; the referee's `dend20.analyse` returns the same dL, dR.
- (D-end) fails at one end only on 16 more of the 6,907.
- These are abstract chirotopes. **Realisability was not tested.**
- (E_LP) is not affected: Φ = 64/3 ≤ 25. (SPLIT) holds on them (10 + 12 = 22).

### 4.4 The (PEEL) counterexamples
- 30 chirotopes on 14 tables, all with U = 26: Ψ = 26 = U, with Φ between 164/9 and 252/13.
- One in full (`cell16`): `0xaa752ada56cb2456a92d49a6d5552b258cad4da73a5a564b539b13a`, Φ = 94/5. All 16 peeling orders give 26; for example LLLL gives 11 + 7 + 4 + 3 + 1. **Every end LP equals its pair count: no band has any saving at any stage.** Φ(γ_L) = 13, Φ(γ_R) = 12.
- Mixed peeling (one or two end vertices per step, W10): Ψ_mix = 26 on all 30. So this is not an artefact of peeling two at a time.
- Their savings (about 7 units; Φ is fractional on 16 of the 30) come only from rows that no end band contains.

### 4.5 Other failures
- **(LOCAL) at N = 10:** `0xaa56934a9a36cb54592c7d6ac54ec6`, U = 17, Φ = 13, ℓ_L = ℓ_R = 8, Φ(γ_L) = Φ(γ_R) = 7. It is not in the referee's sample.
- **(SUB) at N = 8:** 9 sub-tables of size 10 with value 10 > 9, all on `0xab4b9968caccca` (U = 13, Φ = 7). For example T′ = {13, 14, 15, 16, 17, 26, 35, 37, 47, 57}. Dropping pairs from the objective raised the value on 8,248 of 22,222 sub-tables. So (E_LP) is not inherited by sub-tables, and an end argument may not "use up" interior pairs of the minor.
- **Band over a saturated minor (W9), N = 8:** of the 42 chirotopes with γ_L saturated and a_L ≥ 6, 12 have ℓ_L = 6 > 5. So a saturated minor does not force a band saving at that end.

## 5. Task 4 — what the end needs from the interior
**The quantity is the minor's own LP slack.** The step closes at end e exactly when

  B(n − 2) − Φ(γ_e) ≥ ℓ_e − (n − 2).

- B(n − 2) does not supply it: (LOCAL) fails.
- No sum of end-band LPs supplies it: (PEEL) fails with zero band savings.
- (D-end) does not hold either. The correct statement compares Φ(γ) with B(n), not with Φ(γ_e) + n − 2.

Profile of the both-ends (LOCAL) failures:

| set | cases | U − B(n) | band excess a_e − (n − 2) | ℓ_e = a_e at both ends | (SPLIT) margin |
|---|---|---|---|---|---|
| N = 8 | 1 | 1 | (1, 1) | yes | 1 |
| N = 10 | 1 | 1 | (1, 1) | yes | 1 |
| N = 12, prereg sample | 41 | 1 | (1, 1) | yes | 3–4 |
| N = 12, W7 | 1,582 | 1 on 1,215; 3 on 330; up to 6 | (1, 1) on 1,008; up to (5, 5) | 1,272 | ≥ 2 (≥ 3 on 1,580) |

- In the commonest case U = B(n) + 1 and a_L = a_R = n − 1, each minor has U(γ_e) = B(n − 2) exactly. Then the step is: **the minor is not free**, with a saving of at least 1.
- So for U = B(n) + 1, (E_LP) says: no chirotope with U = B(n) + 1 is free, and its saving is at least 1.

## 6. Status against the brief's target list
1. **Split lemma:** not proved. Its exact form (SPLIT) has no counterexample (§4.2). Its second alternative, slack in the minor, cannot come from any band of the minor (§4.4).
2. **Excess-1 case:** not proved. The corner case is proved and table-only (§2.2). The half-row case depends on the chirotope (§3). Reduced to §2.4: Φ(γ_e) ≤ B(n − 2) − 1 when ℓ_e = n − 1.
3. **Strengthened hypothesis:** none with a proved step. Refuted candidates: (PEEL), mixed peeling, (SUB), band-over-saturated.
4. **Obstruction:** yes, three exact ones: (D-end) at N = 12 (§4.3); every end-band peeling at N = 12 (§4.4); sub-tables at N = 8 (§4.5).

## 7. Predictions
| | prediction | outcome |
|---|---|---|
| T1-P1 | ≥ 90 % of saving certificates use only blocks, 4-end rows, half-rows (70 %) | **failed** at N = 10 (75 %; link rows were not foreseen); met at N = 8 |
| T1-P2 | ≥ 80 % integral (60 %) | met (100 %) |
| T1-P3 | every non-block 4-end row is in the 6-set with the three end labels (50 %) | met |
| K1 | (SPLIT) on N = 8 and the N = 10 sample (95 %); on N = 11, 12 (65 %) | met; met |
| K2 | (LOCAL) holds at N = 11 (55 %); fails somewhere at N = 12 (65 %) | met; met |
| K3 | (PEEL) at N = 8 (70 %), N = 10 (60 %), N = 12 sample (50 %) | met on all three; **then failed on the post-hoc W7 sample** |
| K4 | (SUB) holds at N = 8 (65 %); non-monotone somewhere (90 %) | **failed**; met |
| T3 | complete proof 3 %; lemma extending Lemma E 45 %; (SPLIT) failure 25 %; hypothesis with proved step 5 % | no; **yes**; none found; no |
| W1 | corner saving is table-only (60 %) | met |
| W4 | missed tables halved at N = 8, 10 (70 %); ≥ 11 of 22 at N = 11 (50 %); all 204 excess-2 stay (60 %) | met; met (16); **failed** (198 settled) |
| W5 | some half-row pattern is table-only (40 %) | not met |
| W6 | hard set shrinks ≥ 30 % at N = 12 (55 %) | met (93 %) |
| W7 | K1 and K3 hold on all (65 %); K2 fails at N = 12 (50 %) | **failed** (K3); met |
| W8 | every coupled case has U = B + 1, a_e = n − 1 (70 %); < 100 saturated at N = 8 (50 %) | met at N = 8, 10 and the first sample, **failed** on W7; met (3) |
| W9 | band over saturated minor: saving at N = 8 (60 %), N = 10 (50 %) | **failed**; not run |
| W10 | Ψ_mix ≤ 25 on some PEEL failure (50 %); > 25 on some (60 %) | **failed**; met |

## 8. Process notes and limits
- **Deviations:**
  - The N = 11 sample was taken as the 6 unsettled tables in full, plus every k-th of the first 1,100 models of the other 16 (said in NOTE 3 before it ran).
  - Many N = 12 tables have fewer chirotopes than the cap: 713 and 828 analysed, not 1,000 and 1,020.
  - W9 at N = 10 was dropped after it failed at N = 8.
- The cell code is archived as a notebook, not as one script per cell.
- **Not done:**
  - no proof of the induction step;
  - no realisability test of the (D-end) counterexamples;
  - N = 12 beyond the samples (at most 3 chirotopes per table in W7);
  - (SPLIT) on block-certified tables (not needed for the induction).
- The clock tool and the cell log agree to the minute.
- No pushes, no emails, no addendum edits. Nothing was run on the laptop.

## 9. Plain summary and suggested next step
**Plain summary.**
- The plan was: peel two points off one end of the path, and show the bound drops by at most n − 2. That exact statement, (D-end), is **false** at 12 points. It fails on 4 sign patterns found here. The bound we actually need (at most k²) still holds on them, with room to spare.
- A new rule was proved: four extra patterns on six neighbouring points always save 2, whatever the configuration. This makes most of the hard cases easy: at 12 points, 93 % of the hard tables need no linear program at all.
- Looking only at the two end arcs can never be enough. Some patterns have no saving visible at any end, in any order of peeling, yet the true value is far below the bound.
- One statement survived every test: at some end, the end's value plus the true value of what is left is within the bound. It is not proved.

**Suggested next step.**
1. **Cold review of this round first,** above all §4.3 (the (D-end) counterexamples) and §2.1 (the run-of-six lemma). The batch-20 register's proof route, P425's reading and the N = 14 plan all depend on them.
2. **Use the run-of-six gadgets in the N = 14 computation** (P429): put them in the level formulas' blocking clauses and in the hard-table test. At N = 12 they cut the hard set from 36,114 to 2,561 tables.
3. **Test whether the (D-end) counterexamples are realisable.** If only non-realisable chirotopes break (D-end), the statement could still hold for real paths.
4. **Proof route:** replace (D-end) by a statement that carries the minor's slack. The smallest open piece is the case U = B(n) + 1: no such chirotope is free. The saturated chirotopes are very few (2 at N = 6, 3 at N = 8); listing them at N = 10 and N = 12 is cheap and would show whether they form one family.
