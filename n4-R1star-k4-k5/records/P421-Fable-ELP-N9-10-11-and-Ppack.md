> **Header added by Opus (P422, 21:25 PT, 2026-12-12); the rest of this file is Fable's record as uploaded.**
> Independent check P422 (records/4): §5 at N = 9 and N = 10 REPRODUCES with own code (2,639 and 49,147 tables equal as sets; 0 and 793 hard tables; 28,649 hard N = 10 chirotopes; own exact LP max 15 ≤ 16; packing short on exactly the one §6 chirotope).
> Fix to §6: the counterexample's table is 15 of the 16 even pairs ((2, 8) missing) plus (1, 8) and (2, 9), not "all 16 plus (1, 8)".
> Fix to §7/§9: P420's N = 9 dumps were void only in its first run; its corrected run (records/2) is exhaustive for U ≥ 15.
> N = 11 was not rechecked by P422; P423 (records/5) re-did N = 11 by another route.
> Paths: `math-lab/p421/...` = `tree/p421/...` in this package; the referee's `lib18.py` it imports is in `tree/referee-batch18/`.

# P421 — (E_LP) holds for every chirotope on 9, 10 and 11 labels (so R1\* at k = 4, V = 11); (P_pack) is false at N = 10; what the general dual needs (2026-12-12, 20:04–21:09 PT, Fable 5.2) — UNREVIEWED

**Status: UNREVIEWED. Nothing here has been cold-reviewed.** The headline (R1\* at V = 11) is a computer-assisted result that rests on a SAT enumeration written tonight. It needs an independent re-enumeration before anything is built on it or published.

- Prereg: `math-lab/g1arch/prereg11.txt`, P421 entry at 20:04, notes 1–10, RESULT at 21:09.
- Code and logs: `math-lab/p421/` (`code/`, `out/`) and `math-lab/p421/p421_code_logs.tar.xz`, SHA256 `3b3cb77766e8603b3175651f95b65354d72592067fd70e8507779d059fe51974`.
- Every command line: `p421/out/jobs421.cmd` (cells 1–23).
- Ran in the Anthropic cloud container (2 cores), not on Bear's laptop. About 75 core-minutes in total.
- Cells, rows and exact LP certificates come from the referee's `lib18.py`, copied unchanged. Everything else is own code.
- **Post-hoc:** only tasks T0–T5 were preregistered at 20:04. PH1–PH9 were designed after seeing earlier results. Each was labelled in the prereg file before it ran, with three exceptions listed in §9.

## 0. Summary
1. **(E_LP), hence (E), holds for every uniform rank-3 chirotope on 9, 10 and 11 labels.** N = 10 is k = 4, so this gives **R1\* at V = 11**, given the reviewed chain (E) ⟹ R1\* (batches 15, 16).
2. **(P_pack) is false.** At N = 10 exactly one chirotope (up to global sign) has fewer gadgets than needed: U = 17, no gadget of type A or B at all. It is realisable. (E_LP) still holds on it (exact LP 15 ≤ 16).
3. **No gadget-level end induction survives.** (I1) fails at N = 7, (I2b) at N = 10, (I2) at N = 10.
4. **Types A and B are a complete dual only at N ≤ 8.** From N = 10 the exact LP needs chains and trees of rows linked through non-crossing sets, and sometimes fractions.
5. **Two candidates survive everything tested:** (P_gen), the 0/1 dual with chains, and (D-end), a gadget-free end induction on LP values. Both are evidence only.
6. **No general proof** of (E_LP) was found.

## 1. Definitions used here
Path on labels 0…n, N = n + 1. Arc i = {i−1, i}. Crossing table T = set of crossing pairs (i, j), j ≥ i + 2. U = |T|. B(n) = Σ_{j=3..n} ⌈(j−2)/2⌉. need = ⌈(U − B(n))/2⌉ when U > B(n).
- **ν** = maximum number of crossing-disjoint gadgets of types A and B (exact ILP; every packing rechecked as an exact Lemma-2 certificate). **ν\*** = its LP relaxation (exact rational feasible point).
- **Lemma G** (= the batch-17 grid rule, proved): if (i,j), (i+1,j), (i,j+1), (i+1,j+1) all cross and j ≥ i + 3, these four sets are a type-A gadget, for every chirotope with that table.
- **(I1)**: some end e has ν(γ) − ν(γ minus the end vertex) ≥ ⌈(a_e − ⌈(n−2)/2⌉)/2⌉, a_e = crossing pairs through the end arc. **(I2)**: the same with the two end vertices, a_e = pairs through the two end arcs, budget n − 2. **(I1b), (I2b)**: both ends. Each of (I1), (I2) would give (P_pack) by induction (the end minor has no chord, so ν is monotone).
- **(F)**: Φ_LP = U − 2ν\* for every chirotope.
- **(P_gen)**: choose Lemma-1 rows whose coefficients on crossing members equal ι (any number c = 0…4 of crossing members), each crossing pair in at most one row, every non-crossing set with total coefficient 0. Then X ≤ U − S, S = Σ (c − 2). (P_gen): the best 0/1 choice has S ≥ U − B(n). A = one row with c = 4; B = two rows with c = 3.
- **(D-end)**: if U > B(n), some end e has Φ_LP(γ) − Φ_LP(γ minus the two end vertices at e) ≤ n − 2. (D-end) for all N ⟹ (E_LP), by Lemma 3's induction.

## 2. Task 1 — where the gadgets sit (N = 8 set, kill paths, samples)
Control: ν on the 28,985 N = 8 chirotopes is 1 on 11, 2 on 28,809, 3 on 165, as the referee and P420 found.
- **Type A: 144,098 gadgets, exactly 7 local patterns** (the same 7 at N = 10). 106,878 are full 2 × 2 blocks (0 exceptions to Lemma G). The rest sit in runs of six (5- or 6-member cells) and in (4,2)/(2,4) cells with 6 members.
- **Type B: 75,888 gadgets, 60 local patterns at N = 8, 80 at N = 10** (32 new). Cell-shape pairs among (2,4), (4,2), (6), (3,3), (2,2,2). The commonest B is a full 2 × 3 block, which two A blocks already cover.
- **The 11 tight chirotopes:** on each, all gadgets share one crossing pair or one arc (11 of 11). Full listing with crossing tables: `out/n8_tight11.log`.
- **Kill paths:** ν = 2, type B only (6–7 B gadgets, no A).
- **Sign pattern:** on most tight tables ι = (−1)^{i+j} on every crossing pair; blocks and row runs keep that phase.

## 3. Task 3 — rules, with exact failures

| rule | N = 7 (808) | N = 8 (28,985) | stored paths (613) | verdict |
|---|---|---|---|---|
| (P_pack) | holds | holds | holds, tight on some k = 4, 5, 6 samples | **false at N = 10** (§5) |
| grid blocks only | holds | fails on 152 | fails on kill paths and 1 sample | false |
| type A only | holds | fails on 1 | fails on the 5 kill paths | false |
| every maximal packing suffices | — | fails on 165 | — | false |
| (I1), some end | **fails on 728** | fails on 4 | — | false |
| (I2b), both ends | holds | holds | fails on 4 samples with need > 0 | false |
| (I2), some end | holds | holds | holds on all 613 | **false at N = 10** (below) |
| (D-end), some end | holds, margin 1 | holds, margin 0 on 81 | holds on all 568 with N ≤ 12 | alive |

- **(I2) violators** (climb, seed 4212; re-decided from scratch with exact integers): real integer paths at N = 10 with U = 17, need 1, ν = 1, where both two-vertex ends have 8 crossing pairs (budget 7) and ν(γ) = ν(minor) = 1. Three near-identical chirotopes, one cluster. Coordinates: `out/I2_violators.log`. (D-end) holds on them (differences 6, 6).
- **"New pairs only" is false on paper:** on the N = 10 R-end violator (need 1), new gadgets inside the end arcs' pairs would give A ≤ 6 or Z ≤ 6 on Q, but an edge-rule pattern has A = Z = 8.
- **Climbs** (real integer paths, single-coordinate moves): no (P_pack) violation in 46,469 (N = 10) + 26,496 (N = 12) evaluations; no (D-end) violation in 18,473 (N = 10) + 34,089 (N = 9), with margin 0 reached on 1,859 accepted steps.

## 4. Task 4 — where a fractional or larger dual is needed
- **N = 7 and N = 8: U − 2ν\* equals the exact LP on every chirotope** (808 and 28,985). ν\* > ν on 241 N = 8 chirotopes (3/2, 5/2, 9/4), never needed for (E_LP).
- **(F) is false from N = 10.** U − 2ν\* > Φ_LP on 19 of the 568 stored structures with N ≤ 12 and on all five game paths (gaps 1, 1, 4/3, 2, 606/215). First case: samples408_k4#65, U = 17, ν = ν\* = 1, packing bound 15, exact LP 13.
- **What closes the gap: chains and trees.** In optimal 0/1 solutions of (P_gen) the components are A 705 times, B 208, chain (3,3,2) 24, star (3,3,3,1) 10, and a few larger ones. U − S_int equals the parity floor of the LP on 8 of the 19; the fractional version equals the LP on 565 of 568.
- **(E_LP) itself** never needed more than an integer A/B packing on any stored path. It does need more on the N = 10 counterexample (§5) and on 6 chirotopes found at N = 12.

## 5. Task 2 — exhaustive N = 9, 10, 11 by SAT (post-hoc PH4, PH8, PH9)

### 5.1 Method
- **Encoding** (`sat421.py`): one variable per triple; every 3-term Grassmann–Plücker relation; one indicator per crossing pair; χ(012) = +.
- **Validation:** 192 and 11,904 chirotopes at N = 5, 6; 404 at N = 7 with U ≥ 7; **exactly the referee's set of 28,985** at N = 8 (set equality, 6.2 s).
- **Tables instead of chirotopes.** Enumerate the crossing tables with U > B(n). A table with `need` disjoint full blocks certifies (P_pack) and (E_LP) for all its chirotopes at once (Lemma G). For every other ("hard") table, enumerate all its chirotopes and certify each by exact A/B packing, else by the exact LP certificate.
- **Certificate-guided version** (`cegar421.py`, `cegar2_421.py`): a certified table or chirotope excludes, by one clause, every chirotope that carries the same certificate. At UNSAT every chirotope with U > B(n) is certified.

### 5.2 Results

| N | B(n) | tables with U > B(n) | hard tables | hard chirotopes | by A/B packing | by exact LP | (E_LP) failures |
|---|---|---|---|---|---|---|---|
| 8 | 9 | 139 | 28 | 152 | 152 | 0 | 0 |
| 9 | 12 | 2,639 | **0** | — | — | — | **0** |
| 10 | 16 | 49,147 | 793 | 28,649 | 28,648 | **1** | **0** |
| 11 | 20 | not listed (guided run only) | 22 | 16,612 | 16,612 | 0 | **0** |
| 12 | 25 | incomplete | — | — | — | 6 so far | 0 in 22,026 solver calls |

- **Cross-checks:**
  - a second solver (Glucose) with a second cardinality encoding gives the same 2,639 and 49,147 tables as sets;
  - the guided run reproduces the hard tables exactly at N = 8, 9, 10 (28, 0, 793);
  - the chirotope-level guided run at N = 10 ends complete with 0 failures and the same single LP-tier chirotope;
  - at N = 8 the hard tables hold exactly the 152 chirotopes on which grid-only fails;
  - 209,480 chirotopes of a cancelled N = 9 list have 463 tables, all among the 2,639;
  - all 76 stored N = 10 structures with U ≥ 17 have their table in the 49,147.
- **N = 12 (k = 5)** did not finish in 900 s. Block certificates have nearly saturated (1,496); gadget certificates still grow linearly (20,524), because each fixes all 20 triples of every gadget cell.

### 5.3 What the result rests on
1. The 3-term relations define uniform rank-3 chirotopes (validated by counts and by set equality at N = 8).
2. The solvers' final "unsatisfiable" answers (two solvers agree on the tables; no proof log was kept).
3. Lemma G (batch 17, reviewed).
4. Exact integer or Fraction certificates on every hard chirotope.
5. Global sign: negating χ keeps the table and the LP value (batch-18 report §2a).

## 6. The (P_pack) counterexample (N = 10)
- χ (triples in lex order):
  `+-+-+-+-+-+-++-+-+--++-++-+--+++--++-+-+--+-+-++--+--+-++---++--+-+-+-+-+-++-+-+-++-+-+-+--+-+-+--+-+-+-+-++-+-+--+-+-+-`
- **Realisable** (all 120 triple signs rechecked exactly):
  g = (−742743, −49146, −667770), (311083, −221954, 924101), (372720, 661260, −651010), (−208003, −752500, 624883), (−338009, 790294, −511064), (545778, −684627, 483129), (−716832, 472818, −512440), (789615, −128608, 599974), (190313, 472542, −860515), (−372702, −566121, 735255).
- **Crossing table:** all 16 pairs with j − i even (the Theorem-C checkerboard) plus the single pair (1, 8). U = 17 = B(9) + 1. Invariant under path reversal.
- **No gadget of type A or B:** 0 and 0 by `lib421` and by the referee's own `pack18.gadgets` (run from its source). 35 half-rows exist, but no non-crossing set carries both signs.
- **Exact LP = 15** (certificate = exact primal point): three rows with multiplier 1, with 3, 2 and 3 crossing members, chained through two non-crossing sets. Eight crossing pairs, sum ≤ 6.
- (P_gen) and (D-end) hold on it.
- It is the only failure among all chirotopes on 10 labels. (P_pack) holds for every chirotope on 7, 8, 9 and 11 labels, and fails again at N = 12 (6 chirotopes with U = 26 and no A/B gadget so far; exact LP 22 or 24).

## 7. Register
**Proved here (computer-assisted, exact; UNREVIEWED).**
- (E_LP) and (E) for every chirotope on 9, 10 and 11 labels; hence R1\* at k = 4 (V = 11).
- (P_pack) for every chirotope on 9 and 11 labels; (P_gen) for every chirotope on ≤ 11 labels.
- (P_pack) false at N = 10 on a realisable chirotope.
- (I1) false at N = 7; (I2b) and (I2) false at N = 10 on real paths; (F) false at N = 10.
- (D-end) for every chirotope with U > B(n) at N = 7 and N = 8.
- Fractional A/B packing equals the exact LP on every chirotope at N = 7 and N = 8.

**Evidence only.** (D-end) and (P_gen) beyond those sizes; (E_LP) at N ≥ 12; all climbs.

**Refuted this round.** (P_pack), (I1), (I1b), (I2), (I2b), (F), grid-only, A-only, "every maximal packing".

**Not done.** Any general proof. N = 12. The (I2) and (D-end) statistics on the full N = 9 set (P420's N = 9 dumps were void; my chirotope-level N = 9 list is partial).

## 8. Predictions

| | prediction | outcome |
|---|---|---|
| T0 | control reproduced (93 %) | met |
| D1 | Lemma G, 0 exceptions (97 %) | met |
| D2, D3 | non-grid A gadgets exist; grid blocks are the majority (70 %, 60 %) | met |
| D4 | tight chirotopes: all gadgets share a pair or an arc (55 %) | met, 11 of 11 |
| (G) | fails; holds on ≥ 90 % of N = 8 (95 %, 60 %) | met |
| (A) | fails on kill paths (90 %); holds on all of N = 8 (40 %) | met; **failed** (1 chirotope) |
| (M) | fails at N = 8 (80 %) | met |
| (I1b) | fails at N = 8 (70 %) | met |
| (I1) | holds on N = 8 (50 %) | **failed** |
| (I2) | holds on N = 8 (45 %) | met; later refuted at N = 10 |
| T3 | ν ≥ need on all stored (85 %); ν\* = ν on ≥ 95 % of N = 8 (60 %) | met; met (99.2 %) |
| T3 | (P_pack) holds on P420's N = 9 set (60 %) | met for all of N = 9, by my own enumeration |
| T4 | no (P_pack) violation in the climbs (65 %) | met |
| T5 | general proof 3 %; (I1) proved 3 %; (E_LP) at k = 4 5 %; structured family 35 % | **(E_LP) at k = 4 done**; the others not |
| PH1 | (F) fails on the samples or games (65 %) | met |
| PH2 | (I2) holds on all of N = 9 with U ≥ 13 (50 %) | not tested (no full N = 9 chirotope list) |
| PH3 | an (I2) failure is found (50 %); a (P_pack) failure is found (15 %) | met; not in the climbs |
| PH4 | controls exact (85 %); N = 10 feasible here (30 %); no (E_LP) failure (90 %); no (P_pack) failure (75 %, then 70 %) | met; met; met; **failed** |
| PH5 | U − S_int = parity floor of LP on ≥ 90 % of the gap set (60 %); fractional = LP on all 568 (40 %); new components appear (90 %) | **failed** (8 of 19); **failed** (565); met |
| PH6 | (D-end) holds on N = 7, 8 (75 %); on stored N ≤ 12 (60 %); both-ends fails somewhere (85 %) | all met |
| PH7 | a (D-end) violation is found (45 %) | not met (none found) |
| PH8 | controls exact (90 %); N = 11 completes (60 %); N = 12 completes (25 %) | met; met; not met |
| PH9 | controls exact (85 %); N = 12 completes in 900 s (35 %); no (E_LP) failure at N = 12 in what is covered (90 %) | met; not met; met |

## 9. Process notes
- **Slip before any run:** a `pip download` probe wrote two wheel files into `math-lab/`; moved at once to `math-lab/_to_delete/p421_stray_wheels/`.
- **Runs without a prior label** (all disclosed in the prereg notes):
  1. the N = 7 set (808 chirotopes) was added as the induction base;
  2. the switch from chirotope-level to table-level enumeration (cell 16) ran before NOTE 6;
  3. the second-solver cross-check and the examination of the counterexample (cells 19, 20) ran before NOTE 7.
- **Cancelled by me:** the chirotope-level N = 9 enumeration (622 s, > 200,000 models, partial list kept); the table-level N = 12 run (227 s); the second cancel closed the shared kernel, with all results already on disk.
- **Crashes before any result**, each fixed and rerun: a pickling error, two missing names in tabulation cells, an empty LP on a stored structure with no positive 4-set.
- `sat421.py` gained a `card` parameter (default unchanged) while cell 18 was running on the earlier import.
- The N = 9 prediction of "about 38,000 chirotopes" came from P420's void dumps; the true number with U ≥ 13 is above 209,480.
- No pushes, no emails, no addendum edits.

## 10. Plain summary and suggested next step
**Plain summary.**
- The bound we need (the LP form of the edge rule gives at most k²) is now checked on every possible sign configuration with 9, 10 and 11 points. Ten points is the case k = 4, so R1\* would hold at V = 11, the first new size since V = 9. This took minutes, because a SAT solver lists the few thousand crossing tables instead of the millions of configurations.
- The referee's packing idea (P_pack) is not the general answer. One real 10-point path has no gadget at all, yet the LP still gives the bound, through three rows chained together.
- Every "peel two end vertices and count new gadgets" rule is false. The version that compares LP values at an end, (D-end), has no failure yet, but it has no slack either.

**Suggested next step.**
1. **Cold review of §5 before anything else.** The V = 11 claim rests on unreviewed code. The referee should write an own encoding or enumerator, reproduce the 2,639 and 49,147 tables and the 28,649 hard chirotopes at N = 10, keep a proof log for the final "unsatisfiable", and recheck the counterexample of §6.
2. **Finish N = 12 (k = 5, V = 13).** Make the gadget clause depend only on what the gadget uses (for type A in an H-cell: the cell's crossing set and four ι signs, by the batch-17 forced-order result) and run on the laptop's cores after 23:55. Time a 10-minute probe first.
3. **For a general proof, aim at (D-end) or (P_gen), not (P_pack).** First kill-test both with LP-scored chirotope walks at N = 10–12, and list the chain shapes on the hard N = 10 chirotopes.
