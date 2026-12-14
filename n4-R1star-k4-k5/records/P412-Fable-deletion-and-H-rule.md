# P412 — (E): single-vertex deletion fails, two-vertex deletion survives, and the edge rule on crossing pairs alone (Φ_H) already stays at or below k² on every path tested, including the k = 8–11 game paths (2026-12-12, 14:28–15:19 PT, Fable 5.2) — UNREVIEWED

**Spot check P415 (Opus, 15:22–15:24, own code; records/3):**
- **§4.1 reproduced exactly.** Φ_H on the nine game paths is 27, 35, 48, 60, 62, 73, 83, 98, 96, and Theorem C k = 3–7 gives k². On all 600 P407 + P408 paths, Φ_H > k² on none and = k² on 75 (all P407).
- **§4.3 reproduced exactly with this record's definition of a grid cell (two separate runs of three):** 17, 18, 17, and the game list 27 … 98.
- Side finding: if the 2 × 2 blocks inside a run of six are added, #86 and #111 drop to ≤ 16; only #67 (17) still fails.
- Not checked: §2 (the (V1) witnesses, (L-del)) and §3 ((V2)).

**Status: UNREVIEWED.** No general statement is proved. Target (E) is still open, including at k = 4.
- Prereg: `math-lab/g1arch/prereg11.txt`, P412 at 14:28; notes 1–6 (14:37, 14:43, 14:46, 14:54, 15:04, 15:19); RESULT at 15:19 with one correction line.
- Code and logs: `math-lab/p412/` (archive `p412_code_logs.tar.xz`, SHA256 `d1208d81…3580`). Every command line is in `p412/out/jobs412.cmd` and at the head of each log.
- Everything from note 2 onward is **post-hoc** (designed after seeing earlier results) and is marked so below.
- All MILP values are floating-point solver output. Every violation quoted as "verified" was re-checked with integers by separate code.

## 0. Summary
1. **Fails.** The natural induction step "some vertex can be deleted at cost ≤ c_n" is false for edge-rule patterns and for oriented-matroid liftings. Exact witnesses at N = 9 and at N = 10 (§2).
2. **Survives.** The two-vertex version (V2) held on 1,316 paths and in ten adversarial climbs. It is tight on Theorem C at every adjacent pair (§3).
3. **New sharper target (E_H), post-hoc.** Keep only the crossing pairs as variables, and only the cells that hold at least four of them. This relaxation Φ_H ≥ Φ_edge still stays ≤ k² on all 606 sample paths and in 171,433 climb steps. On the nine game paths it is solved exactly in 0.1 s each and sits 9 to 27 below k² (§4).
4. **Which circuits matter.** The positive 4-sets that contain a path arc give the full edge bound on all 63 paths tried (Φ_dom = Φ_edge). Grid cells alone do not suffice; exact counterexamples in §4.3.

## 1. Definitions
A path has N vertices g₀…g_n and n = N − 1 arcs, for any N ≥ 5. c_n = ⌈(n−2)/2⌉ and B(n) = Σ_{j=3..n} c_j, so B(2k+1) = k².
- η is an edge-rule pattern on the positive 4-sets, and X(γ, η) = Σ over crossing pairs of ι η.
- γ∖l is the path with g_l deleted: arcs l and l+1 are replaced by the chord g_{l−1}g_{l+1}. η restricted to the 4-sets avoiding l still obeys the edge rule, because the cells of γ∖l are the cells of γ that avoid l.
- **D_l(η) = X(γ, η) − X(γ∖l, η)**. For l = 0 or n this is row 1 or column n.
- D2_l(η) is the same with g_l and g_{l+1} deleted, l = 0…n−1.

Statements tested:
- **(V1)** min_l D_l(η) ≤ c_n for every edge-rule η. It would give Φ_edge ≤ B(n) by induction on n.
- **(V2)** min_l D2_l(η) ≤ n − 2. It would give (E) by induction N → N − 2 from N = 4.
- **(AV2)** Σ_l D2_l(η) ≤ n(n−2), and the weaker **(AV2w)** Σ_l D2_l(η) ≤ n(n−1) − 1, which still implies (V2).
- **Φ_H**: variables η on crossing pairs only. For every 6-set holding ≥ 4 crossing 4-sets, those pairs, in the cyclic order of the cell, change sign at most twice. **Φ_dom**: the same with the positive 4-sets that contain a domino {i−1, i}.
- **(E_H)**: Φ_H ≤ k² for every generic planar path.

## 2. What is proved, and what fails

### 2.1 Proved (small)
**Lemma (L-del).** Fix an interior vertex l and an arc j with j ≤ l − 2 or j ≥ l + 3. Of the three pairs (j, l), (j, l+1), (j, chord), either none, one or two cross. If two cross, their contribution t_j = ι_{j,l}η_{j,l} + ι_{j,l+1}η_{j,l+1} − ι_{j,ch}η_{j,ch} is 0 when the two η agree and ±2 when they differ.
- *Count.* The five vectors g_{j−1}, g_j, g_{l−1}, g_l, g_{l+1} have a 2-dimensional dependence space. Its non-negative part is {0} or a pointed planar cone with two extreme rays, each a positive 4-subset. So the 5-set has 0 or 2 positive 4-subsets, and at most two of them are the three pairs.
- *Signs.* −arc j is a geodesic segment that meets the boundary of the geodesic triangle g_{l−1}g_l g_{l+1} in at most two points, once inward and once outward. With the boundary oriented as arc l + arc (l+1) − chord, this gives ι_{j,l} = −ι_{j,l+1} and ι_{j,ch} = ι_{j,l} or ι_{j,l+1}. The sign part is this in/out argument plus an exact check; it is not written out from the determinant definition.
- *Check:* 0 violations in 34,640 cases on 1,316 paths (`del412_*.log`).
- So D_l = 2 × (number of signed sign-changes of η across the triangle) + terms of size ≤ 1 from the path's two ends and the two neighbouring arcs. For real heights the first part is twice the intersection number of −γ with the lifted triangle.

**Chain.** Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H. A cyclic subsequence of a cycle with ≤ 2 sign changes has ≤ 2 changes. So (E_H) ⟹ (E) ⟹ R1\*.

**Grid rule (from the reviewed D3′, D4).** If (i,j), (i+1,j), (i,j+1), (i+1,j+1) all cross, the complements of their 4-sets in T = {i−1,i,i+1,j−1,j,j+1} are the edges of a closed 4-cycle on the labels i+1, j+1, i−1, j−1. So these four are the whole cell cycle. ι alternates around it, hence **m = ιη is not constant on a full 2 × 2 block**.

### 2.2 (V1) is false — exact witnesses
| | N = 9 (climb seed 4122) | N = 10 (climb from P408 k4 #32, seed 4142) |
|---|---|---|
| file, entry | `del412_climb_N9_s4122.json` [11] | `del412_climbfromD2_p408_s4142.json` [last] |
| U, X(η) | 10, 10 (η = ι on every pair) | 16, 14 (one mismatch, pair (3,7)) |
| budget c_n | 3 | 4 |
| D_l, l = 0…n | 4, 4, 5, 6, 6, 4, 4, 6, 4 | 6, 7, 5, 6, 6, 6, 6, 5, 7, 5 |
| edge rule | OK on all 70 cells | OK on all 170 cells |
| solver-free check | `verify412_N9a.log` | `verify412_N10a.log` |
| over OM liftings (5-set rule) | restored: max-min = 2 | **still violated: max-min = 5**, optimal, witness passes all 252 tables |
| real heights | witness not a height pattern; best found 2 | neither witness is a height pattern; best found 3 |

- Coordinates (exact binary floats) and the full η are in the verify logs.
- Both paths have X ≤ B(n) (10 ≤ 12 and 14 ≤ 16). (V1) fails because every minor is far below its own bound, not because (E) fails.
- **For real heights (V1) is not refuted.** The evidence is thin: LP infeasibility of the witnesses (float) and 3,000 height restarts per path.
- End-only peeling fails much more often, as in P409: max_η min(D_0, D_n) > c_n on 23 of 280 k = 4 paths. Control: P408 k4 #7 gives 5 > 4, while its min over all l is 3.

### 2.3 (AV2) is false
max_η Σ_l D2_l exceeds n(n−2) on Theorem C at k = 5 (103 > 99, with a non-constant η of X = 21) and on 25 k = 4 sample paths (excess up to 5).
- At k = 6 and 7 the MILP stopped at its time limit with feasible values 151 > 143 and 199 > 195.
- (AV2w) held on all 1,330 paths solved (largest value 3 below the threshold at k = 4). It is **not established on Theorem C at k = 6, 7**, where only those lower bounds exist (thresholds 155 and 209). Do not build on it.

## 3. What survives: (V2)
| set | paths | max D2 − (n−2) | = 0 on |
|---|---|---|---|
| Theorem C k = 2–5 and prefixes | 20 | 0 | 20 |
| P408 k = 4 | 100 | −1 | 0 |
| P407 k = 4 | 180 | 0 | 41 |
| P409 search N = 9 | 16 | −1 | 0 |
| random, N = 6…10 | 1,000 | −1 | 0 |
| climbs on D2 (post-hoc), N = 8, 9, 10, ten segments of 150 s | — | 0 | — |

- On Theorem C every adjacent-pair deletion costs exactly n − 2 (at k = 4: D2 = 7 at all nine positions), for the constant pattern and for the max-min pattern.
- Over OM liftings: D2om ≤ n − 2 on the six paths run, with equality on Theorem C prefixes 8 and 10.
- The climbs are light at N = 10 (about 3,400 steps in total). (V2) is a candidate lemma, not an established one.

## 4. Post-hoc: the edge rule on crossing pairs only

### 4.1 Φ_H ≤ k² on everything
| paths | k | U | Φ_H | k² | Φ_edge (P410) |
|---|---|---|---|---|---|
| K6 | 6 | 37 | **27** | 36 | 25 |
| P404 game-2 | 7 | 53 | **35** | 49 | 33 |
| game-2 | 8 | 68 | **48** | 64 | ≤ 44 (dual bound) |
| game-3 | 9 | 86 | **60** | 81 | ≤ 56 (dual bound) |
| K9c0 | 9 | 86 | **62** | 81 | — |
| s911 | 10 | 103 | **73** | 100 | ≤ 71 (dual bound) |
| s912 | 10 | 107 | **83** | 100 | — |
| s913 | 11 | 128 | **98** | 121 | — |
| s914 | 11 | 126 | **96** | 121 | — |

- Each is solved to optimality in about 0.1 s: 13 to 32 cells and U binary variables. The full edge-rule MILP did not finish in an hour at k ≥ 8.
- Sample sets (606 paths): P407 k = 4, 5 (360), P408 k = 4, 5, 6 (240), Theorem C k = 3–8 (6). **Φ_H > k² on none.** Φ_H = k² on Theorem C and on 75 P407 paths (41 at k = 4, 34 at k = 5). The RESULT entry in the prereg file says 709; 606 is the right count (correction appended there).
- **Solver-free check:** an independent branch and bound (`exactH412.py`, integers only) equals the MILP on 380 of 380 paths (P408 k4, P407 k4, P408 k5).
- **Gap to the exact Φ_true** on those 380: 0 on 270, 2 on 87, 4 on 20, 6 on 3.
- **Climbs on Φ_H − k²:** 171,433 steps at k = 3, 4, 5, 6 from random and sample starts. Maximum 0. Equality with U > k² does occur (k = 4, U = 18, `famH412_climbfrom_p408k4_s4161.json`), unlike for Φ_edge in P413.

### 4.2 The cells involved
A 6-set can hold ≥ 4 crossing pairs only in three shapes. The cyclic order of the pairs was the same in every instance of the first two shapes (2,415 cells logged):
- **Grid (two runs of three):** the 2 × 2 block of §2.1. Rule: m not constant.
- **Run of four plus a domino** {a,…,a+3} ∪ {d−1, d}: the pairs (a+1,a+3), (a+1,d), (a+2,d), (a+3,d) in this cyclic order (and the mirror image). Rule: η not alternating around the four. Both relative signs of ι(a+1,a+3) against ι(a+1,d) occur, so the rule in terms of m depends on ι.
- **Run of six:** the k = 2 hexagon cell with four or five crossing pairs; the order depends on which pairs cross (ten orders seen).

So Φ_H is a function of the crossing table (H, ι) and these local orders. It does not see the non-crossing positive circuits at all.

### 4.3 Sharpness — where smaller families fail (exact, branch and bound)
- **Grid cells only:** Φ_G = 17, 18, 17 > 16 on P408 k4 #67, #86 and P407 k4 #111 (Φ_true = 13, 12, 13; Φ_H = 15, 12, 13). A k = 3 climb reached Φ_G = 10 > 9 (MILP only).
- **Grid plus run-of-four cells:** P408 k4 #67 still gives 17 (MILP).
- Grid cells alone do settle all nine game paths (27, 35, 48, 60, 64, 73, 85, 100, 98).
- Not checked: whether the integer grid program was already computed in the Addendum 30–31 work. The game value Φ_P = 37 on K6 is a different, weaker bound.

### 4.4 Φ_dom
Φ_dom = Φ_edge on all 61 P408 k = 4 paths with U > k², on K6 (25) and on the k = 7 game path (33). Not run at k ≥ 8.

## 5. Predictions
| | prediction | outcome |
|---|---|---|
| 1 | (L-del) holds (97 %) | met |
| 2 | controls (90 %) | met |
| 3 | (V1) on A1–A3 (35 %); climb finds nothing (25 %) | first met, second failed |
| 4 | (V2) on A1–A3 (30 %) | met |
| 5 | Φ_H > k² on K6 or k = 7 (70 %); Φ_dom ≤ k² (50 %); Φ_dom = Φ_edge on half (30 %) | failed; met; met |
| PH3 | (AV2) (30 %), (AV2w) (45 %) | failed; held where solved |
| PH4 | 5-set rule restores (V1) on both violators (55 %) | failed (one of two) |
| PH5 | Φ_H ≤ k² on sets (60 %); climbs find nothing (45 %); order fixed by type (70 %) | met; met; met for two shapes |

## 6. Caveats
- (E_H) and (V2) were found by looking at the data. They need a preregistered test and a cold review before anything is built on them.
- Samples and climbs are not an enumeration. At k = 3, (E) is a theorem but (E_H) is not: it rests on about 60,000 climb steps.
- Not done: Φ_dom at k ≥ 8; (V1) and (V2) for real heights beyond two paths; OM runs at k ≥ 5; the preregistered D1 climbs at N = 8, 10 beyond one segment (replaced, note 2).
- Process slips, all logged: detached jobs died with the shell call, so everything ran in foreground batches of ≤ 170 s; one batch was cut at 120 s and rerun; the Part B game-path file names were wrong at first (nothing ran); with `CLIMB_OBJ=D2` the last climb log line labels its tuple in the wrong order; one time stamp was typed before reading the clock (note 6).

## 7. Suggested next step
1. **Make (E_H) the target and attack it at k = 4 as a finite problem.** Φ_H depends only on the crossing table (H, ι) and the three cell shapes. Enumerate the realisable tables on 10 vertices, or find enough necessary conditions on (H, ι) that the joint maximum over (H, ι, m) is ≤ 16. A first probe is one MILP over tables with the grid alternation, the hexagon constraints on every run of six, and the k = 3 list on every window of eight.
2. **Before that, a preregistered kill test of (E_H):** exact Φ_H on every stored exact path and on long climbs at k = 3 and 4; at k = 3 an enumeration over 8-vector configurations would settle it.
3. **(V2)** as the inductive form: longer climbs at N = 10 and 12, then the same test over real heights.
4. Send §2 (the two (V1) witnesses, (L-del)) and §4 to the batch-16 or batch-17 cold review.

No pushes, no emails.
