# Batch 17 — referee report (P412, P414, P415, literature claims; topological degree, n = 4, constant 1/8)

Referee: Claude (Opus 5.5), cold session, 2026-12-12. Package `batch17-review-2026-12-12-pkg.zip`,
SHA256 `b8d2092912ac6b9e99131cd6e906e13671703d539698f2ed4e963ef483ab563e` (computed here; MANIFEST.sha256: all 711 files OK).
Own code and logs: `referee-batch17-2026-12-12.zip` (`code/`, `logs/`, `run_all.sh`; numpy + scipy ≥ 1.9 + gcc; every script takes the
package's `run/` folder as its first argument and reads only data from it). All runs: cloud Linux container, python 3.13, numpy 2.5.3,
scipy 1.18.1, 2 cores.

**Own tools (written for this review; no package code is imported anywhere).**
- `core17.py`: everything combinatorial is computed from the chirotope χ(a,b,c) = sign det(g_a, g_b, g_c) (exact Fractions), so the
  same code serves real paths and abstract chirotopes (item 9). Positive 4-sets, σ, ι = −σ, crossing pairs of a path and of any minor,
  cell cycles (graph "share 3 labels"). The cell order was checked against an independent **geometric** order (extreme rays of the
  3-dimensional cone of nonnegative dependences, sorted by angle around an interior ray): 0 of 1,374 cycles differ.
- `phiH.c`: exact Φ_H (or any "≤ 2 sign changes on given cyclic lists" program) by iterative deepening on the number of flips
  m = ιη = −1, branching on a violated cell, with a disjoint-cell lower bound. Integers only, no floating point. Controls: brute force
  over all 2^U patterns on 400 real paths and 300 synthetic instances, 0 mismatches (`test_core17.log`).
- `milp17.py`: own MILP for edge-type rules with a different encoding from the package (≤ 1 descent 1→0, continuous descent
  variables). Every optimum is rechecked with integers.
- `realise17.py`: exact realisability of a sign pattern by heights. Feasible: an LP point rounded to rationals, every sign rechecked in
  Fractions. Infeasible: a Gordan certificate (y ≥ 0, y ≠ 0, Σ y_S η_S α_S = 0), whose rational null vector is verified exactly. Exact
  Φ_true by iterative deepening on top of it (controls: P408 k4 #0, #7, #13, #32, #67 all equal the stored values).
- `om17.py`: own 5-set tables (exact kernel basis, coordinates c_x of the five circuit vectors, sector probing u = ±perp(c_x) ± δc_x
  with an exact δ), and an own Φ_OM MILP with one selection variable per allowed pattern of each 5-set (P414 used no-good rows).

---

## 0. Headline

- **Nothing in the batch is refuted. The three items that matter most hold, and two of them are now proved, not just checked.**
  - **CLAIMS 1e (the chain Φ_edge ≤ Φ_dom ≤ Φ_H, hence (E_H) ⟹ (E) ⟹ R1\*): PROVED** (§1.1; a two-line argument, correct as stated).
    Cells with ≤ 3 crossing pairs indeed impose nothing.
  - **CLAIMS 1a (L-del): PROVED from the determinant definition** (§2; a short Cramer-vector argument, plus an exhaustive check over
    all 384 uniform chirotopes on 5 labels). The record's "D_l = 2 × (…) + end terms" sentence is not right as written (E3), but
    nothing uses it.
  - **CLAIMS 1c (V2): survives everything.** My own 60-CPU-minute hunt at N = 8, 9, 10 found no violation; (V2) is **proved at
    N ≤ 6** by an exhaustive check over all 23,808 uniform chirotopes on 6 labels. Still evidence only for N ≥ 7.
- **New, and useful for the proof attempt:**
  - **The cyclic order of the crossing pairs in a cell is forced by the crossing set alone** (exhaustive enumeration of every possible
    cell, §1.3). Only three shapes hold ≥ 4 crossing pairs; the run of six admits exactly 10 crossing sets of size ≥ 4. So **Φ_H is a
    function of the crossing table (H, ι) alone**, and (E_H) is a purely combinatorial statement about crossing tables.
  - On the U > k² equality path (s4161 [6], U = 18): **Φ_H = 16 = k², but Φ_edge = 12 and Φ_true = 12 exactly** (§1.4). Φ_H can sit
    4 above Φ_edge at k = 4. (E_H) is much stronger than (E) and has no slack there.
  - **A stronger Φ_OM formulation reaches k = 5 in seconds** (P414 found no feasible point in 300 s). Theorem C k = 5 gives 25, and on
    the first 10 P408 k = 5 paths with U > k², Φ_OM ≤ 20 < 25 on all of them, solved to optimality (§5.4). That is new evidence for (E′)
    at k = 5.
- **Errors: E1–E8**, all of wording, scope or process; none changes a result. The ones that matter:
  - **E1 (CLAIMS 4a, records 2 and 4): "real heights give exactly the realisable liftings" is wrong as worded.** Heights on the fixed
    vectors give the liftings that BSY call *acyclic* (Remark 1.2: regular tilings of this zonotope). At N = 6 every OM lifting is a
    realisable oriented matroid, yet only 140 of 144–160 are height patterns (exact, §5.3). So "abstract (non-realisable) liftings beat
    every height assignment" should read "liftings not induced by heights on this configuration".
  - **E2 (CLAIMS 1h, record 1 §4.3): the sharpness claim depends on a narrower grid definition than the grid rule of CLAIMS 1f.** Under
    the rule as stated (every full 2 × 2 block, including j = i + 3), Φ_G = 17, 12, 13: only P408 k4 #67 exceeds 16.
  - **E5/E6 (process): some post-hoc runs were not labelled before they ran** (Φ_G sharpness, exactH412, realom412), and two labelled
    ones started seconds before their note's clock stamp.
- **Safe targets?** (E_H) and (V2) are both unrefuted and are reasonable targets, but each is **evidence only beyond small cases**, and
  (E_H) is the riskier of the two (§10). My chirotope-level kill test (item 9: 1.55 million chirotopes at k = 3, 4, realisable or not)
  found no Φ_H > k².

---

## 1. CLAIMS 1e–1h — Φ_H (OWN; most important)

### 1.1 CLAIMS 1e — the chain and the implication (E_H) ⟹ (E) ⟹ R1\*: **CONFIRMED (proved)**

**Proof.** Let η be any edge-rule pattern (signs on all positive 4-sets; ≤ 2 sign changes around every cell cycle).
- Around one cycle, the number of sign changes equals the number of maximal runs of equal signs (when there are ≥ 2 runs). Deleting
  entries cannot create runs. So the crossing pairs of a cell, read in the cell's cyclic order, change sign at most twice.
- Hence η restricted to the crossing pairs is feasible for Φ_H, with the same objective Σ ι η. So Φ_edge ≤ Φ_H. The same argument with
  the domino-containing positive sets gives Φ_edge ≤ Φ_dom ≤ Φ_H.
- With Φ_true ≤ Φ_edge (batch 16, reviewed): Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H. So (E_H) ⟹ (E) ⟹ R1\*. ∎

**Cells with ≤ 3 crossing pairs impose nothing: correct.** A cyclic sequence has an even number of changes, at most its length, so a
cyclic sequence of length ≤ 3 has 0 or 2. The relaxation is therefore exactly "all cells with ≥ 4 crossing pairs".

Also checked: a 6-set holds ≥ 4 crossing pairs only if it is the union of two crossing 4-sets with disjoint complements (four 2-subsets
of a 6-set that pairwise meet form a star or a triangle; a star puts all four 4-sets into one 5-set, which has ≤ 2 positive 4-subsets).
This is the candidate rule my code uses; scanning every 6-set instead gave the same cells on 60 random paths.

### 1.2 CLAIMS 1g — exact Φ_H recomputed (own cells, own exact branch and bound, own MILP): **CONFIRMED**

| path | k | U | cells | **Φ_H exact** | own MILP | claimed | k² | B&B nodes |
|---|---|---|---|---|---|---|---|---|
| K6 | 6 | 37 | 13 | **27** | 27 | 27 | 36 | 18 |
| game-2 | 7 | 53 | 22 | **35** | 35 | 35 | 49 | 136 |
| game-2 | 8 | 68 | 24 | **48** | 48 | 48 | 64 | 34 |
| game-3 | 9 | 86 | 32 | **60** | 60 | 60 | 81 | 46 |
| K9c0 | 9 | 86 | 26 | **62** | 62 | 62 | 81 | 320 |
| s911 | 10 | 103 | 31 | **73** | 73 | 73 | 100 | 167 |
| s912 | 10 | 107 | 29 | **83** | 83 | 83 | 100 | 355 |
| s913 | 11 | 128 | 29 | **98** | 98 | 98 | 121 | 52 |
| s914 | 11 | 126 | 32 | **96** | 96 | 96 | 121 | 267 |

- **Theorem C** (own construction from the trigonometric cyclic polytope), k = 3–8: Φ_H = 9, 16, 25, 36, 49, 64 = k², exact and MILP.
- **All 600 sample paths** (P407 k = 4, 5: 360; P408 k = 4, 5, 6: 240), exact B&B on every one:
  - Φ_H > k² on **none**; Φ_H = k² on **75** (41 P407 k4 + 34 P407 k5), none with U > k²;
  - own exact value equals P412's stored value on 600/600, and equals my own MILP on 600/600;
  - Φ_H − Φ_true (stored exact Φ_true): P407 k4 {0: 173, 2: 7}; k5 {0: 155, 2: 24, 4: 1}; P408 k4 {0: 56, 2: 40, 4: 4};
    k5 {0: 41, 2: 40, 4: 16, 6: 3}; k6 {0: 7, 2: 14, 4: 14, 6: 5}. Always Φ_true ≤ Φ_H (a consistency check of the chain).
- The required paths P408 k4 #67, #86 and P407 k4 #111: Φ_H = 15, 12, 13 (Φ_true 13, 12, 13), as in record 1 §4.3.
- What this does **not** cover: the 171,433 climb steps (not rerun; time-limited and seeded). My own adversarial searches are §9.

### 1.3 CLAIMS 1f — grid rule, cell shapes and cyclic orders: **CONFIRMED, and strengthened (orders are forced)**

**Grid rule (proved).** If (i,j), (i+1,j), (i,j+1), (i+1,j+1) all cross (this needs j ≥ i + 3), their complements in
T = {i−1,i,i+1,j−1,j,j+1} are {i+1,j+1}, {i−1,j+1}, {i+1,j−1}, {i−1,j−1}: a closed 4-cycle on the labels i+1, j+1, i−1, j−1. The cell
graph of T is one 2-regular cycle (batch 16), so no further positive 4-subset fits: these four are the whole cell. Adjacent ones share 3
labels, and by the position rule of §2 (σ_S σ_S' = (−1)^{pos_S(x)+pos_S'(x')}) ι alternates around the 4-cycle. With η = ι m, η changes
at an edge iff m does not, so #changes(η) = 4 − #changes(m), and "η ≤ 2 changes" ⟺ "m not constant". ∎ This holds for every j ≥ i + 3,
including j = i + 3, where T is a run of six.

**Shapes and orders — exhaustive** (`item1c_orders.py` → `item1c_orders.log`). For every run-length shape of a 6-set and every set C of
≥ 4 of its domino 4-sets declared "crossing", I enumerated **every** candidate cell: every simple cycle of length 3–6 on the six labels,
read as complement edges, admissible iff the domino 4-sets on it are exactly C (a positive domino 4-set is a crossing pair; a
non-crossing domino 4-set is not positive). Result:
- Only the shapes (3,3), (4,2), (2,4) and (6) contain ≥ 4 domino 4-sets (4, 4, 4 and 6 of them). So the three shapes of record 1 §4.2
  are all of them.
- (3,3): one admissible cycle, the 4-cycle above.
- (4,2) and its mirror: two admissible cycles, **one cyclic order**: (a+1,a+3), (a+1,d), (a+2,d), (a+3,d), as stated in the record.
- (6): exactly **10** crossing sets of size ≥ 4 are possible (9 of size 4, one of size 5; size 6 is impossible). Each has 1 or 2
  admissible cycles and **exactly one cyclic order** of C.
- So the cyclic order of the crossing pairs is determined by the crossing set, in every case. **Φ_H depends only on (H, ι).** On the
  sample and game paths, every observed order agrees with the forced one (13 crossing sets seen, including all 10 hexagon sets; checked
  programmatically).

(The run-of-four rule in terms of m depends on ι(a+1,a+3) relative to the others, which the position rule does not fix: (a+1,a+3) shares
only 2 labels with the other three. Consistent with "both relative signs occur".)

### 1.4 CLAIMS 1g — the equality case with U > k²: **CONFIRMED, with a caution**

`famH412_climbfrom_p408k4_s4161.json` entry 6 (stored score [0, 18]): own U = 18, **Φ_H = 16 = k²** (exact and MILP).
The other six entries give 8, 9, 10, 13, 15, 15, matching their stored scores. On the equality path itself (`item1d_eq.log`):
- **own Φ_edge = 12** (MILP, dual bound 12.0);
- **exact Φ_true = 12**: all 1 + 18 + 153 patterns with ≤ 2 flips are excluded by exactly verified Gordan certificates, and a rational
  h realising a 3-flip pattern is rechecked sign by sign.

So on this path Φ_H − Φ_edge = 4: Φ_edge keeps a slack of 4 below k² while the H-only relaxation reaches k². (E_H) can be tight on paths
where (E) is far from tight. (I computed Φ_edge only on the paths named in this report, so I do not claim 4 is the largest such gap.)

### 1.5 CLAIMS 1h — sharpness: **CONFIRMED WITH FIXES (E2)**

| | P408 k4 #67 | #86 | P407 k4 #111 |
|---|---|---|---|
| Φ_G, P412's definition (two *separate* runs of three, j ≥ i + 4) | 17 | 18 | 17 |
| Φ_G, every full 2 × 2 block (the rule of CLAIMS 1f, j ≥ i + 3) | **17** | **12** | **13** |
| Φ_H | 15 | 12 | 13 |

Both columns reproduce P412/P415 exactly (exact B&B). The sharpness statement "grid cells alone fail on #67, #86, #111" is true only for
the narrower definition. With the grid rule exactly as CLAIMS 1f states it, only #67 exceeds k² (P415's side finding, confirmed). On the
game paths: P412-definition Φ_G = 27, 35, 48, 60, 64, 73, 85, 100, 98 (as claimed); every-block Φ_G = Φ_H on all nine. Φ_dom = Φ_edge
(record 1 §4.4) was NOT CHECKED.

---

## 2. CLAIMS 1a — Lemma (L-del) (OWN, proof): **CONFIRMED; sign part PROVED here**

**Setting.** a = g_{j−1}, b = g_j (arc j), p = g_{l−1}, q = g_l, r = g_{l+1}. The three pairs are the three 4-subsets of the 5-set that
contain {a, b} (arc j before l) or {c, d} = {g_{j−1}, g_j} (arc j after l + 1).

**Counting part (correct as in the record).** The dependences of 5 generic vectors in R³ form a 2-dimensional space D. The
nonnegative part D₊ is {0} or a pointed 2-dimensional cone (if a positive circuit λ exists, λ + tμ for a kernel vector μ with μ_x ≠ 0
at its zero x is strictly positive for small t of the right sign). Its extreme rays are exactly the positive 4-subsets. So a 5-set has 0
or 2 positive 4-subsets, and at most two of the three pairs cross.

**Sign part — proof from the determinant definition.**
- For S = (w₁ < w₂ < w₃ < w₄) the Cramer vector is (det(w₂w₃w₄), −det(w₁w₃w₄), det(w₁w₂w₄), −det(w₁w₂w₃)). S is positive iff all four
  entries have one sign σ_S, and ι_S = −sign det(g_i, g_{j−1}, g_j) = −σ_S (it is the first entry).
- **Position rule.** Let S, S′ be positive and share the three labels R, with S = R ∪ {x}, S′ = R ∪ {x′}. The determinant of R (in
  increasing order) is the Cramer entry of x in S, with sign (−1)^{pos_S(x)+1}, and of x′ in S′, with sign (−1)^{pos_S′(x′)+1}. Since each
  Cramer vector has one sign, **σ_S σ_S′ = (−1)^{pos_S(x) + pos_S′(x′)}**.
- Arc j before l (labels a < b < p < q < r): (j,l) = abpq, (j,l+1) = abqr, (j,ch) = abpr.
  - abpq vs abqr: x = p at position 3, x′ = r at position 4 → ι_{j,l} = −ι_{j,l+1}.
  - abpq vs abpr: x = q at 4, x′ = r at 4 → ι_{j,ch} = ι_{j,l}.
  - abqr vs abpr: x = q at 3, x′ = p at 3 → ι_{j,ch} = ι_{j,l+1}.
- Arc j after l + 1 (labels p < q < r < c < d): (l,j) = pqcd, (l+1,j) = qrcd, (ch,j) = prcd; positions (1,2), (2,2), (1,1) give the same
  three relations.
- In the minor, ι_{j,ch} = −sign det(g_j, g_{l−1}, g_{l+1}) (before) or −sign det(g_{l+1}, g_{j−1}, g_j) (after), which is −σ of abpr,
  resp. prcd, in increasing order. So the convention matches. ∎

So whenever two of the three cross, t_j = ι(η − η′) with the matching ι, i.e. t_j ∈ {0, ±2}, and 0 iff the two η agree.

**Checks** (`item2_ldel.log`):
- Exhaustive over all 384 uniform rank-3 chirotopes on 5 labels (the 3-term Grassmann–Plücker relations), both label patterns: 0
  violations of either part.
- 420 random paths, N = 6–12 (14,280 cases), and all 600 sample paths (36,320 cases): 0 violations.
- The record's count is reproduced: its A1–A3 sets are 1,316 paths with 34,640 cases (from its own jsons; the RESULT entry's 39,960
  was correctly withdrawn).

**E3 (record 1 §2.1, last bullet).** "So D_l = 2 × (number of signed sign-changes …) + terms of size ≤ 1 from the path's two ends and the
two neighbouring arcs" is not right as written. Exactly one of the three pairs can cross for an arc j that is neither a path end nor a
neighbour of the triangle (e.g. when −g_j lies in the triangle). Then t_j = ±1. This happens in 11,916 of the 36,320 sample cases. The
sentence needs a pairing argument (consecutive arcs through a vertex inside the triangle) that is not given, and for abstract edge-rule
η there is no such pairing. Nothing in the batch depends on the sentence.

---

## 3. CLAIMS 1b — (V1) is false for edge-rule patterns (OWN): **CONFIRMED**

Own chirotope, cells, minors and D_l (`item3_v1.log`):

| | N = 9 witness (climb s4122 [11]) | N = 10 witness (climbfromD2 s4142 [last]) |
|---|---|---|
| positive 4-sets / cells | 28 / 70 (stored η keys = positive sets) | 45 / 170 |
| edge rule on every cell | max changes 2: OK | max changes 2: OK |
| U, X(η) | 10, 10 | 16, 14 (one mismatch at (3,7)) |
| D_l, l = 0…n | 4, 4, 5, 6, 6, 4, 4, 6, 4 | 6, 7, 5, 6, 6, 6, 6, 5, 7, 5 |
| min vs c_n | **4 > 3** | **5 > 4** |
| own max-min MILP D1 (edge rule) | 4 (dual bound 4.0) | 5 (dual bound 5.0) |
| D2_l (for the record) | min 5 ≤ 6 | min 6 ≤ 7 |
| own OM max-min (5-set rule) | 2 ≤ 3: **restored** | **5 > 4**: still violated |
| stored OM witness (omdel412_N10a) | — | 0 of 252 own tables violated; edge rule OK; X 14; same D_l; min 5 |
| **height-realisable?** | **No** (exact Gordan certificates) | **No** (exact Gordan certificates) |

Realisability, all exact (certificates printed in the log):
- N = 9: the whole edge-rule witness (28 sets) has a certificate with 7 weights. Even the 15 sets that enter X and the D_l have one
  (5 weights).
- N = 10: the whole witness has a certificate (7 weights); the 19 sets in X and the D_l have one (8 weights). The stored OM witness (all
  210 circuits, Cramer convention) is not a height pattern either (7 weights), nor its part in X and the D_l (8 weights).

So both witnesses are exactly non-realisable, and (V1) is refuted for edge-rule patterns (both N) and for OM liftings (N = 10), not for
real heights, exactly as claimed. The "best found 2 / 3 over heights" (3,000 restarts) was NOT CHECKED.

---

## 4. CLAIMS 1c–1d — (V2) and (AV2) (OWN)

### 4.1 D2 recomputed: **CONFIRMED** (`item4_sample.log`)
- Theorem C k = 2–5 and all prefixes N ≥ 5 (20 paths): D2 = n − 2 on every one, with **D2_l = n − 2 at every position l** (e.g. k = 5:
  all eleven equal 9).
- P408 k = 4 #0–#19: own D2 equals P412's value on 20/20 (all 4–6 against budget 7).
- 50 own random paths at each N = 8, 9, 10: max D2 − (n−2) = −2, −3, −4.

### 4.2 Own (V2) hunt: **no violation**
`code/run_hunts.sh` → `logs/hunt_*.log`. Hill climb on path coordinates: score (D2 − (n−2), −#l attaining the min, U); one vector moved
per step (Gaussian, scale 0.03/0.1/0.3); sideways moves accepted; restart after 400 non-improving steps. Each step is an own edge-rule
MILP with an integer recheck. Two parallel chains, 30 minutes each:

| N | starts | seconds | D2 evaluations | best D2 − (n−2) |
|---|---|---|---|---|
| 8 | random | 600 | 68,213 | 0 (U = 10) |
| 8 | Theorem C prefix | 300 | 42,420 | 0 |
| 9 | random | 600 | 51,251 | 0 (U = 11) |
| 9 | the (V1) witness, perturbed | 300 | 24,768 | 0 (U = 12) |
| 10 | all P407/P408 k = 4 samples | 900 | 21,190 | 0 (U = 14) |
| 10 | random | 600 | 21,703 | −1 |
| 10 | the (V1) witness, perturbed | 300 | 8,557 | 0 (U = 16) |

**238,102 evaluations, no violation.** But equality D2 = n − 2 is reached at N = 8, 9 and 10 on many paths that are not Theorem C,
including from random starts. (V2) has **no slack** on a large set of paths, not only on Theorem C.

### 4.3 (V2) at small N: **PROVED for N ≤ 6** (`item4_exhaustive6.log`)
- N = 5: the minor after deleting two adjacent vertices has 3 vertices and no pairs, so D2_l = X ≤ U ≤ 2 (a 5-set has ≤ 2 positive
  4-subsets). Hence (V2).
- N = 6: exhaustive over all **23,808** uniform rank-3 chirotopes on 6 labels (every generic 6-vector path has one of them). For each, the
  max over edge-rule η of min_l D2_l was computed by brute force over the variables that occur (a pattern on a cyclic subsequence
  with ≤ 2 changes always extends to the whole cell, and conversely). **max (D2 − (n−2)) = 0**, with equality on 6 chirotopes. The
  same run gives (V1) at N = 6 (max D1 − c_5 = 0), Φ_edge ≤ 4 and Φ_H ≤ 4.
- I do not see a proof for general N, and the (AV2) failure below rules out the obvious averaging route. One remark that may help: on
  Theorem C every adjacent-pair deletion is tight for every maximiser, so any inductive proof must choose l from η, not from the path.

### 4.4 (AV2) is false: **CONFIRMED**
Theorem C k = 5 (own construction): own MILP gives max_η Σ_l D2_l = **103** (dual bound 103), with an edge-rule witness rechecked with
integers: D2_l = 9, 15, 7, 7, 9, 9, 9, 7, 7, 15, 9, sum 103 > n(n−2) = 99, X = 21. Identical to P412's stored witness profile. (AV2w)
is NOT CHECKED beyond this; P412 itself says it is open at Theorem C k = 6, 7.

### 4.5 The induction (V2) ⟹ (E): correct
η\* optimal for γ; pick l with D2_l(η\*) ≤ n − 2; η\* restricted to γ∖{l, l+1} obeys the edge rule (its cells are the cells of γ avoiding
l, l + 1), so Φ_edge(N) ≤ Φ_edge(N − 2) + 2k − 1 at N = 2k + 2, and Φ_edge(4) ≤ 1 gives k². ✓

---

## 5. CLAIMS 2 — the 5-set rule (OWN)

### 5.1 Exact tables (CLAIMS 2a): **CONFIRMED** (`item5_ab.log`)
- 200 random 5-sets: always exactly 10 patterns.
- Every table pattern is realised by an explicit exact h (built from the kernel basis), and 300 random heights per set never leave the
  table. In fact the sector method enumerates the realisable patterns exactly by construction (σ_x = sign⟨c_x, u⟩ with
  u = (k₁·h, k₂·h) ranging over all of R²), so table = realisable patterns is a proof, not a sample.
- **3-element form (BSY Lemma 2.6(2)):** pattern allowed iff its restriction to every 3 of the 5 circuits is one of the 6 realisable
  patterns of those 3. It equals the 10-pattern table on 200/200 sets. **Proof of the equivalence:** the signed vectors p_x c_x ∈ R² lie
  in an open half-plane iff 0 ∉ conv{p_x c_x} (Gordan); by Carathéodory in R², 0 ∈ conv of the five implies 0 ∈ conv of some three. ∎

### 5.2 "5-set rule ⟹ edge rule" (CLAIMS 2c): **PROVED (modulo two classical theorems), and checked**
Proof. Fix a 6-set T with a positive 4-subset. By Las Vergnas' localization theorem (dual form, §6), η satisfying the 5-set rule on the
six 5-subsets of T is the signature of a single-element lifting of M|T, i.e. of a single-element extension (by an element p) of the
rank-3 dual (M|T)\* on 6 elements. By the Folkman–Lawrence topological representation theorem this is an arrangement of 7 pseudocircles
on S².
- The positive circuits of M|T are the cocircuits Y ≥ 0 of (M|T)\*: the vertices of the closure of the positive region R₊ = ∩_e S_e⁺,
  which is nonempty because a positive vertex has the (+,+) quadrant around it. ∂R₊ is a simple closed curve; consecutive vertices lie
  on a common pseudocircle, i.e. share one zero, i.e. the circuits share 3 labels. So the vertex order along ∂R₊ is the cell cycle.
- S_p ∩ R₊ = ∩_e (S_p ∩ S_e⁺). Each S_p ∩ S_e⁺ is an open half of the circle S_p, between two antipodal points. An intersection of open
  halves of a circle is empty or one open arc (two closed halves always overlap, so the complement of their union is an arc; induct).
- S_p crosses ∂R₊ only at endpoints of that arc: where S_p crosses an edge on S_e, all other signs are +, so S_p enters R₊ there. So
  S_p meets ∂R₊ in ≤ 2 points. The vertices split into ≤ 2 arcs of constant η: ≤ 2 sign changes. ∎

(Alternatively: rank-3 oriented matroids on ≤ 8 elements are realisable (Goodman–Pollack), so the extension is realised by vectors and
the batch-16 proof applies.) Check (`item5_c.log`): 40 random 6-vector configurations, **all 5,904 OM liftings** enumerated by DFS over
the six tables: 0 edge-rule violations.

### 5.3 Height patterns versus OM liftings (bears on CLAIMS 4a and records 2, 4): **E1**
On the same 40 configurations, each OM lifting was tested **exactly** for being a height pattern: 144–160 OM liftings per configuration,
**exactly 140** height patterns every time (5,600 of 5,904). Every one of these liftings is a realisable oriented matroid (rank 4 on 7
elements; its dual has rank 3 on 7 elements, all realisable). So the dividing line is not realisable / non-realisable but
"induced by heights on this fixed configuration" (BSY Remark 1.2: *acyclic* signatures; regular tilings) versus "any lifting".

### 5.4 Φ_OM recomputed (CLAIMS 2b): **CONFIRMED** (`item5_d.log`; own tables, own extended MILP, exact Φ_true)

| path | U | own Φ_OM | own Φ_edge | exact Φ_true (own) | P414 (OM / edge / true) |
|---|---|---|---|---|---|
| P408 k4 #0 | 17 | **11** = Φ_edge | 11 | 9 | 11 / 11 / 9 |
| P408 k4 #16 | 19 | **11** = Φ_true | 13 | 11 | 11 / 13 / 11 |
| P408 k4 #44 | 20 | **10** = Φ_true | 12 | 10 | 10 / 12 / 10 |

Each OM optimum passes all 252 own tables and the edge rule. Not checked: the other 33 gap paths, Duet's t1–t3 reruns.

**Extra: k = 5 is reachable.** With the selection formulation, Theorem C k = 5 solves in 4 s (Φ_OM = 25 = k²) and P408 k5 #0 in 7 s
(Φ_OM = 18).
On the first 10 P408 k = 5 paths with U > 25 (`item5_omk5.log`, each solved to optimality in 2–66 s; each optimum passes every own table
and the edge rule):

| P408 k5 # | 0 | 3 | 4 | 5 | 6 | 9 | 10 | 11 | 12 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|
| U | 26 | 26 | 26 | 26 | 27 | 26 | 26 | 28 | 26 | 26 |
| Φ_true (stored, batch-16 exact) | 16 | 14 | 18 | 18 | 17 | 16 | 20 | 18 | 18 | 16 |
| own Φ_edge | 18 | 18 | 18 | 18 | 19 | 16 | 20 | 20 | 18 | 16 |
| own Φ_OM | 18 | **14** | 18 | 18 | **17** | 16 | 20 | 20 | 18 | 16 |

So Φ_OM ≤ k² on all ten (max 20). Of the four paths with an edge gap, the 5-set rule closes it fully on #3 and #6, and not at all on #0
and #11 — the same "about half" picture as at k = 4.
P414's "k ≥ 5 not reached" is a weakness of the no-good formulation, not of the relaxation.

---

## 6. CLAIMS 4 — literature (records 4, 5)

Read for this review: Backman–Santos–Yuen, arXiv:1904.03562 v3 (pp. 1–21, via alphaXiv), and Liu, arXiv:1606.05033 (full text).
Las Vergnas 1978 and BLSWZ ch. 7 not read (as for the authors).

- **4a: CONFIRMED WITH FIXES (E1).** BSY §2: a generic single-element lifting induces a generic circuit signature ✓. But "real heights
  give exactly the realisable liftings" conflates two things. BSY Remark 1.2 calls the signatures obtained from a lifting of a *fixed*
  matrix *acyclic*; these are what heights give. §5.3 shows they are a strict subset even when every lifting is a realisable OM.
- **4b: CONFIRMED.**
  - Liftings of M ↔ extensions of M\* (duality; Liu §2.3 states it, BSY "by duality").
  - M\* has rank N − 3; contracting an (N−5)-set (independent, M uniform) leaves rank 2, and (M\*/A)\* = M∖A = M|(5-set). Its cocircuits are
    the five circuits of M in that 5-set.
  - A uniform rank-2 OM on 5 elements is 5 lines through the origin with 10 sectors. So there are exactly 10 generic extensions, and a
    localization changes sign exactly twice around the antipodal 10-cycle of cocircuits.
  - BSY Lemma 2.6(2) reads verbatim: "σ is the circuit signature of a single-element lifting if and only if it is so when restricted to
    every uniform rank one minor on three elements" ✓. From BSY's proof of Theorem B, the minor is M/B|A with |B| = r − 1, |A| = 3: here
    3 circuits through a common pair inside a 5-set, as Duet says ✓. Its equivalence with the 10-pattern form is §5.1 (Carathéodory).
  - **E4 (small):** the arXiv v3 title is "Extension-lifting bijections for oriented matroids" (record 5 gives "Topological bijections for
    oriented matroids", an earlier title); cite the version used.
- **4c: CONFIRMED.**
  - Own Theorem C construction, k = 2–8: χ(a,b,c)(−1)^{a+b+c} is constant (exact; min |det| ≥ 2.5·10⁻³), so it is the alternating OM
    up to the reorientation (−1)^i.
  - Duet's zigzag (−1)^i(1, i, i²) has the **same chirotope up to a global sign** (k = 2–8), so t3's "zigzag" is Theorem C.
  - Liftings of C^{N,3} ↔ extensions of its dual (alternating C^{N,N−3} up to reorientation) ↔ B(N,3) by Ziegler 1993 Thm 4.1(B) ✓.
  - **Does B(N,3) help beyond U = k²?** For the bound itself, no: on this configuration U = k², so Σ ι η ≤ U = k² is trivial, and B(N,3)
    is the lifting space of this one configuration only. It can help with the equality case: describe all maximisers (rigidity, (T)),
    and possibly a flip-graph argument near Theorem C, since B(N,3) is graded and connected. The bound is at stake only on
    non-alternating configurations with U > k², whose lifting spaces are not higher Bruhat orders.
- **4d: CONFIRMED, and sharper than stated.** Liu: "a realizable uniform oriented matroid of high rank and corank 3 with disconnected
  extension space"; the proof builds "a large realizable uniform oriented matroid of rank 3" whose flip graph of uniform liftings is
  disconnected (Thm 2.10), with N "roughly 10⁵". That is exactly our object (liftings of a rank-3 uniform M), but at an astronomically
  large size. So flip-connectivity arguments over liftings need their own justification, though nothing is known to fail at our sizes.
  (Sturmfels–Ziegler 1993, as quoted by Liu, prove the conjecture for rank ≤ 3 or corank ≤ 2. That is extensions of rank-3 OMs, not
  liftings.)

---

## 7. CLAIMS 3 — P415 rerun: **CONFIRMED**
`p415/h415.py` rerun from the package's run/ (`logs/h415_rerun/`):
- `samples` (all 600 paths; the script has no per-path mode, so "two sample paths" became all 600), `grid`, and `grid` with
  GRID_SEPARATE=1: identical to the shipped logs apart from the header and run times.
- Grid definitions confirmed from the code: `grid_only` keeps cells whose crossing pairs are exactly {(i,j), (i+1,j), (i,j+1), (i+1,j+1)};
  GRID_SEPARATE=1 additionally drops j < i + 4.
- My own values (§1.5) agree with both.
- Note: P415 builds its cells with `edgecore.structure`, the same construction P412 uses. Its independence is in the solver and
  selection code only. This review's cells are independent.

---

## 8. Process (prereg11-P414-P412-P415.txt; CLAIMS 5)

**P414: honest and in order.**
- The objective sign bug was found by the smoke test and fixed before any result. The smoke outputs were deleted, so this is
  unverifiable but plausible.
- The k = 4 rescoping (NOTE 2, 13:59) came before any k ≥ 5 value.
- Prediction (3)'s failed half is reported as FAILED. The non-reproduction of Duet's table is reported plainly.
- The c5 mismatch diagnosis is reasonable, and my exact construction (§5.1) makes it moot.

**P412: mostly honest; three slips.**
- **E5.** Runs launched without a POST-HOC label written before they ran, although the prereg promises one: the Φ_G runs (15:11 PT,
  famH412_G_*, GR), exactH412 (15:15) and realom412 (15:18). NOTE 5 (15:04) lists only PH5 (i)–(iv). They appear first in the RESULT
  entry. None changes a conclusion: exactH is a control, Φ_G a side claim, realom a realisability test.
- **E6.** Two labelled post-hoc batches started seconds before their note's clock stamp:
  - PH1 (CLIMB_OBJ=D2 climbs) at 14:42:58 vs NOTE 2 stamped 14:43;
  - PH4 (omdel412) at 14:53:58 vs NOTE 4 stamped 14:54, in the same batch as verify412 N10a.
  - Minute-resolution stamps cannot settle the order. Given NOTE 6's admission that times were sometimes typed before reading the
    clock, "written before it runs" is plausible but not demonstrable.
- **E7.** The RESULT entry (and record 1 §2.1's heading "Proved (small)") calls (L-del) "rigorous … hand proof in the record", but the record itself says the sign part is not written
  from the determinant definition. Fixed now by §2.
- The 709 → 606 and 39,960 → 34,640 corrections are right (I recount 1,316 paths and 34,640 cases from the A1–A3 jsons).
- Prediction (5)'s failure (Φ_H > k² expected) is reported honestly, and it is what produced (E_H). The record correctly marks (E_H)
  and (V2) as found by looking at the data.

**P415: one generous verdict.**
- **E8.** Prediction (c), as preregistered ("cells whose crossing pairs form a full 2 × 2 block"), gave 17, 12, 13 and so FAILED against
  P412's 17, 18, 17. It became MET only after switching to P412's narrower definition. The switch is logged and explained, but the
  verdict should read "failed as preregistered; met with P412's definition".

**CLAIMS 5 corrections:** all four P414 items and the P415/P412 items are accurately described.

---

## 9. Optional chirotope-level kill test of (E_H) (OWN)
`item9_chiro.py` → `logs/item9_k3.log`, `logs/item9_k4.log`. Φ_H is a function of the chirotope (and by §1.3 of (H, ι) alone), so I
walked over **uniform rank-3 chirotopes**, realisable or not.
- **Moves:** a mutation flips χ on one triple and is kept only if every 3-term Grassmann–Plücker relation through that triple still
  holds (for uniform rank 3 these relations characterise chirotopes); a reorientation flips one element.
- **Search:** score (Φ_H − k², U), exact Φ_H by `phiH.c` at every step, moves with score ≥ current accepted, restart after 600 stale steps.
- **Starts:** real configurations. At k = 3: Theorem C and 30 random 8-vector paths. At k = 4: Theorem C, the s4161 equality path, and
  all 280 P407/P408 k = 4 samples.

| k | N | wall | chirotopes evaluated | accepted moves | max Φ_H − k² | equality cases (max U at equality) |
|---|---|---|---|---|---|---|
| 3 | 8 | 900 s | 614,324 | 220,900 mutations + 16,651 reorientations | **0** | 2,474 (U = 9 only) |
| 4 | 10 | 1,500 s | 936,943 | 252,649 + 13,231 | **0** | 969 (U up to 18) |

**No violation of (E_H) at chirotope level.**
- At k = 3 every uniform rank-3 chirotope on 8 elements is realisable (Goodman–Pollack), so this walk is over real configurations; it
  is not an enumeration.
- At k = 4 the walk certainly passes through chirotopes not tested for realisability. None exceeded k², so the question "is a violation
  realisable?" did not arise.
- Limits: a local walk from real starts, scored by a coarse objective. Most evaluated chirotopes sit at Φ_H − k² ≈ −8, so the walk does
  not stay near the boundary for long. It is a kill test, not a proof.

---

## 10. Verdicts

| claim | verdict | reason |
|---|---|---|
| 1a (L-del) | **CONFIRMED (proved here)** | count: 2-dim dependence cone; signs: Cramer position rule (§2); exhaustive over 384 chirotopes. E3 on the D_l sentence |
| 1b (V1 false) | **CONFIRMED** | both witnesses rechecked with own code; N = 10 also over OM (stored witness + own MILP); both exactly non-realisable (Gordan) |
| 1c (V2 survives) | **CONFIRMED as evidence** | own D2 on Theorem C, 20 P408, 150 random; own 60 CPU-min hunt; proved for N ≤ 6 |
| 1d (AV2 false) | **CONFIRMED** | own MILP + integer recheck: 103 > 99 at Theorem C k = 5 |
| 1e (chain, (E_H) ⟹ (E)) | **CONFIRMED (proved)** | subsequence argument; ≤ 3-pair cells impose nothing |
| 1f (grid rule, shapes, orders) | **CONFIRMED, strengthened** | grid rule proved; exhaustive enumeration: only three shapes, all orders forced |
| 1g ((E_H) evidence) | **CONFIRMED** (climbs NOT CHECKED) | exact B&B on 9 game paths, Theorem C k = 3–8, all 600 samples; equality case reproduced (with Φ_edge = Φ_true = 12) |
| 1h (sharpness) | **CONFIRMED WITH FIXES** (E2) | true only for the narrower grid definition; under 1f's rule only #67 fails |
| 2a (tables) | **CONFIRMED** | own exact construction; random heights; 3-element form; equivalence proved |
| 2b (Φ_OM k = 4) | **CONFIRMED** (3 of 36 paths) | own formulation; exact Φ_true. "k ≥ 5 not reached" is a formulation artefact |
| 2c (5-set ⟹ edge) | **CONFIRMED (proved** modulo Las Vergnas + Folkman–Lawrence) | 5,904 liftings checked |
| 2d (Duet reproduces) | NOT CHECKED | Duet's scripts not rerun |
| 3a, 3b (P415) | **CONFIRMED** | rerun identical; own code agrees. E8 on its verdict |
| 4a | **CONFIRMED WITH FIXES** (E1) | heights give the acyclic signatures, a strict subset even of realisable liftings |
| 4b | **CONFIRMED** | BSY Lemma 2.6(2) read verbatim; dual translation checked; title fix |
| 4c | **CONFIRMED** | alternating at k = 2–8; zigzag = Theorem C; B(N,3) adds nothing to the bound itself |
| 4d | **CONFIRMED** | Liu read: rank-3 uniform M, lifting flip graph disconnected, N ≈ 10⁵ |

**Errors.**
- **E1** CLAIMS 4a, record 4 §1, record 2 ("abstract (non-realisable) liftings"): "realisable" should be "induced by heights on this
  configuration" (BSY's acyclic signatures), §5.3.
- **E2** CLAIMS 1h, record 1 §4.3: the sharpness claim depends on the narrower grid definition, §1.5.
- **E3** record 1 §2.1: the D_l decomposition sentence, §2.
- **E4** record 5: BSY title (current arXiv title "Extension-lifting bijections for oriented matroids").
- **E5** P412: the Φ_G, exactH412 and realom412 runs were not labelled post-hoc before running.
- **E6** P412: the PH1 and PH4 launches precede their notes' minute stamps.
- **E7** P412 RESULT and record 1 §2.1: (L-del) called proved before its sign part was (now proved, §2).
- **E8** P415: prediction (c) failed as preregistered.

**What is PROVED** (beyond batch 16):
- (L-del), both parts.
- The chain Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H, hence (E_H) ⟹ (E) ⟹ R1\*.
- The grid rule; the three-shape classification; forced cyclic orders, so Φ_H = Φ_H(H, ι).
- 5-set rule ⟺ its 3-element form.
- 5-set rule ⟹ edge rule (via Las Vergnas and Folkman–Lawrence).
- (V1) false for edge-rule patterns (N = 9, 10) and for OM liftings (N = 10), with exactly non-realisable witnesses.
- (AV2) false.
- (V2), (V1), (E), (E_H) at N ≤ 6 (exhaustive over chirotopes).
- (V2) ⟹ (E) by induction.

**Evidence only:** (E_H), (E), (E′), (V2) for N ≥ 7, (AV2w), all Φ_OM and Φ_edge values (MILP), all searches.

**Are (E_H) and (V2) safe targets?**
- **(E_H): a reasonable target, with the caveat that it is tight in more places than (E).**
  - For: the implication is proved; Φ_H depends only on (H, ι) with forced local orders; it is exact on every stored path, the game
    paths to k = 11, Theorem C to k = 8, all chirotopes at N ≤ 6, and 1.55 M chirotopes in my walk.
  - Against: Φ_H reaches k² on a U = 18 path where Φ_edge = Φ_true = 12. So a proof of (E_H) cannot lean on anything the H-only rule
    throws away, and the equality set of (E_H) is larger than Theorem C. A failed (E_H) attempt still leaves (E) intact.
  - Recommended before the attempt: let P416 finish, and run a k = 5 chirotope walk (cheap: about 700 evaluations per second at k = 4 here).
- **(V2): unrefuted, but with zero margin on many paths.**
  - Proved for N ≤ 6; 238,102 own evaluations at N = 8–10 without a violation.
  - But D2 = n − 2 is reached on many non-Theorem-C paths, (V1) (a weaker deletion) fell to a 150-second climb, and (AV2) is false. So
    any proof must choose l from η, and the statement has no room for error.
  - Cheap next checks before a proof attempt: (V2) at chirotope level (the same walk with D2 as score), and an exhaustive N = 7 check over
    all chirotopes (needs a C extension enumerator; about 10⁶ chirotopes).
- Neither is proved beyond small N. Both are better targets than (V1) or (AV2), which are dead.
