# Batch 16 — referee report (P406–P411, P413; topological degree, n = 4, constant 1/8)

Referee: Claude (Opus 5.5), cold session, 2026-12-12. Package: `batch16-review-2026-12-12-pkg.zip`,
SHA256 `37bb31b205bc8aadfc11f36a6fa363bf8126f80e5b12b29785fc3ac71aa3d8c7`. Own code and logs: `referee-batch16-2026-12-12.zip`
(`code/`, `logs/`, `run_all.sh`; numpy + scipy ≥ 1.9 + gcc; every script takes the package's `run/` folder as its first argument).
All runs were made in a cloud Linux container (python 3, numpy 2.5.3, scipy 1.18.1, 2 cores).

**Own tools (written for this review; nothing from lib15, edge410/edgecore, model2d or circ411 is imported except where a script
says "comparison").**
- `own16.py`: the planar model in exact rationals. Positive 4-sets, crossing pairs, ι, α, X(h). Exact Φ over any set of crossing pairs:
  iterative deepening on the number d of flips of the all-ι pattern.
  - A C program (`dfs16.c`, 128-bit masks) lists the flip sets of size ≤ m that no current cut excludes.
  - Each listed pattern goes to an LP. If it is infeasible, I extract a Gordan certificate and verify it exactly in Fractions (exact null
    space, one sign); it becomes a new cut. If it is feasible, I keep an exact rational h and recheck every sign in Fractions.
  - A complete DFS with no escape proves d > m. The first feasible escape gives Φ = U − 2d exactly, from both sides.
  - Controls: brute force over all 2^U patterns on 24 random paths (`control_bruteforce.log`). A cut-free enumeration of every pattern
    with < d flips on 25 P408 paths (`control_flipenum.log`). K6 = 21 and the 65 Theorem C vertices (below). 0 mismatches.
- `edge16.py`: own cycle construction (6-sets, adjacency "share 3 labels"). An independent **geometric** order of the facets around
  each face, from the Gale dual (angles of the facet normals in L_E^⊥). Own MILP for Φ_edge with a different formulation (≤ 1 descent
  1→0 around each cycle, which is the same as ≤ 2 sign changes; descent variables continuous). The returned pattern is rechecked
  exactly against every cycle.
- R⁴ side (`own16.degree_and_x`, `planar_at`): exact deg and x_v from 4 × 4 determinants and cone tests in Fractions. An own rational
  frame of M^⊥ (no normalisation; I note why positive rescalings change no sign).

---

## 0. Headline

- **Nothing in the batch is refuted. The two items that matter most hold up.**
  - **CLAIMS 5a:** the planar implementation of (D4) is **correct and implied by D4**. I give a short direct proof (§1) and an
    independent geometric check on 7 paths (0 of 7,737 cycles differ). So Φ_edge is a valid upper bound on Φ_true; CLAIMS 5 does not collapse.
  - **CLAIMS 3 and 2:** **every exact Φ_true is reproduced by my own solver**: all 600 paths (360 P407 + 240 P408, including
    #35 and #39 at k = 6), with 0 disagreements. **(T), J2 and J3 hold on all of them.** The paths are generic (exact check).
- **New exact values.**
  - **Φ_true = 29 exactly** on the k = 7 game-2 path (batch 15 had only the range 29–41).
  - On the k = 8 game-2 path: **Φ_edge = 44** (own MILP, solved to optimality; P410 had 16 ≤ Φ_edge ≤ 44) and **Φ_true ≤ 40 exactly** (every pattern with ≤ 13 flips is excluded by 9,766 exact certificates). Batch 15 had ≤ 56 (and the exact lower
    bound 36); P410's MILP dual bound gave ≤ 44 in floating point. So Φ_true ∈ [36, 40] against k² = 64.
- **Errors: 13 (E1–E13), all of wording, counts, orientation or process. None changes a result. Three deserve attention:**
  - **E1:** the V = 9 Addendum 28 map is stored with deg = −5. In Addendum 28's own orientation (deg ≥ 0), x_v = **+U** at every vertex, not −U.
    Its vertex 4 is a second tight vertex: x_v = 9 = k², U = 9, Φ_true = 9. P406 missed it.
  - **E10:** P411's "15 single-window sums that vanish identically" are sampling artefacts, not identities. One is refuted exactly.
  - **E2:** P408's record cites prereg entries "note 11:16" and "result 11:16" that are not in the prereg file.
- **(E) and (J)** are evidence-only. Both survive everything I threw at them, including my own targeted hunts (§8). Both are reasonable
  proof targets; (E) is the better one, for the reasons in §9.

---

## 1. CLAIMS 5a — the planar implementation of (D4) (OWN; most important) — **CONFIRMED (two wording fixes)**

**What the code does** (`p410/edge410.py` `structure`, verbatim in `p413/edgecore.py`; I diffed the two function bodies and they are identical):
- variables on every positive 4-set S, i.e. the four vectors have a strictly positive dependence;
- for every 6-set T that contains a positive 4-set, the positive 4-subsets are ordered into one cycle, two being adjacent when their
  complements in T (2-sets) share a label, i.e. when the 4-sets share **3** labels;
- η may change sign at most twice around each cycle; cycles of length 3 are skipped, since they never change sign more than twice;
- objective Σ over crossing pairs of ι·η.

**Proof that this rule is implied by realisability** (planar, no Gale duality needed; it re-derives D4 in this form):
- Fix a 6-set T with a positive 4-subset. The nonnegative dependences of g_T form a cone D₊ = ker(G_T) ∩ R^T_{≥0} in the
  3-dimensional space ker(G_T).
  - D₊ is pointed, since it lies in the orthant.
  - It is 3-dimensional: a positive 4-set S has 0 ∈ int conv(g_S), so g_S positively spans R³ and g_T has a strictly positive dependence.
- **Extreme rays.** These are the nonnegative dependences of minimal support. For generic g these are exactly the positive 4-subsets S,
  with ray λ_S, the positive dependence α_S on S.
- **Adjacency.** Two extreme rays are adjacent iff they lie on a common 2-face {λ_l = 0}, i.e. iff S ∪ S′ ⊆ T ∖ {l}, i.e. |S ∩ S′| = 3.
  - Each such face is the cone of nonnegative dependences of 5 generic vectors: 2-dimensional, with exactly two extreme rays.
  - It is a proper face, because D₊ contains a strictly positive vector.
- **The rule.** For heights h, η_S = sign(α_S · h_S) = sign⟨λ_S, h_T⟩, a fixed linear functional on ker(G_T). The extreme rays of a
  pointed 3-cone in cyclic order are split by a plane through 0 into at most two arcs. So η changes sign at most twice around the cycle.
- The non-H positive 4-sets are free variables in the MILP. This is the relaxation "η extends to all facets", which is exactly what (D4)
  says ("on all facets of P, not only the H-facets").
- In Gale terms, E = T^c (N − 6 = 2k − 4 labels) is a face iff g_T has a positive dependence, and the facets ⊇ E are the S^c with
  S ⊆ T positive. This is (D4) as Addendum 29 states it, with "faces with 2k − 4 vertices".

**Own checks** (`item1_edge_impl.py` → `item1_edge_impl.log`). Paths: K6, P408 k4 #7, P408 k6 #35, and Theorem C k = 3–6 (my own
planar paths at v = 0).

| check | result |
|---|---|
| my positive sets with α, crossing pairs with ι, set of 6-sets, and every cyclic order vs `edgecore.structure` on the same exact input | identical on all 7 paths |
| relation graph | 2-regular and a single cycle on every 6-set |
| geometric order (facet normals x_F around E, computed from a float Gale dual, sorted by angle in L_E^⊥) vs the combinatorial order | differs on **0 of 7,737 cycles** |
| x_F > 0 on S for every listed facet (D1) | true on all |
| random rational heights (200 per path) | realised patterns violate the rule on 0 cycles |
| Φ_edge, own MILP vs edgecore | K6 25 = 25; #7 12 = 12; #35 28 = 28; Theorem C 9, 16, 25, 36 = k² |

**Verdict.** The rule as implemented is exactly the D4 rule, not a stronger one. Φ_true ≤ Φ_edge is a theorem, so every Φ_edge
upper bound is an upper bound on Φ_true. **CLAIMS 5 does not collapse.**

Two wording fixes:
- **E11:** CLAIMS 5a says the positive 4-subsets are "adjacent when they share 5 labels". They share **3** labels; their union has 5.
  Their facets share N − 5 labels. The code is right; the sentence is not.
- **E12:** CLAIMS 5a, records/5 and records/7 call T^c a "codimension-2 face". Addendum 29 deliberately corrected this wording (batch-5
  review) to "a face with 2k − 4 vertices". That is codimension 2 in ∂P, codimension 3 in P. The object implemented is the right one.

Logic note (part of **E9**): records/5 says control c1 shows "the cycle construction is right". It does not: random heights rarely produce
3 or more changes, so a wrong order can pass c1. The construction *is* right, but by the argument above and my geometric check, not by c1.

---

## 2. CLAIMS 2 and 3 — exact Φ_true (OWN; most important) — **CONFIRMED**

**Scope** (`item2_phitrue.py`, logs `item2_*_all.log/json`): **all** paths, not a subset.
- P407: 180 + 180.
- P408: 100 + 100 + 40, including the minimum-slack paths and k = 6 #35 and #39.

Every U and every Φ_true agrees with the authors' value: **0 disagreements on 600 paths.** Each value is exact from both sides: an
exact rational witness h, and complete exclusion of every pattern with fewer flips by exactly verified certificates. lib15 was not used.

| set | own result |
|---|---|
| P408 k = 4 / 5 / 6, U > k² | 61 / 69 / 25 paths; max Φ_true − k² = −3 / −5 / −9 (min slack 3, 5, 9); best Φ − k² by U − k² identical to records/3's table |
| P408 k = 6 #35 / #39 | U 44 / 41, Φ_true 22 / 21 (12 s / 10 s with my solver; 1,122 s with lib15) |
| P407 k = 4 / 5 | 9 / 9 paths with U > k², min slack 3 / 4; table identical to records/2 |
| Φ_true = k² | 41 + 34 paths, all class C, all with U = k² (P407). Class C: U > k² on 0 of 120, Φ = U on 120 of 120 |
| U ≤ k² | Φ_true ≤ U on all 427; equality on 133/171, 121/171 (P407), 2/39, 1/31, 1/15 (P408) |
| L2 / L3 (CLAIMS 2d) | both fail on **P407 k = 4 #111** (U = 23, Φ_true = 13: U − k² = +7, Φ − k² = −3) |

- **Other L2/L3 failures:**
  - L3 also fails on P408 k4 #86 (U − k² = +8, Φ − k² = −4) and P408 k5 #93 (+9, −7).
  - L2 fails only on #111.
- **R1\*, (T), J2 and J3 hold on all 600.** On U > k², min slack is 3 at k = 4: J2 holds with margin 1 and J3 with margin 0.
- **Generic?** Yes. All 3 × 3 minors and all 4-set dependence coefficients are nonzero in exact arithmetic on all 600 paths.
  - The smallest normalised |det| is 4.5·10⁻⁶ (P408 k4), 1.1·10⁻⁵ (P408 k5), 1.3·10⁻⁴ (P408 k6), 1.5·10⁻⁵ (P407 k5).
  - Small, but everything is exact, so it does not matter.

**Verdict:** CLAIMS 2a–2d and 3a–3c are **CONFIRMED** (2a's "R⁴ recount" was not redone; my R⁴ cross-check of the model conventions is
§5). (J) is **evidence only**. Its support comes from designed samples: a float local search maximises X, and the minimum slack depends on
how hard the search tried. That caveat in records/3 is correct.

---

## 3. CLAIMS 5b–5d — Φ_edge values (OWN) — **CONFIRMED** (not exact certificates)

**Own MILP** (different formulation, own cycles; `item3_phi_edge.py`):

| path | own Φ_edge | claimed | Φ_true (exact, own) |
|---|---|---|---|
| K6 | 25 | 25 | 21 |
| k = 7 game-2 | 33 | 33 | **29 (new, exact)** |
| P408 k4 #7, #13 | 12, 11 | same | 12, 11 |
| P408 k5 #10, #42 | 20, 20 | same | 20, 20 |
| P408 k6 #9 | 29 | 29 | 27 |
| P408 k6 #31 (gap 6) | 25 | 25 | 19 |
| P408 k6 #35 (gap 6) | 28 | 28 | 22 |
| P413: P407 k5 #110 (S), P408 k6 #7, #16, #23 (all four gap-4 paths), P407 k4 #100, P407 k4 #120 (class C) | 17, 28, 24, 24, 13, 16 | same | 13, 24, 20, 20, 11, 16 |

**Controls:**
- Theorem C k = 3–6: Φ_edge = 9, 16, 25, 36 = k².
- Random heights obey the rule on every tested path (0 violations).
- 200 random k = 3 paths: max Φ_edge = 6 (the authors' sample: 7; Theorem 29.6: ≤ 9). Φ_edge − Φ_true ∈ {0, 2}, never negative.

On every path, my MILP's integer optimum was rechecked exactly against every cycle. Its optimum equals its dual bound, and it equals the
authors' value. Two different MILP formulations agree. The values remain HiGHS optima, so floating point, not exact certificates.

**k = 8, 9, 10 (game paths, s911): what the dual bounds do and do not establish.**
- **Valid.** The implementation is right (§1), so a correct dual bound B gives Φ_true ≤ Φ_edge ≤ ⌊B⌋ on that path. Parity sharpens it,
  since Φ_edge ≡ U (mod 2). Tolerances (≈ 10⁻⁶) cannot matter at bounds of 44, 56, 71 with an integer objective.
- **Not established, part 1.** These are solver numbers, not certificates. The incumbents (16, 12, 1) are far below the bounds, so
  P410 did not know Φ_edge itself. At k = 8 my run settles it (Φ_edge = 44, below); at k = 9 and 10 it is still unknown.
- **Not established, part 2.** Nothing about (E) on other paths at k ≥ 8. The only k ≥ 8 evidence for (E) is these three paths.
- **Better bound (exact, own).** My exact solver gives on the k = 8 game-2 path: **Φ_true ≤ 40** (exact: depth 13 excluded, 9,766 exact cuts, 510 M DFS nodes, 3,679 s; with batch 15's exact lower bound 36, not recomputed here, Φ_true ∈ [36, 40]).
  - That is an exact rational-certificate bound on Φ_true. It improves batch 15's ≤ 56 and beats the P410 float bound ≤ 44.
  - On the k = 7 game-2 path, Φ_true = 29 exactly (12 flips; 3,543 exact cuts; 46 s), against Φ_edge = 33.
- **Φ_edge on the k = 8 path, solved (own MILP, `item3c_milp_k8.log`).** My descent formulation reaches optimality in 1,085 s:
  **Φ_edge = 44**. The incumbent pattern is rechecked exactly against all 12,242 cycles, so 44 is an exact lower bound; the matching
  dual bound is floating point.
  - So P410's dual bound 44 was tight, and its incumbent 16 was just weak.
  - On this path Φ_edge − Φ_true ≥ 4 (Φ_true ≤ 40), and k² − Φ_edge = 20.

**Verdict:** 5b, 5c and 5d are **CONFIRMED** on everything I recomputed. Records/5's title word "certifies" (E9) should be "bounds
(MILP, floating point)".

---

## 4. CLAIMS 4 — P409 (Fable) peeling counterexamples (OWN) — **CONFIRMED WITH FIXES**

`item4_peel.py`: every statement decided with own exact Φ on all 100 P408 k = 4 and all 180 P407 k = 4 paths, plus the N = 9 search
paths.
- **L1 bookkeeping is right.** B(n) = Σ_{m=1}^{n−2} ⌈m/2⌉ = Σ_{j=3}^{n} c_j with c_j = ⌈(j−2)/2⌉. B(2k+1) = k² (k = 1–11),
  B(2k) = k(k−1), c_{j−1} + c_j = j − 2, B(n) − B(n−2) = n − 2.
  - The bases are right: n ≤ 3 gives U ≤ 1 = B(3), and B(2) = 0.
  - Row and column alternation bounds hold on all 280 paths.
  - (AC) pairs columns (4,5), (6,7), … with column 3 alone, and column n alone when n is even. The lemma is correct.
- **(P1min)** fails exactly on P408 #7, #35, #36, #57 and P407 #111, as claimed. On #7: U 18, Φ 12, Φ(γ⁻) = Φ(⁻γ) = 7, c₉ = 4.
  #35/#36/#57: 13 vs 8 + 4. #111: 13 vs 8 / 7 + 4.
- **(AC)** fails on P408 #13 (columns 6+7: 6 > 5, and these columns have exactly 6 pairs, all realised) and #47 (columns 7+8: 7 > 6;
  9 pairs). Nowhere else in P408. **New: 0 failures on all 180 P407 k = 4 paths** (the authors did not run AC there; see E4).
  - Single-column maxima: #13 column 7 = 5 = j − 2; #47 column 8 = 6. Confirmed.
- **(P2both)** fails on P408 #34, #50, #52, #57, #67 and P407 #98, #108, #119, exactly as claimed (#50: 12 vs 4 + 7).
- **(P2end) and (P2start)** hold on all 280 k = 4 paths. (P2end) fails on search409_N9_s1 #1 and s2 #2 (U = 7, all in columns 7–8,
  Φ = 7 > 0 + 6) **and also on s1 #7** (E6).

**Is records/4 §4 justified?**
- §4 items 2–3 are reasonable as heuristics.
- §4 item 1 **misdescribes the mechanism.** It says the inductions fail "because for sparse paths (U small) Φ = U". But **all five**
  (P1min) failures have **U > k²** (18, 19, 19, 19, 23 against 16).
  - Of the (AC) failures, #13 has U = 17 > k²; #47 has U = 16 = k².
  - Of the (P2both) failures, four have U > k² (P408 #34, #52, #57, #67); none of the P407 ones do.
  - Only the (P2end) N = 9 paths, AC #47, P2both #50 (U = 12) and P407 #98, #108, #119 (U = 16, 15, 14) are at or below k².
- What the data show is narrower: **these fixed-budget local inequalities are false.** They do not show that "any proof must use U
  globally". For example, a peeling statement with a stronger hypothesis than Φ(sub) ≤ B(n−1), an induction on (E)'s combinatorial
  structure, or an exchange argument that moves budget between the two ends is not excluded.
- I'd call §4.1's conclusion an opinion, and the "sparse" sentence an error for the P1min cases and AC #13 (**E13**).

---

## 5. CLAIMS 1 — tight vertices (OWN) — **CONFIRMED WITH ONE FIX (E1)**

`item5_tight.py` (exact R⁴ deg and x_v; own planar frame; own X(h); own exact Φ_true).

**Theorem C, k = 3–7, all 65 vertices:**
- x_v (R⁴) = X(h) at the map's own heights = U = Φ_true = k² at every vertex; all facets positive.
- deg = 6, 10, 15, 21, 28 = D(V), as expected (x_v + w_v = 2 deg with w_v = k).

**Addendum 28 V = 11 map** (deg 9, 5 negative facets):
- x_v = (14, 14, 15, **16**, 15, 15, 15, 14, 14, 14, 14).
- At vertex 3: U = 16 and Φ_true = 16 exactly.
- At every vertex the map's heights realise the all-ι pattern (X(h) = U).

**Addendum 28 V = 9 map (E1):**
- As stored, deg = −5 and 22 of 27 facets are negative. So the file is the mirror image of the map Addendum 28 describes (q = 5,
  max_v x_v = k² = 9).
- In Addendum 28's orientation (deg ≥ 0) every x_v changes sign: x_v = (7, 8, 8, 8, **9**, 8, 7, 7, 7) = **+U** at every vertex, exactly as at V = 11.
- **Vertex 4 is a tight vertex: x_v = 9 = k², U = 9, Φ_true = 9 (own exact).**
- So 1b's "V = 9 map: x_v = −U at every vertex (mirror type)" is an orientation artefact. P406's prereg (B) asked for exact Φ_true at
  every vertex with x_v = k², and this vertex was skipped. It is one more instance of (T).

**Other parts of CLAIMS 1:**
- **1c:** K6 = 21 reproduced (own, 5 s; 893 exact cuts).
- **1d:** cannot be checked. Nothing was saved, so the 230,000 "X = k², U = k²" states are float-only. Records/1 says so honestly, but
  the prereg had promised "exact re-verification of every record" (process, §7).

**Convention cross-check:** my planar X(h) equals the R⁴ x_v at all 86 map vertices, including the mixed-sign V = 9, 11 maps. So my
planar sign conventions, ι included, agree with R⁴ independently of lib15/model2d.

---

## 6. CLAIMS 6 — P411 — **CONFIRMED WITH FIX (E10)**

- **Definitions** (`circ411.py`) are right:
  - Piercing point p = a g_{i−1} + b g_i (a, b > 0) on the plane of arc j, written x g_{j−1} + y g_j.
  - Windows by the signs of (x, y). Window N is exactly the crossing pairs, since a g_{i−1} + b g_i − x g_{j−1} − y g_j = 0 is a positive
    dependence.
  - o = sign of the lifted height difference. For N it equals η, since α ∝ (a, b, −x, −y).
  - d = sign det(g_{j−1}, g_j, g_i) = sign det(g_i, g_{j−1}, g_j), so ι = −d for "before" piercings.
- **Convention check:** rerun of `check411.py` gives 350 / 350, log identical. My own piercing code gives Σ_j −Q_N,before = X(h) on
  100 / 100 more.
- **Soundness of the method.**
  - "Invariant ⇒ in the null space of the centred samples" is correct, and the null space is computed exactly. So an **empty** null space
    soundly excludes any linear identity among the present window sums on that (path, arc). That direction is all P411's main conclusion
    needs.
  - The converse is not sound: a null vector found from 200 samples need not be an invariant.
  - **E10:** I tested P408 k4 #7, arc 4, where P411 reports "N_B ≡ 0". The two piercings there are the crossing pairs (1,4) and (2,4),
    with opposite d. Their forms are linearly independent, so the pattern (+, −) is realisable. My exact h gives **N_B = −2**.
  - So the "15 single-window sums that vanish identically" are (at least in this case, and almost certainly in all) **sampling
    artefacts**, not identities. The rest of the conclusion is unaffected.
- **Spot checks** (own code): P408 k4 #13 arc 7 (5 N-piercings): null space {0}. Theorem C k4 arc 5: {0}. Both agree with P411.
- **Scope.** The test excludes identities that are linear in the 8 window sums with per-piercing weights d. It does not exclude identities
  with other weights, nonlinear ones, or ones involving the adjacent arcs i = j ± 1 or a closing of the path. Records/6 says roughly
  this; "Fable's suggestion (a) is refuted" should say "in this linear form" every time (the prereg result does, records/6's last bullet
  does not quite).

---

## 7. Process (prereg vs records; CLAIMS 7)

**Timing.** I compared the prereg stamps with the launch stamps in `jobs*.cmd` (UTC, −8 h).
- Consistent: P406 (10:06:56 after 10:04; relaunch 10:08:43 at note 10:08; C′ at 10:24:42 with the 10:24 addendum); P407; P410
  (11:23:01 after 11:21; addendum runs 11:50:22); P411 (11:54:27, between the corrected 11:53 stamp and the 11:55 result, so the
  correction is consistent with the job log).
- Not verifiable: the P408 penalty note (10:46) says "before the full run", but `jobs408.cmd` shows the full generator launched at
  **10:45:00**. This is within a plausible clock offset, but cannot be confirmed (**E3**). The P410 rerun was launched at 11:32:51,
  just before its 11:33 note: harmless.

**Errors and omissions by record:**
- **E2, P408 record:** cites "note 11:16 (written on 238 of 240), result 11:16". The prereg file has **no P408 result entry at all**
  before P410's prereg, only the 11:39 "ADDENDUM-RESULT". Either the entries were lost or the record is wrong.
- **P409:**
  - **E4:** the 11:39 (AC) prereg names test sets that were not run: random N = 8–12, Theorem C k = 3–6, P407 k = 4. Only P408 k = 4 and
    Theorem C k = 4 have logs. Records/4 §2 says Theorem C is "tight … at every k = 3, 4, 5, in every column pair". For (AC) that is
    shown only at k = 4. No deviation note.
  - **E5:** `search409.py` (the targeted (P2end) search at N = 8, 9, 10) appears in no prereg entry before the 11:44 outcome, and the
    record does not label it post-hoc. The 11:34 note planned a different search (for P2both).
  - **E6:** "(P2end) fails at N = 9 on two search paths": the authors' own `peel409b_searchN9_s1.log` says 2 failures in s1 (#1, #7)
    plus 1 in s2, so **three**.
  - **E7:** "599 random paths": the logs give 199 + 200 + 199 = **598**.
  - **E8:** the P409 prereg predictions are not reported as MET/FAILED anywhere. They were (P1end) 60 %, (P1min) 75 % (both FAILED),
    Theorem C equality 90 %, (P2both) fails 60 % (MET) and (AC) fails 70 % (MET).
- **P406:**
  - prereg (C) promised "exact re-verification of every record". The search saved nothing, so 1d is float-only. The record says this
    plainly, so it is a deviation, not a misreport.
  - The headline "4.6 M steps" mixes preregistered (2.84 M) and post-hoc (1.79 M) runs. This is labelled in the body.
  - E1 (above).
- **P407:** the prereg's descriptive item ("best linear margin law, c = 1/4, 1/3, 1/2, 1") is not reported in records/2. Minor.

**Predictions** are otherwise reported honestly, including the failed ones (P406 40 % and 60 %; P407 L2 40 %).

**CLAIMS 7 items:**
- The two `exact407.py` versions differ only in the output folder (diffed). `p408/exact407.py` is byte-identical to `p407/exact407.py`.
- The edgecore copy is verbatim.
- All five summary scripts reproduce their shipped logs byte for byte. `check411.py` reproduces.
- The P410 bug fix and the dual-bound rerun were logged before they ran (to within a minute).
- P413's smoke outputs being deleted means the smoke test cannot be checked. It does not matter for the results.

---

## 8. Optional: hunts for counterexamples to (J) and (E) (OWN)

- **(J) hunt, k = 4** (`item8_hunt.py J 4 1800 81`): hill climb on the path. Each step is scored by the **exact** Φ_true (own solver),
  restricted to U > k². Starts are the six P408 paths of smallest slack, then random. 1,800 s, 126,141 proposed moves (only moves that keep U > k² are scored, by exact Φ_true), 470 starts. **Best (Φ_true, U) = (13, 21): slack 3 again, now at U = 21.** No path with U > k² and Φ_true ≥ k² − 2 = 14 was found.
- **(E) hunt, k = 5** (`item8_hunt.py E 5 …`): hill climb on Φ_edge (own MILP; ties broken by U) from perturbed Theorem C and from the top P408 k = 5
  paths, then random starts. 1,200 s, 14,921 proposed moves, 54 starts. **Best (Φ_edge, U) = (25, 25) = (k², k²)**: never above k², and never
  Φ_edge = k² with U > k² (the edge analogue of (T) held here too). This extends P413's k = 4 hunt to k = 5.
- **A structural remark that may help a proof of (E).**
  - Φ_edge depends only on the **chirotope** of the labelled vector configuration: positivity of a 4-set, ι and the cycles are all signs of
    3 × 3 minors. Φ_true does not, since it depends on the α magnitudes.
  - So (E) at fixed k is a finite statement about uniform rank-3 oriented matroids on 2k + 2 labelled elements. At k = 3 it is
    Theorem 29.6; at k = 2 it is 29.5.
  - Two consequences:
    - a search over **chirotopes** (pseudoline mutations), realisable or not, is the natural falsification test for (E). If (E) fails only
      on non-realisable chirotopes, a proof must use realisability, which would be useful to know before a proof attempt;
    - an exhaustive k = 4 check is an enumeration of labelled uniform rank-3 OMs on 10 elements, which is large but structured.
  - P414 (the 5-set rule) is a step in this direction.

---

## 9. Verdicts, errors, and what is proved

| claim | verdict | reason |
|---|---|---|
| 1a Theorem C k = 3–7 | CONFIRMED | own exact R⁴ + planar + Φ_true, 65 vertices |
| 1b V = 11 / V = 9 maps | CONFIRMED WITH FIX | V = 9 stored mirrored (E1): x_v = +U, and vertex 4 is tight with U = Φ_true = 9 |
| 1c K6 = 21 | CONFIRMED | own exact |
| 1d search | NOT CHECKED (cannot be) | nothing saved; float only |
| 2a–2c P407 | CONFIRMED | 360/360 exact values reproduced by own solver |
| 2d L2/L3 | CONFIRMED | P407 k4 #111 |
| 3a–3c P408, (J) evidence | CONFIRMED | 240/240 reproduced, including #35 and #39; (J), J3 hold on all 155 (+18 P407) |
| 4a L1 | CONFIRMED | bookkeeping checked |
| 4b counterexamples | CONFIRMED WITH FIXES | all reproduced exactly; (P2end) has 3 failing search paths, not 2 (E6) |
| 4c interpretation | OPINION, partly wrong | "sparse" mechanism is false for the P1min failures, all at U > k² (E13) |
| 5a implementation of D4 | CONFIRMED | own proof and own geometric check; wording E11, E12 |
| 5b controls | CONFIRMED | own |
| 5c values | CONFIRMED (MILP) | own different formulation agrees on 14 paths; k = 7 Φ_true = 29 exact (new) |
| 5c k = 8–10 | CONFIRMED as bounds | float dual bounds; k = 8: Φ_edge = 44 solved (own MILP), exact Φ_true ≤ 40 (own) |
| 5d P413 | CONFIRMED on the 6 paths rechecked | own; the 445-path sweep itself was not rerun |
| 5e / (E) | EVIDENCE ONLY | — |
| 6 P411 | CONFIRMED WITH FIX | conclusion sound; "identically vanishing" sums are artefacts (E10) |
| 7 process | see §7 | E2–E8 |

**Errors:**
- **E1:** records/1 (B), CLAIMS 1b. V9 map orientation (x_v = +U in Addendum 28's orientation; a missed tight vertex).
- **E2:** records/3 header. Cited 11:16 prereg entries are absent.
- **E3:** prereg P408 note 10:46 vs launch 10:45:00. Unverifiable "before the full run".
- **E4:** records/4 §2 and the prereg 11:39 (AC) test sets. Not run, and not noted; the Theorem C AC claim covers k = 4 only.
- **E5:** records/4 §3. `search409` was not preregistered and not labelled post-hoc.
- **E6:** records/4 §3 and CLAIMS 4b. (P2end) fails on 3 search paths (s1 #1, s1 #7, s2 #2).
- **E7:** records/4 §2. 598 random paths, not 599.
- **E8:** records/4. Prereg predictions not reported.
- **E9:** records/5. "certifies" means MILP-bounded; c1 does not show that the cycle order is right.
- **E10:** records/6, CLAIMS 6b. "15 single-window sums that vanish identically" are sampling artefacts (one refuted exactly).
- **E11:** CLAIMS 5a. "share 5 labels" should be "share 3 labels".
- **E12:** CLAIMS 5a, records/5, records/7. "codimension-2 face" should be "face with 2k − 4 vertices" (Addendum 29's corrected wording).
- **E13:** records/4 §4.1. The failures are not all on sparse paths: all five P1min failures, AC #13 and four P2both failures have U > k².

**PROVED** (exact, independently reproduced; safe to build on):
- **The edge-rule relaxation is valid:** Φ_true ≤ Φ_edge for every generic planar path. There is a short planar proof (§1), and it is
  implied by Addendum 29 (D4).
- Exact Φ_true and U on all 600 P407/P408 paths: (T), J2 and J3 hold on these paths.
- Theorem C k = 3–7: x_v = U = Φ_true = k² at all 65 vertices.
- V = 11 vertex 3 and V = 9 vertex 4: tight with U = k².
- K6 = 21. **k = 7 game-2: Φ_true = 29 (new). k = 8 game-2: Φ_true ≤ 40, so Φ_true ∈ [36, 40] (new).**
- All P409 counterexamples: (P1min), (AC), (P2end), (P2both) are false as universal statements.
- L2 and L3 are false.

**EVIDENCE ONLY:**
- (J), (E), R1\*;
- the search statistics (P406, P413 B, my hunts);
- the Φ_edge values themselves (MILP, floating point, though two independent formulations agree);
- the P411 conclusion beyond the linear window-sum form.

**Are (E) and (J) safe proof targets?**
- **(E): yes, and the better of the two.**
  - It is purely combinatorial (a chirotope statement).
  - Its implementation is now proved to be a relaxation of the true problem.
  - It is tight only on Theorem C-like paths with U = k².
  - It has slack ≥ 3 on all 155 designed U > k² paths, and large float-bound slack on the k = 8–10 game paths.
  - Before investing in a proof, run the cheap kill test: a **chirotope-level** hunt at k = 4, 5 (§8), which may also show whether
    realisability is needed.
  - The gap Φ_edge − Φ_true is up to 6 at k = 6, 4 at k = 7 and at least 4 at k = 8 (44 against ≤ 40), so (E) is a stronger statement than R1\*. It could fail at
    larger k even if R1\* holds.
- **(J): plausible, but the margin is thin at k = 4.** The best U > k² path has slack 3, so J2 holds with margin 1. The evidence comes
  from designed local-search samples, plus my exact hunt in §8. (J) is a statement about real heights with no combinatorial
  reformulation yet, while (E) has one. I would attempt (E) first and keep (J) as a well-supported conjecture.
