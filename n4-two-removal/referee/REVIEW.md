# REVIEW of review-t2-2026-11-28.zip (two-vertex removal on C(V,4))

Referee report, 2026-11-28. Scripts and raw outputs: `referee/` (index in `referee/README.md`).

## 0. Summary

I found **no error in any of the mathematical claims 1–7**, in the definitions, or in the three paper-derived items.
Every claim was reproduced with code written from CLAIMS.md alone (exact integer arithmetic; my own SAT encoder with a
different cardinality encoding and a different solver). What I did find:

- one statement that is weaker than the truth and is tested too weakly (claim 6: the sign is one universal sign, not
  "one per map"; `flux.py` would accept a formula whose sign varied from map to map);
- two small code defects that do not affect any stated result (`exact.py` at degree 0, a no-op in `models.py`);
- several stated results with no log in the bundle, and one missing line in `none_log.txt`;
- loose wording in a few places (section 3).

The attempt to break claim 3 failed: I found no real map on C(V,4), V = 14..20, with every a_j ≥ b+1; the best
I reached is min_j a_j − b = 0 for every V. For V = 14 my one-view SAT test is UNSAT at d = 0..9 and 16..20 and was
stopped undecided at d = 10..15, so claim 3 is neither broken nor proved there.

"Independent" below means: obtained with `referee/ref_core.py` / `referee/ref_sat.py` only, nothing from `ours/`.

## 1. Verdict table

| item | verdict | basis | independent of ours/? |
|---|---|---|---|
| Facet list of C(V,4) (two disjoint cycle edges, V(V−3)/2) | CONFIRMED | exact supporting-hyperplane test on the moment curve, V = 7..13, also with 1–2 vertices removed (4,683 facets; t13) | yes |
| deg independent of u; deg = M_4(v) at every v | CONFIRMED | 190 random integer maps V = 7..12, 6 random u each, every vertex; same on every polytope with 1 or 2 vertices removed that was tried (t01) | yes |
| **Orientation convention, big vs. small polytope** | CONFIRMED | (i) deg = **+**½·lk(−Γ, Γ) with one fixed orientation of S³ and my own linking-number routine, for V, V−1 and V−2 vertices alike (t01; again on 438 maps in t06 via Lemma A, flux and sum formula); (ii) proof, §2.1 | yes |
| Interval argument (degrees form {−m..m}) | CONFIRMED, and no longer needed | argument is sound (§2.2); exact path test (t09); replaced by a direct test "deg ≥ D(V)+1 at every vertex is UNSAT", V = 7..13 | yes |
| D(V) is the maximum for V ≤ 13 (in the relaxation) | CONFIRMED | D(V) SAT, "= D(V)+1" UNSAT and "≥ D(V)+1" UNSAT, V = 7..13; real maps of degree D(V) for V = 7..20 (t11) | yes |
| Claim 1 (Lemma A) | CONFIRMED | proof checked line by line (§2.3); exact: 4,170 (map, j) pairs, c_j = I(−Γ′, Δ_j) with a universal sign; SAT V = 7..10, all d in −D−1..D+1; bound attained by real maps for every V = 7..20 | yes |
| Claim 2 (T2), V = 7..13 | CONFIRMED | all-pairs test UNSAT for every d: V = 7..11 mine; V = 12 only d = 0, 1 mine (stopped, see §6); V = 12, 13 follow from claim 3 | yes (V=12 all-pairs for d ≥ 2: not reproduced, not run with ours either) |
| Claim 2 sharpness (b−1 SAT at V=8: 3; V=9: 6; V=10: 5, 6) | CONFIRMED | same SAT/UNSAT pattern; real maps with every pair ≥ b for V = 7..16 (t11) | yes |
| Claim 3 (T2-adj), V = 7..13 | CONFIRMED | neighbouring-pair test UNSAT for every d = 0..D(V)+1: V = 7..12 mine; V = 13 mine for all 17 degrees d = 0..16 (2,267 s solve time); V = 13 also follows from my one-view runs (all 17 degrees) | yes |
| Claim 4 (T2-view), V = 9..13 | CONFIRMED | one-view test UNSAT for every d = 0..D(V)+1, V = 9, 10, 11, 12, 13 (also true at V = 7, 8); controls b−1: SAT exactly at d = 4, 5, 6 for V = 9 and 10 | yes |
| "claim 4's test is a sub-problem of claim 3's"; "every real map satisfies all clauses" | CONFIRMED | §2.4; plus end-to-end checks of both encoders on real maps (t03, t05) | yes / code reading |
| ours/t2enc.py, ours/views.py: variable numbering, trivial cardinalities | CONFIRMED correct | read; instrumented 42,262 cardinality calls (t05); 309 queries agree with my encoder (t12) | comparison |
| Claim 5a | CONFIRMED | exact: V9 a_0 = 4 = b+1; V11 a_0 = 5 = b+1; window3_V10 a_1 = 5 = b+2 | yes |
| Claim 5b | CONFIRMED | exact: a = [4,5,4,5,4,5,4,5,4,4,5], sum 49 > 44. "True for V = 7..10": UNSAT for every d, own encoder | yes |
| Claim 5c | CONFIRMED | exact: c = [2,3,2,2,2,2,2,2,3,2], a_9 = a_0 = 4 > 3. "True for V = 7, 8, 9": UNSAT for every d, own encoder | yes |
| Claim 5d | CONFIRMED | exact: W=2 (4,4); W=3 (4,5,4); W=4 (5,5,6,5). "W=2 true at V=9", "W=4 true at V=9,10,11": UNSAT for every d, own encoder | yes |
| Claim 6 (flux formula) | CONFIRMED, **sign statement too weak** | exact on 438 maps / 4,170 values of j: a_j = **+** sign det(C_{j−1..j+2})·Σ[(i mod 2) − (o mod 2)] for every map; proof completed (§2.5) | yes |
| Claim 7 (reformulation, sign statement) | CONFIRMED | equivalence argued (§2.6); 3,294 exact identities ℓ(π∖{p_j,p_{j+1}}) = deg(C∖{j, j+1}); s_G = **+** sign det(C_i, C_{i+1}, C_k, C_{k+1}); proof of the sign rule (§2.1) | yes |
| Paper item 1: a_j = c_j + cost of j+1 in the polygon without j | CONFIRMED | identity of definitions; exact on 438 maps | yes |
| Paper item 2: cyclic optimum, neighbouring pairs cost b, others 2b−1 | CONFIRMED for V = 7, 9, …, 21 | signs of all minors certified by interval arithmetic, then exact evaluation (t08). No proof for general V | yes |
| Paper item 3: Σ a_j = 6·deg − lk(−Γ, Γ₃) | CONFIRMED | 3-line proof (§2.7); exact on 438 maps, including V divisible by 3 | yes |
| Attempt to break claim 3, V = 14..20 | NOT BROKEN | §4 | yes |
| UNSAT certificates (DRAT) | NOT CHECKED | neither the authors' nor my solver runs were proof-checked | – |

## 2. Details

### 2.1 Orientation (rule 2) and the sign rule of claim 7 — correct, with a proof
Let the remaining vertices be x_1 < … < x_n and G = {g_1 < … < g_4} a facet. With c the mean of the P_x,
det(P_{g_i} − c) is, up to one fixed sign, the 5×5 determinant with rows (1, P_{g_1}), …, (1, P_{g_4}), (1, c), which
by linearity is the average over x of the Vandermonde determinants V(g_1, …, g_4, x) = [∏_{i<j}(t_{g_j} − t_{g_i})] ·
∏_i (t_x − t_{g_i}). By Gale evenness the last product is > 0 for every other x if G does not contain the cycle edge
(last, first), and < 0 for every other x if it does. Hence ε_G = η·(+1 / −1) in the two cases with a universal η
(I find η = +1; t13). Writing the two edges in cyclic order is the identity permutation in the first case and a
4-cycle (odd) in the second, so **s_G = η · sign det(C_i, C_{i+1}, C_k, C_{k+1})**, on the full polytope and on every
polytope obtained by deleting vertices, with the same η. That is exactly what is needed for deg(C) and deg(C∖S) to be
comparable: both are the Brouwer degree of the vertex map on the boundary of a convex body in the same oriented R⁴.
Checked exactly: the product s_G · sign det(cyclic order) is +1 for every facet of every polytope tested, and
deg = +½ lk for V, V−1, V−2 vertices (never −½). The costs are therefore well defined as stated.

Remark: `ours/lib.py` computes the orientation of a reduced polytope from a *different* point set (the moment curve
re-sampled with V′ points) than section 0 prescribes. By the argument above this gives the same signs; `t2enc.py` and
`exact.py` follow section 0 literally. `t2enc.py` uses floating point for ε_G; I compared 17,388 values (V = 7..14, up
to two vertices removed) with exact rationals: no mismatch.

### 2.2 Interval argument — sound; what depends on it
deg is the degree of the piecewise-linear map ∂C(V,4) → R⁴∖0, P_i ↦ C_i. Along a path of configurations it can change
only when the image of a facet passes through 0, i.e. when a *facet* minor vanishes and the dependency has
coefficients of one sign; a generic path meets these walls one at a time and transversally (their pairwise
intersections have codimension 2 and R^{4V} is connected), and the change is then ±1. With the mirror symmetry this
gives {−m, …, m}. The sentence in CLAIMS.md omits "one wall at a time" and "only facet minors matter" but is right.
Exact test (t09): on rational paths map → random map → mirror map, sampled at 6,000 points, the degree never jumped by
more than the number of facet minors that changed sign, single flips gave steps 0 or 1 only, and every value in [−d, d]
was met.

Only one thing in claims 2–4 depends on it: that d = 0..D(V)+1 covers all degrees ≥ 0, given "d = D(V)+1 is UNSAT".
I removed the dependence: "M_4(v) ≥ D(V)+1 at every v" is UNSAT for V = 7..13 (mode `ge`).
Related remark: Lemma A gives max deg(V) ≤ max deg(V−1) + b(V) without any SAT, and for odd V this is exactly
D(V) = D(V−1) + b. I used this to bound the degree range at V = 14 (d ≤ 15 + 5 = 20).

### 2.3 Claim 1 — proof is right; small omissions
- "at most V − 4 arcs cross S": right. −Γ′ has V − 1 arcs; one lies in S; its two neighbours have an endpoint on S and,
  being shorter than π and not contained in S, do not meet S again. No other vertex −C_k lies on S (4×4 minors ≠ 0).
- alternation: right; the remaining V − 2 arcs form a path between two points of S whose transversal crossings of S
  alternate in direction, and only crossings inside Δ_j count, so each sign occurs at most ⌈(V−4)/2⌉ times.
- degenerate arcs: an arc of −Γ′ cannot touch ∂Δ_j or an edge/vertex of Γ′, because that needs a positive dependency
  among at most four of the C's. The same fact gives the disjointness that the bilinear expansion of lk needs (not
  stated in the proof).
- lk(∂Δ, −∂Δ) = 0 and lk(X, −Y) = lk(−X, Y) = lk(Y, −X): right (the antipodal map of S³ preserves orientation).
- ⌈(V−4)/2⌉ = ⌊(V−3)/2⌋ = b for both parities: right.
- The proof imports deg = ½ lk for Γ **and** Γ′ with the same sign; that is the orientation question of §2.1.
- Exact tests (t06): |c_j| ≤ b and c_j = +I(−Γ′, Δ_j) on 438 maps; the count "V − 4 arcs cross S" is attained.
- **Attained?** Yes, for every V = 7..20: the cyclic optimum (odd V) and the cyclic optimum on V+1 vertices with one
  vertex deleted (even V) have c_j = b for all j (t08, t11). For odd V ≤ 13 this is forced: D(V) − D(V−1) = b.
- The stated SAT test ("UNSAT at bound b for every degree, SAT at b−1") is imprecise: Lemma A is two-sided, so the
  test c_0 ≥ b+1 must also be run at negative degrees. I ran d = −D−1..D+1 for V = 7..10: all UNSAT; the authors'
  code gives the same on that range. At b−1 it is SAT only for some degrees (V=7: 1..3; V=8: −1..3; V=9: 0..6;
  V=10: −3..6), not "for every degree". No log of the authors' runs is in the bundle.

### 2.4 Claims 2–4 (SAT)
My encoder (`ref_sat.py`): GP relations as 16 blocking clauses of length 6 per relation; ε_G from exact rationals;
auxiliary p_G/n_G with full equivalences; a hand-written two-sided totalizer per constraint; Glucose 4.
Before any claim was run it was validated on 34 real integer maps (chirotope fixed by assumptions): all GP clauses
hold and 5,046 cardinality questions are answered exactly as the exact degrees dictate (t03).

Soundness of each test ("every real map satisfies all clauses"): a real counterexample to claim 3 at degree d has
M_4(v) = d at every v and deg(C∖{j, j+1}) ≤ d − b − 1 for every j, and that degree equals M_4(v) at every remaining v;
the GP relations hold for real determinants; all auxiliary variables are defined by equivalences. Same for the
all-pairs, one-view, single-vertex, window, sum and greedy tests. Claim 4's constraints (view 0 only, the V − 2 pairs
avoiding 0) are a subset of claim 3's, so UNSAT transfers; "some pair not containing a given vertex" follows from the
rotation invariance of deg, which holds by the cyclic sign rule of §2.1. ("Its clause set is a subset" is literally
false because auxiliary variables are numbered differently; the constraint set is a subset, which is what matters.)

Results (full table: `referee/out_sat_summary.txt`):

| test | V verified with my own encoder and solver | result |
|---|---|---|
| degrees existing on C(9,4) | 9 | d = 0..6 SAT, 7 UNSAT |
| max degree | 7..13 | D(V) SAT; "= D(V)+1" and "≥ D(V)+1" UNSAT |
| claim 3 (neighbouring pairs) | 7, 8, 9, 10, 11, 12; 13: all 17 degrees d = 0..16 (2,267 s solve time) | UNSAT at every degree run |
| claim 4 (one view) | 7, 8, 9, 10, 11, 12, 13 (d = 0..D(V)+1) | all UNSAT; V = 13: 17 queries, 1,149 s solve time |
| claim 2 (all pairs) | 7, 8, 9, 10, 11; 12 only d = 0, 1 | all UNSAT |
| control all-pairs, b−1 | 8, 9, 10 | SAT exactly at V=8: 3; V=9: 6; V=10: 5, 6 |
| control one-view, b−1 | 9, 10 (also 7, 8, 11) | SAT exactly at d = 4, 5, 6 (V = 9, 10) |
| claim 1 (single vertex) | 7..10, d = −D−1..D+1 | all UNSAT at b |
| beyond the claims: one view at V = 14 | 14, d = 0..9 and 16..20 only | UNSAT (1,574 s); d = 10..15 not decided |

Checked **only** by running the authors' code: nothing. Compared with the authors' code: V = 7..11 (309 queries over
none/adj/view/all/single/win2/win4, both thresholds): 0 disagreements (t12). A sample of 127 of my queries was repeated
with CaDiCaL 1.9.5 on my CNF: 0 disagreements. I did not run the authors' code at V = 12, 13.

Reading of `t2enc.py` / `views.py`: correct. All χ and auxiliary (xnor/AND) variables come from one IDPool and are
created before `top = E.pool.top`; `top` is threaded through every `CardEnc.atleast` call. Instrumented on 42,262
calls: top never decreases, and no cardinality clause uses a variable outside its own inputs and its own fresh range.
Trivially false constraints return `[[]]` and are detected before solving; trivially true ones return no clause; both
branches agree with exact degrees on real maps (273 queries with χ fixed, t05). Cosmetic: `term()` creates the two
final AND gates anew at each call (duplicates, harmless).

Two facts from the controls that the authors may want: at V = 11 the neighbouring-pair test with b−1 is SAT at
d = 6, 7, 8, 10 but UNSAT at d = 9 (both encoders agree); the one-view test with b−1 is SAT there at 6..10.

### 2.5 Claim 6 — true, the proof sketch is sound, the sign is universal
Completion of the proof. Γ = Γ″ + ∂Q_j as chains, Q_j the 4-gon (j−1, j, j+1, j+2). Expanding lk(Γ, −Γ) as in Lemma A
(the same disjointness facts; ∂Q_j and −∂Q_j lie in opposite open hemispheres) gives a_j = lk(−Γ″, ∂Q_j). In the
coordinates x of the basis, the tetrahedron T is the positive orthant with facets F_i = {x_i = 0}. F_3 ∪ F_1 and
F_0 ∪ F_2 are both discs bounded by ∂Q_j (the diagonals (j−1, j+1), resp. (j, j+2), cancel), and with the
orientations induced from ∂Q_j their difference is ±∂T, the sign being sign det(C_{j−1}, …, C_{j+2}) (whether x is an
orientation-preserving chart). Counting intersections of −Γ″ with F_1 ∪ F_3: a passage contributes +1 for leaving and
−1 for entering through an odd facet; counting with F_0 ∪ F_2 gives the same number because every passage has one
entry and one exit. Radial projection takes straight segments to geodesic arcs, and no segment meets an edge of T
(4×4 minors). The closing segment (−C_{j−1} → −C_{j+2}) has x_1 = x_2 = 0 and never enters. ∎
So the sign in claim 6 does not depend on the map. With section 0's conventions and facets numbered x_0..x_3:
a_j = + sign det(C_{j−1}, C_j, C_{j+1}, C_{j+2}) · Σ[(i mod 2) − (o mod 2)], verified exactly on all 438 maps
(7 data maps, the 116 maps of maps_*.jsonl rounded to integers ×10⁹, 315 random integer maps, V = 7..13).
`ours/flux.py` accepts `T.sum(1) == a` **or** `== −a` separately for each map; that tests less than the formula says.

### 2.6 Claim 7 — correct
With u = −C_0 and π = (C_1, …, C_{V−1}), the facets not containing 0 of the full polytope are the pairs of disjoint
edges of π, and those of the polytope without {j, j+1} (0 not in the pair) are the pairs of disjoint edges of π with
p_j, p_{j+1} deleted; by §2.1 the signs are sign det in path order, with the same global sign for both. Conversely any
generic (π, u) gives a map by C_0 = −u. Hence M_4(0) = ℓ(π), the V − 2 = n − 1 reduced degrees are the
ℓ(π∖{p_j, p_{j+1}}), and b = ⌊(n−2)/2⌋. The "global sign convention" is harmless because a reflection changes all ℓ at
once. "Generic" must mean: all 4×4 minors of (p_1, …, p_n, u) are nonzero. Exact test: 3,294 identities, no failure.

### 2.7 Paper-derived items
1. Immediate, as stated. (c_j is defined in section 0 only for deg ≥ 0; here it is used as a signed difference for
   C∖{j}, whose degree may be negative. With Lemma A it gives a_j ≤ b(V) + b(V−1) = V − 4.)
2. True for every odd V = 7..21 with certified signs: degree D(V), all single costs b, all V neighbouring pairs b, all
   other pairs 2b − 1, independent of the gap. I have no proof for general V.
3. Proof: a_j = lk(−Γ″_j, ∂Q_j) = lk(−Γ, ∂Q_j) − lk(−∂Q_j, ∂Q_j) = lk(−Γ, ∂Q_j), and Σ_j ∂Q_j = 3Γ − Γ₃. ∎
   (Γ₃ is three closed polygons when 3 | V.) Exact on 438 maps.

### 2.8 Claim 5 — the maps
My exact evaluation reproduces `data/exact_maps.txt` entry for entry (minors, degree, all c_j, all a_j); output in
`referee/out_t02_claim5.txt`. Notes on wording:
- 5a: the V = 9 and V = 11 maps refute "≤ b" only; "≤ b+1" is refuted by window3_V10 (a_1 = b+2) and also by
  window4_V12 (a_2 = 6 = b+2). As worded the claim is right.
- 5c: the map has eight vertices of minimal cost; the rule fails at j = 0 only. So "for every cheapest vertex" is
  refuted; "for some cheapest vertex" is not refuted by this map (j = 2 works).
- The cost tables stored in maps_9/10/11.jsonl (116 maps) agree with my exact evaluation in every entry.

## 3. Errors, gaps and weaknesses (complete list, however small)
1. Claim 6: "one global sign ± per map" should be one universal sign; `flux.py` tests the weaker statement (§2.5).
2. `ours/exact.py`: `s = 1 if D > 0 else -1` negates all printed costs when the degree is 0. No data map has degree 0.
3. `ours/models.py`: `C=(C if s>0 else C)` is a no-op (the mirror image was presumably intended). Latent: all 116
   stored maps have non-negative degree, so stored `deg`, `c`, `P` are right.
4. `data/none_log.txt` has no line for V = 9. (Mine: 6 SAT, 7 UNSAT.)
5. No logs in the bundle for: claim 1 (mode single), claim 2 (all-pairs, any V), the b−1 controls, 5b for V < 10, 5c,
   5d. I reproduced all of them except the all-pairs test at V = 12 for d ≥ 2.
6. Claim 1's SAT sentence: negative degrees not mentioned; "SAT at b−1" holds for some degrees only (§2.3).
7. Claim 1's proof omits the disjointness needed for bilinearity of lk and relies on the orientation statement (§2.3).
8. Interval argument: stated in one line; needs "facet minors only, one wall at a time" (§2.2). Not needed any more.
9. Claim 4 is stated for V = 9..13; it also holds at V = 7 and 8.
10. "Claim 3 … its clause set is a subset of the all-pairs one": constraint set, not clause set.
11. Claim 2's sharpness is stated only in the relaxation (SAT proves nothing by itself, as section 0b says). Real maps
    with every pair cost ≥ b exist for V = 7..16 (t11), so the bound b is sharp on real maps there.
12. `lib.py` does not implement section 0's orientation literally for reduced polytopes (equivalent, §2.1); `t2enc.py`
    decides ε_G in floating point (verified).
13. Claim 7: "generic" is undefined (§2.6).
14. Paper item 2 is a computation for specific V, not a theorem.
15. Neither side has checked an UNSAT proof. The agreement of two independent encoders and three solvers (CaDiCaL
    1.5.3, Glucose 4, CaDiCaL 1.9.5) on V ≤ 11, and of Glucose 4 with the authors' logs at V = 12, 13, is strong but
    it is not a certificate.

The README's worry about a variable-numbering bug does not apply to the scripts in `ours/` (§2.4).

## 4. Attempt to break claim 3 (V = 14..20)
Three methods; details and every record in `referee/hc_log.txt`, `hc_results.jsonl`, `hcsym_log.txt`,
`out_hc_summary.txt`, `log_p4.txt`.

**(a) Exact, V = 14 only (SAT relaxation, my encoder).** Degree range without the interval argument: max deg on C(13,4)
is 15 and Lemma A gives deg ≤ 15 + b(14) = 20 on C(14,4). Claim 4's one-view test at V = 14: UNSAT for d = 0..9 and
d = 16..20; d = 10..15 not decided in the time I had. So a counterexample at V = 14, if there is one, has degree
10..15. (Degree 15 is SAT in the plain relaxation and realised by a real map.)

**(b) Annealing over real maps, V = 14..20** (`hc.py`). Objective: first the total deficit Σ_j max(0, b+1−a_j), then
the number of pairs above b, with deg ≥ 0 enforced. Moves: one vector perturbed at a random scale (10⁻³..0.5), mixed
with another vector, or redrawn. Starts: the cyclic optimum (for even V the cyclic optimum on V+1 vertices minus one,
which also has every a_j = b); the cyclic optimum on fewer vertices with random vertices inserted; map_average_V11_d8
and map_window4_V12_d8 with random vertices inserted; a random map. Two rounds (55 s, then 120 s + 60 s per start).
The float evaluator was checked against the exact code beforehand, and every reported record was re-evaluated exactly
(all agreed).

| V | b | runs | maps evaluated | largest min_j a_j − b | most pairs above b in a map with min = b |
|---|---|---|---|---|---|
| 14 | 5 | 5 | 0.78 M | 0 | 3 of 14 |
| 15 | 6 | 7 | 0.76 M | 0 | 0 of 15 |
| 16 | 6 | 7 | 0.59 M | 0 | 2 of 16 |
| 17 | 7 | 7 | 0.44 M | 0 | 0 of 17 |
| 18 | 7 | 7 | 0.36 M | 0 | 2 of 18 |
| 19 | 8 | 7 | 0.33 M | 0 | 0 of 19 |
| 20 | 8 | 7 | 0.27 M | 0 | 2 of 20 |

**(c) Maps with cyclic symmetry** (`hc_sym.py`), where a_j is periodic. Period 1 ("torus polygons",
C_i = R^i C_0, R a double rotation of order V): complete enumeration of all rotation pairs. Odd V = 15, 17, 19: 16, 112,
144 generic maps, best a_j − b = 0 (the known optimum and relatives). Even V: every such map has a vanishing minor.
Periods 2..6: annealing from 25–69 generic starts each; best min a_j − b: −1 (V = 15, k = 3), −2 (V = 15, k = 5),
−1 (V = 18, k = 2), −2 (V = 18, k = 6), 0 (V = 20, k = 2). Five of these runs (V = 16 with k = 2, 4; V = 18 with k = 3;
V = 20 with k = 4, 5) stopped on an exactness assertion and gave nothing.

**How hard I tried: moderately.** About 3.5 million evaluated maps, roughly 45 minutes on two cores shared with the
SAT runs. The annealer is weak: for V ≥ 14 it never produced a map with more than 3 pairs above b and none below,
whereas the authors' V = 11 map has 5 of 11. I give this failure little weight. The informative part is (a). A
stronger attack would be to finish (a) at d = 10..15 and, if any is SAT, to realise models as in `ours/models.py`.

## 5. Prior art
Searched (web search and alphaXiv): Bihan's degree papers; "linking number spherical polygon antipodal"; "self-linking
number projective space polygon bound"; "maximal linking number of two polygons with n and m edges"; "maximally
writhed"; the two-vertex-removal statement in several phrasings. I also looked at the authors' public repository
(README and the prior-art section of n4-linking) to see what is already cited.

What I actually read: abstracts and the excerpts returned by the searches, not full papers.
- F. Bihan, *Descartes' rule of signs for the topological degree*, arXiv:2611.34336 (abstract): degree through signs of
  maximal minors; fewnomial bound |deg| < ½·min(M(n,N), M(k,N)), which for n = 4 is of order N²/4. It does not, from
  the abstract, contain a vertex-removal statement. I did not verify the u-independence citation in the paper itself;
  it is elementary (degree of a map of spheres) and I checked it numerically.
- J. Viro (Drobotukhina), *Linking number in a projective space as the degree of a map*, arXiv:math/0405364; O. Viro,
  arXiv:alg-geom/9410030 and math/0005162 (self-linking / encomplexed writhe): the notion ½·lk(Γ, −Γ) is the
  self-linking number of the null-homologous projective knot under Γ. Already cited by the authors' repository.
- Mikhalkin–Orevkov, *Maximally writhed real algebraic links* (Invent. Math. 2019) and sequels: the smooth algebraic
  analogue of the extremal problem (|w| ≤ (d−1)(d−2)/2, extremal links classified). No polygonal version found there.
- Hass–Lagarias, arXiv:math/0211364: writhe versus number of edges of a polygon; they state that the maximal writhe of
  an unknotted n-gon is not known. Diao–Ernst (linking numbers of lattice polygons), DeTurck–Gluck (linking integrals
  on Sⁿ with an antipodal hypothesis), Ackerman–Keszegh–Rote (intersections of two polygons): related, different
  settings.

**Not found**: a bound on lk(Γ, −Γ) for a spherical/projective V-gon in terms of V, Lemma A, or any statement about
removing two vertices. Absence in a one-hour search of abstracts is weak evidence of novelty.

## 6. What I did not do, and where I stopped
- All-pairs test (claim 2) at V = 12: only d = 0, 1 (223 s and 122 s); I stopped it to free a core. V = 13: not run.
- One-view test at V = 14 (outside the claims): d = 10..15 undecided. When I stopped, d = 15 had run about 22 minutes
  and d = 10 about 6 minutes without an answer (d = 9 took 604 s, d = 16 took 480 s, on two shared cores). Not run with
  the authors' encoder.
- No DRAT/LRAT proofs produced or checked.
- The authors' code was not run at V = 12, 13, and `t2sum.py`, `t2greedy.py`, `core.py`, `hunt.py`, `models.py` were
  read but not run (5b/5c/5d were re-derived with my own encoder instead).
- No proof of paper item 2 for general V; no proof of claims 2–4 beyond the computed V.
- Bihan's paper, Viro's paper and the repository's n4-linking proof were not read in full; deg = ½ lk was verified
  numerically (exactly) rather than re-proved.
- Convex hulls were not recomputed by a hull code; the facet list was checked by exact supporting-hyperplane tests.
- The search of §4 is a moderate effort, not an exhaustive one.
