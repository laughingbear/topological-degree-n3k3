# Cold review — "the pentagon chain" (P322), package pentagon-review-2026-12-09

Referee: fresh session, no context beyond the package. Everything below was recomputed with my own code
(scripts in the accompanying zip, `referee-pentagon-2026-12-09.zip`); the shipped scripts were run only for comparison.

## Verdicts

| Claim | Verdict |
|---|---|
| P1 (splitting w_A = w_P + w_Q; hexagon = pentagon + triangle) | **CONFIRMED** |
| P2(a) (L_5(k) = k+1, k = 1..40; chain numbers) | **CONFIRMED** |
| P2(b) (potential 0/1, certificate on every transition, L_5(k) ≤ k+1 for all k) | **CONFIRMED** |
| P2(c) (real pentagon + real columns: sum of gains ≤ k+1) | **CONFIRMED** |
| P3(a) (rung 3: k consecutive columns gain ≤ 2k+2) | **CONFIRMED** |
| P3(b) (octagon: \|lk(A,B)\| ≤ 2m) | **CONFIRMED** (one wording fix, see §6) |
| P3(c) (pentagon: \|lk(A,B)\| ≤ m) | **CONFIRMED** |
| P3(d) (hexagon: (k+1) + ceil(k/2), \|lk\| ≤ floor(3m/2)) | **CONFIRMED** (one wording fix, see §6) |
| P3(e) (\|lk(n-gon, m-gon)\| ≤ mn/4 for n = 4, 6, 8) | **CONFIRMED** |

No number in CLAIMS.md or in the two logs is wrong. I did not find a counterexample to any claim on real vectors.
Two things worth the authors' attention are not errors in the claims: (i) the **unclaimed** conjecture "exact maximum
floor(n/2)·floor(m/2) − [m, n both even]" is false at the level of GP sign maps for the pentagon from m = 9 on (§4),
and (ii) the sign convention of Prop. 25.5 comes out as the *negative* of the standard R^3 convention in my frame (§5, immaterial for the bounds).

## 1. P1 — splitting (CONFIRMED)

Logic. Row i of the octagon A uses only A_0, A_i, A_{i+1}, J, K. For i = 1, 2, 3 these are rows 1–3 of
P = (A_0, A_1, A_2, A_3, A_4). For i = 4, 5, 6 put Q = (Q_0, …, Q_4) = (A_0, A_4, A_5, A_6, A_7); then row j of Q is
(Q_j, Q_{j+1}, J, K) = (A_{j+3}, A_{j+4}, J, K) with replacement vector Q_0 = A_0, i.e. row i = j+3 of A, for j = 1, 2, 3.
The relabelling 0,4,5,6,7 → 0,1,2,3,4 is order preserving, so all ordered determinants (and hence all sign conventions
and all GP relations) carry over verbatim. The hexagon case is the same with Q replaced by the triangle (A_0, A_4, A_5),
whose only row is row 4 of A.

Numerics (`p1_split_test.py`, own sink routine `common.py` written from the definition): 100,000 random columns with random
octagons, cycling through Gaussian / clustered (all 10 vectors within 0.05 of a common direction) / nearly flat
(4th coordinate × 10⁻³) / uniform on S^3: **0 mismatches** of the six row signs against (rows of P) ++ (rows of Q, computed by
the pentagon routine on the relabelled Q with no knowledge of A); hexagon = pentagon + triangle: **0 mismatches** in 100,000.
Observed octagon column gains ranged over −3..3.

## 2. P2(a), P2(b) — independent rebuild of the chain (CONFIRMED)

`p2_chain_rebuild.py`: own enumeration (generic GP-relation checker on integer-coded sign maps; sinks evaluated by applying
the definition literally to each 7-point map, not by hand-derived literals). Every number agrees with CLAIMS.md and
`logs/p322_pentagon_chain.log`:

| quantity | mine | claimed |
|---|---|---|
| 6-point GP sign maps (states) | 3,840 (32 base codes × 120) | 3,840 |
| 7-point GP sign maps (extensions) | 3,486,720 | 3,486,720 |
| state pairs with ≥ 1 extension | 460,800 | 460,800 |
| weights over state pairs (max over extensions) | −2: 28, −1: 14,940, 0: 385,680, 1: 59,188, 2: 964 | same |
| weights over extensions (extra) | −2: 1,440, −1: 233,952, 0: 3,015,936, 1: 233,952, 2: 1,440 | — |
| L_5(k), k = 1..40 | 2, 3, …, 41 (= k+1 for every k) | same |
| least φ ≥ 0 with φ(s') ≥ φ(s) + w − 1 | fixed point after 12 sweeps; values 0: 3,270 states, 1: 570 states | same |
| transitions violating the certificate | 0 | 0 |

Hence sum of weights over any k-step walk ≤ k + max φ − min φ = k + 1. Shipped `p322_pentagon_chain.py` rerun: identical output.

## 3. P2(c) — max over extensions, free start, state after a step (CONFIRMED)

Logic, checked line by line:
* A real pair of consecutive columns (c_{t−1}, c_t) with the pentagon gives one real 7-point sign map; it satisfies all 105
  GP relations of the 7-set (real determinants), so it is one of the enumerated extensions; its restrictions to
  {0..4, J} and {0..4, K} are GP maps, hence states; its real gain is the weight of that extension, which is ≤ the maximum
  over extensions with the same (s, s'). So the real walk is a walk in the chain with step weights ≤ chain weights. Taking
  the maximum is the right object for an *upper* bound (it would be wrong for a lower bound, which is not claimed).
* "Free start": the max-plus iteration starts from f ≡ 0 on all 3,840 states, i.e. no assumption on the state before c_0,
  and the potential bound k + φ(s_k) − φ(s_0) ≤ k + 1 uses only φ ≥ 0 and max φ = 1, again for any start.
* State after a step: the sign map on {A_0..A_4, c_t} is the restriction of the 7-point map to {0..4, K}; renaming K → J
  keeps the order 0 < 1 < 2 < 3 < 4 < J (J, K are the two largest labels), so every sorted 4-subset and every permutation
  sign is unchanged. The same map is the restriction to {0..4, J} of the next step's 7-point map, so the walk chains.
* Only the 7-sets {A_0..A_4, c_{t−1}, c_t} need to be in general position; the whole-sequence hypothesis in P2(c) is
  stronger than needed (harmless).

Numerics (`p2c_real_steps.py`): 300,000 real steps in five families (Gaussian; clustered; nearly flat; both columns near A_0;
K within 0.02 of J): real sign maps were always GP states (0 failures), **0 missing transitions, 0 steps with real gain >
chain weight, 0 violations of φ(s') ≥ φ(s) + gain − 1**. Slack (chain weight − real gain): 0 in 279,354 steps, 1 in 19,768,
2 in 878. 12,000 real walks (k = 2, 3, 5, 8, 13, 21): state-after = state-before on every step, no total above k+1
(largest real totals seen: 1, 2, 3, 3, 3, 4).

## 4. Second method — own SAT encoder (CONFIRMED, and extended)

`my_sat.py` (all 3-term GP relations on every 6-subset of all points, each as 16 blocking clauses — no equality variables;
sinks as exact 5-literal conjunctions of both signs; cardinality by sequential counter). `sat_batch.py`, `sat_extra.py`.

* Pentagon windows: maximum **k + 1 for k = 1..8** (SAT at k+1, UNSAT at k+2 in every case; ≤ 2 s each).
* Pentagon closed m-gons: **2, 4, 4, 6, 6, 8 for m = 3..8** (as claimed), and **9, 10, 11 for m = 9, 10, 11**
  (SAT at m, UNSAT at m+1). So on GP sign maps the bound of P3(c) is attained for m = 9, 10, 11, and the unclaimed
  conjecture floor(n/2)·floor(m/2) = 2·floor(m/2) fails for odd m ≥ 9 *at the sign-map level*. Whether these sign maps are
  realisable by real vectors is open: my hinge-loss realiser (`realize.py`, 170 restarts) reached 964 of 1,001 determinant
  signs for one m = 9 model and no more, which proves nothing either way. (The same realiser realises the m = 5, gain-4
  model in one restart.) The authors' conjecture should therefore be stated for real polygons only, and the pentagon case
  m ≥ 9 needs a realisability argument before it is believed.
* Rung 3 (octagon base, rows 1–6) windows: maxima **3, 6, 7, 10, 11, 14, 15, 18 for k = 1..8** (UNSAT at value+1; so
  "gain ≥ 2k+3" is UNSAT for k = 1..8); bound 2k+2 exact at even k, one above at odd k, as claimed.
* Closed octagon m-gons on GP sign maps (extra): **4, 7, 8, 11 for m = 3..6** and ≥ 12 for m = 7 (the m = 7, 8 UNSAT
  runs were not finished) — all ≤ 2m, equal to floor(n/2)·floor(m/2) − [both even] where finished.
* Shipped `p320_cyclic_sat.py`, rerun on the same 24 pentagon cases: output identical to `logs/p322_pentagon_sat.log`
  (also: closed m = 9 gives SAT at 9, as my encoder does).

## 5. Numerical attack on real vectors (no break found)

`search_real.py` (random restarts: Gaussian, bunched near A_0, Hopf-winding seeds; simulated annealing on single-vertex
moves, 120–150 s per case on a shared 2-core box). `lk_tools.py` computes the linking number of geodesic polygons on S^3
**without sinks**: stereographic projection from a random pole (orientation-preserving frame), great-circle arcs sampled
into 240–300 segments, then (i) the exact signed crossing count of the two polylines in a random planar projection and
(ii) the Gauss double sum; the two agree with each other and across two random frames in every reported case.

Calibration (`lk_calib.py`): Hopf-type pairs (A winding p times round one great circle, B winding q times round the
orthogonal one) give |lk| = pq as they must, and on 599/599 random (octagon, m-gon) pairs the identity
**S(A, B) := Σ_q w_A(B_q, B_{q+1}) = −lk(A, −B)** held, with lk in the standard R^3 Gauss convention of my frame.
So Prop. 25.5 is confirmed numerically up to a global sign (the "fixed orientation convention" of CLAIMS.md is the
opposite of mine — of no consequence for |lk|).

Largest values found on real vectors (every best configuration re-verified by the crossing count):

| octagon vs closed m-gon | m=3 | m=4 | m=5 | m=6 |
|---|---|---|---|---|
| largest \|lk\| found (real) | 3 | 6 | 6 | 8 |
| bound 2m | 6 | 8 | 10 | 12 |
| sign-map maximum (SAT) | 4 | 7 | 8 | 11 |

(m = 7, 8 runs did not finish within the budget.)

| pentagon vs closed m-gon | m=3 | m=4 | m=5 | m=6 | m=7 | m=8 |
|---|---|---|---|---|---|---|
| largest \|lk\| found (real) | 2 | 4 | 4 | 5 | 6 | 6 |
| bound m | 3 | 4 | 5 | 6 | 7 | 8 |
| sign-map maximum (SAT) | 2 | 4 | 4 | 6 | 6 | 8 |

| octagon window, k+1 columns | k=2 | k=3 | k=4 | k=5 | k=6 | k=7 | k=8 |
|---|---|---|---|---|---|---|---|
| largest real total found | 5 | 6 | 7 | 8 | 10 | 9 | 12 |
| bound 2k+2 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
| sign-map maximum L_3(k) | 6 | 7 | 10 | 11 | 14 | 15 | 18 |

Nothing exceeded a bound; the annealer does not even reach the sign-map maxima, so the gap between "largest found" and the
bound says nothing about tightness on real vectors (see §7 for the realisation attempts).

## 6. P3(b)–(e): the written arguments

* (b) Laps: walking round B r times is a sequence of rm consecutive real columns (c_0 = B_0, …, c_{rm} = B_0), each
  consecutive pair with A in general position; P3(a) gives r·S ≤ 2rm + 2, S = lk(A, −B) an integer, so S ≤ 2m + 2/r → S ≤ 2m.
  Mirror: a reflection of R^4 negates every χ, turns a sink of sign g into a sink of sign −g, hence S ↦ −S, giving
  S ≥ −2m (reversing the orientation of B does the same). "−B is arbitrary" is right (B ↦ −B is a bijection on polygons).
  Removing general position: lk is locally constant on pairs of disjoint closed curves; a generic small move of the vertices
  keeps disjointness and makes every 4 of the n+m vectors independent, and general position in that sense already forces
  disjointness (an intersection point of arcs (A_i, A_{i+1}) and (B_q, B_{q+1}) is a linear dependence of those 4 vectors).
  **Wording fix:** the statement should say the polygons are well defined — no two consecutive vertices antipodal (otherwise
  "the" geodesic edge is not defined); with that, "A and B disjoint" is the only hypothesis. "In particular in R^3" is
  correct: x ↦ (x, 1)/|(x, 1)| maps straight polygons to geodesic polygons in an open hemisphere, diffeomorphic to R^3,
  preserving lk.
* (c) Same with k + 1: r·S ≤ rm + 1 → S ≤ m.
* (d) Triangle row: by the five sink literals, a sink of sign g at column (J, K) of the triangle (T_0, T_1, T_2) needs
  χ(T_0, T_1, T_2, J) = g and χ(T_0, T_1, T_2, K) = −g, i.e. the column crosses the hyperplane of the triangle in direction g.
  Along a path c_0, …, c_k the crossings of a fixed hyperplane alternate in direction, so at most ceil(k/2) columns are
  sinks of sign +, at most ceil(k/2) of sign −, and |Σ row 4| ≤ ceil(k/2). **Wording fix:** "pierced alternately" should be
  "the crossings of the triangle's hyperplane alternate in direction" — consecutive *sinks* need not alternate when non-sink
  columns lie between them, but the bound only needs the crossings. Arithmetic: r·S ≤ (rm + 1) + ceil(rm/2) ≤ 3rm/2 + 3/2,
  so S ≤ 3m/2 + 3/(2r) → S ≤ floor(3m/2). (At k = 1 the window bound 3 exceeds the true single-column maximum 2; fine for a bound.)
* (e) n = 4: rows 1 and 2 cannot be sinks of the same sign in one column (row i of sign g forces χ(0, i+1, J, K) = −g, row i+1
  of sign g forces χ(0, i+1, J, K) = +g — this holds for any two adjacent rows of any base), so |w| ≤ 1 per column and
  |lk| ≤ m = 4m/4. n = 6: floor(3m/2) ≤ 6m/4; n = 8: 2m = 8m/4. Correct. (The adjacent-row fact also gives the trivial
  |w| ≤ ceil((n−2)/2) per column for any n, consistent with the observed ranges −2..2 for the pentagon, −3..3 for the octagon.)

## 7. Scope: which relations P3(a) needs; the NOT-claimed list

P3(a) uses, for each step t, exactly the 3-term GP relations on the two 7-point sets {A_0, A_1, A_2, A_3, A_4, c_{t−1}, c_t}
and {A_0, A_4, A_5, A_6, A_7, c_{t−1}, c_t} (105 relations each; nothing relating {A_1, A_2, A_3} to {A_5, A_6, A_7}, nothing
between non-consecutive columns). Any sign map on the points of an octagon and a column sequence satisfying these relations
obeys the bound; in particular every sign map satisfying ALL GP relations, and every real configuration. So P3(a) is a
statement about real configurations / full GP sign maps (and more), not about a relaxation with fewer relations — the
"NOT claimed" line about G_3 is correctly cautious: it is stronger, not weaker, than a statement about G_3 would be, but it
says nothing about G_3 itself. The rest of the NOT-claimed list is right; the only item I would amend is the conjectured
exact maximum (§4): it must be stated for real polygons, since GP sign maps violate it for the pentagon at m = 9, 10, 11.

Other remarks on CLAIMS.md: none wrong. Minor: P2 lists "state pairs 460,800" as both the number of pairs and the number
of chain transitions (they are the same thing, fine); the hypothesis "every 4 of the vectors involved independent" in
P2(c) can be weakened to each 7-set; P1's "elementary" is justified.

Realisation attempts of the SAT extremal sign maps (`realize.py`, `multi_models.py`): see the addendum at the end for what
finished; a non-realised model proves nothing about real tightness.

## 8. Literature (brief)

I found no published proof of |lk| ≤ mn/4, of |lk| ≤ 2m for an octagon, or of |lk| ≤ m for a pentagon.
* J. Hsu, "On relating linking number and stick number" (CSUSB REU report, 2014): Prop. 4.3.1, lk(L) < mn/2 for an m-stick
  and an n-stick component, via the Gauss integral split into mn edge pairs each contributing < 1/2 (spherical-quadrilateral
  area < 2π); it sets "improve by a factor 1/2" (i.e. mn/4) as a goal, not a theorem or a stated conjecture.
* G. T. Jin, "Polygon indices and superbridge indices of torus knots and links" (JKTR 1997): stick numbers of torus links
  T(p, q), 2 ≤ p < q ≤ 2p, equal to 2q, via superbridge index; gives lower bounds (e.g. T(2,4): two quadrilaterals with lk 2)
  but no upper bound on lk in terms of edge counts. Johnson–Mills–Trapp (2013) extend to 2p < q ≤ 3p.
* E. Karadayi, "Topics in random knots and R-matrices from Frobenius algebras" (USF dissertation, 2010): random knots in the
  cube (determinant invariant) — not about this bound; the related Arsuaga–Blackstone–Diao–Karadayi–Saito 2007 paper is
  about linking of *random* polygons.
* Related but different: Diao–Ernst "Upper bounds on linking numbers of thick links" (JKTR 2002) — lattice/thick polygons,
  order n_1·n_2^{1/3}; Burkholder–Harrell–Leake (Rose-Hulman REU 2021) — maximum linking number of monotone polygons in
  *book embeddings* only; Panagiotou–Millett–Lambropoulou 2010 and Flapan–Kozai 2016 — mean (squared) linking numbers.
The trivial crossing bound (each edge pair crosses at most once in a projection) gives lk ≤ mn/2 as well; mn/4 would be a
genuine factor-2 improvement, and I could not find it in print, including on arXiv up to today.

## Files in the zip
`common.py`, `p1_split_test.py` (+ `p1_split.out`); `p2_chain_rebuild.py` (+ `.out`); `p2c_real_steps.py` (+ `.out`);
`my_sat.py`, `sat_batch.py`, `sat_extra.py` (+ `sat_*.out`); `lk_tools.py`, `lk_calib.py`, `search_real.py` (+ `search_*.out`,
best configurations `best_*.npy`); `realize.py`, `multi_models.py` (+ outputs, SAT models `model_*.json`); shipped-code reruns
`shipped_*.out`. Python 3, numpy, scipy, python-sat (CaDiCaL 1.5.3).

## Addendum: realisation attempts (inconclusive)
Hinge-loss realiser with random restarts (`realize.py`): realises the pentagon/5-gon gain-4 SAT model in one restart
(all 210 signs), but reached only 323–326 of 330 signs for the octagon k = 2 window gain-6 models (4 distinct SAT models
tried) and the closed octagon/3-gon gain-4 model, 692/715 for the k = 4 window gain-10 model, 485/495 for the closed
octagon/4-gon gain-7 model, and 964/1,001 for the pentagon/9-gon gain-9 model. The annealer on real vectors likewise
stopped below the sign-map maxima (octagon/3-gon: 3 vs 4; window k = 2: 5 vs 6). Whether the bounds 2k+2 (even k) and
2m, m are attained by real configurations is therefore not settled by this review in either direction; the bounds themselves
are confirmed regardless.
