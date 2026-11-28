# REVIEW — review-2026-11-28 (topological degree, n = 4)

Referee: Claude (cold review, no context beyond the archive). Date of review: 2026-11-28.
All referee code and raw outputs are in `referee/`. Nothing in `ours/` was imported, copied or run; I read
`ours/wsat.py`, `ours/fastenc.py` and `ours/neigh10.py` only after my own encoder and controls were finished, to look
for hidden assumptions. Comparisons are against the files in `ours_results/`.

**Bottom line.** I could not break any claim. Every computational statement I re-ran came out the same, with a
different encoder (own totalizer, own GP clause generator), a different solver (CaDiCaL 1.5.3), every answer recorded,
no time-outs or unknowns, and own-checked RUP proofs for the central UNSAT answers. The link bound (your n = 3 theorem)
turned out to change **no answer at all** in 219,011 pairs of recorded queries. What I did find are gaps between what was
computed and what is stated (section "Errors and weaknesses"); the most important is that N1/A1 are claims about all
degrees but only one or two degrees were asked, which needs a short lemma (given below) or the extra queries (done).

**Where I stopped.** Items A to F were all run to completion. Two things are partial and are marked as such below:
the re-check of your 11-26 sweep (7,973 + 39 + 6,000 of 247,882 spheres) and the proof check at degrees 7 and 8 on the
neighbourly 10-vertex spheres (150 of 3,537; degree 9 has a checked proof on all 3,540).

## 1. Verdict table

| Claim | Verdict | Basis | Independent? |
|---|---|---|---|
| C-a (three complexes are neighbourly 3-spheres, f = (10,45,70,35)) | CONFIRMED | closed pseudomanifold, all vertex links 2-spheres, shelling found and re-verified from the definition, H = (Z,0,0,Z) by Smith normal form; identical to `neighbourly_10[73, 943, 74]` | yes |
| C-b (all 210 minors nonzero) | CONFIRMED | exact integers, two determinant routines | yes |
| C-c (n_k; \|W\| = 36 > 35 on 73 and 943) | CONFIRMED | n_k = (8,4,5,4,8), (8,4,7,4,8), (8,3,5,3,8) at 1,873 / 1,997 / 1,993 generic u, exact | yes |
| "\|4·deg + X\| ≤ F on neighbourly spheres" is false at V = 10 | CONFIRMED | follows from C | yes |
| S1, S2 (identity), S3 | CONFIRMED | proof checked (section 3); 0 failures in 4,250 vertex checks on 496 integer maps on 38 spheres, \|deg\| up to 17 | yes |
| S2 (bound \|w_v\| ≤ ⌊(3d_v−8)/4⌋), applicability of the n = 3 theorem to links | CONFIRMED as mathematics (proof read) | the Gauss–Bonnet proof in `note/D33.tex` uses nothing but an oriented simplicial 2-sphere and independence of the three vectors of each triangle; never violated in 4,250 links, attained in 173 | proof read, not re-derived by machine |
| "UNSAT ⇒ no vertex map of that degree" (section 2) | CONFIRMED | follows from S1 (and S2 if the link bound is used); 477 positive controls | yes |
| N1 (\|deg\| ≤ 8 on all 3,540; degree 9 UNSAT) | CONFIRMED | all 3,540, every degree 0..22 and −1..−22, with and without link bound; RUP proof checked for degree 9 (no link bound) on all 3,540 | yes |
| N2 (table of largest SAT degree) | CONFIRMED, and sharpened | V = 6..9: 1; 3; 3,3,3,3; 5 on 38 and 6 on 12. V = 10: exactly 6 on 2,896 (you state "≤ 6"), 7 on 641, 8 on {73, 74, 943} | yes |
| N3 (max \|deg\| = 8 for neighbourly V = 10) | CONFIRMED | N1 + C | yes |
| Lists are what they claim | CONFIRMED | every member of every list is a shellable closed pseudomanifold; pairwise non-isomorphic; counts by f-vector for V = 10 equal Lutz's Table 2 row by row | yes (nauty also used by you; own canonical form for all lists except the 247,882) |
| Benchmarks 1, 2, 5, 39, 1,296, 247,882 and 3,540 | CONFIRMED | Lutz, arXiv:math/0604018, Tables 1 and 2 (read today) | — |
| Benchmark 50 neighbourly at V = 9; 431 polytopal at V = 10 | CONFIRMED | Datta's survey arXiv:math/0701735 Thm 5.16; Firsching's table (page.mi.fu-berlin.de/moritz/polytopes) | — |
| Benchmark 4 neighbourly at V = 8 | NOT CHECKED | no source found in the time; consistent with the 39-list | — |
| P1 (8/11/16 SAT, 9/12/17 UNSAT) | CONFIRMED | own exact hull, f-vectors as stated; degrees 8, 11, 16 of the given C recomputed exactly | yes |
| P2 (C(V,4), V = 9..13: 6, 6, 10, 10, 15; next UNSAT) | CONFIRMED (SAT statement) | Gale evenness cross-checked with an exact hull | yes |
| P2, remark "optimal on the cyclic polytope itself" | CONFIRMED for V = 9, 11, 13; NOT ESTABLISHED for V = 10, 12 | see weakness W-3 | — |
| P3 (10 / 14 / 18 UNSAT) | CONFIRMED | plus exact degree 9 / 13 / 17 of the published maps | yes |
| A1 (all 1,343 spheres) | CONFIRMED (SAT statement) | 0 differences from both of your result files; every degree asked | yes |
| A1, "agree with the exact values" for V ≤ 8 | NOT CHECKED | only V = 9 (degree 6 on C(9,4)) was recomputed | — |
| A2 (β maxima −2, −1, −1, −0.2) | CONFIRMED as arithmetic on A1 | they are upper bounds on β, see weakness W-4 | yes |
| A3 (degree 7 UNSAT on the 154 spheres with E ≤ 31) | CONFIRMED | largest SAT degree there is 5 (3 spheres), 4 (100), 3 (51); RUP proofs checked | yes |
| Edge numbers of the 39 spheres of `sat8_idx.json` | CONFIRMED | 39: 2, 40: 4, 41: 9, 42: 9, 43: 8, 44: 4, 45: 3 — all ≥ 39 | yes |
| "max β = 1/3 at V = 10" | CONFIRMED where re-run, rest NOT CHECKED | depends on the 11-26 sweep; I re-ran E ≤ 35 completely (7,973 spheres), the 39, and a random 6,000; see section 6 | partly |
| W1 | CONFIRMED | all degrees −T−1..T+1 (not only −dmax..dmax), with and without link bound | yes |
| W2 | CONFIRMED | same | yes |
| Identification of \|deg\| with Bihan's Thm 1.3; Hattori–Masuda citation | NOT CHECKED | arXiv page could not be fetched (rate limit); the facts used are proved directly in section 3 | — |

## 2. Claim C

Script `A_certificates.py`, output `out_A_certificates.json`. Entirely independent, exact integers.

| | sphere 73 | sphere 943 | sphere 74 |
|---|---|---|---|
| facet list equals `neighbourly_10[idx]` | yes | yes | yes |
| f-vector | (10,45,70,35) | same | same |
| every triangle in exactly 2 facets, strongly connected, orientable, 10 vertex links are 2-spheres | yes | yes | yes |
| shelling found, then re-verified from the definition | yes | yes | yes |
| integer homology H_0..H_3 | Z, 0, 0, Z | same | same |
| my orientation equals your `eps` | yes | yes | yes |
| zero minors out of 210 | 0 | 0 | 0 |
| smallest \|minor\| | 10 | 1,752 | 61 |
| facets with s_G = +1 / −1 | 32 / 3 | 33 / 2 | 31 / 4 |
| generic u tested (generic for all 120 triples) | 1,873 | 1,997 | 1,993 |
| distinct n_k seen | 1: (8,4,5,4,8) | 1: (8,4,7,4,8) | 1: (8,3,5,3,8) |
| W = 4·deg + X | 36 | 36 | 35 |

The u included 500 small vectors (entries in −5..5) and 500 of the form ±10⁶·C_v + small, i.e. close to the special
positions. A shellable closed pseudomanifold is a sphere, so (C-a) does not rest on the homology computation.
So |W| = 36 > F = 35 on spheres 73 and 943: confirmed. On sphere 74, W = 35 = F.

## 3. Claim S

### 3.1 The argument, checked

I checked the argument and it is correct. Written out with the points where genericity is used:

* **n_k does not depend on u** (you cite Hattori–Masuda; that paper is about lattice multi-fans, and I did not read it.
  A direct proof is five lines, so the citation is not needed). The coordinates of u in the basis C_G change sign only
  when u crosses the hyperplane spanned by a triangle τ of K. τ lies in exactly two facets G = τ∪{a}, G′ = τ∪{b}. On the
  wall u has the same τ-coordinates in both; say m of them are negative. If C_a and C_b are on opposite sides of the
  wall, then s_G = s_G′ (coherence of o) and one facet has k = m, the other k = m+1, and they swap: n_m and n_{m+1} are
  unchanged. If they are on the same side, s_G = −s_G′ and both have the same k before and after: they cancel in every
  n_k. Only "u not in the span of a triangle of K" is needed. n_k(u) = n_{4−k}(−u) gives n_0 = n_4, n_1 = n_3.
* **S1.** Put u = −C_v + εw. For G ∋ v the C_v-coordinate of u is −1 + O(ε) < 0, so k ≥ 1. For G ∌ v the coordinates of
  C_v in basis G are quotients of minors containing v, all nonzero, so for small ε the sign pattern of u is minus that
  of C_v; k(u,G) = 0 iff k(C_v,G) = 4. Hence deg = M_4(v). The only hypothesis is that the minors are nonzero.
* **S2, S3.** Put u = +C_v + εw. For G ∌ v, k(u,G) = k(C_v,G). For G = {v}∪τ the C_v-coordinate is positive and the
  τ-coordinates are ε times the coordinates of w mod C_v in the basis (C_t mod C_v), so k(u,G) is the k of the link map
  at w̄, with sign s_G. So n_0 = M_0(v) + w_v and n_3 = M_3(v) + (link n_3) = M_3(v) + w_v. The 3×3 minors of the link
  map are the 4×4 minors containing v, so the link map is generic. The sign of w_v depends on how "induced
  orientation" is read; since only |w_v| enters clause (b), this is harmless. (In my code w_v is *defined* as
  Σ_{G∋v} s_G·[w̄ in the cone of τ̄]; I checked that this is independent of w̄ and equals, up to one global sign per
  vertex, the degree of an explicitly projected 3-dimensional map with its own coherent orientation.)
* **The n = 3 bound on the link.** I read the proof of Theorem 1 in `note/D33.tex` of your repository. After its
  "Reduction" paragraph it uses only: an oriented simplicial 2-sphere with V vertices and 2V − 4 triangles; the three
  vectors of every triangle independent (so every spherical triangle is non-degenerate with angles in (0, π)). The
  steps 4π·deg = Σ σ_t·Area, Area = angle sum − π, Σ of signed angles at v = 2π·w_v, 2w_v ≤ pos_v − 1, Σ_v pos_v = 3p
  are all correct and give 4·deg ≤ p + V − 4 ≤ 3V − 8. Nothing refers to the Newton polytope. It therefore applies to
  the link of v (d_v vertices, vectors in R⁴/R·C_v). d_v ≥ 4 always, and d_v = 4 gives the bound 1, which is right.
  I did not review the lower-bound part of that note (not used here).
* **An identity used in W1 but not listed in Claim S:** Σ_v w_v = W. Proof: evaluate every w_v at the same generic u;
  a facet with k(u,G) = 0 is counted at its 4 vertices, a facet with k = 1 at exactly one vertex (the one carrying the
  negative coordinate), others never; so Σ_v w_v = 4n_0 + n_1. Tested below.

### 3.2 Exact tests

Script `B_identities.py`, output `out_B_identities.json`. 38 spheres: 21 from `spheres.json` (V = 5..9), 5 from the
neighbourly lists V = 8, 9, 6 neighbourly with V = 10, sphere 101272, the two record spheres (V = 12, 14) and the three
polytope boundaries (V = 10, 12, 14); 23 of the 38 are not neighbourly. 496 integer maps (uniform, small-entry, and
"clustered" maps; plus the three certificates and six high-degree maps: degree 9, 13, 17 from your public repository
and 8, 11, 16 from `data/`). 491 of the 496 maps have facets of both signs. Degrees seen: −2..2 and 8, 9, 11, 13, 16, 17.

For each map: n_k at up to 12 generic u (always one value), n_0 = n_4, n_1 = n_3; for each of the 4,250 (map, vertex)
pairs: link n_k at 4 directions (always one value), an independent 3-dimensional computation of |w_v|, then
S1, S2, S3, the companion identities M_1(v) = X − n_1(link), M_2(v) = n_2 − n_2(link), the link bound, and Σ_v w_v = W.

**Failures: 0.** The link bound was attained 173 times (e.g. |w_v| = 6 at d_v = 12, 5 at d_v = 10 and 11, 4 at d_v = 8
and 9) and never exceeded.

## 4. The relaxation, and my encoder

`sat.py`. Variables x_S for the 4-subsets. GP clauses generated from the three-term relation with my own sign
bookkeeping (the relation itself is tested exactly on random integer matrices in `C_controls.py`); 16 clauses per
(pair, 4-set), 50,400 for V = 10. Indicators "all coordinates of C_v in basis G negative / positive, and χ(G) = ±"
by Tseitin ANDs; M_4(v) = d and d − B_v ≤ M_0(v) ≤ d + B_v through my own totalizer (both directions), thresholds
passed as assumptions. Solver: CaDiCaL 1.5.3 (python-sat `cadical153`), unbounded `solve`, so the only possible
answers are sat / unsat; a third column would have been recorded as `unknown`: there are none.

**Soundness.** I looked for the hidden assumptions you list and found none:
* orientation: my orientation routine reproduces your `eps` on the certificates; the relaxation is invariant under
  χ → −χ, which sends d to −d (a reflection of R⁴). I did not assume this: for every sphere in the runs N, A1, A3 and
  the 39, the degrees −1..−T−1 were asked as well and the answers are mirror images in all cases (0 exceptions).
* which facets are counted: M_k(v) runs over facets not containing v, in the proof and in both encoders.
* vertices of low degree: d_v = 4 gives B_v = 1, correct.
* the sign of deg: see first item.

**Positive controls (rule 4).** `C_controls.py`, `C_controls2.py`: 477 real integer maps, chirotope fixed to the real
one, all degrees in a window asked with and without the link bound. Required: SAT at the exactly computed degree and
at no other. Result: **477 of 477**. They include the three certificates (also reflected, degree −8, and also with
Glucose 4 and MiniSat 2.2), the three polytope maps (8, 11, 16), the degree-9, 13 and 17 maps, cyclic maps of degree
6, 10, 15, and 456 random maps on spheres from all lists (exact degrees −2..2). So the encoder is not "UNSAT for
everything": it accepts every real map at its true degree, up to degree 17.
A separate control for the link-bound clauses (`C_controls3.py`): with the certificate chirotopes fixed, "M_0(v) = m" is
SAT exactly for m equal to the exact M_0(v), for all 30 vertices and m = −6..12 (570 queries, 0 wrong; the exact link
degrees on sphere 73 are six 4's and four 3's, sum 36 = W). So those clauses are live; they are merely never decisive.
The W-encoder has its own controls (section 8).

**Proofs.** I could not install drat-trim (the environment refused fetching and compiling it), so I wrote a forward
RUP checker (`rup.py`, two watched literals; tested: accepts real proofs of pigeonhole formulas from three solvers,
rejects a corrupted proof and a proof for a satisfiable formula). Proofs were produced by Glucose 3 on the CNF of my
encoder with the degree as unit clauses, and checked:

| run | queries | UNSAT with checked proof |
|---|---|---|
| degree 9, no link bound, all neighbourly V = 10 | 3,540 | 3,540 |
| first UNSAT degree (largest SAT + 1), no link bound, neighbourly V = 10: a random 150 of the 3,537 (123 at degree 7, 27 at degree 8) | 150 | 150 |
| first UNSAT degree, no link bound, all spheres V ≤ 9 | 1,343 | 1,343 (one of them trivially: V = 5 at degree 2) |
| degree = largest SAT + 1 (4, 5 or 6), no link bound, the 154 spheres with E ≤ 31 | 154 | 154 |
| special: 73/74/943 at 9 (link) and 10 (no link); six other neighbourly spheres at 8; 101272 at 10; V12 at 14; V14 at 18 | 21 | 21 |

The proofs are short (degree 9 on the 3,540: between 23 and 172, median 62, learnt clauses), so these UNSAT answers are easy
for a solver and the time-out question of section 8 of CLAIMS.md does not arise for them. With the lemma of section
5.1, a proof at the first UNSAT degree settles all larger degrees.

## 5. Claim N

`run_sweep.py neigh6..neigh10`, `analyse.py neigh`; outputs `out_sweep_neigh*_cadical153.jsonl` (one line per sphere,
every answer). **All 3,540 spheres were done, not a sample.** For each sphere every degree d = 0..T+1 was asked with
and without the link bound, and −1..−T−1 with it (T = 21 for neighbourly V = 10: the number of facets missing a vertex;
beyond T the query is trivially UNSAT).

| V | spheres | largest SAT degree (identical with and without link bound) |
|---|---|---|
| 6 | 1 | 1 |
| 7 | 1 | 3 |
| 8 | 4 | 3, 3, 3, 3 |
| 9 | 50 | 5 on 38, 6 on 12 |
| 10 | 3,540 | 6 on 2,896; 7 on 641; 8 on 3 (indices 73, 74, 943) |

* Degree 9 and every degree 10..22: UNSAT on all 3,540, with and without the link bound. No unknowns.
* On every sphere the set of SAT degrees is the full interval [−max, max].
* Comparison with `ours_results/neighbourly10_maxdeg.json`: 10,617 answers recorded there (9,973 unsat, 644 sat);
  **0 differ** from mine. (Your loop stops at the first SAT, so degree 7 was not asked on 73, 74, 943; it is SAT.)
* Second solver: Glucose 4.1 with my encoder, degrees 7..22: 113,280 answers, 0 differences from the CaDiCaL run.
* `C(10,4)` is index 0 of `neighbourly_10.json`; its largest SAT degree is 6 (agrees with P2).
* The three neighbourly members of `sat8_idx.json` (21415, 32923, 48632) are isomorphic to 74, 73, 943: the two
  sweeps (11-26 on all spheres, 11-28 on the neighbourly list) agree on which neighbourly spheres allow degree 8.

### 5.1 A step that is missing in CLAIMS.md (N1, A1, P)

"Degree 9 is UNSAT" excludes degree exactly ±9. N1 says |deg| ≤ 8, which also needs 10, 11, … excluded, and UNSAT of
d in the relaxation says nothing about d + 1. Two ways to close this, both done:

1. I asked every degree up to the trivial bound: all UNSAT (above).
2. **Lemma (the attained degrees form an interval).** On a fixed K the set of degrees of generic vertex maps is
   {−m, …, m}. Proof: the generic maps are the complement in R^{4V} of the hypersurfaces {det C_S = 0}. Two generic maps
   can be joined by a path that crosses these hypersurfaces one at a time at points where exactly one minor vanishes
   and the four vectors span a hyperplane with a dependency λ having no zero entry (everything else has codimension 2).
   If S is not a facet, no n_k changes. If S = G is a facet, fix a u off that hyperplane: before the crossing the
   coordinates of u in basis G have the signs of λ, afterwards of −λ, and s_G flips; so the contribution of G to n_0
   goes from s·[λ > 0] to −s·[λ < 0], a change of 0 or ±1, and no other facet changes. Since C and its reflection have
   degrees d and −d, every value in between occurs. ∎
   So "d UNSAT" does imply "no map with |deg| ≥ d". `ivt_test.py` illustrates it: along a path certificate → random
   map → reflected certificate (6,000 rational sample points, exact), the degree visits every value −8..8 on each of
   the three spheres and never jumps by more than 1 between samples.

A by-product: on spheres 73, 74, 943 every degree 0..8 is attained by a real map.

### 5.2 The lists

`D_lists.py` (`out_D_lists_small.json`, `out_D_lists_big.json`).

| list | members | all closed pseudomanifolds with 2-sphere links | shelling found and verified | pairwise non-isomorphic |
|---|---|---|---|---|
| `spheres.json` V = 5, 6, 7, 8, 9 | 1, 2, 5, 39, 1,296 | yes | all | yes (nauty and own canonical form agree) |
| `neighbourly_6..9` | 1, 1, 4, 50 | yes | all | yes (both) |
| `neighbourly_10` | 3,540 | yes | all | yes (both) |
| `spheres10.json.gz` | 247,882 | yes | all 247,882 | yes (nauty only) |

* Each neighbourly list equals, up to isomorphism, the set of members with E = V(V−1)/2 of the full list (V = 6..10).
* Edges → number of spheres at V = 10: 30: 30, 31: 124, 32: 385, 33: 952, 34: 2,142, 35: 4,340, 36: 8,106,
  37: 13,853, 38: 21,702, 39: 30,526, 40: 38,553, 41: 42,498, 42: 39,299, 43: 28,087, 44: 13,745, 45: 3,540.
  This is exactly the S³ column of Table 2 in Lutz, *Combinatorial 3-manifolds with 10 vertices* (arXiv:math/0604018),
  which I read today; Table 1 there gives 1, 2, 5, 39, 1,296, 247,882. Lutz also states that all 3-spheres with at
  most 10 vertices are shellable, which matches "shelling found for all".
* Since the literature count is 247,882 and the file holds 247,882 pairwise non-isomorphic 3-spheres, the file is
  complete *if Lutz's count is right*; the same for 3,540. That is the logical status: not an independent enumeration.
* 50 neighbourly spheres with 9 vertices (23 polytopal): Datta, arXiv:math/0701735, Thm 5.16, quoting
  Altshuler–Steinberg. 431 neighbourly 4-polytopes with 10 vertices: Firsching's table. I did not read Altshuler
  1977 itself; the 3,540 is confirmed through Lutz's Table 2. "4 at V = 8": no source checked.
* V = 8 by edges: 22: 3, 23: 5, 24: 8, 25: 8, 26: 6, 27: 5, 28: 4. V = 9: 26: 7, 27: 23, 28: 45, 29: 84, 30: 128,
  31: 175, 32: 223, 33: 231, 34: 209, 35: 121, 36: 50. (No source checked for these splits.)

## 6. Claims P and A

### P (`P_claims.py`, `out_P_claims.json`, `P2_attained.py`)
Every degree 0..T+1 asked, with and without the link bound; answers identical in both modes.

| complex | f-vector (mine) | SAT degrees | first UNSAT, and all above | exact degree of an exhibited map |
|---|---|---|---|---|
| ∂conv(A), `polytope_N10_deg8` | (10,39,58,29) | 0..8 | 9..18 UNSAT | 8, n_k = (8,3,3,3,8) |
| ∂conv(A), `polytope_N12_deg11` | (12,60,96,48) | 0..11 | 12..33 UNSAT | 11, n_k = (11,4,6,4,11) |
| ∂conv(A), `polytope_N14_deg16` | (14,70,112,56) | 0..16 | 17..41 UNSAT | 16, n_k = (16,6,12,6,16) |
| C(9,4) | (9,36,54,27) | 0..6 | 7..16 UNSAT | 6 (repo map), n_k = (6,3,9,3,6) |
| C(10,4) | (10,45,70,35) | 0..6 | 7..22 UNSAT | none found, see W-3 |
| C(11,4) | (11,55,88,44) | 0..10 | 11..29 UNSAT | 10 (repo map) |
| C(12,4) | (12,66,108,54) | 0..10 | 11..37 UNSAT | none found, see W-3 |
| C(13,4) | (13,78,130,65) | 0..15 | 16..46 UNSAT | 15 (repo map) |
| sphere 101272 (V = 10, E = 40) | (10,40,60,30) | 0..9 | 10..19 UNSAT | 9 (repo map), n_k = (9,4,4,4,9) |
| record sphere V = 12 | (12,63,102,51) | 0..13 | 14..34 UNSAT | 13 (repo certificate), n_k = (13,8,9,8,13) |
| record sphere V = 14 | (14,77,126,63) | 0..17 | 18..44 UNSAT | 17 (repo certificate), n_k = (17,9,11,9,17) |

The hulls were computed by exact brute force (every 4-subset, sign of all other points); A is in general position
in all three files. All eleven complexes are shellable closed pseudomanifolds. "Repo map" means a file from
github.com/laughingbear/topological-degree-n3k3 whose degree I recomputed exactly; the facet lists there equal those
in `data/`.

### A1, A2 (`run_sweep.py upto9`, `analyse.py upto9`)
All 1,343 spheres, every degree. **0 differences** from `maxdeg_upto9.json` and from `maxdeg_upto9_strict.json` (all 8,541 statuses recorded in the strict file agree with mine).
No unknowns. "E: max" table as you state it:
V = 8: 22: 3, 23: 3, 24: 3, 25: 3, 26: 4, 27: 4, 28: 3. V = 9: 26: 4, 27: 4, 28: 4, 29: 4, 30: 5, 31: 6, 32..36: 6.
Also V = 5: 1; V = 6: 1, 1; V = 7: 18: 2, 19: 2, 20: 2, 21: 3. Overall 1, 1, 3, 4, 6.
The link bound changes the largest SAT degree on 0 of the 1,343 spheres. β maxima from these: −2, −1, −1, −1/5.

### A3 and the 11-26 sweep (`run_sweep.py a3 | sat8 | e32_35 | sample10`)
* E ≤ 31: 154 spheres (30 with E = 30, 124 with E = 31, as in Lutz's table). Degree 7 UNSAT on all, and so is 6:
  the largest SAT degree is 5 on 3 spheres, 4 on 100, 3 on 51.
* The 39 indices of `sat8_idx.json`: all 39 have degree 8 SAT; degree 9 is SAT only on 101272 (which is itself one of
  the 39); degree 10 nowhere. Edge numbers as in the verdict table.
* Re-check of parts of the 11-26 sweep (your input, not re-claimed): all 7,819 spheres with 32 ≤ E ≤ 35: degree 8
  UNSAT on every one (degree 7 is SAT on exactly one, index 244603, E = 35). Random sample of 6,000 of the 247,882
  (seed in the script), degrees 6..T+1: degree 8 and above UNSAT on all 6,000 (largest SAT degree 7 on 363 of them, at most 6 on 5,637). The sample happens to contain none of the 39, so it tests only one direction: no sphere outside the list allows degree 8.
* The arithmetic of "max β = 1/3": β ≤ 1/3 ⇔ 4·deg ≤ E − 4. Needed: deg ≤ 6 for E ≤ 31 (A3, confirmed); ≤ 7 for
  E = 32..35 (confirmed, exhaustive); ≤ 8 for E = 36..39 and ≤ 9 for E ≥ 40 (the 11-26 sweep; confirmed only on my
  sample and on the 39). Equality at 101272: (36 − 34)/6 = 1/3, with an exhibited map of degree 9 (recomputed).
  So the value 1/3 is attained, and the upper bound is as good as the 11-26 sweep for the 239,909 spheres with E ≥ 36
  that I did not re-run.

## 7. Item F: everything again without the link bound

Every query above was asked in both modes (GP clauses + M_4(v) = d only, versus the full clause (b)).

**The link bound changes nothing.** Number of queries whose answer differs between the two modes: **0** of 219,011, over
all runs (N for V = 6..10, A1, A3, the 39, E = 32..35, the sample, P1, P2, P3). Claim W re-run without it
(`W_claims.py nolink`): same answers for W1 and W2. So no claim in CLAIMS.md depends on the unrefereed n = 3 theorem
in the form of clause (b). (Clause (i) and (ii) of W use the identities S2, S3 and Σ w_v = W, not the bound.)
This agrees with what your README reports for the part you re-ran, and extends it to A1, A3, N2 below degree 9 and W,
which you had not re-run.

## 8. Claim W (`W_claims.py`, `out_W_claims.json`, `out_W_claims_nolink.json`)

My encoder adds (i) M_3(v) − M_0(v) ≥ K − 5d for every v and (ii) Σ_v M_0(v) ≤ V·d − K (one totalizer over all
vertices) to the section-2 clauses.
Controls: with the chirotope of the certificates fixed, "W ≥ K at degree 8" is SAT exactly for K ≤ 36 (73, 943) and
K ≤ 35 (74), and UNSAT at degree 7. All three pass.

* **W1.** K = F + 1, every degree −T−1..T+1, neighbourly spheres V = 5..9 (1, 1, 1, 4, 50): UNSAT everywhere.
  ("W ≥ F" is SAT on V = 5, on V = 7, and on 12 of the 50 with V = 9; on none with V = 6, 8.)
* **W2.** Sphere 73: "W ≥ 37" UNSAT for every degree −22..22; "W ≥ 36" SAT only at degree 8 (and realised by the
  certificate), so max |W| = 36 on sphere 73. Same-sign (χ(G) = o_G for all facets): "W ≥ 33" UNSAT on 73 (W ≥ 32 is
  SAT, at degree 6 only); "W ≥ 35" UNSAT on 943 (W ≥ 34 is SAT, at degree 7 only).
* Not claimed by you, for information: on sphere 943 "W ≥ 37" is SAT in the relaxation at degree 8, so the relaxation
  does not show max |W| = 36 there.

## 9. Errors and weaknesses found

W-1. **N1, A1, P: one degree asked, all degrees claimed.** "Degree 9 UNSAT" (and "d + 1, d + 2 UNSAT" in A1) does not
  by itself give |deg| ≤ 8. Needs the interval lemma of 5.1 or the extra queries. Both now exist; the claim is true.
  The lemma should be stated in the write-up, with proof.

W-2. **The identity Σ_v w_v = W is used (W1 clause (ii)) but is not in Claim S.** It is true (3.1) and tested.

W-3. **P2's remark is stronger than what is shown for even V.** "The cyclic-type values are optimal on the cyclic
  polytope itself" needs a map of degree 6 on C(10,4) and of degree 10 on C(12,4). The archive has none, and the
  N = 10 and N = 12 entries of `cyclic_systems.json` in your repository have only 9 and 11 hull vertices (one point is
  interior), so they are maps on C(9,4) and C(11,4). For V = 10, 12 what is established is an upper bound on C(V,4);
  "largest SAT degree" is not "largest degree" there. (For V = 9, 11, 13 the repo maps do attain 6, 10, 15.)

W-4. **A2's β maxima are upper bounds unless maps are exhibited.** E.g. −0.2 at V = 9 needs a real degree-6 map on a
  9-vertex sphere with E = 31; the archive contains none. Same for "5 on 38 spheres" etc.: N2 and A1 are statements
  about the relaxation, and are worded correctly as "SAT", but A2 and the phrase "the maximum of β" drop that.

W-5. **N2 "≤ 6 on 2,896"** can be stated exactly: 6 is SAT on all 2,896.

W-6. **"max β = 1/3 at V = 10" rests on a sweep that is outside this review** for 239,909 of the 247,882 spheres. Say so
  next to the claim, not only in the last sentence of A3.

W-7. **Citations.** Hattori–Masuda treats lattice multi-fans; for real vectors the three facts used are elementary
  (3.1) and should be proved in place. The identification with Bihan's Thm 1.3 is asserted in section 0 and not
  checked by anything in the archive (nor by me).

W-8. **Section 8 of CLAIMS.md, compared with what I found.** Nothing is worse than stated; three items are better:
  the link bound is irrelevant to every answer; the UNSAT proofs are tiny, so the conflict budget of `fastenc.py`
  (200,000) is never near; and a second encoder and solver agree on all 10,617 + 8,541 answers recorded in `ours_results/`. Still open
  as you say: S1–S3 and the n = 3 proof have now been read by one more reader, not by a human expert; the enumeration
  is tied to Lutz only through counts.

W-9. **Small things.**
  * `certificates/sphere73_deg8_X4.json` has no `index` and no `nk` field; the other two have both.
  * `sat8_idx.json` contains 101272 itself; "the 39 spheres … and degree 9 occurs only on index 101272" reads as if it
    were a 40th.
  * `ours/neigh10.py` stops at the first SAT, so `neighbourly10_maxdeg.json` has no entry "7" for 73, 74, 943. Not an
    error, but "the program asked 9, 8, 7" is not literally true for those three.
  * `ours/fastenc.py` shares one solver across spheres through activation literals. I see no unsoundness in it (old
    types are switched off by a unit clause), and the answers agree with a fresh solver per sphere; but a variable
    offset error there would be silent, so the per-sphere mode should stay available as a cross-check.
  * `ours/wsat.py` restricts W1 to degrees −dmax..dmax with dmax taken from your published maxima; with all degrees
    asked (mine) that dependence disappears.
  * N1 quotes the bound ⌊V(V−3)/8⌋ = 2, 3, 5, 6, 8; for V = 6 and V = 8 the largest SAT degree is 1 and 3, so the
    formula is an upper bound only and is not tight there. Fine as stated, but it invites being read as "the maximum".
  * README says the lists are "relabelled"; consequently indices into `neighbourly_10.json` and into
    `spheres10.json.gz` name different labelings of the same sphere (73 ↔ 32923, 74 ↔ 21415, 943 ↔ 48632). Worth a
    line in the README.

## 10. What I did not do

* I did not re-run the 11-26 sweep on all 247,882 spheres. Done: E ≤ 35 (7,973 spheres, exhaustive), the 39, and a
  random 6,000.
* I did not compare the sphere files with Lutz's files (only counts, by f-vector), and did not re-enumerate.
* I did not read Bihan (arXiv:2611.34336: two fetch attempts were rate-limited), Hattori–Masuda, Altshuler 1977 or
  Altshuler–Steinberg. Sources actually read: Lutz arXiv:math/0604018 (tables), search-result excerpts of Datta's
  survey and of Firsching's page.
* I did not use drat-trim; proofs were checked with my own RUP checker, and they are proofs from Glucose 3, not from
  CaDiCaL (whose answers are therefore confirmed by a second solver plus proof, not by a proof of their own). The
  SAT answers have no certificate beyond the solver's model.
* The proof run at the first UNSAT degree on the neighbourly 10-vertex spheres was cut to a random 150 of 3,537: degree-7
  proofs have about 900 lemmas and my Python checker needs 8 s each, so the full run would have taken hours. (Degree 9
  is proved on all 3,540.)
* No own-checked proofs for: degrees above the first UNSAT degree; P1, P2 (except the three P3 items); claim W;
  the runs with the link bound (except the three special spheres at degree 9).
* I did not run anything in `ours/`. I read three of its files after finishing my own code; the rest not at all.
* I did not review the lower-bound (gluing) part of the n = 3 note, and did not verify the n = 3 bound by an
  independent SAT computation on 2-spheres; it was checked by reading the proof and by 4,250 exact link evaluations.
* I did not try to realise any SAT degree by a real map (e.g. 7 on the 641 spheres, 6 on C(10,4)), and did not check
  the "exact values" quoted for V ≤ 8 in A1.
* The same-sign part of W2 was run for degrees ≥ 0 only (with all s_G = +1 the degree cannot be negative).
* Job 009: not looked at.

## 11. Files in `referee/`

`lib.py` (exact arithmetic, orientation, shelling, homology, n_k, M_k, link degree) · `sat.py` (encoder) · `rup.py`
(proof checker) · `A_certificates.py` · `B_identities.py` · `C_controls.py`, `C_controls2.py`, `C_controls3.py` · `run_sweep.py`,
`analyse.py`, `final_stats.py` · `rup_sweep.py` · `D_lists.py` · `P_claims.py`, `P2_attained.py` · `W_claims.py` ·
`ivt_test.py` · `extra_checks.py` · outputs `out_*.json`, `out_sweep_*.jsonl` (every solver answer), logs `*.log`.
Paths inside the scripts are those of my sandbox (`/home/claude/referee`, archive under
`/home/claude/arch/review-2026-11-28`, your public repository cloned to `/home/claude/n3repo`).
