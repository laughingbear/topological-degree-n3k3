# Claims for cold review — topological degree, n = 4, work of 2026-11-28 (morning)

Nothing here is published. Please try to break it. Verdict per claim: CONFIRMED / REFUTED / NOT CHECKED, with the basis.

## 0. Definitions (everything below uses exactly these)

**Sphere.** K is a simplicial 3-sphere on the vertices 0..V−1, given by its facets (sorted 4-tuples). V vertices,
E edges, F facets (F = E − V). K is *neighbourly* if E = V(V−1)/2.

**Orientation.** o_G ∈ {+1, −1} for each facet G, coherent: if G and G′ share a triangle and the vertex missing from
the triangle sits at (0-based) position i in G and j in G′, then o_G′ = −(−1)^(i+j)·o_G. Normalised by o = +1 on the
first facet of the list. (`ours/wsat.py`, function `orient`.)

**Vertex map.** A vector C_v ∈ R⁴ for each vertex, with every 4×4 minor of the V×4 matrix nonzero.
s_G := o_G · sign det(C_G) (rows of C_G in increasing vertex order).

**Degree and X.** For u ∈ R⁴ not in the span of any three of the C_v: write u in the basis C_G; k(u, G) := number of
negative coordinates; n_k := Σ over facets with k(u, G) = k of s_G (k = 0..4). Used facts (known: complete simplicial
multi-fans, Hattori–Masuda, Osaka J. Math. 40 (2003); we only cite them): n_k does not depend on u, n_0 = n_4, n_1 = n_3.
**deg := n_0, X := n_1, W := 4·deg + X.** Reversing the orientation changes the sign of all n_k, so statements are about
|deg| and |W|. For K = boundary of a simplicial 4-polytope conv(A) and a coefficient matrix C, |deg| is the absolute
value of Bihan's formula (arXiv:2611.34336, Thm 1.3) for the topological degree of the polynomial system with
exponents A and coefficients C.

**Special positions.** For a vertex v: M_k(v) := Σ over the facets G not containing v with k(C_v, G) = k of s_G.
Link degree w_v := degree (same definition one dimension down) of the map on the link of v (a simplicial 2-sphere on
the d_v neighbours of v) that sends a neighbour w to the image of C_w in R⁴/R·C_v, with the orientation induced from K.

## 1. Claim S (identities; the soundness of everything computational rests on S1 and S2)
For every sphere K, every vertex map and every vertex v:
- **S1.** M_4(v) = deg.
- **S2.** M_0(v) = deg − w_v, and |w_v| ≤ ⌊(3·d_v − 8)/4⌋.
- **S3.** M_3(v) = X − w_v. (Only used in claim W2.)
Our argument: evaluate n_k at u = −C_v + ε·(generic) for S1 (no facet containing v can have u in its cone, the
coordinate of u along C_v is ≈ −1), and at u = +C_v + ε·(generic) for S2/S3 (the facets containing v contribute the
link degree). The bound on w_v is our own n = 3 theorem, 4·|deg| ≤ 3N − 8 for N vectors in R³ on a simplicial 2-sphere
with N vertices: github.com/laughingbear/topological-degree-n3k3 (cold-reviewed twice on 2026-11-26, not peer-reviewed).
**Please check:** the limit argument and its sign conventions; that the n = 3 theorem as proved there applies to an
arbitrary simplicial 2-sphere with a generic vertex map (the link of v), not only to the situation of that note; and
the identities numerically on random integer maps on several spheres (we did: 9 maps + 61 SAT controls on 11-27).

## 2. The relaxation ("oracle")
SAT variables: the signs χ(S) of the 4×4 minors of C, one per 4-subset S. Clauses: (a) for every pair σ and 4 further
vertices a<b<c<d the three terms of the Grassmann–Plücker relation [σab][σcd] − [σac][σbd] + [σad][σbc] = 0 are not all
of one sign; (b) for a target degree d: M_4(v) = d for every v, and |d − M_0(v)| ≤ ⌊(3·d_v − 8)/4⌋ for every v, where
"coordinate i of C_v in basis G is positive" is χ(G with g_i replaced by v)·χ(G) > 0 (Cramer). Every real vertex map of
degree d satisfies all clauses (given S1, S2). **UNSAT ⇒ no vertex map of degree d on K. SAT proves nothing by itself.**
Code: `ours/wsat.py` (class Enc), `ours/fastenc.py` (same encoding, one persistent Glucose4 solver, activation literals,
conflict budget 200,000 per query; a query that hits the budget returns 'timeout', which must not be read as UNSAT).

## 3. Claim C (explicit certificates; checkable without any SAT)
`certificates/sphere73_deg8_X4.json`, `sphere943_deg8_X4.json`, `sphere74_deg8_X3.json` (facets, our orientation `eps`,
integer vectors `C`). For each: **(C-a)** the complex is a neighbourly simplicial 3-sphere with f = (10, 45, 70, 35);
**(C-b)** all 210 minors of C are nonzero; **(C-c)** n_k = (8, 4, 5, 4, 8), (8, 4, 7, 4, 8), (8, 3, 5, 3, 8) respectively
(up to a global sign), so |deg| = 8 on all three and **|W| = 36 > F = 35 on spheres 73 and 943**.
Consequence claimed: the statement "|4·deg + X| ≤ F on neighbourly 3-spheres" (our guess of 11-27, true for V ≤ 9 by
an exact SAT test, see W1) is false at V = 10.

## 4. Claim N (neighbourly spheres, V ≤ 10)
Lists `data/neighbourly_V.json`, V = 6..10: 1, 1, 4, 50, 3,540 spheres.
**Benchmark sources (quoted from memory, please verify):** numbers of combinatorial 3-spheres with 5..10 vertices
1, 2, 5, 39, 1,296, 247,882 (Grünbaum–Sreedharan; Barnette; Altshuler–Steinberg; Altshuler; Lutz's manifold page);
3,540 neighbourly 3-spheres with 10 vertices (Altshuler 1977); 431 of them polytopal. Our lists come from our own
bistellar-flip enumeration `ours/spheres.py` (`data/spheres.json` for V ≤ 9, `data/spheres10.json.gz` for V = 10; the
neighbourly lists are the members with E = V(V−1)/2, relabelled).
- **N1.** For every neighbourly 3-sphere with V ≤ 10 and every vertex map: |deg| ≤ ⌊V(V−3)/8⌋ (= 2, 3, 5, 6, 8).
  At V = 10: degree 9 is UNSAT on all 3,540.
- **N2.** Largest d that is SAT: V = 6: 1; V = 7: 3; V = 8: 3 on all 4; V = 9: 5 on 38 spheres, 6 on 12;
  V = 10: ≤ 6 on 2,896, 7 on 641, 8 on exactly three (indices 73, 74, 943 of `neighbourly_10.json`, 0-based).
  (At V = 10 the program asked 9, 8, 7 only; "≤ 6" means 7 is UNSAT.) Per-sphere answers: `ours_results/neighbourly10_maxdeg.json`.
- **N3.** Hence the maximum of |deg| over neighbourly 10-vertex 3-spheres is exactly 8 (N1 + claim C).

## 5. Claim P (polytope types and record spheres)
- **P1.** `data/polytope_N10_deg8.json`, `polytope_N12_deg11.json`, `polytope_N14_deg16.json` (points A; boundary of
  conv(A) is simplicial with f-vectors (10,39,58,29), (12,60,96,48), (14,70,112,56)): degree 8 / 11 / 16 is SAT and
  degree 9 / 12 / 17 is UNSAT on the respective boundary complex. (Degrees 8, 11, 16 are attained: published by us.)
- **P2.** Boundary of the cyclic polytope C(V,4), V = 9, 10, 11, 12, 13: largest SAT degree 6, 6, 10, 10, 15; the next
  degree is UNSAT. (So the cyclic-type values are optimal on the cyclic polytope itself for these V.)
- **P3.** `data/sphere_deg9.json` (V = 10, E = 40, carries a degree-9 map, published): degree 10 UNSAT.
  `data/record_spheres_V12_V14.json`: degree 14 UNSAT on the 12-vertex sphere (degree 13 attained, published),
  degree 18 UNSAT on the 14-vertex sphere (17 attained, published).

## 6. Claim A (all spheres with V ≤ 9, and β at V = 10)
- **A1.** For each of the 1 + 2 + 5 + 39 + 1,296 spheres in `data/spheres.json`: the largest SAT degree is the one in
  `ours_results/maxdeg_upto9.json` (d SAT, d + 1 and d + 2 UNSAT). Summary by number of edges, "E: max":
  V = 8: 22: 3, 23: 3, 24: 3, 25: 3, 26: 4, 27: 4, 28: 3.
  V = 9: 26: 4, 27: 4, 28: 4, 29: 4, 30: 5, 31: 6, 32: 6, 33: 6, 34: 6, 35: 6, 36: 6.
  Overall maxima 1, 1, 3, 4, 6 for V = 5..9 (these agree with the exact values we published on 11-26).
- **A2.** β(K) := (4·|deg|max − (E − 6))/(V − 4). Maxima of β from A1: −2, −1, −1, −0.2 for V = 6, 7, 8, 9.
- **A3.** At V = 10 (247,882 spheres, `data/spheres10.json.gz`): degree 7 is UNSAT on all 154 spheres with E ≤ 31.
  Together with our sweep of 2026-11-26 (cold-reviewed then: "degree ≥ 8 is possible in the relaxation on only the 39
  spheres of `data/sat8_idx.json`", whose edge numbers are all ≥ 39, and degree 9 occurs only on index 101272 with
  E = 40, degree 10 nowhere) this gives **max β = 1/3 at V = 10**. The 11-26 sweep is an input here, not re-claimed;
  re-checking any part of it is welcome.

## 7. Claim W (minor)
- **W1** (from 11-27, never reviewed): "W ≥ F + 1" is UNSAT for every degree on every neighbourly sphere with V ≤ 9
  (relaxation of `ours/wsat.py`: clauses of section 2 plus M_3(v) − M_0(v) ≥ K − 5d for every v and
  Σ_v (M_4(v) − M_0(v)) ≥ K; degrees −dmax..dmax with dmax = 1, 1, 3, 4, 6 for V = 5..9).
- **W2.** On sphere 73, "W ≥ 37" is UNSAT for every degree −9..9 (so max |W| = 36 there). With all facets of the same
  sign (s_G = +1 for all G), "W ≥ 33" is UNSAT on sphere 73 and "W ≥ 35" is UNSAT on sphere 943.

## 8. What we know is weak
- S1–S3 were machine-checked on examples but never proof-read by anyone else.
- No UNSAT answer has a checked proof (DRAT/RUP) yet; one solver (Glucose 4.1 via python-sat), one encoder family.
- In the first runs of A1 and N2 (V ≤ 9) the loop treated any non-SAT answer as UNSAT without recording time-outs; we
  re-ran them with every status recorded (`ours/strict.py`); the outcome of that re-run is in `README.md`.
- The enumeration was not compared with Lutz's files today (it was on 11-26, for V = 10).
- The link bound in clause (b) uses our own unrefereed theorem. If it turns out not to apply, the claims should be
  re-run without it (flag `link=False` in `fastenc.Oracle.ask`); we did not do that.
- Job 009 (a search on the PC that uses the same oracle) is still running and is not part of this review.
