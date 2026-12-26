# n = 4: neighbourly spheres with at most 10 vertices, and an exact test per polytope type (2026-11-28)

Third addendum to the n = 4 results of this repository (`n4-bounds/`, `n4-records/`). Setting: F. Bihan, *Descartes'
rule of signs for the topological degree*, arXiv:2611.34336. Found with Claude; every statement below was re-derived in
an independent cold review (own encoder, different SAT solver, own proof checker) before publication. Not peer-reviewed.

## 1. Definitions

*Sphere.* K is a simplicial 3-sphere on the vertices 0..V−1, given by its facets; E edges, F = E − V facets.
K is *neighbourly* if E = V(V−1)/2. *Orientation:* o_G = ±1, coherent (if G, G′ share a triangle and the missing vertex
sits at 0-based position i in G and j in G′, then o_G′ = −(−1)^(i+j)·o_G), +1 on the first facet.

*Vertex map.* A vector C_v ∈ R⁴ for every vertex, all 4×4 minors nonzero. s_G := o_G·sign det(C_G).
For generic u ∈ R⁴ let k(u, G) be the number of negative coordinates of u in the basis C_G and
n_k := Σ_{G : k(u,G) = k} s_G. Then n_k does not depend on u (Lemma 1), n_0 = n_4 and n_1 = n_3.
**deg := n_0, X := n_1.** Reversing the orientation changes all signs; statements are about |deg|.

*Link with polynomial systems.* If K is the boundary of a simplicial 4-polytope conv(A) whose N = V points are all
vertices and in general position, and C is a 4×N coefficient matrix with nonzero maximal minors, then |deg| is the
absolute value of Bihan's formula (Theorem 1.3 of arXiv:2611.34336) for the topological degree of the system with
exponents A and coefficients C. (We use his theorem here; we did not re-prove it.)

## 2. Results

**Theorem A (computer-assisted).** Let K be a neighbourly simplicial 3-sphere with V ≤ 10 vertices. Every vertex map
on K has |deg| ≤ ⌊V(V−3)/8⌋. More precisely, the largest degree that passes the test of section 4 is

| V | neighbourly 3-spheres | ⌊V(V−3)/8⌋ | largest degree passing the test (number of spheres) |
|---|---|---|---|
| 6 | 1 | 2 | 1 |
| 7 | 1 | 3 | 3 |
| 8 | 4 | 5 | 3 (all 4) |
| 9 | 50 | 6 | 5 (38), 6 (12) |
| 10 | 3,540 | 8 | 6 (2,896), 7 (641), 8 (3) |

**Theorem B.** The maximum of |deg| over all neighbourly 3-spheres with 10 vertices is exactly 8. It is attained on
exactly three of the 3,540 spheres (numbers 73, 74, 943 of `data/neighbourly_10.json`, 0-based), by the explicit
integer vertex maps in `certificates/`: n_k = (8,4,5,4,8), (8,3,5,3,8), (8,4,7,4,8). For comparison, the cyclic polytope
C(10,4) allows at most 6.

**Consequence for Bihan's question.** A system of 4 polynomials in 4 variables whose 10 exponent vectors are the
vertices of a neighbourly simplicial 4-polytope (in general position) has |topological degree| ≤ 8; with N ≤ 10
exponent vectors of that kind, ≤ ⌊N(N−3)/8⌋. (For all 10-vertex simplicial polytopes the maximum is also 8, see `n4k5/`.)
The bound is a statement about neighbourly spheres only: the 10-vertex sphere of degree 9 (`n4k5/`) is not neighbourly.

**Theorem C (a guess that fails).** "|4·deg + X| ≤ F for every vertex map on a neighbourly 3-sphere" holds for V ≤ 9
(section 4, with the extra clauses of section 4.3) and is false for V = 10: on spheres 73 and 943 the certificates have
|4·deg + X| = 36 > 35 = F.

**Theorem D (our record types are optimal for their own type).** The test of section 4 excludes
- degree 9, 12, 17 on the boundary complexes of the polytopes of `data/polytope_N10_deg8.json`, `polytope_N12_deg11.json`,
  `polytope_N14_deg16.json` (which carry maps of degree 8, 11, 16: `n4k5/`, `n4-records/`);
- degree 7, 11, 16 on the cyclic polytopes C(9,4), C(11,4), C(13,4), so the value (N−1)(N−3)/8 of `n4-bounds/` is the
  exact maximum on the cyclic polytope itself for N = 9, 11, 13;
- degree 10, 14, 18 on the spheres with 10, 12, 14 vertices that carry maps of degree 9, 13, 17 (`n4k5/`, `n4-records/`).

## 3. Three lemmas (elementary; proofs in full)

**Lemma 1.** n_k does not depend on u. *Proof.* The signs of the coordinates of u in the bases C_G change only when u
crosses the hyperplane spanned by the vectors of a triangle τ of K. τ lies in exactly two facets G = τ∪{a}, G′ = τ∪{b}.
On the wall u has the same τ-coordinates in both; say m of them are negative. If C_a and C_b lie on opposite sides of
the wall then s_G = s_G′ (coherence) and one facet has k = m, the other k = m + 1, and they exchange these values. If
they lie on the same side then s_G = −s_G′ and both have the same k before and after, so they cancel in every n_k. ∎
Since k(−u, G) = 4 − k(u, G), also n_0 = n_4 and n_1 = n_3.
Lemma 1, n_1 = n_3 and the formula 4·deg + X = Σ_v w_v in 4.3 are Corollary 3.2 and equation (3.1) of Hattori and Masuda,
*Theory of multi-fans* (2003).

**Lemma 2.** For every vertex v let M_4(v) be the sum of s_G over the facets G not containing v for which all four
coordinates of C_v in the basis C_G are negative. Then M_4(v) = deg. *Proof.* Take u = −C_v + εw with w generic and ε
small. For a facet G ∋ v the coordinate of u along C_v is −1 + O(ε) < 0, so G does not count for n_0. For G ∌ v the
coordinates of C_v in the basis C_G are quotients of minors, all nonzero, so for small ε the coordinates of u have the
opposite signs: k(u, G) = 0 exactly when all coordinates of C_v are negative. ∎

**Lemma 3 (the degrees form an interval).** On a fixed K the set of degrees of generic vertex maps is {−m, …, m} for
some m. *Proof.* Two generic maps can be joined by a path that crosses the hypersurfaces {det C_S = 0} one at a time,
at points where exactly one minor vanishes and the dependency λ among those four vectors has no zero entry. If S is not
a facet nothing changes. If S = G is a facet, fix u off the hyperplane: the coordinates of u in basis G have the signs
of λ before and of −λ after, and s_G flips, so the contribution of G to n_0 changes by 0 or ±1 and no other facet
changes. A map and its mirror image have degrees d and −d. ∎
So "degree d is impossible" implies "no map with |deg| ≥ d".

## 4. The test

**4.1 Clauses.** Boolean variables: the signs χ(S) of the 4×4 minors of C, one per 4-subset S of the vertices.
(GP) For every pair σ and four further vertices a < b < c < d, the three terms of the Grassmann–Plücker relation
[σab][σcd] − [σac][σbd] + [σad][σbc] = 0 are not all of one sign.
(M4) For every vertex v: M_4(v) = d, where "coordinate i of C_v in basis G is negative" is
χ(G with g_i replaced by v)·χ(G) < 0 (Cramer's rule) and s_G = o_G·χ(G).
Every real vertex map of degree d satisfies all clauses (Lemma 2). **Unsatisfiable ⇒ no vertex map of degree d on K**,
hence none of larger |degree| (Lemma 3). Satisfiable proves nothing by itself: where a degree is claimed to be
attained, an explicit integer map is given.

**4.2 What was run.** `oracle.py` is a self-contained version (python-sat, CaDiCaL, a fresh solver per sphere);
`verify_sat.py small` re-runs Theorems A (V ≤ 9), D and the three special spheres in a few minutes,
`verify_sat.py all10` re-runs V = 10 (degree 9 on all 3,540 spheres, then 8 and 7). `verify_certificates.py` checks
the three certificates from the definitions in exact arithmetic (3-sphere by an explicit shelling, neighbourly, all
minors nonzero, n_k at 200 generic u) without any SAT.
The original computation used a different program (Glucose 4.1, one persistent solver with activation literals, and
additionally a bound on the degrees of the vertex links from our n = 3 theorem). The cold review re-ran everything with
a third, independent encoder: all 3,540 spheres at every degree 0..22 and −1..−22, with CaDiCaL 1.5.3 and with
Glucose 4.1; 477 positive controls (real maps of exactly known degree, chirotope fixed: satisfiable at the true degree
and at no other); own-checked RUP proofs for degree 9 on all 3,540 spheres and for the first impossible degree on every
sphere with V ≤ 9. The link bound changed none of 219,011 answers, so it is not part of the test described here.

**4.3 Theorem C for V ≤ 9.** With w_v := deg − M_0(v) (M_0(v): the same sum as M_4(v) with "all coordinates positive";
w_v is the degree of the map induced on the link of v) one has 4·deg + X = Σ_v w_v, because a facet with k(u, G) = 0 is
counted at its four vertices and a facet with k = 1 at exactly one. Adding "Σ_v w_v ≥ F + 1" to the clauses is
unsatisfiable for every degree on all 57 neighbourly spheres with V ≤ 9.

## 5. The lists
`data/neighbourly_V.json` (V = 6..10: 1, 1, 4, 50, 3,540 spheres) come from our own bistellar-flip enumeration of all
simplicial 3-spheres with at most 10 vertices. Checked: every member is a shellable closed pseudomanifold, the members
are pairwise non-isomorphic, and the numbers of 10-vertex 3-spheres by edge count (247,882 in all; 3,540 with 45 edges)
equal Table 2 of F. H. Lutz, *Combinatorial 3-manifolds with 10 vertices*, arXiv:math/0604018. The lists are complete if
those published counts are; we did not compare with Lutz's files sphere by sphere. `data/spheres.json`: all spheres
with 5..9 vertices (1, 2, 5, 39, 1,296).

## 6. Not claimed
- That ⌊V(V−3)/8⌋ bounds the degree on neighbourly spheres with more than 10 vertices (open; we know no proof).
- That the degrees 5, 6, 7 in the table of Theorem A are attained everywhere (they pass the test; maps were exhibited
  only where stated). Degree 6 at V = 9 is attained on the cyclic polytope (`n4-bounds/`).
- Anything about non-neighbourly spheres beyond Theorem D.

Files: `README.md`, `oracle.py`, `verify_sat.py`, `verify_certificates.py`, `certificates/` (3 files), `data/`.

## 7. The review
`referee/REVIEW.md` is the cold referee report (2026-11-28), `referee/CLAIMS.md` the claims it was given (it labels them
C, S, N, P, A, W; this README states C, S1, N, P and W1; the claims A2/A3 of that file are not made here), `referee/*.py`
the referee's own programs and `referee/out_*.json` their smaller outputs. The weaknesses listed in section 9 of the
report are addressed above: Lemma 3 is stated and proved (W-1), Σ_v w_v = 4·deg + X is proved in 4.3 (W-2), the cyclic
statement is made only for N = 9, 11, 13 (W-3), "passes the test" is not called "attained" (W-4), Lemma 1 is proved in
place (W-7).
