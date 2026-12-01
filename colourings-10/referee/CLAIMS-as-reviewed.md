# Claims for review: simplicial maps of 3-spheres to the boundary of the 4-simplex — the 10-vertex census, two new exact values of λ(3,d), and a negative answer to Basak–Gupta–Trivedi's Question 42

Everything below is computer work plus one short lemma (§4). Nothing here has been reviewed. Please try to break each
claim, not only to reproduce it. `run_all.sh` re-runs everything (QUICK by default; `FULL=1` re-runs the whole census,
about 35 CPU-minutes). Requirements: gcc, Python 3 with numpy, scipy, python-sat, pynauty.

## 0. Definitions and conventions
- A **3-sphere** here is a simplicial complex whose geometric realization is homeomorphic to S³ (in dimension 3 every
  triangulation is combinatorial). Facets are 4-sets of vertices; a coherent orientation ε_F (with F read in increasing
  vertex order) is computed by propagation across ridges (`common.orient`).
- A **colouring** c: V(K) → {0,…,4} is the same as a simplicial map f_c: K → ∂Δ⁴ (vertex i of Δ⁴ = colour i). It is
  **non-degenerate** if every facet gets four distinct colours (BGT's definition: surjective and facets onto facets).
- **Degree.** For m ∈ {0..4} let T_m = {0..4} ∖ {m}. deg_m(c) = (−1)^m · Σ ε_F · sgn(c(F)), the sum over facets F with
  c(F) = T_m as a set, sgn(c(F)) the sign of the permutation sorting the colours of F (F in increasing order). For a
  simplicial map of oriented spheres all five deg_m are equal (Hopf / the standard chain argument); this is checked for
  every colouring we report. The census uses deg_4 only. |deg| is invariant under permuting the colours.
- **λ(3,d)** (Apolonskaya–Musin) = least number of vertices of a 3-sphere with a colouring of degree d; **Λ(3,d)** (BGT)
  the same for non-degenerate colourings; **λ\*(3,3,d)** (Musin arXiv:2007.08715v7) the same over boundary complexes of
  simplicial 4-polytopes ("polytopal spheres").
- Papers: K. Apolonskaya, O. Musin arXiv:2511.10870 (λ(3,2), λ(3,3), λ(3,4) = 8, 9, 10); B. Basak, R. K. Gupta,
  A. Trivedi arXiv:2409.00907v2 [BGT] (Λ, facet-minimal maps, Question 42, Conjectures 40, 41); A. Ryabichev
  arXiv:2512.01137v3 (Questions 1–3; Appendix: the periodic colouring φ_k of the cyclic polytope); Q. Wang, Zenodo
  10.5281/zenodo.23430458 v2.0 (census of the 1,296 nine-vertex 3-spheres: max |deg| 3, on 37 types); O. Musin
  arXiv:2007.08715v7 (2 Oct 2026): "Exact values beyond the known cases remain open."

## 1. The input: all 10-vertex 3-spheres (`data/spheres10.json.gz`)
**Claim 1.1.** The file lists 247,882 simplicial 3-spheres with 10 vertices, pairwise non-isomorphic, and this is all of
them (Lutz's count). It was produced by our own enumeration (closure of the boundary of the cyclic polytope C(10,4)
under bistellar 2-3 / 3-2 flips, nauty canonical forms; `code/spheres.py`, run on 11-26 and re-used since).
Checks: `prep.py` (closed orientable pseudomanifolds, χ = 0, vertex links 2-spheres, distinct labelled lists, 3,540 with
35 facets = the neighbourly ones); `hulls.py`: **exactly 162,004 of them are combinatorially equivalent to one of
Firsching's 162,004 polytopal 10-vertex spheres** (`data/firsching_polytopalsimplicialspheres10_4.txt.xz`, downloaded
from github.com/mo271/polytope-data release assets; convex hulls of his realizations by qhull, canonical forms by
nauty), and 85,878 are not. Weak point: distinctness up to isomorphism rests on our canonical forms; completeness on
the flip-connectivity of the space of 10-vertex 3-spheres and the count matching Lutz's.
Spheres with 5–9 vertices are re-enumerated by `small.py` (1, 2, 5, 39, 1,296).

## 2. The census (`code/census.c`)
For each sphere: all colourings using all five colours, one per orbit of the colour permutations (restricted growth
strings; colourings with ≤ 4 colours have degree 0), depth-first with the degree accumulated facet by facet; outputs
max |deg| over all colourings, over non-degenerate colourings, and the set of attained |deg|.
**Claim 2.1 (controls).** For 5..9 vertices the maxima are 1, 1, 1, 2, 3, and at 9 vertices max 3 is attained on exactly
37 spheres (Wang's values).
**Claim 2.2 (10 vertices; `data/c10a.txt.gz`, `c10b.txt.gz`; summary `logs/census10_summary.txt`).**
| max |deg| over all colourings | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| spheres | 84,184 | 162,540 | 1,153 | 4 | 1 |
Max over non-degenerate colourings: 0 on 247,351 spheres; 1: 324; 2: 158; 3: 37; 4: 10; 5: 1; 6: 1. Every |deg| in 0..6
is attained (also by non-degenerate colourings). Max 6: sphere #128691 only (30 facets, colouring 0012341234,
non-degenerate). Degree 5: #15321, #57765 (non-degenerate), #75443, #76249.
**Claim 2.3 (independent check, `brute.py`).** All 5¹⁰ colourings without symmetry reduction (numpy, separate orientation
code) on spheres #0, #198, #15321, #57765, #101272, #128691 give the same maxima and the same sets of attained |deg|.
**Claim 2.4 (geometric check, `verify.py`, self-contained).** For every example in `data/examples.json`: closed
3-manifold with 2-sphere links; deg_m equal for m = 0..4; and the Brouwer degree of the perturbed vector map (colour i ↦
vertex a_i of a 4-simplex around the origin, plus small integer noise), computed as the signed number of facet cones
containing a random direction, in exact rational arithmetic, for 3 directions, equals deg.

## 3. Consequences for λ
**Claim 3.1.** λ(3,d) = 5, 8, 9, 10, **10, 10** for d = 1..6; Λ(3,d) is the same; λ\*(3,3,d) is the same (the spheres
attaining 4, 5, 6 at 10 vertices include polytopal ones: #128691, #57765, #15321, #75443, #76249 are polytopal by §1).
New: d = 5, 6. Lower bounds from Claim 2.1 (≤ 9 vertices give ≤ 3). The formula λ(3,d) = d + 6 (true for d = 2, 3, 4)
fails at d = 5.
**Claim 3.2.** λ(3,7) and Λ(3,7) are 11 or 12. Lower bound: Claim 2.2. Upper bound: a 12-vertex 3-sphere with a
non-degenerate colouring of degree 7 (`v12.py`; also `examples.json`: v12_degree7) obtained from an 11-vertex sphere with
a non-degenerate degree-6 colouring having one facet of the minority sign, by Wang's move (§4). The 11-vertex spheres
searched (`ext11.py`: every facet subdivision of the 5 spheres with max ≥ 5 and of 200 with max 4, plus all bistellar
flips of the subdivisions of the top 5; 6,045 types) have max 6 — no conclusion about λ(3,7) = 11.
**Claim 3.3 (Ryabichev's Question 3, data only; `q3.py`).** Our degree of the periodic colouring φ_k (i ↦ i mod 5) of
C(k,4) agrees with Wang's formula q^{h−j}(q+1)^j for k = 6..40 (we ran 6..40; the package runs 6..16). Since φ_10 = φ_11 =
φ_12 = 4, the census and Claim 3.2 show φ_k is not degree-maximal among k-vertex spheres for k = 10, 11 (≥ 6), 12 (≥ 7);
Wang showed k = 9. Simulated annealing over all colourings of C(k,4), k ≤ 16, never beat φ_k.
**Claim 3.4 (facet-minimal maps; BGT Conjecture 40 asks, for n = 3, for d = 5..9).** Degree 6 is attained facet-minimally
(30 = 5·6 facets) on 10 vertices (#128691). Degree 5 at 10 vertices needs ≥ 29 facets (non-degenerate degree-5 colourings
only on #57765, 29 facets), so the open case d = 5 is not decided here.
**Claim 3.5 (a correction of our own).** The bound |deg| < (3k² − 11k)/16 that holds for all vertex maps on k-vertex
3-spheres (our published Theorem M) does NOT improve the colouring bound: for colourings each target facet needs ≥ |d|
preimages, so 5|d| ≤ F ≤ k(k−3)/2 (upper bound theorem), i.e. λ(λ−3) ≥ 10d — stronger than λ² > 16d/3.

## 4. BGT Question 42: "Fix n ≥ 3 and d ≥ 1. Let K be a triangulated n-sphere, and let f : K → S^n_{n+2} be a simplicial map of degree d. Must K be a polytopal sphere?" — Claim: no, for n = 3 and every d ≥ 1, even for non-degenerate maps
**Lemma 4.1.** Let K' be the stellar subdivision of a simplicial 3-sphere K at a facet σ (new vertex v, link ∂σ). If K'
is the boundary complex of a convex 4-polytope P', then K is the boundary complex of P := conv(Vert(P') ∖ {v}).
*Proof.* Every vertex of P' other than v is a vertex of P. Each facet of P' not containing v keeps its supporting
hyperplane, so it is a facet of P; these are exactly the facets of K other than σ and they form a 3-ball B whose
boundary is ∂σ. ∂P is a 3-sphere containing B, so ∂P ∖ int B is a 3-ball with boundary ∂σ. A facet of P in it has all
its vertices in σ: a vertex u ∉ σ already has its whole star in B (its link in B is a 2-sphere), and in the simplicial
3-sphere ∂P no further facet can contain u. So ∂P ∖ int B consists of the single facet σ and ∂P = K. ∎
**Moves** (all are facet subdivisions; the new vertex gets the colour missing from the subdivided facet, so
non-degenerate maps stay non-degenerate): subdividing a non-degenerate facet whose contribution has the sign opposite
to deg ("minority") raises |deg| by 1 (Wang); subdividing a majority facet lowers |deg| by 1; Ryabichev's A(K)
(Prop. 3 of arXiv:2512.01137) raises |deg| by 1 with 3 vertices.
**Seeds.**
- Degenerate maps: d = 1 on any 3-sphere (colour one facet 0,1,2,3, all other vertices 4); d = 2 on both non-polytopal
  8-vertex spheres (`data/q42_nonpolytopal_degree2_V8.json`; f = (8,28,40,20), (8,27,38,19); Barnette's and Brückner's).
- **Non-degenerate: among the 85,878 non-polytopal 10-vertex spheres exactly three carry a non-degenerate colouring of
  nonzero degree: #107236 (degree 2, colouring 0012344321), #107427 (degree 2, 0012344231), #101272 (degree 4,
  0012343421)** (census + §1 classification; `post.py`, `q42nd.py`). Non-polytopality: all three are absent from
  Firsching's list (§1); #107236, #107427 also by our oriented-matroid test `polysat.py` (a rank-5 uniform chirotope with
  χ(F ∪ w) = ε_F for facets F, vertices w ∉ F, plus all 3-term Grassmann–Plücker relations: UNSAT ⇒ not polytopal); for
  #101272 polysat is SAT (inconclusive) — it is the sphere of our earlier published certificate (repository
  laughingbear/topological-degree-n3k3, folder n4k5: four compatible chirotopes, each refuted by a biquadratic final
  polynomial).
**Claim 4.2.** Starting from the seeds, the moves give non-polytopal 3-spheres with maps of every degree d ≥ 1:
non-degenerate from #107236 / #107427 with d + 8 vertices for d ≥ 2 (and degree 1 on 11 vertices by one majority
subdivision); checked by `family.py` up to d = 10 (degree equal on all five targets, non-degeneracy, links), polysat
re-run up to 11 vertices (UNSAT). Non-polytopality of all members follows from Lemma 4.1.

## 5. Things we know are weak
- Completeness/distinctness of the 10-vertex list (§1) is checked only indirectly.
- polysat is a necessary condition for polytopality (UNSAT certifies non-polytopal); its encoding was reviewed with
  our addendum 1 in November, but please re-read it.
- The 11-vertex search (Claim 3.2) is heuristic.
- Novelty: a few web searches only (Musin v7, Wang's Zenodo v2.0, BGT v2, Ryabichev v3 contain no values beyond
  λ(3,4) and no census beyond 9 vertices; nothing else found).
- BGT may intend Question 42 differently (e.g. with further restrictions); we answer it as literally stated.
