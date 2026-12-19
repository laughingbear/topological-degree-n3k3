# P586 literature check — Lemma Q, Corollary Q′, (23/168)V² degree bound
Date: 2026-12-19. All references below were located and checked (arXiv API / PDF text / Crossref) during this check.

## Verdicts
| Item | Verdict |
|---|---|
| 1. Lemma Q (|lk(H,K)| ≤ ½Σ c_j(K) + (n/2)c_0(K), via a 2-chain of discs in great spheres through the edges) | **NOT FOUND**. The general method (bound lk by counting crossings of K with a spanning surface made of flat pieces) is standard folklore. This exact edge-sphere/strip statement, and its R³ half-strip analogue, were not found |
| 2. Corollary Q′ (|lk(H,−H)| ≤ Σβ_j + 3n) | **NOT FOUND**. The hemisphere ⇒ lk(H,−H)=0 fact is elementary, and lk(K,−K) for curves in S³ appears in recent differential geometry (see below). No quantitative bound in terms of great-sphere crossings was found |
| 3. |deg| ≤ (23/168)V² for the n=4 cyclic/topological-degree problem | **NOT FOUND (new constant)**, but a **bound of the same order is KNOWN**: Bihan's Theorem 2 gives |deg F| < ½ M(4,N) = N(N−3)/4 ~ N²/4. So the new result improves the leading constant from 1/4 to 23/168 ≈ 0.137. It is not the first quadratic bound. The addendum must say this explicitly |

## Closest works

### For item 3 (must cite)
- **F. Bihan, "Descartes' rule of signs for the topological degree", arXiv:2611.34336 (Nov 2026).** Theorem 2: if n,k ≥ 2 and all maximal minors of A and C are nonzero, then |deg F| < ½ min(M(n,N), M(k,N)), where M(d,N) is the number of facets of the cyclic d-polytope with N vertices. For d=4, M(4,N)=N(N−3)/2. That gives |deg F| < N(N−3)/4, which is quadratic in N with leading constant 1/4. The paper says that for n,k ≥ 3 it is unknown whether this bound is sharp: it gives |deg F| ≤ 4 for n=k=3 and ≤ 13 for n=k=4. Theorem 2′ settles D(n,2)=D(2,n). Theorem 3 (H-duality) proves D(n,k)=D(k,n).
  → Compare our 23/168 directly with this 1/4. Check that our "V" is Bihan's N (number of monomials/vertices) before stating the ratio.
- **F. Bihan, "Topological degree of sparse polynomial maps", arXiv:2610.29808 (v2; title earlier "Topological degree of fewnomial maps").** This is the facet-sum and Viro-type signed-count formulas for deg F under the half-space condition (H). It is the source of the framework.
- Background only: F. Bihan, P.-J. Spaenlehauer, "Sparse polynomial systems with many positive solutions from bipartite simplicial complexes", arXiv:1510.05622 (uses cyclic polytopes). F. Bihan, arXiv:2612.02674 "Polynomial systems with C(n+k,n) positive solutions" (Dec 2026, cyclic-polytope subcomplexes, lower-bound side).
- Amplituhedron sign-flip side, which we did not re-verify for an n=4 degree bound: Parisi–Sherman-Bennett–Williams, "The m=2 amplituhedron and the hypersimplex", arXiv:2104.08254. Arkani-Hamed–Thomas–Trnka, "Unwinding the amplituhedron in binary", arXiv:1704.05069. Neither has a quadratic degree bound of our type.

### For items 1–2 (connections; none contains Lemma Q/Q′)
- **K. Enomoto, Y. Kitagawa, M. Umehara, "Rigidity of the Clifford tori as immersed surfaces in the 3-sphere", arXiv:2612.15986 (10 Dec 2026).** This is the closest in spirit to Q′. They study lk(K,−K) (eq. 3.2) and lk(K r_θ, K) for frame-lifts K ⊂ S³ of spherical curves. They express the *change* of linking number as a signed count of crossings (Prop. 3.2) and prove Lγ(π) > Lγ(2π) = lk(K,−K) (Prop. 3.3). It is smooth and uses quaternionic translates. It gives no upper bound on |lk(K,−K)| via great-sphere crossings and nothing polygonal. It is worth citing as recent use of antipodal self-linking in S³. It also cites Y. Kitagawa, "Embedded flat tori in the unit 3-sphere", J. Math. Soc. Japan 47 (1995) 275–296, which uses linking numbers to show that embedded flat tori are antipodally invariant. We have not checked Kitagawa 1995 itself.
- **D. DeTurck, H. Gluck, "Linking integrals in the n-sphere", arXiv:0802.0320.** Linking number in S^n as the degree of a map from the join K*L. This is an integral formula, not a combinatorial bound.
- **J. Hass, J. C. Lagarias, "The minimal number of triangles needed to span a polygon embedded in R^d", in Discrete and Computational Geometry (Algorithms and Combinatorics 25), Springer 2003, pp. 509–526, DOI 10.1007/978-3-642-55566-4_23; arXiv:math/0211364.** An n-gon in R³ bounds an embedded surface of ≤ 7n² triangles, and some need ≥ ½n² − O(n). Their lower bounds come from genus and writhe, not linking. This is the closest "spanning surfaces made of flat pieces, counted against edges" analogue. Lemma Q's chain of discs in great spheres through the edges is a different, non-embedded, multiplicity-weighted construction.
- **Y. Diao, C. Ernst, E. J. Janse van Rensburg, "Upper bounds on linking numbers of thick links", J. Knot Theory Ramifications 11 (2002) 199–210, DOI 10.1142/S0218216502001573.** This bounds linking numbers by length and thickness, not by edge counts or plane crossings.
- **C. Adams et al., "Duality properties of indicatrices of knots", arXiv:1205.5248.** Bridge maps and tantrix/binormal indicatrices, with versions for stick knots. It is related to "great-sphere crossing counts of polygons" but does not bound linking.
- **S. Pacitti Gentil, "New four-vertex type theorems for spherical polygons", arXiv:2404.08077.** Discrete Segre/Ghomi results on spherical polygons, with lower bounds on inflections plus self/antipodal intersections. This is the discrete Sturm–Hurwitz/Barner-type circle of ideas. It has no linking bounds.
- Stick-number literature (Adams et al., Negami, Huh–Oh, Insko–Trapp arXiv:1308.0709, Hong–No–Oh arXiv:1402.1642) bounds stick number against crossing number. The trivial projection bound |lk(H,K)| ≤ (# H–K crossings)/2 ≤ nm/2 is folklore. None of these papers has bounds through counts of crossings with planes or spheres through edges.

## Suggested citations for the addendum
1. Bihan, arXiv:2611.34336, Theorem 2. This is required: the prior quadratic bound N(N−3)/4, which we improve to (23/168)V².
2. Bihan, arXiv:2610.29808, for the degree formulas.
3. Enomoto–Kitagawa–Umehara, arXiv:2612.15986, for antipodal self-linking lk(K,−K) in S³ and crossing-count formulas.
4. Hass–Lagarias 2003, for polygonal spanning surfaces with O(n²) flat pieces, as context for Lemma Q.
5. Optional: DeTurck–Gluck arXiv:0802.0320 (linking in S^n), Pacitti Gentil arXiv:2404.08077 (discrete Barner/Segre-type results for spherical polygons).

## Caveats
I did not find a paper stating Lemma Q or Q′, but the searches had limits. MathOverflow returned nothing relevant, and books (e.g. Banchoff/Pohl-era surveys, Fenchel) could not be searched in full text. The method itself (bounding lk by crossings of K with a spanning chain) is standard, so claim novelty only for the specific edge-sphere chain and the resulting quantitative bounds.
