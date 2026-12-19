# n = 4: the rung laws are linking-number bounds — a hexagon and an m-gon link at most ⌊3m/2⌋ times (2026-12-09)

Twenty-fifth addendum to the n = 4 results of this repository. It uses the notions of the twenty-first to twenty-fourth
([n4-window-law/](../n4-window-law/README.md), [n4-window-ladder/](../n4-window-ladder/README.md)): signed sinks seen from a vertex,
the gain of a column, rungs. Found with Claude. Theorems 25.6 and 25.7 are computer-assisted, and the sign-map form of Lemma 25.2 is
proved by exhaustive enumeration. Sections 1–5 were checked in an independent cold review in a fresh session, with the reviewer's own
code throughout (`referee/`); the second encoder of Theorem 25.7 (`code/p320_cyclic_sat.py`) and section 6 were added after that
review. The write-up as a whole was then audited by a second referee in a fresh session (`referee/writeup/`: report, a third encoder
for Theorem 25.7, own recounts of every witness, an own Alexander-polynomial method for section 6). Not peer-reviewed.

**In one paragraph.** The sink count that this repository studies has a plain geometric meaning: a sink is a piercing of a triangle
by an arc on the 3-sphere, the gain of a column is the number of times an arc pierces a fan of triangles, and the total gain of a
closed chain of columns is a linking number of two polygons. Read this way, the rung-2 law of Addendum 21 becomes a statement outside
the setting of topological degrees: **a hexagon and a polygon with m sides, disjoint, on S³ or in R³, have linking number at most
⌊3m/2⌋ in absolute value** (Theorem 25.6). The best general bound we found in the literature is mn/2 for polygons with m and n sides
(here 3m); improving it to mn/4 is named there as a goal. We also prove mn/4 — precisely ⌊m/2⌋⌊n/2⌋ — whenever one of the two polygons
is planar (Theorem 25.4), and for a hexagon and an m-gon prove |lk| ≤ ⌊3m/2⌋ − 1 for 3 ≤ m ≤ 11, which is the exact maximum for
3 ≤ m ≤ 8 (Theorem 25.7).

## 1. Setting

Vectors in R⁴; χ = sign of the determinant. A *polygon* is a closed chain of geodesic arcs on S³ between consecutive vectors (each arc
shorter than π, i.e. consecutive vectors not antipodal); a *path* is an open chain. Polygons in R³ are a special case (central
projection of an open hemisphere). "General position" for a statement means: every four of the vectors that occur in it are
independent.
Base polygon A = (A₀, …, A_{n−1}), n = 2j + 2 (rung j). For vectors J, K the *cell* of row i (1 ≤ i ≤ 2j) is (A_i, A_{i+1}, J, K); it is
a *sink of sign g* if χ(A_i, A_{i+1}, J, K) = g and replacing any one of the four entries by A₀, in place, gives −g. The *gain* w(J, K)
of the column J → K is the sum of the signs of its sink rows. For j = 2, 3 and J, K two consecutive vertices this is the column gain of
Addenda 21–24.
Orientation: S³ is oriented as the boundary of the unit ball. For disjoint polygons A, C let lk(A, C) be the intersection number of C
with the cone over A from A₀, i.e. the 2-chain F_A = Σ_{i=1}^{n−2} (A₀, A_i, A_{i+1}). (Any other 2-chain with boundary A gives the same
number, since H₂(S³) = 0.) In an affine chart this is minus the classical right-handed linking number; only absolute values are used
below.

## 2. Three identities

**Lemma 25.1 (a sink is a piercing).** In general position, row i is a sink of sign g if and only if cone(A₀, A_i, A_{i+1}) meets
cone(−J, −K), that is, the arc from −J to −K pierces the triangle (A₀, A_i, A_{i+1}); and then g = sign det(A₀, A_i, A_{i+1}, −K).
*Proof.* By Cramer's rule the sink condition says that the coefficients of A₀ in the basis (A_i, A_{i+1}, J, K) are all negative:
A₀ + aA_i + bA_{i+1} + cJ + dK = 0 with a, b, c, d > 0, i.e. A₀ + aA_i + bA_{i+1} = c(−J) + d(−K). Substituting J from this relation
into det(A_i, A_{i+1}, J, K) gives the sign. ∎
Hence w(J, K) is the signed number of piercings of F_A by the arc −J → −K, and the total gain of a path of columns c₀, …, c_k is the
intersection number of the path −c₀, …, −c_k with F_A.

**Lemma 25.2 (tetrahedron).** For T = (a, b, c, d) with o = χ(T) and an arc x → y in general position,
π(bcd) − π(acd) + π(abd) − π(abc) = −o·([y ∈ cone T] − [x ∈ cone T]), where π(u, v, w) is the signed piercing of the triangle
(u, v, w) by the arc. (For real vectors: the four faces with these signs are the boundary of the oriented 3-cell cone T, and the
intersection number of the arc with that boundary is the right side.) The same identity holds for every sign map on the 4-subsets of a
6-set {a,b,c,d,J,K} that satisfies its fifteen 3-term Grassmann–Plücker relations (3,840 maps, exhaustive; `code/p317_tetra_chi.py`
and the reviewer's own enumeration), with π read as a sink seen from the first vertex and [−X ∈ T] as "X in place of each vertex of T
gives −χ(T)". So in a relaxation it is available for every T whose 6-set carries all its relations (sufficient; dropping any single
relation still leaves the identity true, so this condition is not shown to be necessary).

**Lemma 25.3 (round trip).** For any three vectors J, K, L in general position with A,
w(J, K) + w(K, L) = w(J, L) + ℓ, where ℓ is the signed number of edges of A that pierce the triangle (−J, −K, −L); and |ℓ| ≤ n/2.
*Proof.* The closed path −J → −K → −L → −J bounds the triangle, so its intersection number with F_A equals that of A with the
triangle; and w(L, J) = −w(J, L). Each edge of A crosses the great 2-sphere of the triangle at most once, and along a closed polygon
the crossings alternate in direction. ∎
The bound is attained: a triangle and a 2c-gon with |ℓ| = c exist for c = 2, …, 6, in R³ (explicit construction `sharp(c)` in
`referee/scripts/c4_check.py`; coordinates for c = 2, 3, 4 in `referee/sharp_triangle_examples.json`, for c = 2, …, 6 in `referee/writeup/sharp_triangle_examples_c2to6.json`).

## 3. Planar polygons

**Theorem 25.4.** Let A be an n-gon (n ≥ 3) whose vertices lie on a great 2-sphere S, and B an m-gon disjoint from A with no vertex
on S. Then |lk(A, B)| ≤ ⌊m/2⌋·⌊n/2⌋. (The condition on the vertices of B is only for the proof: a small move of B takes them off S
without changing lk.)
*Proof.* Let D be the degree function on S ∖ A of a 2-chain on S with boundary A (defined up to a constant). Then lk(A, B) is the sum
of ±D(y) over the points y where B crosses S, with alternating signs; there are 2c ≤ m such points. Pairing consecutive crossings,
lk is a sum of c differences D(y) − D(y′). Each difference is the signed number of crossings of A with an arc of S from y′ to y; A
crosses the great circle through y′ and y at most n times, alternately, so at most ⌊n/2⌋ times one way (a small move of B removes
degenerate positions without changing lk). ∎
In the reviewer's searches the bound is attained whenever m or n is odd and missed by exactly one when both are even
(n = 4..9, m = 3..8; `referee/c6_break_n*_planar.json`).
*Flat model.* If the base lies within ε of a great 2-sphere and the columns alternate between its two sides, then as ε → 0 the gain
of a column is ±D(−x), where x is the point at which the arc J → K crosses the sphere (so −x is where the arc −J → −K of Lemma 25.1
crosses it) and the sign depends on the orientation of the frame in which D is computed (cold review, C4; `code/p318_roundtrip_flat.py`).
Since consecutive differences of D are at most j + 1 (as in the proof of Theorem 25.4) and |D| ≤ j for the fan from A₀, a path of k
columns then gains at most j⌈k/2⌉ + ⌊k/2⌋. For odd k this is the value L_j(k) = j⌊(k+2)/2⌋ + ⌊(k−1)/2⌋ of the conjectured uniform
middle law, at every rung.

## 4. Closed chains of columns are linking numbers

**Proposition 25.5.** For an n-gon A (n even, rows 1, …, n − 2) and an m-gon B in general position,
Σ_q w(B_q, B_{q+1}) (cyclic) = lk(A, −B) = Σ_{i,q} χ(A_i, A_{i+1}, B_q, B_{q+1})·[p ∈ cone(A_i, A_{i+1}, B_q, B_{q+1})] for every generic
point p, where −B is the antipodal polygon. (The last sum is the degree at p of the join map; p = −A₀ gives the sink count.)
Since −B is an arbitrary polygon when B is, a bound on the gain of every window of rung j is a bound on the linking number of a
(2j+2)-gon with an arbitrary polygonal path, and "seen from one vertex" is the choice of the cone F_A.

## 5. The hexagon

**Theorem 25.6 (computer-assisted).** For every geodesic hexagon A and every m-gon B on S³ with A ∩ B = ∅ (in particular for polygons
in R³): |lk(A, B)| ≤ ⌊3m/2⌋.
*Proof.* (i) *Rung-2 middle law.* Consider the chain whose states are the sign maps on the 4-subsets of {0,1,2,3,4,J} satisfying the
GP relations of that 6-set, together with a free bit β_J (standing for χ(0,4,5,J)); a step is a sign map on {0,…,4,J,K} satisfying
the GP relations of that 7-set; its weight is the signed sinks of rows 1–3 plus 1 if χ(0,4,J,K) = +, β_J = +, β_K = − (the literals
of a positive row-4 sink that do not involve the two free signs of that cell; a negative row-4 sink is counted 0). This is the chain
of Addendum 21. It has 3,840 × 2 states and 1,843,200 transitions; its two-register potential (O ≤ 1, E ≤ 2 in units 2w − 3) reaches
a fixed point, so k consecutive steps from any start weigh at most L₂(k) = ⌊(3k+2)/2⌋ for every k. The reviewer rebuilt the chain
without SAT and without our code (`referee/scripts/c6_chain_own.py`) and confirmed the fixed point and the values for k ≤ 12.
(ii) For a real hexagon and real columns c₀, c₁, … in general position, the signs of the determinants satisfy every GP relation, so
they give a path in this chain; its step weights are at least the true gains w(c_{t−1}, c_t) over rows 1–4, because rows 1–3 are
counted exactly, a real positive row-4 sink implies the three literals, and a real negative row-4 sink (−1) is counted 0 (also
checked on 300,000 real steps, `referee/scripts/c6_real_vs_chain.py`).
(iii) Run r times round the columns B₁, …, B_m. By Proposition 25.5, r·lk(A, −B) ≤ ⌊(3rm+2)/2⌋ for all r, so lk(A, −B) ≤ ⌊3m/2⌋.
(iv) A reflection of R⁴ negates χ and lk; −B ranges over all m-gons; and lk is unchanged by small moves that keep the polygons
disjoint, which removes the general-position hypothesis. ∎
The bound is weaker than the trivial 3(m − 2) (triangulate B; a triangle and a hexagon link at most 3 times) for m = 3 and equal to
it for m = 4; it is new from m = 5 on. The other trivial count, two fan triangles per arc of B, gives 2m.

**Theorem 25.7 (computer-assisted; exact values for short polygons).** For a hexagon A and an m-gon B, disjoint, 3 ≤ m ≤ 11:
|lk(A, B)| ≤ ⌊3m/2⌋ − 1 = 3, 5, 6, 8, 9, 11, 12, 14, 15, and for m = 3, …, 8 the value is attained, also by polygons in R³.
*Proof.* Upper bound: for the 6 + m points with every 3-term GP relation on every 6-subset and exact (two-sided) sinks, "cyclic gain
≥ ⌊3m/2⌋" is unsatisfiable for m = 3, …, 11 — two independent encoders (`code/p320_cyclic_sat.py`, `logs/p320_cyclic.log`;
`referee/scripts/c6_sat_cyclic.py`), and a third one for m ≤ 6 (`referee/writeup/ref3_cyclic_z3.py`); every real pair in general
position gives such a sign map, and Proposition 25.5 applies; the sign of lk and the general-position hypothesis are handled as in
(iv) above. Attainment: explicit coordinates in `referee/c6_break_n6.json` (S³) and `referee/c6_break_R3_n6.json` (R³), linking
numbers recounted by the reviewer (join degree at three points and fan count, stored in the files), by the crossing count of
`code/p321_linktype.py` for m = 3, 4, 5 (`logs/p321.log`), and by the write-up referee (projections, fan count, join degree,
`referee/writeup/ref_lk_R3.py`). ∎
Under the same relations the cyclic maximum for an octagon is 4, 7, 8, 11 for m = 3, 4, 5, 6 (both encoders), and for a quadrilateral
m − 1 for m = 3, …, 10 (reviewer's encoder only; the third encoder agrees for the octagon and the quadrilateral at
m = 3, 4); these values are attained by the planar octagons (m = 3..6) and planar quadrilaterals (m = 3..8) of section 3, so they are the exact maxima there. Every value found, here and in section 3 (where the values are search
maxima, i.e. lower bounds for the true maxima), equals
**⌊n/2⌋·⌊m/2⌋ − [m and n both even]**. We state this as a conjecture for the maximal linking number of an n-gon and an m-gon.
*(Note, 2026-12-19: false for real polygons; a pentagon and a 9-gon in ℝ³ link 9 > 8 times. See
[n4-small-polygon-linking/](../n4-small-polygon-linking/README.md), §3.)*

## 6. Remarks (added after the cold review; checked by the write-up review only)

- *Link types.* The R³ examples of Theorem 25.7 are not (2, 2·lk) torus links: their one-variable Alexander polynomials (two
  projections each, `code/p321_linktype.py`, `logs/p321.log`; three more projections by an independent method, Alexander's region
  matrix, `referee/writeup/ref_alex_regions.py`) are (t−1)(2t²−t+2) for m = 3, (t−1)(t²−t+1)(t²+3t+1) for m = 4 (ten sticks, linking
  number 5), (t−1)(t⁴+1)(t⁶+t³+1) for m = 5; the m = 5 polynomial also differs from that of the other two-component torus link with
  lk = 6, T(4,6). Each component alone has Alexander polynomial 1. SnapPy's census identifies the exterior of the m = 3 link with that
  of L6a2 (6²₂) and the exterior of the m = 4 link with that of L11n253; the m = 5 exterior is not in the census (`referee/writeup/`).
- *Rung 3 by real vectors.* The values L₃(2) = 6, L₃(3) = 7, L₃(5) = 11 of Addenda 23–24 are attained by real vector configurations
  (`witnesses/p316_realised_configs.json`, patterns confirmed by the reviewer and stable under perturbation). In all of the 3 1 3 and
  3 1 3 1 3 examples the eight base vectors lie close to one great 2-sphere (smallest singular value of the 8 × 4 base matrix 0.18–0.34
  against ≥ 0.98 for the other three; heights at most 0.19 for unit vectors) and the columns alternate between its two sides, as in the
  flat model of section 3.
- *What the uniform law would give.* If L_j(k) holds for all k (it is proved for j = 2; for j = 3 up to k = 9, Addendum 24), the
  argument of Theorem 25.6 gives |lk| ≤ mn/4 for an n-gon with n = 2j + 2 and any m-gon. The octagon case, |lk| ≤ 2m, is open.
  *(Note added 2026-12-09, after publication: the octagon case is now proved — Theorem 26.4(a) of the twenty-sixth addendum,
  [n4-pentagon-chain/](../n4-pentagon-chain/README.md), which also restricts the conjecture of section 5 to real polygons.)*

## 7. Literature (as far as we could check)

J. Hsu, *On Relating Linking Number and Stick Number* (REU report, CSU San Bernardino, 2014): lk < mn/2 for a link whose components
have m and n sticks (Prop. 4.3.1), with the improvement by a factor 1/2 named as a goal; a triangle linked n times needs between
2n and 2n + 1 further sticks (Prop. 4.1.1) — the examples of Lemma 25.3 give 2n for n = 2, …, 6. G. T. Jin, *Polygon indices and
superbridge indices of torus knots and links*, J. Knot Theory Ramifications 6 (1997) 281–289, is cited there for a family of
two-component links ("doubles" of torus knots) with s = 2 + 2√(1 + 4·lk) sticks in total, i.e. lk = mn/4 − m/2 when both components have
m sticks. E. Karadayi, *Topics in Random Knots and R-matrices from Frobenius Algebras* (dissertation, Univ. of South Florida, 2010),
§3.4, defines M_n as the largest |lk| of two polygons with n sticks each and conjectures ⌊n/2⌋ ≤ M_n ≤ ⌊n/2⌋ + 2 (Conj. 3.4.11) from
random sampling; the two hexagons with |lk| = 8 in R³ in `referee/c6_break_R3_n6.json` exceed that conjectured upper bound
(5 for n = 6). For the cubic lattice, a link with one planar component and linking number n needs at least
4n + 4 sticks (C. Adams et al., *Stick index of knots and links in the cubic lattice*, J. Knot Theory Ramifications 21 (2012), Prop.
6.2; arXiv:1205.5256). Proposition 25.5 is the S³ analogue of a formula
of J. Viro (Drobotukhina), *Linking number in a projective space as the degree of a map*, arXiv:math/0405364 (the linking number in
RP³ as half the degree of a map from a configuration space of pairs of points). We found no source that proves Theorem 25.4,
Theorem 25.6 or lk ≤ mn/4 in any generality; the search was not exhaustive (several sources, Hsu's report and Karadayi's thesis among
them, were seen only as abstracts or through a reading tool), so we do not claim novelty.

## 8. Not claimed

*(Note added 2026-12-09: the first item below was proved afterwards as an upper bound, see the note in section 6.)*
The octagon bound |lk| ≤ 2m (rung 3 for all k); the conjectured formula of section 5 beyond the listed cases; Theorem 25.7 for
m ≥ 12; attainment of ⌊3m/2⌋ − 1 for m = 9, 10, 11; identities 25.1, 25.3, 25.5 for non-realizable sign maps; the link types of
section 6 beyond what the census identification says; novelty.

## 9. Files

`code/` — `p316_fan.py` (25.1, 25.2 on random vectors; search for sink patterns), `p317_tetra_chi.py` (25.2, sign maps),
`p318_roundtrip_flat.py` (25.3; flat model), `p319_cyclic_linking.py` (25.5), `p320_cyclic_sat.py` (25.7), `p321_linktype.py` (§6).
numpy; python-sat for p320; sympy for p321. Run from inside `code/`.
`logs/` — their outputs (`p316_ident.log` is the `ident` mode of p316; `p320_controls.log` the open-window controls of p320).
`witnesses/` — real vector configurations for rung 3.
`referee/` — the cold review of sections 1–5: report, the reviewer's scripts (own sink and piercing tests, own chain, own SAT
encoders, searches) and witness files. The report refers to the review package of that day (`CLAIMS.md`, context scripts), which is
not reproduced here; `c4_check.py`, `c7_check.py`, `c8_check.py` read that package's paths and `c6_real_vs_chain.py` reads the files
that `c6_chain_own.py` writes to `/tmp`.
`referee/writeup/` — the write-up review: report, third cyclic encoder (z3), own linking-number recounts, own Alexander polynomials
and census identification, own recount of the rung-3 witnesses. `SHA256SUMS`.
