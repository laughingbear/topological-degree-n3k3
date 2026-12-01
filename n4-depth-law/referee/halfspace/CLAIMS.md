# Claims for cold review — topological degree on cyclic 4-polytopes, work of 2026-11-30 (afternoon)

You are asked to referee the claims A–F below. Nothing here is published. Some of it may be wrong: your job is to
find the errors. Sections "Not claimed" lists conjectures that you are NOT asked to prove, only (if you wish) to attack.

## 0. Setting and what may be assumed

**Complex.** V ≥ 7. K = boundary of the cyclic polytope C(V,4), vertices 0..V−1 in cyclic order (indices mod V).
Facets (Gale): G_ij = {i, i+1, j, j+1} for the two "edges" {i,i+1}, {j,j+1} of the V-cycle disjoint; V(V−3)/2 facets.
Every pair of vertices is an edge of K (neighbourly).

**Vertex map.** Vectors C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero ("a map on C(V,4)").
Facet sign: **s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1})** for G = G_ij (rows in this order; this is the coherent
orientation of K normalised to + on {0,1,2,3}; published, repo below, `n4-linking`, Lemma B).
**Degree.** For generic u ∈ R⁴: deg(C) = n_0(u) := Σ_G s_G·[u ∈ open cone(C_G)]. It does not depend on u (published).
More generally, writing u = Σ_{k∈G} c_k C_k, let P_G(u) ⊆ G be the set of k with c_k < 0, and
n_k(u) := Σ_G s_G·[|P_G(u)| = k]. Known and independent of u: n_0 = n_4 = deg, n_1 = n_3 =: X.

**Link degree.** For a face T of K (vertex, edge, triangle), w_T := the degree of the link map of T, i.e. for any
generic u: **w_T = Σ_{G ⊇ T} s_G·[P_G(u) ⊆ T]** (u lies in cone(G∖T) + span(T)). For a facet put w_G := s_G.
w_v is the link degree of the vertex v; w_{xy} is the winding number of the link polygon of the edge xy about the origin of
R⁴/span(C_x, C_y) (a 4-gon if x, y are not adjacent in the cycle, a (V−2)-gon if they are).

**Notation.** b := ⌊(V−3)/2⌋. D(V) := P(P−1)/2 with P := ⌊(V−1)/2⌋ (the conjectured maximum of deg on C(V,4); attained
by C_i = (−1)^i (cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = πi/V, for odd V). f_b(h) := h(2b+1−h)/2 = hb − C(h,2).
For a vertex set U, C^{(U)} := the map with C_x replaced by −C_x for x ∈ U.

**You may assume (already refereed):**
- Published (https://github.com/laughingbear/topological-degree-n3k3): `n4-linking` (deg = ½·lk(Γ, −Γ), Γ the closed
  polygon through C_i/|C_i| on S³ with short geodesic edges; Γ ∩ −Γ = ∅); `n4-two-removal` **Lemma A**: for every
  vertex x, C∖x (delete C_x) is a map on C(V−1,4) and |deg(C) − deg(C∖x)| ≤ ⌈(V−4)/2⌉.
- Refereed 2026-11-30, unpublished — **Lemma W**: |w_v| ≤ b for every vertex v of every map on C(V,4).
  (Proof for reference: v = 0; the link of 0 is the cone from vertex 1 over the cycle (2, …, V−1) together with the
  fan of triangles {V−1, j, j+1}, j = 2..V−3; evaluate the link degree at a direction close to −C̄_1: no triangle
  with vertex 1 covers it; two consecutive fan triangles that both cover it have opposite signs; so the net count is
  at most ⌈(V−4)/2⌉ = b.) Also: deg(C) − deg(C^{({v})}) = w_v.
If you find that one of these is itself wrong or mis-stated, say so first.

## A. Twist-cost formula and half-space formula (pen and paper; the main item)

**Theorem A1.** For every map C and every vertex set U:
  deg(C) − deg(C^{(U)}) = S(U) := Σ_{∅ ≠ T ⊆ U, T a face of K} (−1)^{|T|−1} w_T     (w_G = s_G for facets).
The statement and proof use nothing about C(V,4): claimed for any oriented simplicial sphere of any dimension with a
vertex map (facet determinants nonzero), with the obvious definitions.

*Proof.* Fix generic u. By the formula for w_T, S(U) = Σ_G s_G · Σ_{T : P_G ⊆ T ⊆ G∩U, T ≠ ∅} (−1)^{|T|−1}.
Put A = G∩U. If P_G = ∅ the inner sum is Σ_{∅≠T⊆A}(−1)^{|T|−1} = [A ≠ ∅]. If P_G ≠ ∅ and P_G ⊆ A it is
(−1)^{|P_G|−1} Σ_{S ⊆ A∖P_G} (−1)^{|S|} = (−1)^{|P_G|−1}[A = P_G]. If P_G ⊄ A it is 0. Hence
  S(U) = Σ_{G∩U≠∅} s_G [P_G = ∅] − Σ_{G∩U≠∅} s_G (−1)^{|G∩U|} [P_G = G∩U].
In C^{(U)} the facet G has sign s_G(−1)^{|G∩U|} and its open cone contains u iff P_G(u) = G∩U. So
  deg(C) − deg(C^{(U)}) = Σ_G s_G[P_G = ∅] − Σ_G s_G(−1)^{|G∩U|}[P_G = G∩U],
and the facets with G∩U = ∅ contribute s_G[P_G=∅] − s_G[P_G=∅] = 0. ∎

**Corollary A2 (half-space formula).** Let ℓ be a linear functional, U = {x : ℓ(C_x) > 0}, and ℓ(C_x) ≤ 0 for all
x ∉ U. Then deg(C) = S(U). In particular: U = ∅ ⟹ deg = 0; U = {x} ⟹ deg = w_x;
U = {x, y} ⟹ deg = w_x + w_y − w_{xy}.
*Proof.* Take u with ℓ(u) > 0. If P_G(u) = G∩U ≠ ∅ then u = Σ c_k C_k with c_k < 0 exactly on G∩U, so
ℓ(u) = Σ_{k∈G∩U} c_k ℓ(C_k) + Σ_{k∈G∖U} c_k ℓ(C_k) < 0, a contradiction. So the second sum in the formula for S(U)
vanishes and the first is n_0(u) (a facet covering u must meet U). ∎
(Remark: the vectors with ℓ = 0 need no special treatment in this proof. Check that.)

Numerical evidence: `code/incl.py` (17 maps, all hyperplanes through three vectors and 150 random ones each, both
sides, |U| ≤ 5; note it SKIPS sets U containing a whole facet — the theorem claims those too, test them yourself),
`code/twist.py` (25 random subsets with |U| ≤ 5 on each of 17 maps: 425/425).

## B. Depth law: two proved cases (pen and paper)

**Statement (H)_V (a conjecture, not claimed):** for every map on C(V,4) and every hyperplane {ℓ = 0} through three of
the vectors, with h := the number of vectors on the smaller open side: |deg| ≤ f_b(h).
(h ≤ b always; h = b gives deg ≤ D(V) when V is odd, and b(b+1)/2 = D(V) when V is even as well.)

**Claim B1.** (H)_V holds for h = 0 and h = 1, every V ≥ 5. (h = 0: deg = 0. h = 1: deg = w_x, |w_x| ≤ b = f_b(1).)
With A2 this needs no hyperplane through three vectors: any closed half-space containing all but one vector.
**Claim B2.** For odd V: (H)_{V−1} for all h′ ≤ ⌊(V−4)/2⌋ implies (H)_V.
*Proof.* V odd, b = (V−3)/2, U the smaller side, |U| = h ≥ 1, x ∈ U. C∖x is a map on C(V−1,4) with
b′ = ⌊(V−4)/2⌋ = b − 1, and the same hyperplane has h − 1 vectors on the side of U and V−3−h ≥ h on the other, so its
smaller side has h − 1 ≤ b − 1 vectors. By (H)_{V−1}: |deg(C∖x)| ≤ f_{b−1}(h−1) = (h−1)(2b−h)/2. By Lemma A:
|deg(C)| ≤ b + (h−1)(2b−h)/2 = h(2b+1−h)/2 = f_b(h). ∎
(Check: the three vectors spanning the hyperplane are not deleted; ⌈(V−4)/2⌉ = b for odd V; the arithmetic.)

## C. Two-views identity (proof only sketched — please prove or refute, and test)

A **frame** is g ∈ GL(4, R) with det g > 0; write gC_i = (z₁(i), z₂(i)) ∈ R² × R². Extend linearly along the edges:
Γ̃ := the closed polygon in R⁴∖0 with vertices gC_i (segments between consecutive vertices). Generic frame: neither
planar polygon z₁(Γ̃), z₂(Γ̃) passes through 0. p := winding number of z₁(Γ̃) about 0, q := that of z₂(Γ̃).
φ := arg z₁, θ := arg z₂, r := |z₁|/|z₂| along Γ̃. An **antipodal crossing** is an ordered pair (s, t) of points of Γ̃ on
different edges with φ(s) ≡ φ(t) + π and θ(s) ≡ θ(t) + π (mod 2π); its sign ε(s,t) := sign(θ′(s)φ′(t) − φ′(s)θ′(t))
(derivatives along the polygon); it is **low** if r(s) < r(t).
**Claim C1.** For every generic frame: 2·deg(C) = p·q + J, J := Σ ε(s,t) over the low antipodal crossings.
(Sketch: Γ and −Γ lie in S³ minus the two great circles {z₁ = 0}, {z₂ = 0} ≅ T² × (0,∞), both of class (q, p);
pushing Γ to r = ∞ turns it into p copies of the circle {z₂ = 0}, whose linking number with −Γ is p·q; every antipodal
crossing passed on the way changes the linking number by its sign; deg = ½ lk(Γ, −Γ).)
The sign convention of ε and "low vs high" was fixed by matching `code/tor.py` to the data, not derived — treat the
convention as part of what must be verified. Evidence: `tor.py` (function `pqJ`), about 20,000 map/frame pairs, no failure.
**Claim C2.** J ≡ p·q (mod 2); if a generic frame has no antipodal crossing then deg = p·q/2.
**Claim C3.** p and q are at most ⌊(V−1)/2⌋ in absolute value (each edge subtends an angle < π).
**Claim C4 (computer).** "Every map has a frame with p·q ≥ 2·deg" is FALSE: `code/conjF_counterexamples.json`
(V = 9..14; e.g. V = 13: deg 7 while the largest |winding number| over all planes is 3, so p·q ≤ 9 < 14).
The maximum over frames is computed by `code/fr.py` (`W`), which visits the neighbourhood of every common transversal
of 4 edge lines — check that this really finds the maximum (or find a frame with larger p·q).

## D. Sign-flip law (pen and paper + exhaustive check)
For σ ∈ {±1}^V let C^σ := (σ_i C_i). Fix generic u; e_G ∈ {±1}⁴ := signs of the coordinates of u in the basis C_G;
t_G := s_G·∏_{k∈G} e_G(k).
**Claim D1.** deg(C^σ) = Σ_G t_G·[σ|_G = e_G] = (1/16) Σ_G t_G ∏_{k∈G} (1 + e_G(k)σ_k) for every σ.
(Proof: the coordinates of u in the basis (σ_kC_k) are σ_k c_k; the facet determinant is multiplied by ∏_{k∈G}σ_k.)
**Claim D2.** Hence σ ↦ deg(C^σ) is a polynomial of degree ≤ 4 in σ; deg(C^{−σ}) = deg(C^σ); the coefficient of
∏_{k∈G}σ_k is s_G/16; and the mean over all 2^V σ is (1/16)Σ_G t_G = (F₊ − F₋ − 4X)/16, F± = numbers of facets with
s_G = ±1. Evidence: `code/flip.py` (all 2^V patterns on 6 maps).

## E. Length does not bound the degree (remark)
**Claim E.** For even p ≥ 2 and 0 < a < π/2 the closed curve Γ_a(t) = (cos a·e^{ipt}, sin a·e^{it}) ⊂ S³ ⊂ C² is
disjoint from −Γ_a, lk(Γ_a, −Γ_a) = ±p, and length(Γ_a) → 2π as a → π/2. So no bound for lk(Γ, −Γ) in terms of the
length of Γ exists, while for V-gons with short edges |lk| < V(V−3)/2.

## F. Computer results (float arithmetic unless said; please re-derive independently where feasible)
- **F1 (`code/twist.py`).** Over ALL pairs and ALL triples of vertices of the 17 test maps: max S(pair) and max
  S(triple) never exceed 2b−1 and 3b−3; equality on the cyclic maps V = 9, 11, 13 and on the three maximal messy
  maps (V12 deg 10, V14 deg 15 ×2 in `maps.json`). The unconditional bound S(U) ≤ f_b(|U|) FAILS for |U| = 4
  (V12 deg 10 map, U = {1, 8, 10, 11}: S = 11 > 10).
- **F2 (`code/edge.py`).** "w_y = b ⟹ w_{xy} = 1 for all x not adjacent to y" holds on the odd-V maps tested and
  fails 18 times on the even-V maps V12, V14 of `maps.json` (w_y = b, w_{xy} = 0).
- **F3 (`code/order.py`).** For half-space sets U (side of a 3-vector hyperplane, 2 ≤ |U| ≤ b): an ordering of U with
  every increment S(x_1..x_r) − S(x_1..x_{r−1}) ≤ b − (r−1) exists for all such U at odd V, and does NOT exist for
  some U on the even-V maximal maps (V12 deg 10: exists for 166 of 220; V14: 302 and 274 of 364).
- **F4 (`code/uexact.py`, logs `logs/frames/ux_*.txt`).** Statement (U): "for every 3-vector hyperplane with smaller
  side h ≥ 2 there is a direction d in the hyperplane (pushed slightly towards the small side) lying in at most
  f_b(h) open facet cones." On the 23 maps of `umaps.json`: true for every hyperplane; minimum coverage = f_b(h)
  exactly on cyc9, cyc11, V12_d10_57, V14_d15_84/86 (and V12_d9_5cheap at h = 3). Method: all pairwise intersections
  of the great circles bounding the cones on the hyperplane, 36 probe points around each. Is the enumeration of
  cells complete? Is the "push towards the small side" handled correctly?
- **F5 (`code/hq.py` + `code/qb.py`, logs `logs/qsum/h*_*.txt`, `depth*.txt`).** Chirotope relaxation, one view
  (vertex 0, Grassmann–Plücker relations on the 6-sets through 0): the maximum of M_4(0) (the relaxation's degree)
  subject to "some pair a, b has ≤ h points on the smaller side of the hyperplane (0, a, b)" equals f_b(h) for
  V = 9..13 and all h; for V = 14 at h = 4 (15 UNSAT) and V = 15 at h = 4, 5. V = 14, 15 at h = 2, 3: at-bound SAT,
  one-above not finished. Re-run small V; check that the encoding of the side condition and of M_4 means what is
  claimed, and that UNSAT in the relaxation really implies the statement for real maps.

## Not claimed (conjectures; attack them if you have time)
- (H)_V for 2 ≤ h ≤ b; the maximum of deg on C(V,4) equals D(V) for all V.
- Pair Lemma: w_x + w_y − w_{xy} ≤ 2b − 1 for every pair of vertices of every map on C(V,4).
- Triple Lemma: S({x,y,z}) ≤ 3b − 3 for every triple.
A counterexample to any of these (an explicit integer or rational map) would be the most valuable thing you can return.

## Files
`code/maps.json` (10 stored maps, integer coordinates), `code/umaps.json` (23 maps for F4),
`code/conjF_counterexamples.json`, `code/*.py` (numpy; `hq.py`, `qb.py` need python-sat), `logs/` (server output).
`code/fr.py`: `cyc(V)`, `facets(V)`, `deg(C)`, `mu`, `W`. `code/tor.py`: `pqJ` (the identity C1).
