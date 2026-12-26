# n = 4: link degrees, a depth law, and its first two steps (2026-11-30)

Seventh addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); definitions as in
[n4-two-removal/](../n4-two-removal/README.md) and [n4-linking/](../n4-linking/README.md).
Found with Claude. Everything below was checked in an independent cold review before publication (four reviews,
`referee/`); where a review corrected our wording, the corrected wording is used. Not peer-reviewed.

**In one paragraph.** On the cyclic polytope C(V,4) every vertex has a link degree w_v, and |w_v| ≤ b = ⌊(V−3)/2⌋
(Lemma W). Negating a set U of vectors changes the degree by an inclusion–exclusion sum of link degrees (twist-cost
formula), and when U is exactly the set of vectors on one side of a hyperplane the degree *equals* that sum
(half-space formula). This suggests a **depth law (H)**: if only h of the vectors lie on one side of some hyperplane,
then |deg| ≤ hb − h(h−1)/2; at h = b this is the conjectured maximum D(V) on C(V,4), i.e. the constant 1/8 for cyclic
polytopes. We prove (H) for **h ≤ 2 for every V** by hand (h = 2 is the main new result, [h2-proof.md](h2-proof.md)),
show that odd V follows from even V − 1, and record that the referee of one review proved (H) for every h when
V ≤ 12 by computer. We also prove a bound for maps whose facets all have one sign (Theorem S), a "two views" identity,
a sign-flip law, and correct a gap in the fifth addendum (the even-V values D(V) are attained on C(V,4) itself).

## 1. Setting

V ≥ 5. C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. Facets: all sets {i, i+1, j, j+1} whose two cyclic
edges are disjoint (including the V blocks {i, i+1, i+2, i+3}); V(V−3)/2 facets; every pair of vertices is an edge.
A **map** is C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero. Facet sign s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}), rows in
this order, the closing edge written (V−1, 0) (this is the coherent orientation, [n4-linking/](../n4-linking/README.md)
Lemma B). For generic u and a facet G, P_G(u) ⊆ G is the set of vertices at which the coordinate of u in the basis C_G is
negative, and n_k := Σ_G s_G [|P_G(u)| = k]. Known (Hattori and Masuda, *Theory of multi-fans*, 2003, Corollary 3.2): n_k does not depend on u, n_0 = n_4 = deg, n_1 = n_3 =: X.
deg = ½·lk(Γ, −Γ) for the polygon Γ through the C_i/|C_i| on S³ ([n4-linking/](../n4-linking/README.md)).
b := ⌊(V−3)/2⌋ = ⌈(V−4)/2⌉. D(V) := (V−1)(V−3)/8 for odd V and (V−2)(V−4)/8 for even V. C^{(U)}: the vectors of U negated.

**Link degrees.** For a face T (vertex, edge, triangle): **w_T := Σ_{G ⊇ T} s_G [P_G(u) ⊆ T]**, independent of generic u; it
is the degree of the link map of T (for a vertex v: the map from the link 2-sphere to (R⁴/R·C_v) ∖ 0, up to scaling).
For a facet put w_G := s_G. w_xy is the winding number of the link polygon of the edge xy (a triangle at cyclic
distance 2, a 4-gon at distance ≥ 3, a (V−2)-gon for neighbours).

## 2. The twist-cost formula and the half-space formula

**Theorem A1 (twist cost).** For every map and every vertex set U:

    deg(C) − deg(C^{(U)}) = S(U) := Σ_{∅ ≠ T ⊆ U, T a face} (−1)^{|T|−1} w_T.

*Proof.* Fix generic u. Substituting the formula for w_T, S(U) = Σ_G s_G Σ_{T : P_G ⊆ T ⊆ G∩U, T ≠ ∅} (−1)^{|T|−1}. With A := G∩U,
the inner sum is [A ≠ ∅] if P_G = ∅, it is (−1)^{|P_G|−1}[A = P_G] if ∅ ≠ P_G ⊆ A (alternating sum over the subsets of A∖P_G),
and 0 otherwise. So S(U) = Σ_{G∩U≠∅} s_G[P_G = ∅] − Σ_{G∩U≠∅} s_G(−1)^{|G∩U|}[P_G = G∩U]. In C^{(U)} the facet G has sign
s_G(−1)^{|G∩U|} and its cone contains u iff P_G = G∩U; the facets with G∩U = ∅ cancel. ∎
The proof uses nothing about C(V,4): it holds for any oriented simplicial sphere with a vertex map. Applied to the
link sphere of y it gives **w_y(C^{(x)}) = w_y − w_xy** for x ≠ y. The case |U| = 1 (deg(C) − deg(C^{(v)}) = w_v) is the
standard local-degree jump; A1 is it iterated (Möbius inversion over the faces of each facet). The referee found no
prior statement of A1 or A2 and called them elementary and possibly folklore; so do we.

**Corollary A2 (half-space formula).** Let ℓ ≠ 0 be linear, U = {x : ℓ(C_x) > 0} and ℓ(C_x) ≤ 0 for x ∉ U. Then
**deg(C) = S(U)**. In particular U = ∅ gives deg = 0, U = {x} gives deg = w_x, U = {x, y} gives deg = w_x + w_y − w_xy.
*Proof.* Take u with ℓ(u) > 0. If P_G(u) = G∩U ≠ ∅ then u = Σ c_k C_k with c_k < 0 exactly on G∩U, so ℓ(u) < 0; hence the
second sum vanishes, and the first is n_0(u), since a facet disjoint from U cannot cover u. ∎ (Vectors with ℓ = 0 need
no special treatment.)

## 3. Lemma W and same-sign maps

**Lemma W.** For every map on C(V,4), V ≥ 5, and every vertex v: |w_v| ≤ b.
*Proof* (v = 0). The facets through 0 are A_j = {0, 1, j, j+1}, j = 2..V−2, and B_j = {V−1, 0, j, j+1}, j = 1..V−3. Evaluate w_0
at u = −C_1 + εg: every facet containing 1 (all A_j and B_1) has a negative coordinate at C_1 and is not counted. The
remaining B_2, …, B_{V−3} form a path in which B_j, B_{j+1} share the triangle {V−1, 0, j+1}; if both are counted,
det(C_{V−1}, C_0, C_{j+1}, u) is a positive multiple of both det(C_{V−1}, C_0, C_{j+1}, C_j) and det(C_{V−1}, C_0, C_{j+1}, C_{j+2}), so
s_{B_j} = −s_{B_{j+1}}. The counted facets of one sign are pairwise non-adjacent among V − 4: at most ⌈(V−4)/2⌉ = b. ∎
This improves, on C(V,4), the Gauss–Bonnet link bound of [n4-bounds/](../n4-bounds/README.md); the alternation idea is
that of Lemma A in [n4-two-removal/](../n4-two-removal/README.md), applied to a different quantity (w_v differs from the
deletion cost c_v on 4 of 10 test maps). The bound is attained at every vertex of the odd cyclic maps and on random
maps for every V = 7..16 tested.
**Corollary W1.** |4·deg + X| ≤ V·b, since Σ_v w_v = 4n_0 + n_1 (count at one u; this is their equation (3.1) for m = 3).

**Theorem S (same-sign maps).** Suppose all s_G = +1. Then (S1) X ≥ V − 3 − w_v for every v, and
(S2) 4·deg ≤ (V+1)·b − (V−3). For odd V this reads **deg ≤ D(V)**, attained by the cyclic maps
C_i = (−1)^i(cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = πi/V; for even V it reads deg ≤ ⌊(V² − 5V + 2)/8⌋.
*Proof.* S1: at u_± = C_v ± εg the facets through v with κ_+ ∈ {1, 2} negative coordinates among the three other vertices
contribute to n_1(u_+) resp. n_1(u_−), and #{κ_+ = 0} = #{κ_+ = 3} = w_v; all signs are +1, so 2X ≥ (2V − 6) − 2w_v.
S2: 4·deg = Σ_v w_v − X ≤ Σ_v w_v + min_v w_v − (V − 3) ≤ (V+1)b − (V−3) by S1 and Lemma W. ∎
Equality in S2 was observed only at odd V (at even V ≤ 12 it is impossible by divisibility). The referee of that review found, by a SAT computation in the same-sign chirotope
relaxation, that the same-sign maximum is exactly D(V) for every V ≤ 19 (so S2 is one too high at even V ≥ 14);
`referee/WSQ/REVIEW.md` §4.4 (the referee's programs are not included).

## 4. The depth law (H)

**(H)_V (conjecture).** Let C be a map on C(V,4) and U a *half-space set* (U = {k : ℓ(C_k) > 0} for a linear ℓ ≠ 0 with
ℓ(C_k) ≤ 0 for all k ∉ U) with |U| = h ≤ b. Then **|deg| ≤ f_b(h) := hb − h(h−1)/2 = b + (b−1) + … + (b−h+1).**
Equivalently (move ℓ to an extreme ray of the cone of such functionals): for every hyperplane through three of the
vectors, with h ≤ b vectors on its smaller open side. Since every hyperplane through three vectors has a side with at
most b vectors, (H) implies |deg| ≤ f_b(b) = D(V) for every V. (H) was found from the data: on every map we have, tidy or
not, the maximal ones have every vertex at the largest possible depth.

**Proved.**
- **h = 0 and h = 1, every V** (A2 and Lemma W): deg = 0, resp. deg = w_x with |w_x| ≤ b.
- **h = 2, every V: [h2-proof.md](h2-proof.md).** For a half-space pair {x, y}, |deg| ≤ 2b − 1. The proof splits by the
  cyclic distance of x and y and by parity; two cases need the half-space and three do not.
- **Odd V from even V − 1.** If V is odd and (H)_{V−1} holds for all h, then (H)_V holds. *Proof:* take x on the smaller
  side; C∖x is a map on C(V−1,4) with b′ = b − 1 and h − 1 vectors on the side of x, so |deg(C∖x)| ≤ f_{b−1}(h−1) =
  (h−1)(2b−h)/2; by Lemma A of the fifth addendum |deg C − deg(C∖x)| ≤ b; and b + (h−1)(2b−h)/2 = f_b(h). ∎
  Consequently **h = 3 holds for every odd V.**
- **Every h for V ≤ 12, by computer** (referee of the half-space review, `referee/halfspace/REVIEW.md` §4 F5, programs in `referee/halfspace/referee-code/`): in the
  chirotope relaxation (Grassmann–Plücker relations through one vertex) "|deg| ≥ f_b(h) + 1 with ≤ h vectors on one side"
  is unsatisfiable for V = 5..12 and all h. Every real map satisfies the relations, so this is a proof for real maps,
  modulo solver correctness (no proof certificates were kept).

**Open.** h ≥ 3 at even V, h ≥ 4 at odd V. The top step h = b at even V is the hard step of the whole problem: with
(H) for all h, the maximum on C(V,4) is D(V) for every V.

## 5. Without the half-space the pair bound fails at even V

The unconditional statement "S({x,y}) ≤ 2b − 1 for every pair" (which would give h = 2 at once) is **true at odd V and
false at even V**: there are maps with S({x,y}) = 2b, always with (w_x, w_y, w_xy) = (b, b, 0) and, by Theorems 1, 2 and 5
of [h2-proof.md](h2-proof.md), only at even V and even cyclic distance. 43 such maps at V = 8, 10 (one of them the
referee's) are in `data/even_pair_maps.json`, checked exactly by `verify/check_even_pairs.py`. The referee also found
pair examples at V = 12, 14 (with maximal degree) and triples with S = 3b − 2 at V = 8, 10, 12, 14 (`referee/halfspace/REVIEW.md`
§5), and proved the pair statement for odd V ≤ 13 and the triple statement for odd V ≤ 11 by SAT. In these examples
{x, y} is never a half-space pair, as Theorem H2 requires. So the half-space condition in (H) cannot be dropped.

## 6. Two views, sign flips, length

**Two-views identity.** For g ∈ GL⁺(4) write gC_i = (z₁(i), z₂(i)) ∈ C², join consecutive points by segments, and let
p, q be the winding numbers of the planar polygons z₁, z₂ about 0; φ = arg z₁, θ = arg z₂, r = |z₁|/|z₂|. An antipodal
crossing is a pair of points s, t on different edges with φ(s) ≡ φ(t) + π and θ(s) ≡ θ(t) + π; it is low if r(s) < r(t), and
ε(s,t) := sign(θ′(s)φ′(t) − φ′(s)θ′(t)). If the frame is generic (both planar polygons miss 0; finitely many antipodal
crossings, interior to edges, with ε ≠ 0), then

    2·deg = p·q + J,   J := Σ ε(s,t) over the low antipodal crossings.

The proof is the referee's (`referee/halfspace/REVIEW.md` §3): push Γ to r = ∞ inside S³ ∖ (two great circles) ≅ T² × R;
there it becomes p copies of a core circle, whose linking number with −Γ is p·q, and each low crossing passed on the way
changes lk by −ε. Consequences: J ≡ p·q (mod 2); a frame without antipodal crossings has deg = p·q/2; and |p|, |q| < V/2.
Checked on 11,887 integer frames by the referee (exact winding numbers).

**Sign-flip law.** For σ ∈ {±1}^V let C^σ := (σ_i C_i). Fix generic u, let e_G ∈ {±1}⁴ be the signs of the coordinates of u in
the basis C_G and t_G := s_G ∏_{k∈G} e_G(k). Then deg(C^σ) = Σ_G t_G [σ|_G = e_G] = (1/16) Σ_G t_G ∏_{k∈G}(1 + e_G(k)σ_k). So σ ↦ deg(C^σ)
is a polynomial of degree ≤ 4 in σ, the coefficient of ∏_{k∈G} σ_k is s_G/16, and the mean of deg(C^σ) over all 2^V sign
patterns is (F₊ − F₋ − 4X)/16 (F± = numbers of facets of sign ±1). deg(C^{−σ}) = deg(C^σ) is n_0 = n_4 for C^σ.

**Length does not bound the degree.** For even p ≥ 2 and 0 < a < π/2 the curve Γ_a(t) = (cos a·e^{ipt}, sin a·e^{it}) on S³ is
disjoint from −Γ_a, lk(Γ_a, −Γ_a) = p, and its length tends to 2π as a → π/2. So no bound for lk(Γ, −Γ) in terms of the
length exists, while for V-gons with short edges 2|deg| < V(V−3)/2 (Bihan, Theorem D).

## 7. Correction to the fifth addendum: even V

[n4-two-removal/](../n4-two-removal/README.md) uses D(V) = (V−2)(V−4)/8 for even V as an attained value, but the even
"cyclic systems" of the earlier addenda live on C(V−1,4) plus an interior point, not on C(V,4). The values are right;
here is the missing argument (supplied by the referee of a later review).

**Insertion lemma.** If C is a map on C(V,4), inserting a new vector between C_k and C_{k+1}, close to C_k + C_{k+1} and
otherwise generic, gives a map on C(V+1,4) of the same degree. *Proof:* the polygon on S³ only gains a vertex near the
middle of one short edge; Γ ∩ −Γ = ∅ is an open condition, so lk(Γ, −Γ) and deg = ½ lk do not change. ∎
So the maximum on C(V+1,4) is at least the maximum on C(V,4), and **D(V) is attained on C(V,4) for even V**. Exact integer
maps of degree 3, 6, 10, 15, 21 on C(8,4), …, C(16,4) are in `data/inserted_maps.json` (`verify/check_insertion.py`: all 4×4
minors nonzero, degree evaluated exactly at three u).

**Interval lemma.** The degrees of maps on C(V,4) form an interval of integers containing 0. *Proof:* move the vectors
along a generic path to a map with all vectors in an open half-space (degree 0). Along the path lk(Γ, −Γ) changes only
when an edge of Γ passes through an edge of −Γ, by ±2, so the degree changes by ±1; every intermediate value is the
degree of a map near the path. ∎ Together: on C(V,4) every degree between −D(V) and D(V) occurs.

## 8. Files

- [h2-proof.md](h2-proof.md) — the proof of (H) at h = 2.
- `verify/exact.py` — exact integer evaluation of deg, w_T, S(U) (no dependencies).
- `verify/check_affine.py` — exact check of the affine form used in the proof (Proposition 3), the half-space formula
  and Lemma W on 2,994 point configurations; `verify/check_even_pairs.py` — the maps of section 5;
  `verify/check_insertion.py` — the maps of section 7. Run from `verify/`: `python3 check_affine.py` etc.; outputs in `logs/`.
- `verify/numerics/` — floating-point tests of individual proof steps (numpy, scipy): `lemmaA.py`, `chainlemma.py`,
  `dist2d.py`, `dist2c.py` (helpers `aff.py`, `ep.py`, `fr.py`). Outputs in `logs/`.
- `data/` — `even_pair_maps.json`, `inserted_maps.json`.
- `referee/` — the four reviews ([referee/README.md](referee/README.md)): `halfspace/` (sections 2, 4, 6: claims, report,
  the referee's code, the code submitted), `WSQ/` (Lemma W, Theorem S: claims, report, submitted code), `pair-round1/` and `pair-round2/` (the h = 2 proof: claims, submitted records, reports, the referees' code and
  outputs). Claims and records are as submitted, before corrections.
