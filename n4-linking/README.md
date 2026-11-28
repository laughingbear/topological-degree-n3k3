# n = 4: on a cyclic polytope the degree is half a linking number (2026-11-28)

Fourth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336. Notation (vertex maps, s_G, n_k, deg) as in [n4-neighbourly/](../n4-neighbourly/README.md).
Found with Claude; re-derived and tested in an independent cold review (`referee/REVIEW.md`) before publication. Not
peer-reviewed.

**What is new and what is not.** The topological core is known: Julia Viro (Drobotukhina), *Linking number in a
projective space as the degree of a map*, arXiv:math/0405364, §6 Theorem 2, proves that for a zero-homologous knot in
RP³ the degree of the secant map is twice the self-linking coefficient, i.e. the linking number of the two lifts to
S³ (section 7). What we add is the observation that the boundary of the cyclic polytope C(V,4) is the secant complex
of a V-gon, so that the degree of a vertex map on it, and with it Bihan's topological degree for systems whose Newton
polytope is a cyclic polytope with all exponents as vertices, equals ½·lk(Γ, −Γ); and the question this raises (section 6).

## 1. Statement

Let V ≥ 5 and let K be the boundary of the cyclic polytope C(V,4) with its vertices numbered 0, …, V−1 in the cyclic
order (indices mod V). By Gale's evenness condition its facets are exactly the sets

    F_ij = {i, i+1, j, j+1},   e_i = {i, i+1} and e_j = {j, j+1} disjoint,

one for every unordered pair of disjoint "edges" e_i, e_j of the V-cycle; there are V(V−3)/2 of them.
Let C_0, …, C_{V−1} ∈ R⁴ be a vertex map (all 4×4 minors nonzero; the proof only uses that the facet minors
det(C_i, C_{i+1}, C_j, C_{j+1}) are nonzero), x_i = C_i/|C_i| ∈ S³, a_i the short great-circle arc
from x_i to x_{i+1} (a_i = cone(C_i, C_{i+1}) ∩ S³), and

    Γ = a_0 + a_1 + … + a_{V−1},

a closed oriented polygon on S³ (automatically simple: two arcs of disjoint edges cannot meet, by the same argument
as Lemma A). −Γ is its image under x ↦ −x, with the induced orientation.

**Theorem L.** Γ and −Γ are disjoint, and

    deg = ½ · lk(Γ, −Γ),

where lk is the linking number in S³ with the conventions of section 2 and the orientation o of K is normalised by
o = +1 on the facet {0, 1, 2, 3}. In particular lk(Γ, −Γ) is even and |deg| = ½·|lk(Γ, −Γ)| whatever the conventions.
(For V = 6 the cyclic order is not unique; the statement holds for each choice. Evenness of lk(Γ, −Γ) holds for every
closed curve disjoint from its antipode: in a generic homotopy a crossing of Γ(s) through −Γ(t) comes with one of
Γ(t) through −Γ(s).)

**Corollary.** The maximal topological degree on C(V,4) equals half the maximal linking number of a closed V-gon on S³
(vertices in general position, short geodesic edges) with its own antipodal image (maxima of absolute values: a reflection of R⁴ changes the sign of both sides). By the
computations of [n4-neighbourly/](../n4-neighbourly/README.md) (Theorem D) the maximal degree is (V−1)(V−3)/8 for V = 9, 11, 13, so the maximal linking number
is (V−1)(V−3)/4 for these V.

## 2. Conventions

S³ is oriented so that a basis (t₁, t₂, t₃) of the tangent space at z is positive iff det(z, t₁, t₂, t₃) > 0.
For three independent vectors w₀, w₁, w₂ the spherical triangle Δ(w₀, w₁, w₂) = cone(w₀, w₁, w₂) ∩ S³ is oriented by
the order of its vertices; its boundary is [w₁, w₂] − [w₀, w₂] + [w₀, w₁]. For a 2-chain Σ of such triangles and an
oriented arc b = [y₀, y₁] meeting a triangle Δ transversally at an interior point z, the intersection sign is

    ι(Δ, b) = sign det(z, w₁ − w₀, w₂ − w₀, y₁ − y₀).

For disjoint closed polygons A, B: lk(A, B) := Σ · B = Σ ι over all intersection points, for any 2-chain Σ with ∂Σ = A
transverse to B. (Standard: independent of Σ because H₂(S³) = 0.) The vertices of a triangle need not be unit vectors:
at an intersection point ι equals sign det(w₀, w₁, w₂, y₁) (Lemma C), which does not change when the vectors are
rescaled by positive factors; the differences w₁ − w₀, … are not tangent to S³, but only their classes modulo z matter.
Calibration (referee): for the Hopf link A: e₁→e₂→−e₁→−e₂, B: e₃→e₄→−e₃→−e₄ these conventions give lk(A, B) = +1.

## 3. Three lemmas

**Lemma A (disjointness).** a_i ∩ (−a_j) = ∅ for all i, j.
*Proof.* A common point gives αC_i + βC_{i+1} + γC_j + δC_{j+1} = 0 with α, β, γ, δ ≥ 0, (α, β) ≠ 0, (γ, δ) ≠ 0. The
vectors involved are 2, 3 or 4 distinct ones among the C's, and any 4 of the C's are independent, so all coefficients
vanish (when indices coincide, e.g. j = i, the coefficient of C_i is α + γ = 0, so α = γ = 0, and so on). ∎

**Lemma B (orientation).** For a facet F_ij put D_ij := det(C_i, C_{i+1}, C_j, C_{j+1}) (rows in this order; D_ij = D_ji
because exchanging the two pairs is an even permutation). Then s_{F_ij} = sign D_ij for every facet.
*Proof.* Declare the ordered 4-tuple (i, i+1, j, j+1) positive for F_ij. This is a coherent orientation: two facets
are adjacent across a triangle in exactly the following situations (and the ones obtained by exchanging the roles of
i and j, or reversing the direction of the cycle; the declared orientation is invariant under both, because
(j, j+1, i, i+1) and (i+1, i, j+1, j) differ from (i, i+1, j, j+1) by even permutations, and for V ≥ 5 a facet determines
the pair {i, j} uniquely):
(1) F_ij and F_{i,j+1} share {i, i+1, j+1} (when j + 2 ≠ i). Replacing in the positive tuple (i, i+1, j, j+1) the
vertex j by the new vertex j + 2 in the same slot gives (i, i+1, j+2, j+1), which is the positive tuple
(i, i+1, j+1, j+2) of F_{i,j+1} with two entries exchanged, hence negative.
(2) Four consecutive vertices: F = {c, c+1, c+2, c+3} and F′ = {c+1, c+2, c+3, c+4} share {c+1, c+2, c+3}. Replacing c
by c + 4 in the same slot of (c, c+1, c+2, c+3) gives (c+4, c+1, c+2, c+3), a cyclic shift of the positive tuple
(c+1, c+2, c+3, c+4) of F′ by a 4-cycle, hence negative.
"Same slot, opposite sign" is exactly the coherence rule (it is the rule o_G′ = −(−1)^(a+b)·o_G written for unsorted
tuples). K is strongly connected, so this orientation is ±o; on {0, 1, 2, 3} both are +1. Hence o_G times the sign of
the permutation sorting (i, i+1, j, j+1) is +1, and s_G = o_G · sign det(sorted rows) = sign D_ij. ∎

**Lemma C (intersection sign).** Let Δ = Δ(w₀, w₁, w₂) and b = [y₀, y₁] with w₀, w₁, w₂, y_l independent for l = 0, 1.
Δ and b meet in an interior point iff α₀w₀ + α₁w₁ + α₂w₂ = β₀y₀ + β₁y₁ has a solution with all five coefficients
positive; the point is then unique and ι(Δ, b) = sign det(w₀, w₁, w₂, y₁).
*Proof.* Existence and uniqueness are clear. With z = Σ α_k w_k one has
(z, w₁ − w₀, w₂ − w₀) = (w₀, w₁, w₂)·M with det M = α₀ + α₁ + α₂ > 0, so ι = sign det(w₀, w₁, w₂, y₁ − y₀). Since
β₀y₀ + β₁y₁ lies in the span of the w's, β₀·det(w, y₀) + β₁·det(w, y₁) = 0, so the two determinants have opposite signs
and det(w, y₁ − y₀) has the sign of det(w, y₁). ∎

## 4. Proof of Theorem L

Choose u generic (not in the span of any three of the C's). Let
Σ = Σ_i Δ(−u, C_i, C_{i+1}), the cone from −u over Γ. The boundaries [−u, C_i] cancel in pairs, so ∂Σ = Γ.
The edges of −Γ are b_j = [−C_j, −C_{j+1}]. A common point of the closed triangle Δ(−u, C_i, C_{i+1}) and the closed arc
b_j gives

    α₀·(−u) + α₁C_i + α₂C_{i+1} = −β₀C_j − β₁C_{j+1},   all coefficients ≥ 0, α ≠ 0, β ≠ 0.

If α₀ = 0 this is a point of Γ ∩ (−Γ), impossible by Lemma A. So α₀ > 0 and
α₀·u = α₁C_i + α₂C_{i+1} + β₀C_j + β₁C_{j+1} is a non-negative combination. If a coefficient vanishes or two of the indices
coincide, u lies in the span of at most three of the C's, excluded by the choice of u. Hence the four indices are
distinct, e_i and e_j are disjoint, F_ij is a facet whose open cone contains u, all coefficients are positive and the
point is interior to both the triangle and the arc; only now Lemma C applies (its independence hypothesis holds).
Conversely each facet whose cone contains u gives exactly one intersection point for the ordered pair (i, j) and one
for (j, i). The sign is

    ι = sign det(−u, C_i, C_{i+1}, −C_{j+1}) = sign det(u, C_i, C_{i+1}, C_{j+1}) = sign( (β₀/α₀)·det(C_j, C_i, C_{i+1}, C_{j+1}) ) = sign D_ij

(substitute u; moving C_j two places is an even permutation). Therefore, with Lemma B,

    lk(Γ, −Γ) = Σ · (−Γ) = 2 · Σ_{facets G with u in cone(C_G)} sign D_G = 2 · Σ_{G ∋ u} s_G = 2·n_0(u) = 2·deg.  ∎

Remarks. (i) The proof also shows directly that n_0(u) does not depend on u for these complexes. (ii) With another
spanning chain (e.g. a fan from a vertex of Γ) the number of intersection points is different but the signed sum is
the same (referee: 77 of 180 test maps).

## 5. Checks (all by the referee, independent of our own code; `referee/`)
- 205 vertex maps (180 random or structured, V = 5..14; our published systems with N = 5, 7, 9, 11, 13 monomials from
  `n4-bounds/cyclic_systems.json`; 20 more with V = 5): lk computed exactly from section 2 with fan chains from two
  polygon vertices, a cone from a random apex and a chain spanning −Γ, all equal to 2·deg ("+" in 109 cases, 0 = 0 in
  71, "−" never); the Gauss linking integral agrees, with its sign calibrated separately.
  Published systems: deg = 3, 6, 10, 15 and lk = 6, 12, 20, 30 for N = 7, 9, 11, 13.
- Facets of C(V,4) = pairs of disjoint edges of the V-cycle: exact hulls of moment-curve points, V = 5..16; source
  D. Gale, "Neighborly and cyclic polytopes", Proc. Sympos. Pure Math. 7 (1963), Theorem 3.
- To re-run on the published systems: `cd referee && python3 03_published.py ../../n4-bounds/cyclic_systems.json`
  (exact parts need only the Python standard library; the Gauss integral needs numpy).

## 6. What this does and does not give
- It turns the problem on cyclic polytopes into a question of polygonal knot theory: **how large can lk(Γ, −Γ) be for a
  V-gon on S³** — equivalently, how large is the self-linking coefficient of a zero-homologous knot in RP³ made of V
  sticks? |lk| < V(V−3)/2, because deg = ½(n_0(u) + n_0(−u)) and no cone contains both u and −u (this is Bihan's
  Theorem 2 of arXiv:2611.34336); exact value (V−1)(V−3)/4 for V = 9, 11, 13;
  the bound V²/4 + O(V) for all V would give max deg = V²/8 + O(V) on C(V,4), matching our construction.
- For two unrelated polygons with m and n edges in R³ the only proved bound we found is lk < mn/2 (each pair of edges
  contributes less than 1/2 to the Gauss integral; e.g. J. Hsu, REU report, CSU San Bernardino 2014), and examples
  with lk ≈ mn/4 are known (torus links). We found no proof of a bound of the form mn/4 + lower order terms. Our
  search was not exhaustive.
- It says nothing yet about other spheres or polytopes. Open: is there an analogous formula for the antistar of a
  vertex in a general neighbourly sphere?

## 7. Prior art (found and read by the referee)
- **Julia Viro (Drobotukhina), "Linking number in a projective space as the degree of a map", arXiv:math/0405364**
  (Uppsala preprint 1998), §6: for a zero-homologous oriented knot k in RP³ the self-linking coefficient sl(k) is the
  linking number of the two lifts of k to S³, i.e. lk(Γ, −Γ); Theorem 2: the degree of the secant map is 2·sl(k). Her
  Theorem 1 is proved by the same cone argument as section 4. Sign conventions not matched. One normalisation question
  about the 1990 paper of Drobotukhina (cited in O. Viro, arXiv:1901.07686) is unresolved.
- Not found anywhere: the identity for vertex maps on C(V,4) / Bihan's topological degree; any bound on lk(Γ, −Γ) for a
  V-gon. Bihan (arXiv:2610.29808, Cor. 3.6) has the n = 2 analogue: the degree is the winding number of the polygon.
- **Our published systems are polygons on torus curves of type (p, q) = ((V−1)/2, (V−3)/2)** (the angles in the two
  coordinate planes advance by p and q steps of 2π/V per vertex), and lk = p·q = (V−1)(V−3)/4, the classical
  self-linking of a (p, q) torus curve. Our own remark, not checked by the referee: a V-gon with short edges on
  a (p, q) torus curve needs p, q < V/2, and for p = q the curve is a great circle, which meets its antipode; this is
  one way to see where (V−1)(V−3)/4 comes from.

## 8. The review
`referee/REVIEW.md` is the cold referee report on the first version of this note; `referee/*.py` and `referee/out/` are
the referee's programs and outputs. This version incorporates its corrections: V ≥ 5 instead of V ≥ 6, the weaker
hypothesis on the minors, the argument excluding boundary intersections before Lemma C is applied (G1), the invariance
remark in Lemma B (G2), scale invariance of the intersection sign (G3), the corrected Corollary (E3), and the removal
of a wrong remark about the sign of our own numerical check (E1) and of a vacuous remark (E2). The report's items W8–W11
concern scripts of ours that are not part of this folder.
