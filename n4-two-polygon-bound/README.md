# n = 4: the constant as a quadratic form on circulations, and the two-polygon bound (2026-12-18)

> **Status:** cold-reviewed in five batches (51: Theorem 41.1; 52: §§2–4 and the triangle lemma; 53: the SAT encoder and the small
> cases; 54: the wedge lemma and the window bound; 55: the window values up to (7,7) and the literature). Every finding of those
> reviews that bears on this addendum is applied below. The §6 item on linear certificates comes from the batch-56 review, which is
> not part of this folder. The referees' reports are in [referee/](referee/). Write-up review: batch 58 (CONFIRMED WITH FIXES, applied).

Forty-first addendum. It records four things.

1. **The asymptotic constant is the maximum of a quadratic form** (Theorem 41.1). limsup D_max(V)/V², with D_max(V) the largest |deg| on
   C(V,4) (the constant 1/8 of the conjecture; 3/20 is the best proved, [n4-heptagon-rate/](../n4-heptagon-rate/README.md); *update 2026-12-19: now κ ≤ 9/64, [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md), and κ ≤ 23/168, [n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md); update 2026-12-20: κ ≤ (497 − 5√265)/3072 ≈ 0.13529, [n4-balanced-tilt/](../n4-balanced-tilt/README.md)*) equals the supremum of
   deg(z)/‖z‖₁² over nonnegative circulations z on finite point sets in ℝ⁴, where deg(z) is an explicit quadratic form.
2. **A two-polygon bound would give 1/8** (Proposition 41.3). If any two closed geodesic polygons c, c′ on S³ with L and L′ edges
   satisfy |lk(c, −c′)| ≤ LL′/4 (the bound (B)), then |deg| ≤ V²/8 + o(V²) on C(V,4). The constant 1/4 in (B) cannot be lowered.
3. *(Superseded 2026-12-19: (B) holds whenever one polygon has 3–8, 10 or 12 edges; see [n4-small-polygon-linking/](../n4-small-polygon-linking/README.md), §5.)* **(B) holds in small cases**: whenever one polygon has at most 4 edges, for (5,5) by hand, and for (5,6), (6,6), (5,7) by SAT with
   DRAT proofs checked by drat-trim.
4. **A general bound with constant 3/8 instead of 1/4**, from a 2 × 2 "wedge lemma": |lk(c, −c′)| ≤ 3LL′/8, and ≤ 31LL′/98 ≈ 0.316·LL′
   when L, L′ ≥ 8. For two polygonal (stick) knots in ℝ³ with m and n sticks this reads |lk| ≤ 3mn/8 (≤ 31mn/98 for m, n ≥ 8). We
   did not find a published bound for stick links better than the elementary mn/2 (§5).

The 3/8 bound does not improve the constant of the conjecture: through Proposition 41.3 it gives only 3/16, and even if 31/98 held for every pair it would
give only 31/196 ≈ 0.158; both are weaker than the proved 3/20 (and than the 9/64 of the forty-fourth addendum). Its interest is as a step towards (B). Found with Claude (the main statements
were proposed by Claude Fable 5.2 in replies to our briefs and then checked by independent referees).

## 1. Setting

Points P_1, …, P_n ∈ ℝ⁴ in general position (every 4 linearly independent), u ∈ ℝ⁴ generic. Directed edges e = (a, b), a ≠ b. For
two directed edges e = (a, b), e′ = (c, d) with four distinct ends put

    M_u(e, e′) = s(e, e′) · [u ∈ int cone(P_a, P_b, P_c, P_d)],   s(e, e′) = sign det(P_a, P_b, P_c, P_d),

and M_u(e, e′) = 0 if e and e′ share an end. A *circulation* is a vector z on directed edges with zero divergence at every point
(Bz = 0, B the incidence matrix); a directed closed polygon c through the points is the circulation with 1 on its edges. Put

    deg_u(z) = ½ zᵀ M_u z,     ‖z‖₁ = Σ_e |z_e|.

On the unit sphere S³ a polygon c is the closed geodesic polygon through the points P_a/|P_a|, and −c its antipodal image.

**Linking form** (batch 52, B1; the published linking formula [n4-linking/](../n4-linking/README.md) for c′ = c). For any two closed
polygons c, c′ on the points (they may share vertices or edges, and c = c′ is allowed), c and −c′ are disjoint, and

    lk(c, −c′) = cᵀ M_u c′.

*Disjointness*: a common point of an arc of c and an arc of −c′ is a nontrivial nonnegative linear relation among at most four of
the points (shared vertices merge coefficients), which general position forbids. *Formula*: cone −c′ from the generic point u; a
cell e × e′ contributes exactly when u ∈ int cone(e ∪ e′), with sign s(e, e′); pairs sharing a vertex span a 3-dimensional
subspace, which misses generic u. In particular deg_u(c) = ½ lk(c, −c), which by [n4-linking/](../n4-linking/README.md) is the
topological degree of the vertex map on C(V,4) given by the vertices of c.

## 2. The constant as a quadratic form

**Theorem 41.1** (Fable's "Theorem 6"; batch 51, both directions CONFIRMED, with finding E6 applied). For nonnegative circulations
z the value deg_u(z) does not depend on u; write deg(z). With

    κ := sup { deg(z) / ‖z‖₁² : n ≥ 4, P_1, …, P_n in general position, z ≥ 0 a nonzero circulation },

write D_max(V) for the largest |deg| of a vertex map on C(V,4) (all 4 × 4 minors nonzero; the conjecture is D_max(V) = D(V) =
C(m, 2), m = ⌊(V−1)/2⌋).
Then D_max(V) ≤ κV² for every V, and limsup_{V→∞} D_max(V)/V² = κ. Consequently sup_V D_max(V)/V² = limsup_V D_max(V)/V² = κ, the conjecture's constant 1/8 is the statement κ = 1/8, and the proved bound gives κ ≤ 3/20. *(Update 2026-12-19: the forty-fourth addendum gives κ ≤ 9/64, and with this theorem |deg| ≤ (9/64)V² for every V; [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md). Later updates: κ ≤ 23/168, [n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md); 2026-12-20: κ ≤ (497 − 5√265)/3072 ≈ 0.13529, [n4-balanced-tilt/](../n4-balanced-tilt/README.md).)*

*Proof.* (≤) A vertex map on C(V,4) with vertices C_0, …, C_{V−1} in general position is a directed V-gon; its circulation z has
‖z‖₁ = V and deg(z) = its degree (§1). So D_max(V) ≤ κV² (a vertex map of negative degree becomes one of positive degree after
reflecting one coordinate, which negates every 4 × 4 minor).

(≥, and u-independence.) Let z ≥ 0 be a rational circulation whose support is connected, and N an integer with Nz integral. The
directed multigraph with (Nz)_e copies of each edge e is balanced and connected, so it has an Eulerian closed walk W of length
V = N‖z‖₁. Replace the t-th visit of W to the point P_i by P_i + ε ξ_{i,t} with generic ξ, and let Γ_ε be the resulting polygon
(distinct points, general position for small generic ε). Fix a generic u. For ε below a threshold depending on u:
- two walk edges whose underlying edges have four distinct ends contribute M_u(e, e′), as before;
- two walk edges whose underlying edges share an end have their four vertices within O(ε) of a subspace of dimension ≤ 3, whose cone
  misses u; they contribute 0 (this includes walk edges adjacent in W, which share a vertex of Γ_ε).

So deg(Γ_ε) = ½ (Nz)ᵀ M_u (Nz) = N² deg_u(z) exactly. The left side is a topological degree, the same for every generic u (and
constant for ε in (0, ε₀)); hence deg_u(z) does not depend on u for such z. The quadratic form deg_u − deg_{u′} vanishes on the
rational circulations with connected support, which are dense in the nonnegative circulations with that support, so u-independence
holds for all z ≥ 0 (and on the whole circulation space: the all-ones vector on all directed edges is a circulation with full, connected support, so the
nonnegative circulations contain a nonempty open subset of the circulation space, and a quadratic form that vanishes on an open set
vanishes identically). If the support of z is
disconnected, join its components by edges traversed once in each direction; this changes V by O(1) and deg by O(N). Thus
D_max(N‖z‖₁ + O(1)) ≥ N² deg(z) − O(N), and letting N → ∞ (and approximating real z by rational ones) gives
limsup D_max(V)/V² ≥ deg(z)/‖z‖₁² for every z. ∎

(The referee checked the identity deg(Γ_ε) = N² deg(z) on 24 perturbed walks; the one deviation came from an ε that was too large,
which is why the threshold depends on the configuration. ε must be small relative to the point set.)

## 3. The two-polygon bound

Put β := sup |lk(c, −c′)| / (L L′) over all point sets in general position and all pairs of closed polygons c, c′ with L and L′
edges (sharing vertices allowed, c = c′ allowed). By §1, lk(c, −c′) = cᵀ M c′, and by Theorem 41.1's u-independence this is a
bilinear form in two circulations.

**(B)** β = 1/4, i.e. |lk(c, −c′)| ≤ LL′/4 for every two closed geodesic polygons on S³ in general position.

**Proposition 41.2** (batch 52). β ≥ 1/4: there are stick links (c and −q in one open hemisphere, i.e. a stick link in ℝ³, §5) in which an n-gon c and a quadrilateral q have
lk = n − 2, so |lk|/(4n) → 1/4. (Fable's "construction D": c zigzags between the points (−i, −i, −3) and (i/2 + 1/4, 2i + 1, 3),
i = 1..n/2, q = (0, −X, 1), (−X, 0, −1), (X, 0, −1), (0, X, 1) with X = 100. The referee computed lk = n − 2 exactly for even
n = 4, …, 16 under 3 perturbations and 3 directions u; `referee/scripts/t7_constrD.py`.)

**Proposition 41.3** (batch 52, B3). κ ≤ β/2. In particular (B) implies κ ≤ 1/8, i.e. |deg| ≤ V²/8 + o(V²) on C(V,4).

*Proof.* A nonnegative circulation is a nonnegative combination z = Σ w_i c_i of directed simple cycles (a 2-cycle contributes 0,
since M_u((b,a), e′) = −M_u((a,b), e′); so (B) is needed only for L, L′ ≥ 3), and since all entries are
nonnegative, ‖z‖₁ = Σ w_i L_i. Then deg(z) = ½ Σ_{i,j} w_i w_j c_iᵀ M c_j ≤ ½ Σ w_i w_j β L_i L_j = (β/2) ‖z‖₁². ∎

Conversely β ≤ 4κ (batch 52, B3: polarise deg on w c + w′ c′ and on w c − w′ c′ (which is the
nonnegative circulation w c + w′·rev(c′), with the same ‖·‖₁), using |deg| ≤ κ‖·‖₁² for both), so (B) and the
conjecture differ by at most a constant factor; (B) is the cleaner target. When c and −c′ lie in one open hemisphere (that is, c and c′ in
opposite open hemispheres), (B) is a statement about stick links in ℝ³ (§5); that case is an open goal in the literature (Hsu 2014, §5).

## 4. Small cases of (B)

**Lemma 41.4** (triangle lemma; batch 52, B2, proof checked line by line, 0 violations in exhaustive exact tests). Let T be a
triangle on the points and c′ a closed polygon with L′ edges (vertices may be shared). Then |lk(T, −c′)| ≤ ⌊L′/2⌋.

*Proof.* By u-independence take u = −(t_1 + t_2 + t_3) + εg with g generic and ε → 0. For an edge e of T and an edge e′ = (p, q) of
c′ with p, q ∉ T, u ∈ int cone(e ∪ e′) forces a positive dependency λ_1 t_1 + λ_2 t_2 + λ_3 t_3 + νp + ρq = 0 in which the vertex of
T not on e has the smallest λ; so for each such e′ exactly one edge of T is selected, or none. If e′ = (t_i, q) shares exactly one
vertex with T, the only edge of T that can contribute is the one opposite t_i; in the basis t_1, t_2, t_3, q the vector u has
coordinates (−1, −1, −1, 0) + O(ε), so u is in no such cone. Edges e′ inside T meet
every edge of T and contribute 0. With φ(x) = det(t_1, t_2, t_3, x), a positive dependency forces φ(p)φ(q) < 0, and for each choice
of e the sign is s(e, e′) = sign φ(p). Hence lk(T, −c′) counts, with sign, the edges of c′ that pass directly from {φ > 0} to
{φ < 0} and are selected; two consecutive edges of a closed polygon cannot both pass from + to −, so at most ⌊L′/2⌋ edges count. ∎

**Corollary 41.5** (fan bound). Fanning c into L − 2 triangles from one vertex: |lk(c, −c′)| ≤ min((L−2)⌊L′/2⌋, (L′−2)⌊L/2⌋).
Hence (B) holds whenever min(L, L′) ≤ 4, and for L = L′ = 5 (6 ≤ 25/4). The first cases it leaves open are (5,6), (5,7), (6,6).
*(Note, 2026-12-19: this understates what was known. The published bounds of Addenda 25 and 26 already give (B) whenever one polygon
has 5, 6 or 8 edges, and the forty-second addendum adds 7, 10 and 12 edges; the smallest open pair is (9,9). See
[n4-small-polygon-linking/](../n4-small-polygon-linking/README.md), §5.)*

**Theorem 41.6** (SAT; batch 53). (B) holds for (L, L′) = (5,6), (6,6) and (5,7): |lk| ≤ 7, 9, 8 respectively.

*Method.* A relaxation to chirotopes: Boolean variables for the signs of all 4 × 4 minors of the L + L′ points of two vertex-disjoint
polygons and u; clauses for all three-term Grassmann–Plücker relations (for uniform sign maps these are exactly the chirotope
axioms); for each pair of edges e ∈ c, e′ ∈ c′ an indicator forced true when the cell is positive and contains u, and one forced true
when it is negative and contains u (cone membership via Cramer's rule: the four determinants with u substituted all have the sign of
det); a cardinality constraint Σ pos − Σ neg ≥ K. Any real configuration with lk(c, −c′) ≥ K gives a model, so UNSAT at
K = ⌊LL′/4⌋ + 1 proves lk ≤ ⌊LL′/4⌋; reversing c gives the other sign (batch 53, E2). Polygons sharing vertices reduce to this case:
c and −c′ are disjoint curves, so separating shared vertices by a small perturbation does not change lk (batch 54, B).
`sat/twopoly_sat.py` (encoder), `sat/dump.py` (writes the CNF: `python3 dump.py L L′ K`).

| (L, L′) | K | CNF sha256 (prefix) | CaDiCaL rel-2.1.3 (f13d744) | DRAT proof | drat-trim |
|---|---|---|---|---|---|
| (5,5) | 7 | b212c110 | UNSAT, 16 s | 3.3 MB | VERIFIED |
| (5,6) | 8 | f5ed3738 | UNSAT, 224 s | 27 MB | VERIFIED |
| (6,6) | 10 | 8738b076 | UNSAT, 691 s | 86 MB | VERIFIED |
| (5,7) | 9 | c0d7d66d | UNSAT, 2,157 s | 245 MB | VERIFIED (1,619 s) |

The referee of batch 53 rebuilt all four CNFs byte for byte, validated the encoder against real configurations (SAT at the real
value, UNSAT one above, 150 random and all extremal examples, 0 mismatches), re-solved (5,5) and (5,6) with proofs checked by its own
RUP checker, and re-solved (5,7) (UNSAT, 860 s, solver only). At the time of that review the (5,7) DRAT check had not finished (its finding E1); it finished
afterwards with `s VERIFIED` (`logs/twopoly_5_7_K9.check.log`), and that log has not been re-checked by a referee. Proofs were not
kept; logs in `logs/`.

**Remarks** (batch 53). (i) Abstract (chirotope-level) maxima of lk: 3 at (4,4), 4 at (4,5), 5 at (4,6); real configurations reach
3 and 4 at (4,4), (4,5). (ii) These small cases cannot distinguish β = 1/4 from faster-growing alternatives such as (L−2)(L′−2)/2:
the first pairs where such a law exceeds ⌊LL′/4⌋ are (6,9) and (7,8), then (8,8) (finding E9), so the small cases are evidence, not a trend.

## 5. The wedge lemma and the bound 3/8

For two consecutive edges e_0 = (a, v), e_1 = (v, b) of c and two consecutive edges e′_0 = (a′, v′), e′_1 = (v′, b′) of c′, say that
(e_i, e′_j) *crosses* if u or −u lies in int cone(e_i ∪ e′_j), and put M(e, e′) = s(e, e′)·[±u ∈ int cone(e ∪ e′)] ∈ {0, ±1}. Since
lk is u-independent, 2·lk(c, −c′) = Σ_{e,e′} M(e, e′) (the u- and −u-terms each sum to lk).

**Lemma 41.7** (wedge lemma; Fable round 6; batch 54 CONFIRMED WITH FIXES, all applied). If all four pairs (e_i, e′_j) cross, the
four signs s(e_i, e′_j) are not all equal. Hence every 2 × 2 block of consecutive rows and columns of M has |sum| ≤ 3.

*Proof.* Work in ℝ³ = ℝ⁴/⟨u⟩ and its sphere of rays S², and write x̄ for the image of x; put det₃(x̄, ȳ, z̄) := det(u, x, y, z).
1. A crossing means o·λu = p + q with p ∈ int cone(e_i), q ∈ int cone(e′_j), λ > 0, o = ±1. So p̄ = −q̄ ≠ 0: the open arc ē_i meets
   the open arc −ē′_j, at a point p̄_ij.
2. Substituting the last vertex of e′ from this relation into det(a, b, x′, y′) (e = (a, b), e′ = (x′, y′)) gives s(e, e′) = −o·σ with
   σ = sign det₃(ā, b̄, x̄′); substituting b instead gives s = −o·τ with τ = sign det₃(x̄′, ȳ′, ā). So σ_ij = τ_ij.
3. The arc −ē′_0 crosses the great circle of ē_0 exactly once, so ā′ and v̄′ lie on opposite sides of it: σ_01 = −σ_00. Dually the arc
   ē_0 crosses the great circle of ē′_0, so ā and v̄ are separated: τ_10 = −τ_00, i.e. σ_10 = −σ_00; and then σ_11 = σ_00. So σ is a
   checkerboard, and all four s are equal iff o is a checkerboard (o_00 = o_11 = −o_01 = −o_10).
4. Π = span(a, v, b) and Π′ = span(a′, v′, b′) do not contain u, so they map isomorphically to ℝ³. For r̄ ∈ ℝ³ lift r̄ to Π and −r̄ to
   Π′; the sum of the lifts is f(r̄)·u with f linear. At a crossing, sign f(p̄_ij) = o_ij.
5. The points p̄_00, p̄_01 lie on the open side (ā, v̄) and p̄_10, p̄_11 on the open side (v̄, b̄) of the spherical triangle ā v̄ b̄. In an
   affine chart containing that closed triangle, great arcs are segments and f is affine. The segments [p̄_00, p̄_10] ⊂ −ē′_0 and
   [p̄_01, p̄_11] ⊂ −ē′_1 are disjoint (their lines meet only at ±v̄′, which lies on neither, since −v̄′ is an endpoint and the arcs are
   shorter than π). p̄_00, p̄_01 lie on one open ray from v̄ and p̄_10, p̄_11 on another, at an angle < π; disjointness of those two
   segments forces the nested order (if p̄_01 is nearer v̄ than p̄_00, then p̄_11 is nearer v̄ than p̄_10). So Q = p̄_00 p̄_01 p̄_11 p̄_10 is
   a convex quadrilateral: each interior angle is an angle of a triangle with apex v̄, or π minus one.
6. The diagonals of a convex quadrilateral meet at a point z. If o were a checkerboard, f(z) would be both positive and negative. ∎

The lemma also holds for every chirotope on the seven labels a, v, b, a′, v′, b′, u: with all three-term Grassmann–Plücker relations,
"all four cross and all four s equal" is UNSAT for s ≡ +1 and for s ≡ −1 (batch 54, SAT check C1); without the relations it is SAT.
On 119,210 real all-crossing configurations the referee found the 14 sign patterns other than "all equal", and no other.

**Corollary 41.8.** |lk(c, −c′)| ≤ 3LL′/8. *Proof.* Each entry of the cyclic L × L′ matrix M lies in exactly four of the LL′ cyclic
2 × 2 blocks, so 8·lk = Σ_blocks (block sum) ≤ 3LL′, and likewise −8·lk ≤ 3LL′. If c and c′ share vertices the bound still holds
directly: a pair of edges with a common end has M = 0, so if all four pairs of a block cross, the six vertices a, v, b, a′, v′, b′ are
distinct and Lemma 41.7 applies. ∎

**Proposition 41.9** (window bound; batch 54 B, batch 55 Item 2). Let μ(k, k′) be the largest value of Σ M over a path of k edges
against a path of k′ edges (labels y_0..y_k, x′_0..x′_{k′}, u) over all chirotopes satisfying the three-term relations. Then
|lk(c, −c′)| ≤ μ(k, k′)·LL′/(2kk′) whenever L > k and L′ > k′.

*Proof.* Each entry lies in exactly kk′ of the LL′ cyclic k × k′ windows (k ≤ L, k′ ≤ L′), and after separating shared vertices by a small perturbation, which does
not change lk (§4), a window of a real configuration with
L > k, L′ > k′ uses k + 1 and k′ + 1 distinct vertices, so its sum is at most μ. Summing, 2kk′·lk ≤ μLL′; the negative side follows
because −χ is again a chirotope with M(−χ) = −M(χ) (batch 54, E5). ∎

Values (`sat/window_sat.py`, `python3 window_sat.py k k′ K dump` writes the CNF; UNSAT side by CaDiCaL with DRAT proofs checked by
drat-trim, SAT side by a model checked against all relations):

| (k, k′) | (2,2) | (2,3) | (2,4) | (3,3) | (3,4) | (4,4) | (4,5) | (5,5) | (6,6) | (7,7) |
|---|---|---|---|---|---|---|---|---|---|---|
| μ | 3 | 5 | 6 | 7 | 9 | 11 | 14 | 17 | 23 | 31 |
| μ/(2kk′) | 0.375 | 0.417 | 0.375 | 0.389 | 0.375 | 0.344 | 0.350 | 0.340 | 0.319 | 0.316 |

The values (2,2)–(6,6) except (4,5) were reproduced by the batch-54 referee with an independent encoder; (4,5) rests on our own run (SAT at 14,
UNSAT with a DRAT proof checked by drat-trim at 15, `logs/window_results.log`). (7,7) = 31: the UNSAT side (K = 32) has a 134 MB DRAT
proof verified by drat-trim (`logs/window_7_7_K32.check.log`), re-solved UNSAT by the batch-55 referee on the same CNF (solver only); the K = 31 model was
checked with the referee's own code. So |lk| ≤ 31LL′/98 ≈ 0.3163·LL′ when L, L′ ≥ 8. At (4,4) the value 11 is attained by real configurations (batch 55,
Item 3, exact). Partial: μ(8,8) ≥ 39 (a model at K = 39, reproduced and checked by the batch-55 referee), so windows of size 8 cannot give less
than 39/128 ≈ 0.305. The upper side was not settled at the time of review; since then K = 42 came back UNSAT with a DRAT proof
verified by drat-trim (`logs/window_8_8_K42.results.log`, `logs/window_8_8_K42.check.log`; not reviewed), so 39 ≤ μ(8,8) ≤ 41.

**Where one-sided wedge arguments stop** (batch 54, D). A spiral c′ = A_1B_1…A_nB_nA_{n+1} with A_j = D^{j−1}(−1, 1, 1, 1),
B_j = D^{j−1}(1, −8, −4, −2), D = diag(4, 16, 4, 16) (coordinates relative to a wedge (a, v, b) and u) has the two rows of the wedge
summing to 3n against L′ = 2n + 1 (checked exactly for n = 2, 3, 4). So bounds that look at two consecutive edges of c at a time
cannot beat 3/8; this suggests that (B) needs a genuinely two-sided argument. (The referee confirmed the spiral; the broader heuristic statements
around it in the reply were not verified.)

**Stick links in ℝ³.** Lift x ∈ ℝ³ to (x, 1) ∈ ℝ⁴. For a link of two disjoint polygonal knots c (m sticks) and d (n sticks) in ℝ³ in
general position (no four vertices coplanar, after a small perturbation that does not change lk), let c be the lift of c and c′ the
negated lift of d. Central projection identifies ℝ³ with the open hemisphere, segments with geodesic arcs, and −c′ with d, so
lk(c, −c′) = lk(c, d). Corollary 41.8 and Proposition 41.9 give

    |lk(c, d)| ≤ 3mn/8,   and   |lk(c, d)| ≤ 31mn/98 if m, n ≥ 8.

*(Note, 2026-12-19: in ℝ³ this is superseded by Theorem 43.1 of the forty-third addendum, |lk(c, d)| ≤ ½·min(⌊m/2⌋n, m⌊n/2⌋) ≤ mn/4
([n4-stick-link-quarter/](../n4-stick-link-quarter/README.md)), which also settles the one-hemisphere case of (B) mentioned in §3. On
S³, Corollary 41.8 and Proposition 41.9 remain the best general bounds we have.)*

**Literature** (P524, P532; batch 55 Item 4 and finding E7). The elementary bound is |lk| ≤ mn/2 (in a generic projection two sticks
of different components cross at most once, and lk is half the signed crossing count). Hsu ("On relating linking number and stick
number", CSUSB REU report, 2014, https://reuatcsusb.github.io/papers/2014/Hsu14.pdf) proves lk < mn/2 and states mn/4 as an open goal;
doubles of torus knots (attributed there to Jin, J. Knot Theory Ramifications 6 (1997), https://doi.org/10.1142/s0218216597000170)
reach about mn/4, as does Proposition 41.2. We did not find a bound better than mn/2 in the literature we searched (web, including
X); we did not search MathSciNet or zbMATH, and we have not checked the weaving-pattern literature (Pach–Pollack–Welzl) or all
stick-number papers (Adams et al., McCabe, Huh–Oh, Calvo, Negami), where a 2 × 2 sign lemma of this kind could appear in other
language. So no novelty is claimed for 3/8.

## 6. What does not work (for the record)

- A positive "clique" of C(k, 2) cells through one u exists among k vertex-disjoint edges (Fable round 4; batch 52 B7, with its sign
  fix E2: in the explicit instance take α_j = +λ̄_j e^{−iψ}, β_j = +λ̄_j e^{+iψ} with λ_j = e^{2πij/k}, ψ = π/2 − π/(2k)); so no
  certificate that discards negative cells can reach 1/8.
- The "great-circle norm" certificate lk(x, −y) ≤ ½‖x‖₁·sup_G |lk(y, G)| is false: a triangle T and a circulation y made of five triangles on a common edge have
  |lk(T, −y)| = 5 against a bound of 4.5 (batch 52 B8: |lk(T, −y)| = 5 exactly; the value 3 of sup_G |lk(y, G)|, hence 4.5, is
  from sampling 2·10⁵ great circles, so this refutation is numerical).
- Linear certificates with no positive-semidefinite part cannot prove 1/8: the batch-56 referee found an 11-point configuration on
  which the best such certificate is 3/23 > 1/8 (floating point, two solvers); we confirmed in exact rational arithmetic that it is at
  least 3/23 (an exact feasible solution, of value 3/23, of the linear program that defines the certificate's best value). This last check has not been separately reviewed.

## 7. Files

- `README.md`; `sat/twopoly_sat.py` (two-polygon encoder), `sat/dump.py` (write a two-polygon CNF), `sat/window_sat.py` (window
  encoder; imports twopoly_sat.py);
- `logs/twopoly_cnf.SHA256SUMS`, `logs/twopoly_drat_results.log`, `logs/twopoly_*.check.log` (drat-trim output);
  `logs/window_cnf.SHA256SUMS`, `logs/window_results.log`, `logs/window_6_6_K24.check.log`, `logs/window_7_7_K32.check.log`,
  `logs/window_8_8_K42.results.log` and `.check.log` (not reviewed), `logs/window_maxima_search.log` (the solver-only search for each μ). The
  `solve=-3s` entry for 4_5_K15 in `window_results.log` is a timestamp artefact (batch 55, E4); the "UNREVIEWED" tags in the encoder
  headers predate batches 53–55;
- `referee/REPORT-batch51-theorem6.md` (excerpt), `referee/REPORT-batch52.md`, `referee/REPORT-batch53.md`, `referee/REPORT-batch54.md`,
  `referee/REPORT-batch55-windows.md` (excerpt); `referee/REPORT-batch58-writeup.md` (the write-up review); `referee/scripts/` (`core.py`, `t3_fan.py`, `t7_constrD.py`: the batch-52 referee's
  exact checks of the triangle lemma and construction D; they keep the referee's working setup);
- `SHA256SUMS`.

The reports keep the referees' working paths and their names for the statements (Fable's Theorem 6 is Theorem 41.1 here; F1–F3, R5b
and R6 are Fable's replies; P5xx are our internal run labels). No proofs (DRAT) are shipped; the CNFs rebuild from the encoders and
their sha256 are listed.

## 8. References inside this repository
Linking formula: [n4-linking/](../n4-linking/README.md). Best proved constant 3/20: [n4-heptagon-rate/](../n4-heptagon-rate/README.md).
Exact small values: [n4-max-degree-V17-V19/](../n4-max-degree-V17-V19/README.md), [n4-max-degree-V16-V21/](../n4-max-degree-V16-V21/README.md).
