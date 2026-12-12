# n = 4: Gale duality at a vertex — the signed count of crossing facets at a vertex is at most k² at V = 7 and V = 9 (2026-12-10)

Twenty-ninth addendum. Fix a vertex v of a vertex map on C(V,4), V = 2k + 3 odd, and count with signs the facets avoiding v whose cone
contains C_v or −C_v: x_v. The twenty-eighth addendum ([n4-vertex-calculus/](../n4-vertex-calculus/README.md)) shows that x_v ≤ k² at
every vertex (**Conjecture R1\***) would give the conjectured constant 1/8 for the degree on C(V,4) at every V. Here:

- the count x_v is rewritten as a statement about a **planar path with free vertex heights** (§2), with an exact sign formula, and the
  constant k² is derived from alternation in one regime of heights (§3);
- **Gale duality** turns that into a statement about the facets of a single simplicial polytope: the crossing facets are its
  "H-facets", the heights are points, the signs are facet orientations, and the realisable sign patterns are visibility patterns (§4);
- **R1\* is proved at V = 7** by hand (§5) and **at V = 9** by an exhaustive computation over all labelled simplicial 3-spheres on at
  most 8 vertices (§6). The bound k² is attained by Theorem C's map at both V; at V = 9 equality forces the Gale polytope to be C(8,4)
  with one of three labellings (Theorem 29.7).

R1\* at V = 7, 9 does not give anything new for the degree at these V (deg ≤ D(V) is known for V ≤ 15); it is the statement that would
give 1/8 if it held at every odd V, and the method is the content. Everything was checked in two independent cold reviews (the
reviewers' reports, code and logs are in [referee/](referee/)); §6 is computer-assisted. No novelty is claimed. Found with Claude.

## 1. Setting

Notation of the twenty-eighth addendum: C_0, …, C_{V−1} in general position, facets t = {a, a+1, c, c+1}, s_t = sign det(C_t),
deg ≥ 0; odd V = 2k + 3. At a vertex v, **x_v := Σ_{t ∌ v} s_t [C_v ∈ cone(C_t) or −C_v ∈ cone(C_t)]**; x_v + w_v = 2·deg (Lemma 28.7).

**Conjecture R1\*.** For odd V, x_v ≤ k² at every vertex of every vertex map on C(V,4).

**Theorem 29.1 (open-path form).** R1\* holds at V if and only if, for every open geodesic path π = (p_0, …, p_n) on S³ with n = 2k + 1
arcs and every point M in general position with it,
X_π(M) := Σ_{i+1<j} s_ij [±M ∈ cone(p_{i−1}, p_i, p_{j−1}, p_j)] ≤ k², s_ij = sign det(p_{i−1}, p_i, p_{j−1}, p_j).
If the path lies in one open hemisphere of M^⊥ then X_π(M) = ±w_M, so |X_π(M)| ≤ k.

*Proof.* The sum defining x_v involves no facet through v, so x_v = X_π(C_v) for π = Γ ∖ v; conversely every (π, M) in general position
is (Γ ∖ v, C_v) for the polygon Γ = π + M. (The bound for the mirror image is automatic: in the orientation with deg ≥ 0,
x_v = 2·deg − w_v ≥ −k by Lemma 28.7 and Lemma W, so a reflected configuration has X ≤ k.) Hemisphere: if all ⟨p_l, M⟩ > 0 then fix⁻ = 0, so deg(Γ) = 0 and X = −w_M; if all
< 0 then fix⁺ = 0, deg(Γ) = w_M and X = w_M (Lemma 28.7). ∎

## 2. The planar model

Choose an orthonormal basis B of M^⊥ with det[B; M] = +1 (otherwise every sign below flips). A point C ≠ ±M is a positive multiple of
g + hM with g ∈ S² ⊂ M^⊥ and h = tan(latitude). So the path π is a **planar geodesic path g_0, …, g_n on S² with heights h_0, …, h_n**.
Generic: all 3 × 3 minors of the g's are nonzero.

**Theorem 29.2.** (a) The heights are free: for every planar path and every h ∈ R^{n+1} the points g_l + h_l M form a geodesic path in S³
projecting onto it; the whole configuration is invariant under the shear h_l ↦ h_l + ⟨g_l, ν⟩ (ν ∈ M^⊥), which is the linear map
I + Mν^T (det 1, fixes M).
(b) A pair (i, j) **crosses** (±M ∈ cone) iff the dependence of the four planar points a, b, c, d = g_{i−1}, g_i, g_{j−1}, g_j has all
coefficients of one sign σ. Then, with (α, β, γ, δ) = σ·(det(b,c,d), −det(a,c,d), det(a,b,d), −det(a,b,c)) > 0,
ℓ_ij(h) := αh_{i−1} + βh_i + γh_{j−1} + δh_j,

    s_ij = ι_ij · sign ℓ_ij(h),   ι_ij := −σ = −sign det(g_i, g_{j−1}, g_j),

and +M is the one in the cone iff ℓ_ij(h) > 0. ι_ij is minus the direction in which arc j crosses the great circle of arc i.
(c) Row alternation: |Σ_{j>i+1} ι_ij| ≤ ⌈(n−1−i)/2⌉; and Σ_{crossing} ι_ij = −w_M.
(d) Hence **R1\* ⟺ Φ(γ) := max over h of Σ_{crossing pairs} ι_ij · sign ℓ_ij(h) ≤ k² for every generic planar path γ** of 2k + 1 arcs.

*Proof.* (a) Positive combinations of endpoints project to positive combinations; the shear is linear and fixes M. (b) ±M ∈ cone iff
Σλ_l g_l = 0 with λ > 0, and then Σλ_l(g_l + h_lM) = (Σλ_l h_l)M; expanding det along the h-column gives
det(C_{i−1}, C_i, C_{j−1}, C_j) = −σ·ℓ_ij(h). (c) The arcs i + 2, …, n cross the great circle of arc i alternately, each at most once; the
crossing pairs of row i are a subset of these crossings with ι = ∓ the direction, so at most ⌈(n−1−i)/2⌉ have one sign. With all heights
negative every η = −1, so X = −Σι, while X = deg(Γ) = w_M by the hemisphere statement. ∎

## 3. Where k² comes from: hierarchical heights

**Theorem 29.3.** Fix a generic planar path and suppose the heights satisfy, for every crossing pair (i, j),
α_ij |h_{i−1}| > β_ij |h_i| + γ_ij |h_{j−1}| + δ_ij |h_j| (the lowest-index vertex dominates; such heights exist for every planar path,
with a steepness that depends on the path). Then |X| ≤ Σ_{m=1}^{2k−1} ⌈m/2⌉ = k². The same holds when the highest index dominates.

*Proof.* Each crossing pair has sign ι_ij · sign h_{i−1}, so X = Σ_i sign(h_{i−1}) Σ_{j>i+1} ι_ij ≤ Σ_i ⌈(n−1−i)/2⌉ by Theorem 29.2(c);
the row lengths are 2k − 1, 2k − 2, …, 1, and Σ⌈m/2⌉ = 2(1 + … + (k−1)) + k = k². ∎ This is a regime, not a reduction: on some planar
paths the maximum over all heights exceeds the best hierarchical value (7 against 5 at V = 9), and the outside-in dominance order also
gives k². Whether every dominance order gives at most k² is open (it is implied by R1\*).

## 4. Gale duality

Let G be the 3 × N matrix of the planar points (N = n + 1 = 2k + 2) and Ḡ an N × (N − 3) matrix whose columns span ker G; its rows
ḡ_0, …, ḡ_{N−1} ∈ R^{2k−1} are the **Gale dual**. Generic ⟺ every N − 3 of the ḡ_l form a basis. For a pair (i, j) put
S_ij = {i−1, i, j−1, j} and F_ij = {0, …, N−1} ∖ S_ij; call F_ij an **H-set** (the complement of two disjoint dominoes; there are 2k² − k).

**Theorem 29.4 (the dictionary).** Let the planar path be generic with at least one crossing pair.
(D1) (i, j) crosses iff F_ij is a facet of the cone K = cone(ḡ_0, …, ḡ_{N−1}). K is pointed and full-dimensional, and its cross-section
P is a simplicial (2k−2)-polytope (the **Gale polytope**; some ḡ_l may be interior). So the crossing pairs are the **H-facets** of P.
(D2) The shear quotient of the height space is R^{2k−1} via y = Ḡᵀh, and ℓ_ij(h) is a positive multiple of ⟨x_F, y⟩, x_F the inner
normal of the facet F = F_ij.
(D3) ι_ij = −sign(c) · o(F), where o(F) = sign det(ḡ_F (sorted), x_F) and c is the constant of the Gale identity
det G_T = c·(−1)^{ΣT}·det Ḡ_{T^c} (T a 3-set, both sides in increasing order). ι does not depend on the choice of Ḡ.
(D3′) H-facets that share a ridge have opposite ι.
(D4) A sign pattern η on the crossing pairs is realisable by heights iff η_F = sign⟨x_F, y⟩ for some y ∈ R^{2k−1}. Consequently, for every
y and every face E of P with 2k − 4 vertices (codimension 2 in ∂P), the facets containing E form a cycle and sign⟨x_F, y⟩ changes at most
twice around it (on all facets of P, not only the H-facets).
So: **R1\* ⟺ for every generic planar path and every y ∈ R^{2k−1}, Σ_{F H-facet of P} ι_F · sign⟨x_F, y⟩ ≤ k².**

*Proof.* (D1) "All coefficients of one sign" ⟺ some λ ∈ ker G with λ > 0 on S and λ = 0 off S ⟺ (λ = Ḡx) ⟨ḡ_l, x⟩ = 0 on F and > 0 on S;
by genericity the N − 4 vectors ḡ_F span x^⊥ and no other ḡ_l lies on it, so F is a facet with inner normal x, and conversely. A crossing pair
gives 0 ∈ int conv(all g), hence a strictly positive dependence, i.e. a strictly positive functional on all ḡ_l: K is pointed; full-dimensional
since rank Ḡ = N − 3. (D2) The shear adds the row space of G = (ker G)^⊥ = ker Ḡᵀ; the positive dependence on S is unique up to scale and
equals Ḡx_F restricted to S, so ℓ_ij(h) ∝ ⟨Ḡx_F, h⟩ = ⟨x_F, Ḡᵀh⟩. (D3) The Gale identity holds because the two sides are proportional
alternating 3-forms on the 3-dimensional quotient R^N / ker G. With T = {i, j−1, j}: ΣT = i + 2j − 1, T^c = F ∪ {i−1}; sorting ḡ_{i−1} into
place costs (−1)^{N−3−i}; and det(ḡ_F, ḡ_r) has sign o(F) for every r ∉ F (ḡ_r = positive multiple of x_F plus a vector in span ḡ_F).
Altogether σ_ij = sign(c)(−1)^{N−4} o(F) = sign(c) o(F) since N is even. (D3′) For F = R ∪ {u}, F′ = R ∪ {u′}: o(F)o(F′) =
−(−1)^{#{r∈R: r>u} + #{r∈R: r>u′}}. Two H-sets share N − 5 labels only by sliding one domino by one step, or (if the dominoes are adjacent)
shifting the block by one; in each case u, u′ have no element of R between them, so the two counts agree. (D4) Realisability is (D2). For a
face E with N − 6 labels, L_E^⊥ = (span ḡ_E)^⊥ is 3-dimensional and the normals x_F (F ⊇ E) are the extreme rays of the pointed 3-cone
K* ∩ L_E^⊥ (K* the dual cone), in cyclic order = the order of the facets around E; ⟨x_F, y⟩ = ⟨x_F, π_E y⟩ is linear on that 3-space, and a
plane through the origin cuts the cyclic sequence of extreme rays of a pointed 3-cone into at most two arcs. If some ⟨x_F, y⟩ = 0, perturb y. ∎
(D1–D4 were re-derived by the batch-5 reviewer, who also verified the adjacency classification by brute force for N ≤ 16.)

## 5. R1\* at V = 7

**Theorem 29.5.** Every vertex map on C(7,4) has x_v ≤ 4 at every vertex.

*Proof.* k = 2, N = 6, P is a convex polygon and its edges form a cycle on the extreme labels. The six H-sets are the label pairs
45, 25, 23, 05, 03, 01 (pairs (1,3), (1,4), (1,5), (2,4), (2,5), (3,5)). (a) Vertex 0 carries three H-edges (01, 03, 05); a cycle uses at
most two edges at a vertex, so at most five pairs cross. If five cross, the unused one is at 0 and, by the same count at vertex 5 (05, 25, 45),
at 5: it is 05, and the used edges 01, 03, 23, 25, 45 form the Hamiltonian path 1-0-3-2-5-4, so P is the hexagon 1-0-3-2-5-4 and the
crossing set is {13, 14, 15, 25, 35}. (b) Its five H-edges are consecutive on the hexagon, so ι alternates along them (D3′); a realisable
η changes sign at most twice around the hexagon (D4 with E = ∅); η = ι on the five would change four times, so at least one pair has
η ≠ ι and the sum is at most 5 − 2 = 3. (c) With at most four crossing pairs the sum is at most 4. ∎
The certificate behind (b) is the crossing of the diagonals of a quadrilateral of four consecutive edge normals: a nonnegative
dependence of the four signed forms, supported on {14, 15, 25, 35} or {13, 14, 15, 25}. The value 4 is attained (Theorem C).

## 6. R1\* at V = 9 (computer-assisted)

**Theorem 29.6 (F9).** Let K be a simplicial 3-sphere whose vertices carry distinct labels from {0, …, 7}, let ι_F be the orientation of
the facet F in sorted label order with respect to a coherent orientation of K, and let η be a 2-colouring of the facets of K with at most
two colour changes around every edge of K. Then Σ_{F H-facet} ι_F η_F ≤ 9. Equality holds only when K is the boundary of the cyclic
polytope C(8,4), for three labelled facet sets (48 labellings), each with exactly nine H-facets. If K has at least ten H-facets the
sum is at most 8. (At most 13 H-facets occur.)

*Proof (by computation).* Simplicial 3-spheres with at most 8 vertices: 1, 2, 5, 39 with 5, 6, 7, 8 vertices (two of the 39 are not
polytopal). `code/spheres.py` generates the list by bistellar flips; the batch-5 reviewer certified it complete by an exhaustive method
(backtracking over closed pseudomanifolds containing a fixed facet, manifold test, and a bistellar reduction of every class to the
boundary of the 4-simplex; `referee/batch5/spheres_own.py`). For each sphere, the colourings allowed by the edge rule are enumerated once
(at most 9,031 up to global sign); for each of the 1,821,120 labellings the H-weight vector is formed and the maximum taken.
`verify29.py` section C repeats this in about 20 s; the reviewer did it with independent code. ∎

**Theorem 29.7.** Every vertex map on C(9,4) has x_v ≤ 9 at every vertex. Equality forces the Gale polytope of the planar path at v to be
C(8,4) with one of the three extremal labellings and nine crossing pairs; Theorem C attains it at every vertex.

*Proof.* If no pair crosses, x_v = 0. Otherwise (D1) the Gale polytope is a simplicial 4-polytope on at most 8 vertices labelled by
{0, …, 7}, its boundary is one of the spheres of Theorem 29.6, its H-facets are the crossing pairs, and by (D3) ι is the sorted-facet
orientation up to one global sign (immaterial: the maximum is over ±). By (D4) a realisable pattern extends to a colouring of all facets with
at most two changes around every edge. So x_v ≤ Φ ≤ 9 by Theorem 29.6. ∎

## 7. Remarks and what is not claimed

- At V = 9 the edge rule is a strict relaxation: on about 1,190 climbed planar paths its maximum Φ_face exceeded the exact maximum over
  heights Φ_LP (by 2) in 38 cases — (U, Φ_LP, Φ_face) = (9, 5, 7) ×34, (8, 6, 8) ×2, (10, 6, 8) ×1, (9, 7, 9) ×1 — so the exact value
  never exceeded 7 where they differ, and Φ_face never exceeded 9 anywhere. The weaker rule "both colour classes connected in the dual graph" does NOT suffice: it allows 11 > 9
  on one stored vertex whose exact maximum is 7.
- For V ≥ 11 nothing is claimed. The natural conjecture — Σ ι_F η_F ≤ k² for every labelled Gale polytope and every colouring with at most two
  changes around every face with 2k − 4 vertices, with C(2k+2, 2k−2) the only extremal case — has not been tested. (Typo corrected 2026-12-11; this line
  first read C(2k+2, 2k).)
- R1\* is proved for all same-sign maps at every odd V (Theorem 28.13).

## 8. Files

| file | what |
|---|---|
| `verify29.py` | checks Theorem 29.4 (D1–D4) on random paths at V = 7, 9, 11, Theorem 29.5's structure and Φ ≤ 4 by exact LP, Theorem 29.6 over all 1,821,120 labelled spheres, and Theorem 29.7's chain on random vertex maps and Theorem C; `python3 -I verify29.py` (numpy + scipy; ~35 s); output in `verify29.log` |
| `code/galelib.py` | Gale dual, facets of the Gale cone, normals, ι, the dictionary checks |
| `code/facecut.py` | Φ_face for one planar path (edge cycles, colourings) |
| `code/f9lib.py`, `code/spheres.json`, `code/spheres.py` | labelled spheres, coherent orientation, H-weights, feasible colourings; the 47 spheres and their generator |
| `referee/batch4/`, `referee/batch5/` | the two cold-review reports with the reviewers' scripts and logs (own planar model and exact maximum over heights; own dictionary checks; own exhaustive sphere enumeration and own F9 computation) |

## 9. How this was done

Hand mathematics and computations by Claude (Anthropic; models Fable 5.1 and Opus 5.5) with Laughing Bear, 10 December 2026. Both batches were
cold-reviewed in fresh sessions (Claude Fable 5.1) that re-derived every proof and wrote their own code. The reviewers fixed the sign
convention of ι and the hypothesis of Theorem 29.3, refuted a sentence about other dominance orders, corrected the wording of (D4) ("faces with
2k − 4 vertices", not "codimension-2 faces of P") and two counts, and certified the sphere list by an exhaustive enumeration. Not
peer-reviewed. Responsibility for errors is ours.
