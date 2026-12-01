# Sets with neighbouring vertices: the slot model, the adjacent-pair bound, one pair plus far vertices (2026-12-01, Fable)

**Status: found and written 2026-12-01 (07:35–08:00 PT). Hand proofs below; each statement and each proof step tested
on real maps in exact integer arithmetic and, where it applies, against the solver at the level of sign patterns.
NOT cold-reviewed, NOT published.** Asked by Bear ("attack sets with neighbouring vertices"). Code and logs:
`claude/code/topdeg4/adjacent/` (in the review zip: `code/`, `logs/`).

In one sentence: **the depth law at odd V now holds, for every h, also for sets with ONE pair of neighbours whose other
vertices are spread out and at distance ≥ 3 from the pair (Theorem Q); an adjacent pair alone costs one more than
the law asks (Theorem A); and the sets on which pattern arguments must fail are located (section 6).**

## 0. Setting (published addenda 7 and 8; what may be assumed)

- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. Facets: all sets {i, i+1, j, j+1} with the two cyclic
  edges disjoint, including the blocks {i, …, i+3}. A **map**: C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero.
  s{i, i+1, j, j+1} := sign det(C_i, C_{i+1}, C_j, C_{j+1}) (rows in this order, the closing edge written (V−1, 0); the two
  edges may be listed in either order). deg C and the link degree w_y of a vertex as in addendum 7.
  C^(N): the vectors of N negated. b = ⌊(V−3)/2⌋. S(U) := deg C − deg C^(U).
- **(A1), used in this form only:** for every ordering (u_1, …, u_h) of U,
  S(U) = Σ_i w_{u_i}(C^(u_1, …, u_{i−1})).   (Each step is the case |U| = 1 of the published twist-cost formula.)
- **(A2)** if U is a half-space set of C then deg C = S(U).
- **(W), the fan.** The **slots** of y are the cycle edges (j, j+1), j = y+2, …, y−3 (V−4 slots on the path of the V−3
  vertices y+2, …, y−2). Slot j **covers** if the coordinates of −C_{y+1} in the basis (C_{y−1}, C_j, C_{j+1}, C_y) are
  positive at C_{y−1}, C_j, C_{j+1}. Then w_y = Σ_j s{y−1, y, j, j+1} [slot j covers].
- **Depth law** (conjecture): a half-space set of size 1 ≤ h ≤ b forces |deg C| ≤ f_b(h) := hb − h(h−1)/2.
- Published, reviewed: **Theorem P** (U sparse, i.e. no two vertices cyclically adjacent ⟹ |S(U)| ≤ h(V−2−h)/2 for every
  map) and its Lemma X.

## 1. Lemma M (the slot model)

Fix y. For a slot j put p_j := s{y−1, y, j, j+1}, q_j := s{y, y+1, j, j+1}, and for k ∉ {y−1, y, y+1}
τ_k := sign det(C_{y−1}, C_y, C_k, C_{y+1}).
**Slot j covers ⟺ p_j = q_j = τ_{j+1} = −τ_j. Its contribution to w_y is then p_j.**

*Proof.* Write −C_{y+1} = A·C_{y−1} + B·C_j + Γ·C_{j+1} + Δ·C_y. Substituting this for C_{y+1} in the determinants:
det(C_{y−1}, C_y, C_j, C_{y+1}) = −Γ det(C_{y−1}, C_y, C_j, C_{j+1}), so sign Γ = −τ_j p_j;
det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) = +B det(C_{y−1}, C_y, C_j, C_{j+1}), so sign B = τ_{j+1} p_j;
det(C_y, C_{y+1}, C_j, C_{j+1}) = −A det(C_y, C_{y−1}, C_j, C_{j+1}) = +A det(C_{y−1}, C_y, C_j, C_{j+1}), so sign A = p_j q_j.
The slot covers iff A, B, Γ > 0. ∎

So a fan is described by the facet signs p_j, q_j of the two edges at y and by one sign τ_k per path vertex. The signs
q_j of the fan of y are the signs p_j of the fan of y+1: **neighbouring vertices share a family of facet signs.** In
a twisted map C^(N) (y ∉ N), with ε_k := −1 for k ∈ N and +1 otherwise:
 p_j ↦ p_j ε_{y−1} ε_j ε_{j+1},  q_j ↦ q_j ε_{y+1} ε_j ε_{j+1},  τ_k ↦ τ_k ε_{y−1} ε_{y+1} ε_k.

## 2. Lemma B (blocks) and the general one-fan bound

**Lemma B.** Let X be ANY set of vertices with X ∩ {y−1, y, y+1} = ∅ (neighbours inside X allowed), V ≥ 6. Then
 **|w_y(C) + w_y(C^(X))| ≤ V − 3 − (number of blocks of X),**
a block being a maximal run of cyclically consecutive vertices of X. (For sparse X this is Lemma X.)

*Proof.* By Lemma M, in either map a covering slot (j, j+1) has sign τ_{j+1} = −τ_j (twisted values), and τ_k changes
between C and C′ := C^(X) exactly for k ∈ X.
- A slot with no vertex of X is the same in both maps.
- A slot with exactly one vertex of X does not cover in both maps (p changes sign, the τ of its other endpoint does
  not), and if it covers in one of them its sign is ±τ_v, v the endpoint not in X, as in Lemma X.
- A slot with both vertices in X does not cover in both maps either: p is the same, but covering needs p = τ_{j+1} in
  C and p = −τ_{j+1} in C′. So its total contribution is 0 or ±1.
Cut the path at the vertices of X into segments of consecutive vertices outside X (total length V − 3 − |X|) and give
each slot with one X vertex to the segment of its other endpoint. Exactly as in the proof of Lemma X the slots of a
segment of length L contribute at most L in absolute value (two active slots sharing a vertex outside X have opposite
signs). The slots inside the blocks are |X| − (number of blocks) in number and contribute at most 1 each. ∎

**The general bound β.** For an arbitrary X ∌ y (the neighbours y ± 1 may belong to X) let β(y, X) be the maximum of
w_y(C) + w_y(C^(X)) over all choices of the signs p_j, q_j, τ_k in the model of Lemma M (a maximum over a path, computed
by `model.py: beta`). By Lemma M, |w_y(C) + w_y(C^(X))| ≤ β(y, X) for every map (the model is symmetric under changing all
signs). β(y, X) = V − 3 − blocks(X) when y ± 1 ∉ X.

**Theorem P′ (every vertex set).** For every map and EVERY vertex set U: **2|S(U)| ≤ Σ_{y ∈ U} β(y, U ∖ y).**
*Proof.* Take any ordering of U and its reverse. In the first, the term of y is w_y(C^(P)) with P the set of
predecessors of y; in the second it is w_y(C^(U∖y∖P)). The two maps differ by negating X = U ∖ y. Add the two instances
of (A1). ∎
Theorem P′ contains Theorem P, but for sets with neighbours it is usually NOT sharp (section 6): the fans of neighbouring
vertices are coupled through the shared facet signs, and the theorems below use that coupling.

## 3. Theorem A (an adjacent pair at odd V)

**Theorem A.** V odd, x = y + 1. For every map, **|S({y, x})| ≤ 2b − 2.** (The depth law asks only 2b − 1; at even V
the bound 2b − 1 is Theorem 5 of the published h = 2 proof.) This answers the side question of addendum 7 §8.

*Proof.* Put σ_j := s{y, y+1, j, j+1} for j = y+2, …, y−2 (2b values). In the fan of y, q_j = σ_j (j = y+2, …, y−3).
Negating x changes q_j to −σ_j and every τ_k to −τ_k and leaves p_j. By Lemma M slot j covers in C iff
p_j = σ_j = τ_{j+1} = −τ_j, and in C^(x) iff p_j = −σ_j = −τ_{j+1} = τ_j; the contribution is p_j both times. Hence, with
J_y := {j : σ_j = τ_{j+1} = −τ_j} (τ of the fan of y),
 B_y := w_y(C) + w_y(C^(x)) = Σ_{j ∈ J_y} p_j,  w_y(C) − w_y(C^(x)) = Σ_{j ∈ J_y} σ_j,
and for j, j+1 ∈ J_y: σ_{j+1} = −τ_{j+1} = −σ_j. So B_y ≤ 2b − 1 (the number of slots), with equality only if J_y is
all of y+2, …, y−3, σ alternates on it, and then w_y(C) − w_y(C^(x)) = σ_{y+2} (an alternating sum of 2b − 1 terms).
In the fan of x = y + 1 (apex y, slots j = y+3, …, y−2) the sign p_j is σ_j; negating y changes p_j to −σ_j and τ to −τ.
In the same way B_x := w_x(C) + w_x(C^(y)) = Σ_{j ∈ J_x} q_j (q of the fan of x), w_x(C) − w_x(C^(y)) = Σ_{j ∈ J_x} σ_j, and
B_x = 2b − 1 only if σ alternates on y+3, …, y−2 and w_x(C) − w_x(C^(y)) = σ_{y+3}.
By (A1) for the two orderings, S = w_y(C) + w_x(C^(y)) = w_x(C) + w_y(C^(x)); so 2S = B_y + B_x and
w_y(C) − w_y(C^(x)) = w_x(C) − w_x(C^(y)). If both B_y and B_x equal 2b − 1, σ alternates on all of y+2, …, y−2, so
σ_{y+3} = −σ_{y+2}, while the last identity gives σ_{y+2} = σ_{y+3}. Hence B_y + B_x ≤ 4b − 3; it is even; so S ≤ 2b − 2.
The lower bound is the mirror image. ∎

## 4. Theorem Q (one neighbouring pair, the other vertices far and spread out)

**Theorem Q.** Let x = y + 1 and let Z be a set of k ≥ 0 vertices, no two cyclically adjacent, each in
{y+4, …, y−3} (cyclic distance ≥ 3 from the pair). Put U := {y, x} ∪ Z, h := k + 2. Then for every map
 **|S(U)| ≤ h(V − 2 − h)/2**  (the bound of Theorem P).

**Corollary.** V odd: if a half-space set of C has this shape, |deg C| ≤ hb − h(h−1)/2 = f_b(h): the depth law.
(V even: f_b(h) + ⌊h/2⌋.)

*Proof.* σ_j := s{y, y+1, j, j+1}. Order Z as z_1, …, z_k and apply (A1) to the four orderings
(y, x, z_1, …, z_k), (x, y, z_1, …, z_k) and their reverses. Adding:
 4·S(U) = Q_y + Q_x + 2 Σ_{z ∈ Z} B_z,
 Q_y := Σ_{a, c ∈ {0,1}} w_y(C^(x^a Z^c))  (x negated iff a = 1, all of Z negated iff c = 1), Q_x likewise with y,
 B_z := w_z(M) + w_z(M^(U∖z)), M := C^(the z_i after z).
*Step (i):* Q_y ≤ 2(V−4−2k) + 2k − #{z ∈ Z : σ_{z−1} = σ_z}, and the same for Q_x.
In the map C^(x^a Z^c) the signs of the fan of y are p_j ε, σ_j (−1)^a ε, τ_k (−1)^a ε_k with ε := (−1)^c if the slot
contains a vertex of Z and 1 otherwise, ε_k := (−1)^c if k ∈ Z and 1 otherwise (no slot contains two vertices of Z).
- A slot without a vertex of Z covers iff p_j = σ_j(−1)^a = τ_{j+1}(−1)^a = −τ_j(−1)^a: for at most one a, and then for both
  c. It contributes at most 2 to Q_y. There are V − 4 − 2k such slots.
- The slot (z−1, z) covers iff p(−1)^c = σ_{z−1}(−1)^{a+c} = τ_z(−1)^{a+c} = −τ_{z−1}(−1)^a: this needs **σ_{z−1} = τ_z** and
  determines a and c. It contributes at most 1.
- The slot (z, z+1) covers iff p(−1)^c = σ_z(−1)^{a+c} = τ_{z+1}(−1)^a = −τ_z(−1)^{a+c}: this needs **σ_z = −τ_z** and determines
  a and c. It contributes at most 1.
So the two slots at z contribute at most 2, and at most 1 if σ_{z−1} = σ_z. For Q_x use the fan of x (apex y; its p_j
is σ_j, changed by negating y): the slot (z−1, z) needs σ_{z−1} = τ′_z and the slot (z, z+1) needs σ_z = −τ′_z (τ′ of the
fan of x), with the same conclusion. (Both slots at z belong to both fans because z ∈ {y+4, …, y−3}.)
*Step (ii):* B_z ≤ V − 3 − k − [σ_{z−1} ≠ σ_z].
X := U ∖ z is disjoint from {z−1, z, z+1} and has k blocks: the pair {y, x} and the k − 1 other vertices of Z. By the
proof of Lemma B, B_z ≤ V − 3 − k, where the slot (y, x) of the fan of z was counted with 1. In both maps of B_z the
vertices y, x are negated together or not at all, so there p = s{z−1, z, y, x} = σ_{z−1} and q = s{z, z+1, y, x} = σ_z;
by Lemma M the slot covers in neither map if σ_{z−1} ≠ σ_z.
*Conclusion.* For each z either σ_{z−1} = σ_z, and Q_y, Q_x each lose 1, or σ_{z−1} ≠ σ_z, and B_z loses 1; in both cases
4S loses 2. So 4S ≤ 2[2(V−4−2k) + 2k] + 2k(V−3−k) − 2k = 2h(V−2−h). The lower bound is the mirror image (which
changes all signs p, q, τ, σ and keeps the conditions). ∎

## 5. Checks (logs in `logs/`)

- **Lemma M** (`model.py`, `logs/model.txt`): 24,765 slots of random integer maps, V = 6..13: "covers" as defined in (W)
  agrees with p = q = τ_{j+1} = −τ_j in every case.
- **β is the exact pattern maximum** (`beta_sat.py`, `logs/beta_sat.txt`): for V = 7, 8, 9, 10 and EVERY set X ∌ y (960
  sets, neighbours of y included), the value of `model.beta` is satisfiable and one more is unsatisfiable in the
  cold-reviewed fan encoding (`pat.py: Enc.fan`), for both fans.
- **Real maps, exact** (`realchk.py`, `logs/realchk.txt`; all 2^V twists of each map tabulated): 1,378 maps, V = 6..10:
  |w_y(C) + w_y(C^(X))| ≤ β(y, X) for every y and every X: 2,454,579 cases, no failure, equality in 65,126;
  Theorem P′ for EVERY vertex set U: 537,020 cases, no failure; adjacent pairs (Theorem A at odd V, 2b − 1 at even V):
  11,021 cases, no failure, equality in 389 (both parities together).
- **Theorem Q and its two steps** (`pairfar.py`, `logs/pairfar.txt`): 11,164 maps, V = 8..13, k ≤ 3: the theorem 55,020
  cases; step (i) 110,040 cases (equality 257); step (ii), every base map M = C^(N), N ⊆ Z ∖ z: 190,477 cases
  (equality 672); no failure.
- **Theorem Q at the level of sign patterns** (`logs/theoremQ_survey.txt`): in the survey of addendum 8 (every class,
  V ≤ 16, h ≤ 6), 169 classes have the shape of Theorem Q (h ≥ 3); none is above ⌊h(V−2−h)/2⌋, 50 equal it.

## 6. Where the pattern arguments end (survey data; `cls.py`, `logs/cls_13.txt`, `logs/cls_15.txt`)

Classes of U at V = 15, by (number of adjacent pairs, number of gaps equal to 2). "true"/"false": the depth law
|S(U)| ≤ f_b(h) at the level of sign patterns (survey; classes that hit the search cap are counted in neither column).

| h | (adjacent pairs, gaps 2) | classes | law true for patterns | law false for patterns |
|---|---|---|---|---|
| 4 | (0, ·) sparse | 20 | 20 | 0 |
| 4 | (1, 0), (1, 1) | 23 | 23 | 0 |
| 4 | (1, 2) | 2 | 1 | 1: {−2, 0, 1, 3} |
| 4 | (2, ·), (3, 0) | 11 | 5 | 0 |
| 5 | (0, ·) sparse | 16 | 16 | 0 |
| 5 | (1, 0), (1, 1) | 26 | 26 | 0 |
| 5 | (1, 2), (1, 3) | 18 | 14 | 4 |
| 5 | (2, 0) | 18 | 18 | 0 |
| 5 | (2, 1), (2, 2) | 22 | 19 | 3 |
| 5 | (3, ·), (4, 0) | 11 | 10 | 0 |

- **The law fails for patterns only in classes that have both a neighbouring pair and a gap of 2** (V = 13, 15, h ≤ 5;
  first case {−2, 0, 1, 3}, by one unit; in the examples looked at the gaps of 2 are beside the pair). There the half-space hypothesis and the Grassmann–Plücker relations are indispensable (real maps do satisfy
  the law there for V ≤ 14: addendum 8).
- For one pair and no gap of 2 the pattern maximum is usually f − 1 (the extra unit of Theorem A survives).
- Probes with a higher search cap (`logs/probes.txt`): two far pairs (0,1,5,6), (0,1,6,7) at V = 13, (0,1,5,6), (0,1,7,8) at
  V = 15: pattern maximum f − 1; two pairs at distance 3, (0,1,4,5) at V = 13: f; two pairs and a far vertex: f − 1 or f;
  a block of three and far vertices: ≤ f; at V = 14: ≤ h(V−2−h)/2 in the two cases tried.
  **Conjecture R:** if any two blocks of U are at cyclic distance ≥ 3, then |S(U)| ≤ h(V−2−h)/2 for every map.
  (Theorem P: all blocks single. Theorem Q: one block of two, with single vertices allowed at distance 2 from each other.)
- **Chaining does not work** (`phi.py`, `phi3.py`): with Φ(N) := |N|b − S(N) (so Φ(N ∪ y) − Φ(N) = b − w_y(C^(N)) ≥ 0, and
  the depth law reads Φ(U) ≥ h(h−1)/2), the integer minimum of Φ(U) under all two-map constraints of section 2, Theorem
  A, and even the exact pattern bounds of all 3-subsets and 4-subsets of U, stays below h(h−1)/2 for most classes with
  neighbours. Bounds for small subsets do not add up; the coupling through shared facet signs has to be used inside
  the count, as in Theorem Q.

## 7. What is NOT proved
- The depth law for sets with two or more blocks of neighbours (Conjecture R is the pattern-level target), and for
  sets with a gap of 2 beside a neighbouring pair (needs the half-space; not a pattern statement).
- Hence not yet the maximal degree at odd V.
- Theorem Q's extra unit (pattern maximum f − 1 for most shapes) is not proved; only Theorem A proves it, for h = 2.
