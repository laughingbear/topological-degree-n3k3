# The depth law for sparse vertex sets, for every h and every V (2026-12-01, 05:30–06:30 PT, Fable)

**Status: found and written today. Hand proof below, checked by solver (pattern level, V ≤ 16) and on 32,472 real maps
in exact integer arithmetic. NOT cold-reviewed, NOT published.** Asked by Bear ("continue"; the pending plan was the
pattern-only survey, step (a) of the start doc). Code and logs: `claude/code/topdeg4/sparse/` (in the review zip:
`code/`, `logs/`).

In one sentence: **if no two vertices of U are neighbours on the cycle, then for every map
|deg C − deg C^(U)| ≤ h(V−2−h)/2; at odd V this is exactly the depth law (H), for every h at once.**

## 0. Setting (as in the published addendum 7; what may be assumed)

- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. Facets: all sets {i, i+1, j, j+1} with the two cyclic
  edges disjoint, including the V blocks {i, i+1, i+2, i+3}. Every pair of vertices is an edge; a set of three or more
  vertices is a face only if it lies in a facet.
- A **map** is C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero. s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}) (rows in this
  order, the closing edge written (V−1, 0)). For generic u, P_G(u) ⊆ G is the set of vertices whose coordinate of u in
  the basis C_G is negative; deg C = Σ_G s_G [P_G(u) = ∅].
- Link degree of a face T: w_T = Σ_{G ⊇ T} s_G [P_G(u) ⊆ T] (independent of generic u). C^(U): the vectors of U negated.
- b = ⌊(V−3)/2⌋. A set U is a **half-space set** of C if some linear functional is > 0 on the vectors of U and ≤ 0 on
  all others. The **depth law (H)** (conjecture; proved for h ≤ 2): a half-space set of size h forces
  |deg C| ≤ f_b(h) := hb − h(h−1)/2.

**Published inputs (addendum 7, cold-reviewed):**
- **(A1)** deg C − deg C^(U) = Σ_{∅ ≠ T ⊆ U, T a face} (−1)^{|T|−1} w_T; on the link of y: w_y(C^(x)) = w_y(C) − w_xy(C)
  for x ≠ y.
- **(A2)** if U is a half-space set of C, deg C = deg C − deg C^(U) (the map C^(U) has all vectors in a closed half-space,
  so its degree is 0).
- **(W), the fan.** Fix y. Its **slots** are the cycle edges (j, j+1), j = y+2, …, y−3 (V−4 slots on the path of the
  V−3 vertices y+2, …, y−2). A slot **covers** if the coordinates of −C_{y+1} in the basis (C_{y−1}, C_j, C_{j+1}, C_y) are
  positive at C_{y−1}, C_j, C_{j+1}. Then w_y = Σ_slots s_G [slot covers], G = {y−1, y, j, j+1}.

**Notation.** S(U) := deg C − deg C^(U). U is **sparse** if no two of its vertices are cyclically adjacent (so h ≤ V/2).

## 1. Lemma F (the sign of a covering slot)

For k ∉ {y−1, y, y+1} put τ_k := sign det(C_{y−1}, C_y, C_k, C_{y+1}).
**If the slot (j, j+1) of y covers, then s_G = τ_{j+1} = −τ_j.**

*Proof.* −C_{y+1} = αC_{y−1} + βC_j + γC_{j+1} + δC_y with α, β, γ > 0. Substituting for C_{y+1}:
det(C_{y−1}, C_y, C_j, C_{y+1}) = −γ det(C_{y−1}, C_y, C_j, C_{j+1}) and
det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) = −β det(C_{y−1}, C_y, C_{j+1}, C_j) = +β det(C_{y−1}, C_y, C_j, C_{j+1}).
The order (y−1, y, j, j+1) is an even permutation of the facet order, so the last determinant has sign s_G. ∎

(The fold rule of Lemma W — neighbouring covering slots have opposite signs — is the case of two slots sharing j.)

## 2. Lemma X (one fan, two maps)

**Lemma X.** Let y be a vertex and X a sparse set of vertices with X ∩ {y−1, y, y+1} = ∅. Then

  **|w_y(C) + w_y(C^(X))| ≤ V − 3 − |X|.**

(X = ∅ gives 2|w_y| ≤ V − 3, which is Lemma W.)

*Proof.* Write C′ := C^(X). Since y−1, y, y+1 ∉ X, the fan of y in C′ has the same apex, the same C_y and the same
target −C_{y+1}; τ′_k = τ_k for k ∉ X; and s′_G = s_G·(−1)^{|G ∩ X|}. For a slot σ let c_σ, c′_σ ∈ {0, ±1} be its
contribution (s_G if it covers, else 0) in C and in C′. As X is sparse, a slot contains at most one vertex of X.
1. *A slot without a vertex of X* has the same cone condition and sign in both maps: c′_σ = c_σ.
2. *A slot (x, v) or (v, x) with x ∈ X, v ∉ X* does not cover in both maps: by Lemma F at the endpoint v, its sign
   would be ε τ_v in C and ε τ_v in C′ (ε = +1 if v is the second vertex of the slot, −1 if the first), but
   s′_G = −s_G. So e_σ := c_σ + c′_σ ∈ {0, ±1}, and if e_σ ≠ 0 then e_σ = ε τ_v, whichever map it covers in.
3. Call a slot **active** if it covers in C or in C′, and let its sign be c_σ or c′_σ (the nonzero one).
   *Two active slots that share a vertex j ∉ X have opposite signs:* by Lemma F in the respective maps the signs are
   τ_j (j is the second vertex) and −τ_j (j is the first), and τ_j is the same in both maps.

So w_y(C) + w_y(C′) = Σ_{slots without X} 2c_σ + Σ_{slots with one X vertex} e_σ.
Cut the path y+2, …, y−2 at the vertices of X into **segments** of consecutive vertices not in X; their lengths add up
to V − 3 − |X|. Give each slot with an X vertex to the segment of its other endpoint. For a segment B = (v_1, …, v_L)
its slots are, in order: [the slot (x, v_1) if any], (v_1, v_2), …, (v_{L−1}, v_L), [the slot (v_L, x′) if any];
neighbours in this list share a vertex of B, so by 3 active neighbours alternate in sign. The inner slots carry
weight 2, the at most two end slots weight 1. Take a maximal run of r active slots in the list:
- only inner slots: weighted sum 0 or ±2; the run occupies r + 1 ≥ 2 vertices of B;
- exactly one end slot: weighted sum ±(1 − 2 + 2 − …) = ±1; it occupies r ≥ 1 vertices of B;
- both end slots (the whole list, L + 1 slots): weighted sum ±(1 − 2 + 2 − … ∓ 1) = 0.
Different runs occupy disjoint sets of vertices of B (an inactive slot separates them). Hence the weighted sum over
the slots of B is at most L in absolute value, and summing over the segments gives the lemma. ∎

## 3. Theorem P (sparse sets, every map)

**Theorem P.** Let U be sparse, |U| = h. For every map on C(V,4):

  **|deg C − deg C^(U)| ≤ h(V − 2 − h)/2.**

*Proof.* A face T ⊆ U with |T| ≥ 3 lies in a facet {i, i+1, j, j+1} and so contains two adjacent vertices; there is
none. By (A1), S(U) = Σ_{y ∈ U} w_y − Σ_{pairs {x,y} ⊆ U} w_xy.
Fix y ∈ U and X := U ∖ {y} (sparse, disjoint from {y−1, y, y+1}). Negating a vertex changes only the slots of y that
contain it, the state of a slot in C^(X) depends only on which of its own vertices are negated, and no slot contains two
vertices of X; so w_y(C^(X)) − w_y(C) = Σ_{x ∈ X} (w_y(C^(x)) − w_y(C)) = −Σ_{x ∈ X} w_xy by (A1). Hence
  Σ_{y ∈ U} [w_y(C) + w_y(C^(U∖y))] = 2 Σ_y w_y − 2 Σ_pairs w_xy = 2 S(U),
and by Lemma X each bracket is at most V − 3 − (h − 1) in absolute value. ∎

**Corollary (depth law for sparse half-space sets).** If C has a sparse half-space set of size h, then
|deg C| ≤ ⌊h(V−2−h)/2⌋ (by (A2)). In terms of b:
- **V odd (V = 2b + 3): |deg C| ≤ hb − h(h−1)/2 = f_b(h). This is (H), for every h.**
- V even (V = 2b + 4): |deg C| ≤ f_b(h) + ⌊h/2⌋.
The half-space hypothesis is used only through (A2); the bound on S(U) holds for every map.

Consistency with what was known: h = 1 is Lemma W; h = 2 gives 2b − 1 at odd V (Theorem 1 of the h = 2 proof) and 2b
at even V (Proposition 1; attained at even distance); h = 3 at even V gives 3b − 2, which is the referee's solver
finding of 11-30 ("every map, every triple, V ≤ 16", for which a hand proof was wanted) — now for all V, sparse triples.
For odd V and h = b + 1 the bound is b(b+1)/2 = (V−1)(V−3)/8, the published lower bound for the maximal degree.

## 4. What is NOT proved
- Nothing for sets U with two adjacent vertices (there (A1) has triangle and facet terms, and y ± 1 ∈ X moves the apex
  or the target of the fan).
- Not the maximal degree: a map need not have a sparse half-space set of the right size.
- At even V the sparse bound is f + ⌊h/2⌋, not f; for sparse half-space sets the missing ⌊h/2⌋ needs the half-space
  beyond (A2) (already at h = 2: Theorems 3, 4).
- Sharpness for real maps is only observed, at small V (section 5, check R).

## 5. Checks (all logs in `logs/`)

**S. Pattern-only survey** (`pat.py`; logs `p_V_h.txt`, summary `SURVEY-summary.txt`). The signs of all 4-subsets are
free Boolean variables (no Radon clauses, no Grassmann–Plücker clauses); fans as in the cold-reviewed `rad.py`; for a
set U we ask for the largest K such that Σ_i w_{u_i}(L^(u_1..u_{i−1})) ≥ K for every ordering and every choice of fans
(for real maps each such sum is ∓S(U)). New encoding of the demand (longest path on the subset lattice instead of one
constraint per ordering), cross-checked against the per-ordering encoding on all 60 types with V = 7..11, h ≤ 3
(`xcheck.py`, `logs/xcheck.txt`: 60 agree at the maximum and one above it). Every type of U up to rotation and
reflection. "Pattern-only maximum" is an upper bound for |S(U)| over all maps, not known to be attained.

| V | b | h = 1 | 2 | 3 | 4 | 5 | 6 | depth law f_b(h), h = 1..6 |
|---|---|---|---|---|---|---|---|---|
| 7 | 2 | 2 | 3 | 3 | 3 | | | 2, 3, 3, 2 |
| 8 | 2 | 2 | 4 | 4 | 5 | 5 | | 2, 3, 3, 2, 0 |
| 9 | 3 | 3 | 5 | 6 | 7 | 7 | 7 | 3, 5, 6, 6, 5, 3 |
| 10 | 3 | 3 | 6 | 7 | 9 | 9 | 9 | 3, 5, 6, 6, 5, 3 |
| 11 | 4 | 4 | 7 | 9 | 11 | 11 | 12 | 4, 7, 9, 10, 10, 9 |
| 12 | 4 | 4 | 8 | 10 | 13 | 13 | 15 | 4, 7, 9, 10, 10, 9 |
| 13 | 5 | 5 | 9 | 12 | 15 | 16 | 17 | 5, 9, 12, 14, 15, 15 |
| 14 | 5 | 5 | 10 | 13 | 17 | 18 | 20 | 5, 9, 12, 14, 15, 15 |
| 15 | 6 | 6 | 11 | 15 | 19 | 21 | – | 6, 11, 15, 18, 20, 21 |
| 16 | 6 | 6 | 12 | 16 | 21 | 23 | – | 6, 11, 15, 18, 20, 21 |

Readings:
- **Sparse types** (`chk_survey.py`): 281 in the survey; the pattern-only maximum is never above ⌊h(V−2−h)/2⌋ and equals
  it for 270 (the other 11 are lower, e.g. pairs at odd distance at even V).
- **Odd V: the pattern-only maximum equals the depth law for h ≤ 3 and exceeds it only on sets with adjacent
  vertices** (for h ≤ V/2: h = 4: by 1, on the single type {−2, 0, 1, 3}; h = 5: by 1; h = 6 at V = 13: by up to 2, on
  46 of 76 types). Columns with h > V/2 are weaker than their complements (S(U) = S(complement) for real maps, which
  the relaxation does not know).
- Even V: the excess over f grows with h (1, 1, 3, 3, 5 for h = 2..6 at V = 14).
- Side results, pattern-only hence for every map, V ≤ 16: adjacent pair at odd V: |S| ≤ 2b − 2 (answers the open side
  question of addendum 7 §8 for V = 7..15); three consecutive vertices: |S| ≤ 2b − 1 (odd V), 2b (even V), V = 7..16.

**L. Lemma X by solver** (`lemmaX_sat.py`, `logs/lemmaX_sat.txt`): for V = 7..13 and EVERY sparse X disjoint from
{y, y ± 1}, "w_y(C) + w_y(C^(X)) + |X| ≥ V − 2" is unsatisfiable for both fans, and "= V − 3" is satisfiable (the bound is
tight at pattern level). Control: for X with an adjacent pair (|X| ≤ 3) the inequality is broken in every case.

**R. Real maps, exact integers** (`real.py`, `real2.py`; `logs/real2_seed3.txt`, `logs/real3.txt`): 32,472 maps,
V = 7..12 (random integer maps and sign-twisted moment-curve maps). Lemma F on 230,157 covering slots: no failure.
Lemma X: 259,776 (map, y, X) tests, no failure, equality in 7,108. Theorem P: 259,776 (map, sparse U) tests, no failure,
equality in 894; in a second run equality occurred for h = 1, 2, 3 at both parities and h = 4 at odd V (so the bound
is attained by real maps there, at V ≤ 12). The degree and link degrees were recomputed with a second test vector.

## 6. Lead for the next step (solver only, V = 8..11; not a theorem)
`lemmaXb.py`, `logs/lemmaXb.txt`: for EVERY X disjoint from {y, y ± 1} (adjacent vertices allowed),
|w_y(C) + w_y(C^(X))| ≤ V − 3 − (number of blocks of consecutive vertices of X), tight in every case. The proof of
Lemma X should extend (inside a block, a slot with two negated vertices covers in at most one of the two maps, with
opposite signs). What is still missing for sets with adjacent vertices: the fan when y ± 1 is negated, and the
triangle and facet terms of (A1) — i.e. the right average of w_y(C^(N)) over N ⊆ U ∖ y in place of the two end maps.

A reduction worth recording (not used above): at odd V every map has a half-space set of size exactly b + 1 (turn the
hyperplane from ℓ to −ℓ; the size changes by one at a time from h to V − h), and f_b(b+1) = b(b+1)/2. So **(H) at the
single size h = b + 1, odd V, would give max deg C(V,4) = (V−1)(V−3)/8**, and one is free to choose which
hyperplane to use. Theorem P settles the sizes-(b+1) sets that are sparse (the "every second vertex" sets).
