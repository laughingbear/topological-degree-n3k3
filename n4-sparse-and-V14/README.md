# n = 4: the depth law for spread-out vertex sets, the third rung, and the maxima at 14 and 15 vertices (2026-12-01)

Eighth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); definitions, the twist-cost and half-space
formulas, Lemma W and the depth law as in the seventh addendum, [n4-depth-law/](../n4-depth-law/README.md).
Found with Claude. Everything below was checked in an independent cold review before publication (two reviews,
`referee/`); where a review corrected our wording, the corrected wording is used. Not peer-reviewed.

**In one paragraph.** The depth law of the seventh addendum says that if only h ≤ b of the vectors lie on one side of a
hyperplane, then |deg| ≤ hb − h(h−1)/2 (b = ⌊(V−3)/2⌋); with it for every h the maximum on the cyclic polytope C(V,4) is
(V−1)(V−3)/8 at odd V, i.e. the constant 1/8 for cyclic polytopes. It was proved for h ≤ 2. Here:
**(1)** a short pattern argument proves, for **every h and every V**, that negating a set U of h vectors **no two of which
are neighbours on the cycle** changes the degree by at most h(V−2−h)/2, for every map (Theorem P). At odd V this is
exactly the depth law for such sets, for every h at once. **(2)** For every half-space triple at even V, |deg| ≤ 3b − 2
(Proposition T1). **(3)** A new SAT encoding of the depth law ("Radon relaxation") proves it, with machine-checked proofs,
for every h at V = 12, 13 and 14 and for h ≤ 3 at V = 16. Consequences: **the maximal degree on C(14,4) is exactly 15
and on C(15,4) exactly 21.** The bounds are attained (13 exact configurations at the bound).

## 1. Setting and the depth law

V ≥ 5; C(V,4), maps, facet signs s_G, deg, link degrees w_T, C^{(U)} (the vectors of U negated) and
S(U) := deg C − deg C^{(U)} are as in [n4-depth-law/](../n4-depth-law/README.md) §1–§2. Inputs used below, all published
and reviewed there: **(A1)** S(U) = Σ_{∅ ≠ T ⊆ U, T a face} (−1)^{|T|−1} w_T, and on the link of y: w_y(C^{(x)}) = w_y(C) − w_xy(C);
**(A2)** if U is a *half-space set* (ℓ > 0 on U, ℓ ≤ 0 on the other vectors, for a linear ℓ) then deg C = S(U);
**(W)** |w_y| ≤ b.

**The fan of y** ([n4-depth-law/h2-proof.md](../n4-depth-law/h2-proof.md) §0). The *slots* of y are the cycle edges
(j, j+1), j = y+2, …, y−3: V − 4 slots on the path of the V − 3 vertices y+2, …, y−2. A slot *covers* if the coordinates
of −C_{y+1} in the basis (C_{y−1}, C_j, C_{j+1}, C_y) are positive at C_{y−1}, C_j, C_{j+1}. Then
w_y = Σ_slots s_G [slot covers], G = {y−1, y, j, j+1}.

**The depth law** (conjecture; called (H) in the seventh addendum — not to be confused with Bihan's condition (H)):
for a half-space set U of size **1 ≤ h ≤ b**, |deg C| ≤ f_b(h) := hb − h(h−1)/2. Since f_b(b+1) = f_b(b), the same bound is
expected at h = b + 1. **The range is necessary:** for h ≥ b + 2 the statement is false (referee of the sparse review:
an integer map on C(8,4) with deg 3 and a half-space set of size 4, f_2(4) = 2; on C(10,4) deg 6 with a half-space set of
size 5, f_3(5) = 5; for h > V/2 trivially, since the complement of a half-space set is one too). The seventh addendum
states the range in its §4 but not in its opening paragraph (section 6 below).

A hyperplane through three of the vectors has at most b of the other V − 3 on one of its open sides, and that side is a
half-space set (h = 0 gives deg = 0) ([n4-depth-law/](../n4-depth-law/README.md) §4). So the depth law for all h ≤ b
at a given V gives max |deg| ≤ f_b(b) = D(V) there (D(V) := (V−1)(V−3)/8 at odd V, (V−2)(V−4)/8 at even V).

**Sparse.** A vertex set is *sparse* if no two of its vertices are cyclically adjacent (so h ≤ V/2).

## 2. Spread-out sets: Lemma F, Lemma X, Theorem P

### 2.1 Lemma F (the sign of a covering slot)

For k ∉ {y−1, y, y+1} put τ_k := sign det(C_{y−1}, C_y, C_k, C_{y+1}).
**If the slot (j, j+1) of y covers, then s_G = τ_{j+1} = −τ_j.**

*Proof.* −C_{y+1} = αC_{y−1} + βC_j + γC_{j+1} + δC_y with α, β, γ > 0. Substituting for C_{y+1}:
det(C_{y−1}, C_y, C_j, C_{y+1}) = −γ det(C_{y−1}, C_y, C_j, C_{j+1}) and
det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) = −β det(C_{y−1}, C_y, C_{j+1}, C_j) = +β det(C_{y−1}, C_y, C_j, C_{j+1}).
The order (y−1, y, j, j+1) is an even permutation of the facet order, so the last determinant has sign s_G. ∎

(The fold rule of Lemma W — neighbouring covering slots have opposite signs — is the case of two slots sharing j.)

### 2.2 Lemma X (one fan, two maps)

**Lemma X** (V ≥ 6). Let y be a vertex and X a sparse set of vertices with X ∩ {y−1, y, y+1} = ∅. Then

  **|w_y(C) + w_y(C^{(X)})| ≤ V − 3 − |X|.**

(X = ∅ gives 2|w_y| ≤ V − 3, which is Lemma W.)

*Proof.* Write C′ := C^{(X)}. Since y−1, y, y+1 ∉ X, the fan of y in C′ has the same apex, the same C_y and the same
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

### 2.3 Theorem P (sparse sets, every map)

**Theorem P** (V ≥ 6). Let U be sparse, |U| = h. For every map on C(V,4):

  **|deg C − deg C^{(U)}| ≤ h(V − 2 − h)/2.**

*Proof.* A face T ⊆ U with |T| ≥ 3 lies in a facet {i, i+1, j, j+1} and so contains two adjacent vertices; there is
none. By (A1), S(U) = Σ_{y ∈ U} w_y − Σ_{pairs {x,y} ⊆ U} w_xy.
Fix y ∈ U and X := U ∖ {y} (sparse, disjoint from {y−1, y, y+1}). Negating a vertex changes only the slots of y that
contain it, the state of a slot in C^{(X)} depends only on which of its own vertices are negated, and no slot contains two
vertices of X; so w_y(C^{(X)}) − w_y(C) = Σ_{x ∈ X} (w_y(C^{(x)}) − w_y(C)) = −Σ_{x ∈ X} w_xy by (A1). Hence
  Σ_{y ∈ U} [w_y(C) + w_y(C^{(U∖y)})] = 2 Σ_y w_y − 2 Σ_pairs w_xy = 2 S(U),
and by Lemma X each bracket is at most V − 3 − (h − 1) in absolute value. ∎

**Corollary (depth law for sparse half-space sets).** If C has a sparse half-space set of size h, then
|deg C| ≤ ⌊h(V−2−h)/2⌋ (by (A2)). In terms of b:
- **V odd (V = 2b + 3): |deg C| ≤ hb − h(h−1)/2 = f_b(h). This is the depth law for every h for which a sparse set
  exists, i.e. h ≤ b + 1 — its whole range.**
- V even (V = 2b + 4): |deg C| ≤ f_b(h) + ⌊h/2⌋.
The half-space hypothesis is used only through (A2); the bound on S(U) holds for every map.

Consistency with what was known: h = 1 is Lemma W; h = 2 gives 2b − 1 at odd V (Theorem 1 of
[h2-proof.md](../n4-depth-law/h2-proof.md)) and 2b at even V (its Proposition 1; attained at even distance); h = 3 at even
V gives 3b − 2, which the referee of the h3-radon review (`referee/`) had found by solver for every map and every triple at
even V ≤ 16 (section 4) — now for all V, for sparse triples. For odd V and h = b + 1 the bound is b(b+1)/2 = (V−1)(V−3)/8, the
known lower bound for the maximal degree ([n4-bounds/](../n4-bounds/README.md)).

**Sharpness and limits.**
- The bound of Theorem P is attained by real maps (referee, exhaustive per map over all sparse U): for every h at
  V ≤ 9 and V = 11; V = 10: h = 1, 2, 3, 5; V = 12: h = 1, 6; V = 13: h = 1..4; V = 14: h = 1, 7. Our check
  (`verify/check_sparse.py`) found equality in 400 of 121,050 cases.
- At even V the sparse bound f_b(h) + ⌊h/2⌋ cannot be lowered to f_b(h) at h = V/2 (outside the range of the depth law):
  the referee found maps whose half-space set is exactly the even vertices with |deg| = 1, 3, 6 at V = 6, 8, 10 against
  f = 0, 2, 5 (`referee/sparse/referee-code/out/cert_sparse.txt`). Whether it can be lowered for h ≤ b is open
  (at h = 2 it can: Theorems 3, 4 of h2-proof.md, which use the half-space).
- Sparseness is used: for non-sparse X the additivity step of Theorem P fails (referee: 33.5 M of 56.3 M tested cases),
  and Lemma X with the obvious modification (bound V − 3 − number of blocks of consecutive vertices of X) is true in
  56 M exact tests but its proof does not carry over (across a negated shared vertex two active slots can have the same
  sign). Sets with neighbouring vertices are the open part at odd V (section 7).

**Checks.** `verify/check_sparse.py` (exact integers, stdlib only): 1,050 random maps V = 6..12 (half of them twisted
moment-curve maps, which have large link degrees); every covering slot (Lemma F, 6,737 slots), every vertex y with every
sparse X (Lemma X, 349,350 cases), every sparse U (Theorem P, 121,050 sets); degrees and link degrees recomputed at a
second test vector; no failure (`logs/check_sparse.txt`). Independently, the referee: 3.56 M tests of Theorem P and
10.9 M of Lemma X on 30,785 maps, V = 6..14, every sparse set, plus hill-climbing; no failure. By solver at the level of
sign patterns (`solver/lemmaX_sat.py`): Lemma X holds for every sparse X, V = 7..13, and is tight; for X containing two
neighbours it fails in every case tested (control) (`logs/lemmaX_sat.txt`).

## 3. Half-space triples at even V: Proposition T1

**Proposition T1.** V even, U a half-space triple: |deg C| ≤ 3b − 2. Proof: [t1-proof.md](t1-proof.md).

The depth law asks for 3b − 3. T1 removes the value 3b − 1 for every triple; for sparse triples Theorem P gives 3b − 2
without the half-space. The proof sets up a defect table over the six orderings of the triple, reduces the case
deg = 3b − 1 to two positions of the triple, and excludes both by two tetrahedron containments that contradict each
other (equivalently, two incompatible Radon partitions of the same five points).

## 4. The depth law by computer: the Radon relaxation; max C(14,4) = 15 and max C(15,4) = 21

**The encoding** (`solver/rad.py`). Bring a half-space set U into the affine form of h2-proof.md §5: C_k = (P_k, 1) for
k ∉ U, C_k = −(P_k, 1) for k ∈ U, P_k ∈ R³ (conversely every point set and every U give a map in which U is a half-space
set). Let L be the map with all C_k = (P_k, 1) (deg L = 0). Boolean unknowns: χ(S), the sign of the determinant of the
lifted points of each 4-subset S (the chirotope). Clauses: (R) every 5 points have a proper Radon partition; (GP) the
three-term Grassmann–Plücker relations on every 6-subset; twisting, χ of L^{(N)} on T is χ(T)(−1)^{|T∩N|}; link degrees by
the fan above and by its mirror (apex y + 1, test vector −C_{y−1}), read off from χ. Demand: for every ordering
(u₁, …, u_h) of U and every choice of fans, Σ_i w_{u_i}(L^{(u₁…u_{i−1})}) ≥ K. For real maps each such sum equals
deg L − deg L^{(U)} = −deg L^{(U)} (A1), so **UNSAT at K = f_b(h) + 1 for one U per dihedral class of h-sets proves the depth
law at (V, h)** (the mirror image of R³ gives the other sign; vectors on the hyperplane are removed by a perturbation).
Mode "lean" imposes only 120 orderings with all fans on one side, a subset of the demand, so UNSAT there suffices too.
The referee checked the encoder line by line (47,664 fan comparisons with an independent exact implementation, including
twists that move the apex or the test vector and non-affine maps), the class reduction, the clause sets against real
chirotopes, and 167 hard controls (real configurations with their chirotope imposed: SAT exactly up to their true
degree, including 24 at degree 15 and 13 exactly at the bound).

**Results** (UNSAT at K = f_b(h) + 1 for every class; "proofs" = Glucose 4 proof logs checked by the referee's RUP checker
`rupcheck.cpp`, on the referee's own encoder `myenc.py`; logs in `referee/h3-radon/referee-code/out/`):

| V | b | h | f_b(h) | classes | checked proofs (referee's CNF) | also |
|---|---|---|---|---|---|---|
| 12 | 4 | 2, 3, 4 | 7, 9, 10 | 6, 12, 29 | all | our CNF with checked proofs (referee), our runs |
| 13 | 5 | 3, 4, 5 | 12, 14, 15 | 14, 35, 57 | all (h = 5 lean) | our CNF with checked proofs for h = 3, 4; our runs |
| 14 | 5 | 2, 3, 4 | 9, 12, 14 | 7, 16, 47 | all | our CNF: h = 2, 3 all, h = 4 35 of 47 with checked proofs; our runs |
| 14 | 5 | 5 | 15 | 79 | all 79 (lean) | our encoder (CaDiCaL), all 79 (19 run by us, 60 by the referee) |
| 16 | 6 | 2, 3 | 11, 15 | 8, 21 | all | our CNF with checked proofs; our runs |

V = 12, 13 were known (seventh addendum, by another encoding without kept certificates); with h = 1 (Lemma W) the table
now gives the depth law **for every h ≤ b at V = 12, 13 and 14**, with checked proofs. (V = 13 also follows from V = 12.)

**Theorem M14.** max |deg| on C(14,4) = 15 and max |deg| on C(15,4) = 21.
*Proof.* V = 14: by the table and the remark at the end of section 1, |deg| ≤ f_5(5) = 15; degree 15 is attained by the
inserted map of [n4-depth-law/](../n4-depth-law/README.md) §7 (`data/inserted_maps.json` there). V = 15: removing one
vertex changes the degree by at most b(15) = 6 (Lemma A of [n4-two-removal/](../n4-two-removal/README.md)), so
|deg| ≤ 15 + 6 = 21, attained by the cyclic map of [n4-bounds/](../n4-bounds/README.md). ∎
So D(V) is the exact maximum on C(V,4) for every V ≤ 15. A second, independent route to 15 at V = 14 (the one-view
two-removal test of n4-two-removal, run at V = 14 for the degrees 16..20, the referee of that review reproducing them
with his own encoder) was cold-reviewed on 11-29; its logs are on the author's machine and are not part of this folder.

**Sharpness.** `data/extremal.json` (found by the referee by annealing and by growing point sets): 13 exact configurations
with |deg| = f_b(h) for a half-space set of size h, at (V, h) = (10, 2), (10, 3), (12, 2), (12, 3), (12, 4), (14, 2),
(14, 3), (14, 4), (16, 2). `verify/check_extremal.py` (exact): all 4×4 minors nonzero, degree at two test vectors, all
13 at the bound (`logs/check_extremal.txt`). So the bounds of the table at (14, 3), (14, 4) and (16, 2) are sharp.

**What the relations do** (referee; the triple results with checked proofs). Deleting the Radon clauses changes no answer at the level of
pattern arguments: with no relation at all, only the single-valuedness of χ, "sum ≥ 3b − 1" is UNSAT for every class of
triples at V = 8, 10, 12, 14, 16. Since the fan identities hold for every map, **for every map on C(V,4), V even ≤ 16, and
every triple U: |deg C − deg C^{(U)}| ≤ 3b − 2**, with no half-space hypothesis (for sparse triples and every V this is
Theorem P). The half-space hypothesis and the Grassmann–Plücker relations enter together: with all GP clauses and no (R),
pairs at K = 2b are SAT exactly at even V and even cyclic distance (as Theorems 3, 4 of h2-proof.md need the half-space).
The relations needed are not local: at even V and pair distance 6 or 8 (V = 12, 14, 16), the Grassmann–Plücker
relations of the 6-sets near the pair do not suffice; all are needed.

## 5. The survey with no relations (sign patterns only)

`solver/pat.py`: the signs χ of all 4-subsets are free (no (R), no GP); for a set U it computes the largest K such that
Σ_i w_{u_i}(L^{(u₁…u_{i−1})}) ≥ K for every ordering and every choice of fans, by a longest-path encoding over the subsets of
U (cross-checked against the per-ordering encoding on all 60 classes with V = 7..11, h ≤ 3: `solver/xcheck.py`,
`logs/xcheck.txt`; it uses Lemma W at the level of patterns, which holds because the two literals behind the fold rule
are the same 4-subset with opposite permutation signs). Each such sum equals S(U) for every map, so the result is an
upper bound for |S(U)| over all maps. Every class of U, V = 7..16, h ≤ 6 (h ≤ 5 at V = 15, 16): `logs/survey/`
(`SURVEY-summary.txt`; 44 of the 55 logs were re-run by the referee, identical). Readings:
- **Sparse classes:** 281 in the survey; the maximum is never above ⌊h(V−2−h)/2⌋ (Theorem P) and equals it for 270.
- **Odd V:** the maximum equals f_b(h) for h ≤ 3 and is above it only on sets with neighbouring vertices (for h ≤ V/2:
  by 1 at h = 4, 5; by up to 2 at h = 6, V = 13). So for sets with neighbours the half-space must be used.
- **Adjacent pairs at odd V:** |S| ≤ 2b − 2 for every map, V = 7..15 (the side question of the seventh addendum §8).
- **Three consecutive vertices:** |S| ≤ 2b − 1 at odd V and 2b at even V, V = 7..16 (at V = 13, 15, 16 the value comes from
  the referee's re-run with a higher search limit, `logs/survey/three_consecutive_referee_dmax9.txt`; in our logs these
  13 classes, all containing three consecutive vertices, hit the limit and print "None"; they do not affect the table).
- The columns with h > V/2 are weaker than their complements, and the "depth law" column of the logs prints f_b(h) also
  for h > b + 1, where the law does not apply.

## 6. Corrections to the seventh addendum

- The opening paragraph of [n4-depth-law/README.md](../n4-depth-law/README.md) states the depth law as "if only h of the
  vectors lie on one side of a hyperplane, then |deg| ≤ hb − h(h−1)/2" without the range. It must read **1 ≤ h ≤ b** (as
  in its §4); it is false for h ≥ b + 2 (section 1 above). The repository's front page had the same wording and has been
  corrected with this addendum.
- `n4-depth-law/verify/exact.py` says in its header that every set of at most three vertices is a face of C(V,4). Every
  pair is an edge, but a triple is a face only if it contains two cyclic neighbours. The code is not affected: for a triple
  in no facet the link degree it computes is 0, as it should be. The copy in `verify/` here has the header corrected.

## 7. What is open

- **Sets with neighbouring vertices at odd V.** Together with Theorem P, the depth law for them at odd V would give
  max |deg| = (V−1)(V−3)/8 on C(V,4) for every odd V, hence the constant 1/8 on cyclic polytopes (by insertion, max(V−1) ≤
  max(V) ≤ max(V+1), so even V follows). Every map at odd V has a half-space set of size exactly b + 1 (turn ℓ into −ℓ along a generic
  path; the size changes by one at a time), and f_b(b+1) = (V−1)(V−3)/8, so the law at the single size h = b + 1 suffices,
  for a hyperplane of one's choice.
- Even V: the gap of ⌊h/2⌋ for sparse sets with h ≤ b; the value 3b − 2 for half-space triples (the depth law asks 3b − 3).
- The maxima on C(V,4) for V ≥ 16 (computed but not reviewed: 21 at V = 16, 28 at V = 17). *(Update 2026-12-18: proved, 28 at V = 17 in the thirty-ninth addendum
  [n4-max-degree-V17-V19/](../n4-max-degree-V17-V19/README.md), 21 at V = 16 in the fortieth [n4-max-degree-V16-V21/](../n4-max-degree-V16-V21/README.md).)*

## 8. Files

- [t1-proof.md](t1-proof.md) — the proof of Proposition T1.
- `verify/` — exact integer checks, stdlib only, run with `python3 -I <script>` from any folder: `exact.py` (copy of
  `n4-depth-law/verify/exact.py`, header comment corrected), `check_sparse.py [maps per V] [seed]` (Lemma F, Lemma X,
  Theorem P; the log is `check_sparse.py 150 1`), `check_extremal.py` (the configurations at the bound). Outputs in `logs/`.
- `solver/` — need python-sat (`pip install python-sat`): `rad.py`, `radH.py` (the Radon relaxation as reviewed;
  `python3 radH.py V h seconds [full|lean]`), `pat.py` (`python3 pat.py V h`, the survey), `lemmaX_sat.py V …`,
  `lemmaXb.py`, `xcheck.py`. Outputs in `logs/` (`logs/survey/p_V_h.txt` = `pat.py V h`).
- `data/extremal.json` — the referee's configurations at the bound (points P_k or lifted vectors, and U).
- `referee/` — the two reviews: `h3-radon/` (Proposition T1, the encoder, the computations of section 4) and `sparse/`
  (Lemma F, Lemma X, Theorem P, section 5), each with the referee's report and code.
