# Claims for review, 2026-11-28 afternoon: removing two vertices from a map on the cyclic polytope C(V,4)

Everything here is UNPUBLISHED and has not been reviewed. Claims 1–4 are positive statements, claim 5 lists statements we
believe to be FALSE with explicit counterexamples, claim 6 is a formula, claim 7 a reformulation.

## 0. Definitions (complete; nothing else is assumed)
- V ≥ 7. The vertices of C(V,4) are 0, 1, …, V−1 in cyclic order. Its facets are the 4-sets {i, i+1, k, k+1} (indices
  mod V) made of two disjoint edges of the V-cycle; there are V(V−3)/2 of them. (Gale's evenness condition; confirmed
  independently in an earlier review of ours by exact convex hulls on the moment curve.)
- A **map** is a list of vectors C_0, …, C_{V−1} in R⁴ with all 4×4 minors nonzero.
- Orientation of a facet G = {g_1 < g_2 < g_3 < g_4}: ε_G = sign det(P_{g_1} − c, …, P_{g_4} − c), where
  P_i = (t, t², t³, t⁴) with t = (i+1)/V and c is the mean of the P_i over the vertices of the polytope in question.
  s_G = ε_G · sign det(C_{g_1}, …, C_{g_4}).
- For a vector u in general position, **deg** = Σ_G s_G · [u is a positive combination of the C_g, g ∈ G]. It does not
  depend on u (Bihan, arXiv:2611.34336; it is the topological degree of the associated polynomial map up to sign).
  Letting u tend to −C_v: deg = M_4(v) := Σ over facets G not containing v of s_G · [−C_v is a positive combination of
  the C_g, g ∈ G], the same number at every vertex v.
- **Removing vertices.** For a set S of one or two vertices, the remaining vectors, in the same cyclic order, are a map
  on C(V−|S|, 4) (facets: two disjoint edges of the shorter cycle; orientation ε from the same points P_i, with c the
  mean over the remaining vertices). Its degree is written deg(C∖S). **Please check that this orientation convention
  makes the degrees of the big and the small polytope comparable** (e.g. that it agrees with deg = ½·lk(Γ, −Γ) for a
  fixed orientation of S³, Γ the closed polygon through the C_i/|C_i|; that formula is published in our repository,
  folder n4-linking of github.com/laughingbear/topological-degree-n3k3, and was cold-reviewed).
- For a map with deg ≥ 0: c_j = deg(C) − deg(C∖{j}) ("cost of vertex j"), a_j = deg(C) − deg(C∖{j, j+1}) ("cost of
  the neighbouring pair"), and for any pair cost(j,k) = deg(C) − deg(C∖{j,k}).  **b = ⌊(V−3)/2⌋.**
  A map of negative degree is treated through its mirror image (replace C_i by R·C_i, R a reflection: all degrees
  change sign).
- D(V) = (V−1)(V−3)/8 for odd V and (V−2)(V−4)/8 for even V. Source: the lower bound (odd V) is published in the same
  repository, folder n4-bounds (explicit systems). That D(V) is the MAXIMUM of deg on C(V,4) for V ≤ 13 is our own
  unpublished computation (data/none_log.txt: degree D(V) satisfiable, D(V)+1 unsatisfiable in the relaxation below)
  together with the fact that the degrees of real maps on a fixed polytope form an interval {−m, …, m} (path between
  two maps through generic position changes deg by steps of 1; please check or replace this argument).
  We use D(V) only to know that d = 0..D(V)+1 covers every degree.

## 0b. The SAT relaxation (what "exact" means below)
Variables: the sign χ(S) of det(C_S) for every 4-subset S. Clauses: the three-term Grassmann–Plücker relations (for
every 2-set σ and 4-set {a,b,c,d} disjoint from it, the three products χ(σab)χ(σcd), −χ(σac)χ(σbd), χ(σad)χ(σbc) are
not all of one sign). M_4(v) is a function of χ: the sign of coordinate i of C_v in the basis G is
χ(G with g_i replaced by v)·χ(G). Cardinality constraints (sequential counters) express M_4(v) = d etc.
Every real map satisfies all clauses, so UNSAT means: no real map with these properties. SAT means nothing by itself
(non-realisable sign patterns are allowed). Code: ours/t2enc.py (python-sat, CaDiCaL 1.5.3).

## Claim 1 (Lemma A). |c_j| ≤ ⌈(V−4)/2⌉ = b for every map and every j.
Proof offered. Let Γ be the closed geodesic V-gon on S³ through the C_i/|C_i|, A the antipodal map, Γ' the (V−1)-gon
without j, Δ_j the geodesic triangle (j−1, j, j+1). As chains Γ = Γ' + ∂Δ_j. A triangle and its antipode are separated
by a great sphere, so lk(∂Δ, A∂Δ) = 0; lk(X, AY) is symmetric; hence lk(Γ, AΓ) = lk(Γ', AΓ') + 2·I(AΓ', Δ_j) and, with
deg = ½·lk, c_j = I(AΓ', Δ_j) (signed number of times the antipodal polygon pierces the triangle). Δ_j lies in a great
2-sphere S. A geodesic arc shorter than π crosses S at most once. Of the V−1 arcs of AΓ', one lies in S (the antipode
of the side C_{j−1}C_{j+1}) and its two neighbours end on S, so at most V−4 arcs cross S; along the closed path the
crossings alternate in direction, so at most ⌈(V−4)/2⌉ have a given sign. ∎
Exact test: mode "single" of t2enc.py, V = 7..10: UNSAT at bound b for every degree, SAT at b − 1.

## Claim 2 (T2). Every map on C(V,4) with deg ≥ 0 has a pair {j,k} with cost(j,k) ≤ b. Exact for V = 7..13.
For V = 7..12 by the all-pairs test (mode "all"; V = 12 took up to 432 s per degree) and by claim 3; for V = 13 by
claim 3 only. Sharpness: with b − 1 the all-pairs test is SAT (V = 8: d = 3; V = 9: d = 6; V = 10: d = 5, 6).

## Claim 3 (T2-adj). Every map on C(V,4) with deg ≥ 0 has a NEIGHBOURING pair with a_j ≤ b. Exact for V = 7..13.
Test: M_4(v) = d at every vertex v, and for every j and every vertex v outside {j, j+1}: M_4(v) on the polytope without
j, j+1 is ≤ d − b − 1. UNSAT for every d = 0..D(V)+1 (mode "adj"). Logs for V = 12, 13: data/log_neighbouring_V12_V13.txt
(V = 13: 17 queries, 3,290 s). Claim 3 implies claim 2 (its clause set is a subset of the all-pairs one).

## Claim 4 (T2-view). The same conclusion from ONE vertex: fix v = 0; require only M_4(0) = d on the full polytope and,
for each of the V − 2 neighbouring pairs not containing 0, M_4(0) ≤ d − b − 1 on the polytope without that pair.
UNSAT for every d = 0..D(V)+1 at V = 9, 10, 11, 12, 13 (ours/views.py; logs data/log_oneview_V12_V13.txt; V = 13: 1,165 s).
This has fewer clauses than claim 3's test, so it proves claim 3 again, and the stronger statement "some neighbouring
pair not containing a given vertex is cheap". Controls: with b − 1, SAT exactly at d = 4, 5, 6 for V = 9 and V = 10.

## Claim 5. The following natural strengthenings are FALSE. Integer maps: data/map_*.json; our exact evaluation of each
(rational arithmetic, ours/exact.py): data/exact_maps.txt.
- 5a. "Every neighbouring pair costs ≤ b" (or ≤ b + 1): map_pairbound_V9_d3 (a_0 = 4, b = 3), map_pairbound_V11_d8
  (a_0 = 5, b = 4), map_window3_V10_d5 (a_1 = 5 = b + 2).
- 5b. "Σ_j a_j ≤ V(V−3)/2": map_average_V11_d8: a = [4,5,4,5,4,5,4,5,4,4,5], sum 49 > 44. (It is TRUE for V = 7, 8, 9, 10:
  ours/t2sum.py, UNSAT for every degree; V = 10 log in data/log_average_V10.txt.)
- 5c. "If j is a vertex of minimal cost c_j, then a_{j−1} ≤ b or a_j ≤ b": map_greedy_V10_d5: c = [2,3,2,2,2,2,2,2,3,2],
  a = [4,3,2,2,3,3,3,3,3,4]; vertex 0 has minimal cost and a_9 = a_0 = 4 > 3. (TRUE for V = 7, 8, 9: ours/t2greedy.py.)
- 5d. "Among any W consecutive neighbouring pairs one costs ≤ b": W = 2: map_window2_V10_d4 (a_0 = a_1 = 4);
  W = 3: map_window3_V10_d5 (4, 5, 4); W = 4: map_window4_V12_d8: a = [5,5,6,5,4,…], b = 4.
  (W = 2 is TRUE at V = 9; W = 4 is TRUE at V = 9, 10, 11: mode "winW" of t2enc.py, UNSAT for every degree.)

## Claim 6 (flux formula). Fix j. Write x(P) = (x_0, x_1, x_2, x_3) for the coordinates of a point P in the basis
(C_{j−1}, C_j, C_{j+1}, C_{j+2}). Let Γ'' be the closed polygon through the vertices other than j, j+1 (cyclic order),
and follow its antipode −Γ'' (straight segments between consecutive −C_k). Each passage of this path through the open
positive orthant enters through a facet x_i = 0 and leaves through a facet x_o = 0. Then
    a_j = ± sign det(C_{j−1}, C_j, C_{j+1}, C_{j+2}) · Σ over passages of [(i mod 2) − (o mod 2)],
with one global sign ± per map (the same for all j). Checked numerically (floating point) on 1,016 maps, V = 8..12:
ours/flux.py (needs data/maps_*.jsonl beside it). Not proved in writing; the intended proof: a_j = lk(−Γ'', ∂Q_j) where
∂Q_j is the 4-gon (j−1, j, j+1, j+2), which bounds the two facets x_3 = 0 and x_1 = 0 of the tetrahedron and also the
two facets x_0 = 0 and x_2 = 0.

## Claim 7 (reformulation of claim 4). For a generic open polygonal path π = (p_1, …, p_n) in R⁴ and a generic vector u
put ℓ(π) = Σ over pairs of disjoint edges e = (p_i, p_{i+1}), f = (p_k, p_{k+1}), i < k, of
sign det(p_i, p_{i+1}, p_k, p_{k+1}) · [u is a positive combination of the four points]. Claim: claim 4 for V is
equivalent to "if ℓ(π) ≥ 0 then for some j, ℓ(π) − ℓ(π without p_j, p_{j+1}) ≤ ⌊(n−2)/2⌋", n = V − 1 (up to one global
sign convention). In particular we claim ε_G·(orientation of the sorted 4-set) equals, up to a global sign, the sign of
the permutation that writes the two edges in path order — i.e. s_G = ± sign det(C_i, C_{i+1}, C_k, C_{k+1}) with the
edges in cyclic order. NOT machine-checked by us in this form.

## Things we derived on paper and did not check (please check or refute)
- a_j = c_j + (cost of vertex j+1 in the polygon without j) — immediate from the definitions.
- At the cyclic optimum C_i = (−1)^i (cos t, sin t, cos 3t, sin 3t), t = πi/V, V odd: every neighbouring pair costs
  exactly b and every other pair costs 2b − 1 (computed in floating point for V = 9, 11, 13 only).
- Σ_j a_j = 6·deg − lk(−Γ, Γ₃), Γ₃ the closed chain of chords j → j+3.
