# n = 4: removing two vertices from a map on a cyclic polytope (2026-11-28)

Fifth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336; notation and the linking-number formula as in [n4-linking/](../n4-linking/README.md).
Found with Claude; every statement below was re-derived or recomputed in an independent cold review
(`referee/REVIEW.md`: own exact code, own SAT encoder, other solver) before publication. Not peer-reviewed.

**In one paragraph.** On the cyclic polytope C(V,4) our construction gives degree D(V) = (V−1)(V−3)/8 (odd V), and
D(V) is the maximum for V ≤ 13. We look at what happens to the degree when vertices are removed. Removing one vertex
changes it by at most b = ⌊(V−3)/2⌋ (Lemma A, proved). Removing two suitable vertices also costs at most b: some pair
of *neighbouring* vertices always does it — verified by computer for 7 ≤ V ≤ 13, at every degree (Theorem T). If this
holds for every V, then D(V) is the maximal degree on C(V,4) for every V, i.e. the constant 1/8 on cyclic polytopes.
Four natural ways to prove it are shown to be impossible by explicit integer counterexamples (section 4). The statement
reduces to one about an open polygonal path in R⁴ and one extra vector (section 6). It is open for V ≥ 14.

## 1. Definitions

V ≥ 7. The vertices of C(V,4) are 0, …, V−1 in cyclic order; its facets are the sets {i, i+1, k, k+1} (indices mod V)
of two disjoint edges of the V-cycle. A **map** is a list of vectors C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero.
For a facet G = {i, i+1} ∪ {k, k+1} put s_G = sign det(C_i, C_{i+1}, C_k, C_{k+1}), the two edges written in cyclic
order (this is the orientation of the boundary of the polytope; `referee/REVIEW.md` §2.1 proves that it agrees with the
convex-geometric definition used in our programs, also after vertices are removed). For u in general position

    deg = Σ_G s_G · [u is a positive combination of the C_g, g ∈ G],

independent of u; letting u → −C_v it becomes M_4(v), a sum over the facets not containing v. By [n4-linking/](../n4-linking/README.md),
deg = ½·lk(Γ, −Γ), Γ the closed geodesic V-gon through the C_i/|C_i| on S³.

**Removing vertices.** For a set S of one or two vertices the remaining vectors, in the same cyclic order, are a map on
C(V−|S|, 4); its degree is deg(C∖S) (same sign rule, hence ½·lk of the shorter polygon with its antipode, with the same
orientation of S³). For a map with deg ≥ 0:

    c_j = deg(C) − deg(C∖{j}),      a_j = deg(C) − deg(C∖{j, j+1}),      cost(j,k) = deg(C) − deg(C∖{j,k}),

and **b = ⌊(V−3)/2⌋ = ⌈(V−4)/2⌉**. A map of negative degree is treated through its mirror image.
D(V) = (V−1)(V−3)/8 for odd V and (V−2)(V−4)/8 for even V.

## 2. Lemma A (one vertex)

**Lemma A.** For every map on C(V,4) and every j, |deg(C) − deg(C∖{j})| ≤ b. The bound is attained for every V
(checked for V = 7..20).

*Proof.* Let Γ′ be the (V−1)-gon without j and Δ_j the geodesic triangle (j−1, j, j+1); as chains Γ = Γ′ + ∂Δ_j. No arc
of −Γ′ meets ∂Δ_j or Γ′, and no arc of −∂Δ_j meets Γ′, because that would be a positive dependency among at most four
of the C_i; so the linking numbers below are defined and lk is bilinear on these chains. A triangle and its antipode
lie in opposite open hemispheres, so lk(∂Δ_j, −∂Δ_j) = 0; and lk(X, −Y) = lk(Y, −X) because the antipodal map of S³
preserves orientation. Hence lk(Γ, −Γ) = lk(Γ′, −Γ′) + 2·I(−Γ′, Δ_j), that is

    deg(C) − deg(C∖{j}) = I(−Γ′, Δ_j),

the signed number of times the antipodal polygon pierces the triangle. Δ_j lies in a great 2-sphere S. A geodesic arc
shorter than π that is not contained in S meets S at most once. Of the V−1 arcs of −Γ′ one lies in S (the antipode of
the side from j−1 to j+1) and its two neighbours end on S, so at most V−4 arcs cross S. They form a path, so their
crossings of S alternate in direction, and at most ⌈(V−4)/2⌉ have a given sign. ∎

**Corollary.** max deg on C(V,4) ≤ max deg on C(V−1,4) + b. (Iterated alone this gives only V²/4.)

Computer check: the statement "c_0 ≥ b+1" is unsatisfiable in the relaxation of section 3 for V = 7..10 at every
degree from −D(V)−1 to D(V)+1; with b−1 in place of b it is satisfiable at some degrees.

## 3. Theorem T (two vertices), computer-assisted, 7 ≤ V ≤ 13

**Theorem T.** Let 7 ≤ V ≤ 13 and let C be a map on C(V,4) with deg ≥ 0. Then
1. (**neighbouring pairs**) there is a j with a_j ≤ b: removing the two neighbouring vertices j, j+1 lowers the degree
   by at most b;
2. (**one view**) more precisely, for every vertex v there is such a pair among the V−2 neighbouring pairs not
   containing v, and this already follows from the values M_4(v) of the polytopes involved, seen from v alone;
3. in particular some pair {j,k} has cost(j,k) ≤ b.

The bound b cannot be lowered: there are maps on which every pair costs at least b (V = 7..16, `referee/`).

**Why it matters.** D(V) − D(V−2) = b for every V ≥ 7. So if statement 1 holds for all V, then by induction the maximal
degree on C(V,4) is exactly D(V) for every V: the constant 1/8 for systems whose Newton polytope is a cyclic polytope
with all exponents as vertices, and lk(Γ, −Γ) ≤ 2·D(V) for every V-gon Γ on S³. **For V ≥ 14 statement 1 is
open.** (The referee's partial run at V = 14: no counterexample of degree 0..9 or 16..20; degrees 10..15 undecided.)

**Method.** Variables: the sign χ(S) of det(C_S) for every 4-subset S. Clauses: the three-term Grassmann–Plücker
relations (for every 2-set σ and every 4-set {a,b,c,d} disjoint from it, the products χ(σab)χ(σcd), −χ(σac)χ(σbd),
χ(σad)χ(σbc) are not all of one sign). M_4(v) is a function of χ: the sign of coordinate i of C_v in the basis G is
χ(G with g_i replaced by v)·χ(G). A counterexample of degree d to statement 2 would satisfy: M_4(0) = d on C(V,4) and
M_4(0) ≤ d − b − 1 on the polytope without {j, j+1}, for every j with 0 ∉ {j, j+1} (cardinality constraints). Every
real map satisfies the Grassmann–Plücker clauses, so **unsatisfiable means: no such map**. Satisfiable means nothing by
itself (sign patterns that come from no real map are allowed). For statement 1 the test uses M_4(v) = d at all v and all
V pairs seen from all remaining vertices; its constraints contain those of statement 2 (after a rotation), and those of
the all-pairs test for statement 3 contain those of statement 1, so each unsatisfiable answer passes down the list.

**Results.** Unsatisfiable at every degree d = 0, …, D(V)+1:
- statement 2 (one view, `views.py`): V = 7, …, 13 (V = 13: 17 queries, 1,165 s);
- statement 1 (`t2enc.py`, mode `adj`): V = 7, …, 13 (V = 13: 3,290 s);
- statement 3 directly (mode `all`): V = 7, …, 12 (V = 12 from an earlier run of ours without a log here; the referee
  reproduced V ≤ 11 and two degrees at V = 12; for V = 12, 13 statement 3 rests on statement 1).
The range of d is complete: "deg = D(V)+1" is unsatisfiable for V = 7..13 (ours), and so is "deg ≥ D(V)+1"
(referee). Controls: with b−1 the all-pairs test is satisfiable exactly at d = 3 (V = 8), d = 6 (V = 9), d = 5, 6
(V = 10); the one-view test with b−1 exactly at d = 4, 5, 6 (V = 9 and V = 10).
Logs: `data/log_small_cases.txt` (V ≤ 11 and controls), `data/log_neighbouring_V12_V13.txt`, `data/log_oneview_V12_V13.txt`.

**How reliable.** Two independently written encoders (ours: sequential counters, CaDiCaL 1.5.3; the referee's:
totalizers, Glucose 4, part of it repeated with CaDiCaL 1.9.5) agree on every query that both ran: all of V ≤ 11
(309 queries), and all 17 degrees at V = 13 for statements 1 and 2. **No unsatisfiability proof (DRAT) was produced or
checked by either side.** This is a computer-assisted result, not a certificate.

## 4. Four statements that would imply Theorem T for all V, and are false

Each would prove statement 1 at once. Each fails; the maps are integer vectors in `data/`, evaluated in exact
arithmetic (`exact.py`; ours in `data/exact_maps.txt`, the referee's in `referee/out_t02_claim5.txt`).

| statement | where it holds (unsatisfiable at every degree) | counterexample |
|---|---|---|
| every neighbouring pair costs ≤ b (or ≤ b+1) | — | `map_pairbound_V9_d3` (a_0 = 4, b = 3), `map_pairbound_V11_d8` (a_0 = 5, b = 4), `map_window3_V10_d5` (a_1 = 5 = b+2) |
| Σ_j a_j ≤ V(V−3)/2 (the average is at most (V−3)/2) | V = 7, 8, 9, 10 | `map_average_V11_d8`: a = (4,5,4,5,4,5,4,5,4,4,5), sum 49 > 44 |
| every vertex of minimal cost c_j has a neighbour forming a cheap pair | V = 7, 8, 9 | `map_greedy_V10_d5`: c = (2,3,2,2,2,2,2,2,3,2), a_9 = a_0 = 4 > 3 |
| among any W consecutive neighbouring pairs one costs ≤ b | W = 2: V = 9; W = 4: V = 9, 10, 11 | W = 2: `map_window2_V10_d4` (4, 4); W = 3: `map_window3_V10_d5` (4, 5, 4); W = 4: `map_window4_V12_d8` (5, 5, 6, 5; b = 4) |

So statement 1 is about the minimum only: no bound for a single pair, no averaging, no greedy choice and no window of
fixed length can prove it. (In the third row only "every cheapest vertex" is refuted; "some cheapest vertex" is not.)
Three of the four held for all small V and failed at the next size.

## 5. A formula for a_j

Fix j and write x = (x_0, x_1, x_2, x_3) for coordinates in the basis (C_{j−1}, C_j, C_{j+1}, C_{j+2}). Let Γ″ be the
closed polygon through the vertices other than j, j+1, and follow −Γ″ (straight segments between consecutive −C_k).
Each passage of this path through the open positive orthant enters through a facet x_i = 0 and leaves through a facet
x_o = 0.

**Proposition F.** a_j = sign det(C_{j−1}, C_j, C_{j+1}, C_{j+2}) · Σ over passages of [(i mod 2) − (o mod 2)].

*Proof* (completed by the referee, §2.5). Γ = Γ″ + ∂Q_j, Q_j the 4-gon (j−1, j, j+1, j+2); as in Lemma A,
a_j = lk(−Γ″, ∂Q_j). The positive orthant is the tetrahedron T on the four points; its facets x_3 = 0 and x_1 = 0
together form a disc bounded by ∂Q_j, and so do x_0 = 0 and x_2 = 0; with the orientations induced from ∂Q_j the
difference of the two discs is ±∂T, the sign being that of the determinant. Counting intersections of −Γ″ with the
first disc gives +1 for leaving and −1 for entering through an odd facet; the second disc gives the same number since
every passage has one entry and one exit. No segment meets an edge of T, and the closing segment from −C_{j−1} to
−C_{j+2} never enters. ∎

Equivalently a_j is the winding number around the origin of the plane curve (min(x_1, x_3), min(x_0, x_2)) along −Γ″.
A single arc can pass through the tetrahedra of several j at once, and a_j alone is not bounded by b (section 4).
Also: a_j = c_j + (cost of vertex j+1 in the polygon without j), hence a_j ≤ V − 4 by Lemma A; and
Σ_j a_j = 6·deg − lk(−Γ, Γ₃), Σ_j c_j = 4·deg − lk(−Γ, Γ₂), where Γ_g is the closed chain of chords j → j+g.
`flux.py` checks Proposition F in floating point on 1,016 maps; the referee checked it exactly on 438.

## 6. The same statement for an open path

Let π = (p_1, …, p_n) be points of R⁴ and u ∈ R⁴, with all 4×4 minors of (p_1, …, p_n, u) nonzero. Put

    ℓ(π) = Σ over pairs of disjoint edges (p_i, p_{i+1}), (p_k, p_{k+1}), i < k, of
           sign det(p_i, p_{i+1}, p_k, p_{k+1}) · [u is a positive combination of p_i, p_{i+1}, p_k, p_{k+1}].

**P(n):** if ℓ(π) ≥ 0, then for some j the path π′ obtained by deleting p_j and p_{j+1} has ℓ(π) − ℓ(π′) ≤ ⌊(n−2)/2⌋.

Statement 2 of Theorem T for V is exactly P(V−1) (take u = −C_0 and π = (C_1, …, C_{V−1}); then ℓ(π) = M_4(0); referee
§2.6, 3,294 exact identities). So **P(n) holds for 6 ≤ n ≤ 12**, and P(n) for all n would give max ℓ ≤ D(n+1): an
open path and one vector, no polytope and no closed polygon. In the picture seen from u (project along u, keep the
u-coordinate as height) ℓ counts, with signs, the crossings of π with −π in which π passes underneath, and deleting
the first two points costs the signed number of antipodal arcs that pass above the two-arc path p_1 p_2 p_3.

## 7. The extremal maps

For C_i = (−1)^i (cos t, sin t, cos 3t, sin 3t), t = πi/V, V odd (the systems of [n4-bounds/](../n4-bounds/README.md)):
deg = D(V), every single vertex costs b, every neighbouring pair costs b, and every other pair costs 2b − 1.
This is a computation for V = 7, 9, …, 21 (the referee's, with certified signs), not a theorem. In `map_average_V11_d8`
every neighbouring pair costs at least b although the degree is 2 below the maximum: statement 1 is tight far from
the extremal maps.

## 8. Files

- `t2enc.py` — SAT encoder. `python3 t2enc.py V MODE SHIFT d1 d2 …` with bound b + SHIFT and
  MODE = `all` | `adj` | `one` | `single` | `winW` | `gapG` | `none`; prints sat/unsat per degree.
- `views.py` — one-view test: `python3 views.py V 0 [d …]`.
- `t2sum.py`, `t2greedy.py` — the averaged statement and the greedy rule of section 4.
- `exact.py` — exact degree, c_j and a_j of an integer map: `python3 exact.py data/map_X.json 1`.
- `flux.py`, `lib.py`, `models.py` — Proposition F in floating point (run it in a folder containing `data/maps_*.jsonl`);
  cost tables; sign pattern → real map by gradient descent.
- `data/` — the seven integer maps, `exact_maps.txt`, 116 realised maps with cost tables, the logs.
- `referee/` — the independent review: `REVIEW.md` (verdict table, 15 points of criticism, what was not done) and its
  programs and outputs (unchanged; the scripts refer to the referee's own folder by an absolute path). The claims as the
  referee received them: `referee/CLAIMS.md`.

Needs Python 3 with numpy and python-sat (`pip install python-sat`).

## 9. What is not claimed

- Nothing for V ≥ 14, and no proof for general V of Theorem T, of P(n), or of the pair costs in section 7.
- No machine-checked unsatisfiability certificates (section 3).
- Novelty: the referee's search (abstracts only) found no bound on lk(Γ, −Γ) for polygons in terms of the number of
  edges and no statement about removing two vertices; closest are Mikhalkin–Orevkov (maximally writhed real algebraic
  links) for smooth algebraic curves and J. Viro's self-linking number (see [n4-linking/](../n4-linking/README.md)).
