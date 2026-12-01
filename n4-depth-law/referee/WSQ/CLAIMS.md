# CLAIMS for cold review — Lemma W, Theorem S, statement (Q)   (packed 2026-11-30, ~05:45 PT)

Everything here was written and computed on 2026-11-30 in one session and has NOT been reviewed. The claimant's
programs are in `code/`, their outputs in `logs/`. Public background: github.com/laughingbear/topological-degree-n3k3
(folders `n4-neighbourly/`, `n4-linking/`, `n4-two-removal/`). Please re-derive what you can instead of trusting it.

## 0. Setting (self-contained)
V ≥ 7. A *map* on C(V,4) is a list C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero; indices mod V.
Facets: F_ij = {i, i+1, j, j+1} for disjoint cyclic edges {i,i+1}, {j,j+1}; there are F = V(V−3)/2 (boundary of the
cyclic polytope, Gale evenness).
Facet sign: s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}), rows in this cyclic order, the closing edge written (V−1, 0).
(This is the coherent orientation; published `n4-linking/` Lemma B.)
For generic u and a facet G write u in the basis C_G; k(u,G) = number of negative coordinates.
n_k = Σ_{G : k(u,G) = k} s_G.
Published facts used (please check them, at least numerically):
- (F1) n_k does not depend on the generic u; n_0 = n_4 =: deg, n_1 = n_3 =: X.
- (F2) For a vertex v put  w_v(u) = Σ_{G ∋ v} s_G · [the coordinates of u at the three vertices of G other than v
  are all positive]  (the v-coordinate may have any sign). w_v(u) does not depend on the generic u (it is the degree
  of the link map at v, a map on a 2-sphere into R⁴/R·C_v).
- (F3) Σ_v w_v = 4·n_0 + n_1 (count at one u: a facet with k = 0 is counted at its 4 vertices, a facet with k = 1 at
  the one vertex carrying the negative coordinate, other facets never).
Notation: b = ⌈(V−4)/2⌉ = ⌊(V−3)/2⌋;  D(V) = (V−1)(V−3)/8 for odd V.
M_4(v) = Σ_{G ∌ v} s_G·[−C_v in the open cone of G],  M_0(v) = Σ_{G ∌ v} s_G·[+C_v in the open cone of G].
Published: M_4(v) = deg and M_0(v) = deg − w_v for every v.

## W. Lemma W (claimed proved)
**For every map on C(V,4) and every vertex v: |w_v| ≤ b.**
Proof (v = 0 by symmetry). The facets through 0 are
  A_j = {0, 1, j, j+1}, j = 2..V−2   and   B_j = {V−1, 0, j, j+1}, j = 1..V−3     (2V − 6 facets).
All A_j and B_1 = {V−1, 0, 1, 2} contain vertex 1. Evaluate w_0 at u = −C_1 + ε·g, g generic, ε small: in the basis
of any facet containing 1 the coordinate of u at C_1 is −1 + O(ε) < 0, so none of these facets is counted.
Left: B_2, …, B_{V−3}, a chain of V − 4 facets; B_j and B_{j+1} share the triangle {V−1, 0, j+1}.
If B_j and B_{j+1} are both counted, then
  u = a·C_{V−1} + t·C_0 + c·C_j + d·C_{j+1} = a′·C_{V−1} + t′·C_0 + c′·C_{j+1} + d′·C_{j+2},  a, c, d, a′, c′, d′ > 0,
so det(C_{V−1}, C_0, C_{j+1}, u) = c·det(C_{V−1}, C_0, C_{j+1}, C_j) = d′·det(C_{V−1}, C_0, C_{j+1}, C_{j+2}).
Hence det(C_{V−1}, C_0, C_j, C_{j+1}) and det(C_{V−1}, C_0, C_{j+1}, C_{j+2}) have opposite signs: s_{B_j} = −s_{B_{j+1}}.
So among the counted facets of the chain no two neighbours have the same sign, and the sum of their signs is at most
the largest number of pairwise non-adjacent positions among V − 4, i.e. ⌈(V−4)/2⌉ = b; the same from below. ∎
**Corollary W1.** 4·deg + X ≤ V·b ≤ F for every map on C(V,4) (from F3).
(On other neighbourly 3-spheres "4·deg + X ≤ F" is false: 10-vertex sphere no. 73, own earlier result.)

## S. Theorem S (claimed proved)
Call a map *same-sign* if all s_G are equal; assume all +1 (otherwise reflect R⁴).
**S1.** For a same-sign map and every vertex v: X ≥ V − 3 − w_v.
Proof. Take u_± = C_v ± ε·g. For G ∋ v the v-coordinate of u_± is positive and the other three are ±ε times the
coordinates of g mod C_v, so k(u_±, G) = number of negatives among those three =: κ_±(G), κ_− = 3 − κ_+.
All signs are +1, so n_1 ≥ #{G ∋ v : κ_+ = 1} and n_1 ≥ #{G ∋ v : κ_− = 1} = #{G ∋ v : κ_+ = 2}. Also
#{κ_+ = 0} = w_v(g) and #{κ_+ = 3} = w_v(−g), both = w_v by (F2). Adding:
2·n_1 ≥ (2V − 6) − 2·w_v. ∎
**S2 (Theorem S).** For a same-sign map on C(V,4):  4·deg ≤ (V+1)·b − (V−3).
Proof. 4·deg = Σ_v w_v − X ≤ Σ_v w_v + min_v w_v − (V−3) ≤ (V+1)·b − (V−3)   (F3, S1, Lemma W). ∎
**S3.** For odd V this reads deg ≤ (V−1)(V−3)/8 = D(V), attained by the published cyclic maps
C_i = (−1)^i (cos t, sin t, cos 3t, sin 3t), t = πi/V (same-sign, published Theorem C). For even V it reads
deg ≤ ⌊(V² − 5V + 2)/8⌋ (= 3, 6, 10, 16, 22 at V = 8, 10, 12, 14, 16; the known maxima there are 3, 6, 10, 15, 21).
**S4 (numerical support, floating point).** `code/ss.py` → `logs/same_sign.txt`: 186 same-sign maps (points on torus
curves (cos pt, sin pt, cos qt, sin qt), t = 2πi/V, V = 7..19, with perturbations): Lemma W, S1, S2 and F3 hold in
every case; equality in S2 only on the cyclic-type maps.
**S5 (claim of novelty — please test).** We know no source for Lemma W or Theorem S.

## P. Profiles of ten stored maps (exact integer arithmetic)
`code/prof.py code/maps.json` → `logs/profiles.txt`. For each map: p, q (numbers of positive / negative facets),
(n_0, …, n_4) at two different integer u (asserted equal), all w_v. Claims: in all ten, n_0 = n_4, n_1 = n_3,
Σ_v w_v = 4·n_0 + n_1, |w_v| ≤ b; the high-degree non-cyclic maps (V = 11 degree 8; V = 12 degree 9, 10; V = 14
degree 15) have 13–20 negative facets and X ∈ {1, 2}.

## Q. Statement (Q) — a computer result, NOT a theorem for all V
**(Q_V): for every uniform rank-4 chirotope on V elements (3-term Grassmann–Plücker relations on all 6-subsets),
M_4(0) + M_0(0) ≤ ⌊(V−3)²/4⌋**, where M_4, M_0 are computed from the chirotope: coordinate t of C_0 in the basis G is
χ(G with g_t replaced by 0)·χ(G), s_G = χ(G as cyclic tuple).
- **Q1.** `code/q.py V sum K` (CaDiCaL 1.5.3 via python-sat, totalizer): "sum ≥ ⌊(V−3)²/4⌋ + 1" is UNSAT and
  "sum ≥ ⌊(V−3)²/4⌋" is SAT for V = 7, …, 14. Logs: `logs/controls_V7-10.txt`, `logs/Q_sum_V11-14.txt`
  (V = 12: 21 UNSAT 63 s; V = 13: 26 UNSAT 233 s; V = 14: 31 UNSAT 874 s). One encoder, one solver, no proof files.
- **Q2 (controls).** Same program: max M_4 = 3, 3, 6, 6 at V = 7..10 (known maxima); max (M_4 − M_0) = 2, 2, 3, 3
  (= b, agreeing with Lemma W in the relaxation).
- **Q3 (consequence, arithmetic).** For a real map, 2·deg = (M_4 + M_0) + w_v. So (Q_V) and Lemma W give
  2·deg ≤ ⌊(V−3)²/4⌋ + b: for odd V exactly deg ≤ D(V); for even V deg ≤ V(V−4)/8. Also "(Q_V) with +1 on the right"
  still gives deg ≤ D(V) at odd V (integrality). Hence Q1 re-proves max = 15 on C(13,4) and gives ≤ 17 on C(14,4)
  (known: 15).
- **Q4.** The unsigned analogue is false: `code/n3.py` (uniform rank-3 chirotopes on V − 1 points = the contraction
  at vertex 0): the number of cells {i,i+1,j,j+1} (1 ≤ i, i+2 ≤ j ≤ V−2) with ±C_0 in the cone can be 5, 8, 13, 18
  for V = 7, 8, 9, 10 (bound of (Q): 4, 6, 9, 12). `logs/rank3_unsigned.txt`.
- **Q5 (open, we ask your opinion).** Is (Q_V) true for all V? It is tight at odd V. Not tested at V ≥ 15.

## What we ask of the referee
1. Lemma W and Theorem S: read the proofs line by line; check (F1)–(F3) and the facet list at a vertex independently;
   try to break S2 with your own search for same-sign maps (any V ≤ 16), and Lemma W with any maps.
2. Recompute section P with your own program.
3. (Q): your own encoder, at least V ≤ 12, V = 13, 14 if time allows; a second solver; say whether SAT models at the
   bound are plausible (e.g. the alternating chirotope attains it at odd V).
4. If capacity allows: (Q_15), i.e. "sum ≥ 37" at V = 15 — or tell us how long you expect it to take and the best
   encoding (e.g. only GP relations through vertex 0; one facet term as two 5-literal conjunctions).
5. Prior art for Lemma W, Theorem S, (Q) (oriented matroids, weaving patterns, linking of polygons, multi-fans).
6. Anything you see toward a proof of (Q), or a reason it should fail at larger V.
7. List every overstatement, missing hypothesis (e.g. the least V for which each step is valid) and unclear sentence.
