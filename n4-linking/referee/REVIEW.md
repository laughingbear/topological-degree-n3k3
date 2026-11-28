# Referee report on "The degree on a cyclic polytope is half a linking number" (CLAIMS.md, 2026-11-28)

Referee: Claude. Material received: `review-linking-2026-11-28.zip` only. All referee code and raw output is in `referee/`
(see `referee/README.md`); nothing in it imports `ours/`. `ours/` was read and run only after my own results existed.

## 0. Summary

- **Theorem L is correct as stated, with the plus sign.** With section 2 exactly as written, `deg = +½·lk(Γ, −Γ)`.
  I found no counterexample in 205 exact tests (0 with the opposite sign, 0 with a wrong magnitude), and the proof is
  sound once three small gaps are filled (section 3 below).
- **The explanation of the sign discrepancy in the note is wrong.** Your numerical routine does not "use the other
  convention". Its stereographic chart is built from a random QR basis whose handedness is not controlled. With the
  default `seed=0` the chart happens to reverse orientation, so it returns −lk; with seeds 4, 5, 8, 9, 10 the same routine
  returns +6, +12, +20, +30 on the published systems. Its crossing rule itself is the standard one and agrees with section 2.
- **The topological core is not new.** Julia Viro (Drobotukhina), *Linking number in a projective space as the degree of a
  map*, arXiv:math/0405364 (Uppsala preprint 1998), §6 Theorem 2: for a zero-homologous knot k in RP³ the degree of the
  secant map is twice the self-linking coefficient, the latter being defined as the linking number of the two lifts of k
  to S³, i.e. lk(Γ, −Γ). Her proof of the companion Theorem 1 is the same cone argument as your section 4. What I did not
  find anywhere is the application: that the boundary of C(V,4) *is* the secant complex of the V-gon, so that the degree
  of a vertex map (Bihan's topological degree) is ½·lk(Γ, −Γ).
- Smaller points: Lemma C is used outside its hypothesis; Remark (iii) is vacuous (Γ can never cross itself); `V ≥ 6` and
  "all minors nonzero" are stronger than needed; one sentence of the Corollary is ambiguous by a factor 2; the exact check
  `lkexact.py` does not test the linking statement at all.

## 1. Verdict table

| Item | Verdict | Basis | Independent of your code/proof? |
|---|---|---|---|
| Theorem L (disjointness, `deg = ½ lk`, sign +) | **CONFIRMED** | Proof re-derived line by line (§3); 180 random/structured maps V = 5..14, 5 published systems, 20 extra V = 5 maps: exact lk by section 2 with fan chains from two polygon vertices, a cone from a random apex, and a chain spanning −Γ, all equal to 2·deg; Gauss integral agrees | Yes |
| "lk(Γ, −Γ) is even" | CONFIRMED | Follows from the proof; also true for every closed curve disjoint from its antipode (§5, W7) | Yes |
| Lemma A | **CONFIRMED** | Proof correct; exact test of all V² arc pairs in every case, 0 violations | Yes |
| Lemma B | **CONFIRMED** (proof has a small gap, G2) | Adjacency list complete (hand argument + census V = 5..16); `s_G = sign D_ij` on every facet of every test map; orientation built from the README rule with every adjacency checked | Yes |
| Lemma C | **CONFIRMED** as stated; **misapplied** in §4 (G1) | Algebra checked; my code evaluates ι literally as `sign det(z, w1−w0, w2−w0, y1−y0)` and never uses Lemma C | Yes |
| Corollary, first sentence | **CONFIRMED**, given Theorem L (needs one remark, W5) | Follows; sign symmetry via a reflection of R⁴ | Yes |
| Corollary, "that maximum is (V−1)(V−3)/4 for V = 9, 11, 13" | **NOT CHECKED** (and ambiguous, E3) | Depends on `n4-neighbourly/`, not supplied. I only confirm that the published systems *attain* lk = (V−1)(V−3)/4, deg = (V−1)(V−3)/8 | — |
| Facets of C(V,4) = pairs of disjoint cycle edges, V(V−3)/2 of them | **CONFIRMED** | Exact hulls of moment-curve points, V = 5..16, three parameter sets each; Gale 1963 Thm 3 | Yes |
| Your check `lkexact.py` ("(a) holds", 44 maps, 0 failures) | **CONFIRMED** (reproduced), but weak (W8) | Ran unchanged: `maps: 44 failures of (b): 0`; degrees only in {−1, 0, 1}; tests only a counting identity | Run of your code |
| Your check `lkcheck.py`, magnitudes 6, 12, 20, 30 | **CONFIRMED** | Your function `lk_numeric` rerun; my exact and Gauss values | Both |
| Your check `lkcheck.py`, sign and its explanation | **REFUTED** | §2 | Yes |
| Your check `lkcheck.py`, random maps on C(7,4), C(9,4), C(11,4) "0, +2, −2" | **NOT CHECKED** | The shipped script contains no such run; magnitudes are consistent with the theorem | — |
| Section 6, "trivially ≤ V(V−3)/2" | CONFIRMED (strict), reason given is not a proof (W6) | One-line argument in §5 | Yes |

## 2. The sign question

**Answer: `deg = +½·lk(Γ, −Γ)` with the conventions of section 2 exactly as written and o = +1 on {0,1,2,3}.**

How the sign was fixed, without relying on your proof or on agreement between my own two methods:

1. *Exact, literal section 2.* `referee/lib.py: triangle_arc` solves `α₀w₀+α₁w₁+α₂w₂ = β₀y₀+β₁y₁` in rationals and returns
   `sign det(z, w1−w0, w2−w0, y1−y0)`. The chain is a fan from a polygon vertex, `Σ = Σ_i Δ(C_k, C_i, C_{i+1})` — no
   auxiliary u at all, and automatically transversal for a vertex map. `∂Σ = Γ` is checked formally with the boundary
   formula of section 2.
2. *Hand calibration* (`00_conventions.py`). For the Hopf link A: e₁→e₂→−e₁→−e₂, B: e₃→e₄→−e₃→−e₄, section 2 gives
   lk(A,B) = +1 by hand: Σ = {x₄ = 0, x₃ ≥ 0}, oriented so that ∂Σ = A, has tangent basis (e₁,e₂) at e₃, and B passes
   there with velocity e₄; det(e₃,e₁,e₂,e₄) = +1. The exact code returns +1.
3. *Numerical route tied to section 2 by proof, not by fitting.* (i) Exact check at 200 rational points that
   φ(x) = (x₁,x₂,x₃)/(1−x₄) maps bases with det(z,t₁,t₂,t₃) > 0 to right-handed bases; a general pole is used with a frame
   satisfying det(f₁,f₂,f₃,p) = +1. (ii) The Gauss routine returns +1 on a link in R³ whose Σ·B is +1 by inspection, and
   +1 on the Hopf link above.

Results: published systems (natural order, o = +1 on {0,1,2,3}): deg = 3, 6, 10, 15 and lk = +6, +12, +20, +30 by every
exact chain and by the Gauss integral. Random and structured maps: relation "+" in 109 cases, "0 = 0" in 71, "−" never.
Maps composed with a matrix of negative determinant flip both sides together.

**Why your routine returns the opposite sign** (`04_compare_ours.py`, running your `lk_numeric` unchanged):

| seed | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| det(B₁,B₂,B₃,N) of your chart | −1 | −1 | −1 | −1 | +1 | +1 | −1 | −1 | +1 | +1 | +1 | −1 |
| your value, N = 7 (deg 3) | −6 | −6 | −6 | −6 | +6 | +6 | −6 | −6 | +6 | +6 | +6 | −6 |

and likewise ±12, ±20, ±30. In all 48 runs, value = det(B₁,B₂,B₃,N) · 2·deg. The crossing rule in lines 17–20,
`sign((r×s)_z)·(+1 if Γ is above)`, equals sign[(r_Γ − r_{−Γ})·(t_Γ × t_{−Γ})], which is the standard rule and the one
consistent with section 2. The minus sign comes solely from `B = Q[:,1:]` of a QR factorisation, whose handedness
relative to N is arbitrary. So the sentences "our numerical routine … uses one of those and returns −lk" (section 2)
and "this routine's sign convention is opposite to section 2" (section 5) should be deleted; the fix is one line
(`if det([B|N]) < 0: B[:,0] *= −1`).

## 3. Line-by-line check of the proof

**Section 1 (statement).** Gale description and count: correct (§4). `−Γ` with induced orientation = edges
[−C_j, −C_{j+1}]: this is what the proof uses. The normalisation "o = +1 on {0,1,2,3}" agrees with the README rule
"first facet". Both sides are invariant under rotating or reversing the cyclic labelling (I checked the two orders
for each published system, and four of the 24 orders for V = 5).

**Section 2 (conventions).** Consistent and standard: S³ gets the boundary orientation of the ball; ι > 0 means
(orientation of Σ, direction of B) is a positive basis. Points to state explicitly:
- the triangles in §4 are given by non-unit vectors (−u, C_i, C_{i+1}); ι as written is nevertheless well defined,
  because at an intersection point it equals sign det(w₀,w₁,w₂,y₁) (Lemma C), which is invariant under positive
  rescaling of each vector. The differences w₁−w₀ etc. are not tangent to S³, but only their classes modulo z matter.
- "independent of Σ because H₂(S³) = 0": correct.

**Lemma A.** Correct. Uses only independence of ≤ 4 distinct C's.

**Lemma B.** Correct. Details I verified or filled:
- *"Same slot, opposite sign" is the README rule.* Let T be a positive tuple of G with the vertex not in G′ in slot s,
  and T′ the tuple with the new vertex in slot s. The orientation induced on the common triangle by T is
  (−1)^s·[T without slot s]; by T′ it is sign(T′)·(−1)^s·[same]. Coherence = opposite induced orientations ⇔ sign(T′) = −1.
  For sorted tuples this is (−1)^a o_G = −(−1)^b o_G′, i.e. the README rule. ✔
- *Completeness of the adjacency list.* Each facet F_ij has four triangles. Removing j: the neighbour is F_{i,j+1} if
  j+2 ≠ i (case 1), and if j+2 = i then F is {j,…,j+3} and the neighbour is {j+1,…,j+4} (case 2). Removing j+1: the
  neighbour is F_{i,j−1} if j−1 ≠ i+1 (case 1 read from the other facet), otherwise case 2 read from the other facet.
  Removing i or i+1: the same with i and j exchanged. The census in `out/01_gale_hull.txt` (every facet, every slot,
  V = 5..16) shows exactly the patterns "new = old ± 2" and "new = old ± 4", nothing else. ✔
- **Gap G2 (filled).** "and the ones obtained by exchanging the roles of i and j, or reversing the direction of the
  cycle" needs the remark that the *declared orientation* is invariant under these operations: (j,j+1,i,i+1) and
  (i+1,i,j+1,j) both differ from (i,i+1,j,j+1) by an even permutation. Also the representation of a facet as F_ij must be
  unique for the declaration to make sense; it is for V ≥ 5 (for V = 4, {0,1,2,3} = e₀∪e₂ = e₁∪e₃).
- Case (1): (i,i+1,j+2,j+1) is one transposition from the positive tuple of F_{i,j+1}. ✔ Case (2): (c+4,c+1,c+2,c+3) is a
  4-cycle (odd) from (c+1,c+2,c+3,c+4). ✔ Final step s_G = sign D_ij ✔; D_ij = D_ji ✔.
- Independent check: orientation propagated by the README rule over *all* adjacencies (not a spanning tree) equals
  the sign of the sorting permutation for every facet, V = 5..16, and s_G = sign D_ij on every facet of all 205 maps.

**Lemma C.** Correct: det M = α₀+α₁+α₂ ✔; β₀det(w,y₀)+β₁det(w,y₁) = 0 ⇒ det(w,y₁−y₀) = (1+β₁/β₀)·det(w,y₁) ✔.
Uniqueness: the five vectors span R⁴, so the relation is unique up to scale.

**Section 4 (proof of Theorem L).**
- ∂Σ = Γ: ∂Δ(−u,C_i,C_{i+1}) = [C_i,C_{i+1}] − [−u,C_{i+1}] + [−u,C_i]; the last two telescope around the cycle. ✔
  (Needs −u, C_i, C_{i+1} independent; follows from genericity. Σ is a singular chain; that is harmless.)
- **Gap G1 (filled).** "By Lemma C, Δ(−u,C_i,C_{i+1}) meets b_j iff …" Lemma C (a) needs w₀,w₁,w₂,y_l independent, which is
  false when e_j shares a vertex with e_i (then −C_j or −C_{j+1} is ± one of the w's), and (b) only describes
  interior–interior intersections. Correct argument: any common point of the closed triangle and the closed arc gives
  α₀(−u)+α₁C_i+α₂C_{i+1} = −β₀C_j−β₁C_{j+1} with all coefficients ≥ 0, α ≠ 0, β ≠ 0. If α₀ = 0 this is a point of Γ ∩ (−Γ),
  excluded by Lemma A. So α₀ > 0 and u is a non-negative combination of C_i,C_{i+1},C_j,C_{j+1}. If a coefficient vanishes
  or two indices coincide, u lies in the span of ≤ 3 of the C's, excluded. Hence the four indices are distinct, all
  coefficients are positive, the point is interior to both, and only now does Lemma C apply. Remark (i) gestures at
  this but does not mention the α₀ = 0 case or the failure of the hypothesis.
- Genericity: "−u not in the span of any two" is implied by "u not in the span of any three"; one condition suffices.
- Sign: det(−u,C_i,C_{i+1},−C_{j+1}) = det(u,C_i,C_{i+1},C_{j+1}) = (β₀/α₀)·det(C_j,C_i,C_{i+1},C_{j+1}) = (β₀/α₀)·D_ij ✔.
- "Each covering facet gives exactly two intersection points with the same sign": correct. The two points are
  (triangle i, edge b_j) and (triangle j, edge b_i); both have sign D_ij = D_ji. Measured: the number of intersection
  points of the cone from −u equals 2·#(covering facets) in all 205 cases. (For other chains the number of points
  differs — 77 of 180 cases for the fan — but the signed sum does not.)
- Final line and Remark (ii) ✔.
- **Remark (iii) is vacuous** (E2): a_i ∩ a_j ≠ ∅ for disjoint edges would give a non-trivial relation among four
  distinct C's. Under the hypotheses Γ is always a simple closed polygon (0 self-crossings in all tests).

## 4. The combinatorial input (rule 2)

- *Computation* (`01_gale_hull.py`, exact integers/rationals): for V = 5..16 and three choices of parameters
  (0..V−1; random integers; random rationals) the facets of conv of the moment-curve points, found from the definition
  (a 4-set is a facet iff all other points are strictly on one side), are exactly the unions of two disjoint edges of
  the V-cycle; the polytope is simplicial, all points are vertices, and the count is V(V−3)/2 (5, 9, 14, 20, 27, 35,
  44, 54, 65, 77, 90, 104).
- *Source.* D. Gale, "Neighborly and cyclic polytopes", Proc. Sympos. Pure Math. 7 (1963) 225–232, Theorem 3 (a
  2m-set R of vertices spans a facet iff any two vertices not in R have an even number of points of R between them)
  and Theorem 4 (the count). I read a scan-extraction at
  https://paisajes.matcuer.unam.mx/IMG/pdf/1963-gale-neighborly-cyclic-polytopes.pdf: Theorem 3 was legible, the formula
  of Theorem 4 was not. The count f₃(C(n,4)) = n(n−3)/2 and the evenness condition are stated in arXiv:alg-geom/9609001
  (§4) and arXiv:2407.19693 (Thm 2.1); the cyclic "disjoint consecutive pairs" form for even dimension in
  arXiv:0908.3407 and arXiv:1703.04541 §6.1.2. Of those four I saw search excerpts only. I did not have access to
  Ziegler's *Lectures on Polytopes* (Thm 0.7).
- From evenness to the note's form (d = 4): interior blocks of R are even, and the two end blocks have even total,
  so cyclically R is a union of two disjoint edges {i,i+1}; conversely such sets satisfy evenness.
- V = 6 caveat: C(6,4) has 6 distinct cyclic orders up to the dihedral group (computed, `07_side_claims.py`), so
  "the" cyclic order is a choice there. The theorem holds for each.

## 5. Errors, gaps and weaknesses

**Errors**
- **E1.** Sign attribution (§2 above). The claim that the numerical routine differs "by convention" is false; its
  sign is an uncontrolled property of a random basis. Had the "two different projections" of section 5 been two
  seeds such as 0 and 4, the two runs would have disagreed in sign.
- **E2.** Remark (iii) "Γ may cross itself" — impossible under the hypotheses; delete or replace by "Γ is
  automatically embedded".
- **E3.** Corollary, last sentence: "that maximum is (V−1)(V−3)/4" reads grammatically as the maximal *degree*. It is
  the maximal linking number; the degree is (V−1)(V−3)/8 (published: 6, 10, 15 for V = 9, 11, 13).

**Gaps in the proof (all fillable, filled in §3)**
- **G1.** Lemma C applied to pairs (i,j) where its hypothesis fails, and boundary intersections not excluded by an
  argument (the α₀ = 0 case needs Lemma A).
- **G2.** Lemma B: invariance of the declared orientation under i↔j and reversal; uniqueness of the pair {i,j}.
- **G3.** Section 2/4: ι is applied to triangles with non-normalised vertices; scale invariance should be said.

**Weaknesses and remarks**
- **W1. Hypotheses (rule 4).** `V ≥ 6` is not needed: the statement and proof hold for V = 5 (boundary of the simplex);
  checked on the N = 5 system and 20 random maps (deg ∈ {−1, 0, 1}, lk = 2·deg). V = 4 is excluded (no complex).
- **W2.** "All 4×4 minors nonzero" is more than the proof uses. Only the facet minors D_ij ≠ 0 are needed (they give
  Lemma A, the definition of s_G, and the independence of consecutive triples). Checked: 12 maps with a non-facet
  minor forced to zero still satisfy lk = 2·deg (`06_extras.py` (b)). Genericity is needed only for u, never for C
  beyond this.
- **W3.** Redundant genericity condition on u (see §3).
- **W4.** "deg" in the theorem is the degree of the piecewise-linear map of the README. That this equals the Brouwer
  degree of the polynomial system is repository context I could not check from the archive. It is consistent with
  Theorem A of Bihan, arXiv:2610.29808: for A on the moment curve in increasing order, ε_Γ = +1 on {0,1,2,3}
  (Vandermonde) and (−1)ⁿ = +1, which is your normalisation. I did not solve any polynomial system.
- **W5.** Corollary: "maximal degree" vs "maximal linking number" needs the remark that a reflection of R⁴ changes
  the sign of both, so max = max of absolute values. The polygons in the Corollary are automatically simple.
- **W6.** Section 6, "trivially ≤ V(V−3)/2 (one per pair of disjoint edges)": true, but the parenthesis is not an
  argument (the proof's formula gives two points per covering facet, i.e. only |lk| ≤ V(V−3)). A proof:
  deg = ½(n₀(u)+n₀(−u)) and no simplicial cone contains both u and −u, so |deg| ≤ ½·#facets, with strict inequality
  since u can be chosen outside ± a given cone. This is Theorem 2 of Bihan, arXiv:2611.34336, with M(4,N) = N(N−3)/2.
- **W7.** "lk(Γ, −Γ) is even" is not special to polygons: in a generic homotopy of Γ, a crossing of Γ(s) through
  −Γ(t) occurs simultaneously with one of Γ(t) through −Γ(s), and the antipodal map preserves orientation, so lk
  changes by ±2; a small circle has lk = 0. The natural invariant is therefore ½·lk, which is your deg.
- **W8.** `lkexact.py` checks (a) Lemma B's sign and (b) that the sum over ordered pairs equals 2·n₀. (b) is
  double counting plus Lemma B; it contains no geometry and cannot detect an error in section 2, in Lemma C or
  in the sign. Its random maps only reach degrees −1, 0, 1. So before this review the linking statement rested on
  `lkcheck.py` alone, i.e. on four data points with an unexplained sign.
- **W9.** `lkcheck.py` has no error control (fixed 60 chords per arc, no test that the chords stay away from the other
  curve). It gave correct magnitudes on everything I tried.
- **W10.** `ours/` does not run as shipped: `lkcheck.py` needs `wsat.py` (via `exact.py`), `verify_exact.py` and
  absolute paths; `lkexact.py` runs but only after installing python-sat, which it does not use (imported by
  `oracle.py`). The random-map runs quoted in section 5 are not in the script.
- **W11.** README: "the labelling of the points is NOT the cyclic order" — for N = 7, 9, 11, 13 the natural labelling
  0..N−1 *is* a cyclic order (A is the moment curve at t = 0..N−1). "For N = 10 and 12 one point is interior" — the
  file also has such entries for N = 6, 8, 14. Your recovery heuristic (pairs in the maximal number of facets) is
  correct for V ≥ 7 and fails for V = 6.
- **W12.** The published systems are polygons on torus curves of type ((V−1)/2, (V−3)/2): the angles of (C¹,C²) and
  (C³,C⁴) advance by −(V−1)/2 and −(V−3)/2 steps of 2π/V per vertex (`07_side_claims.py`). The measured lk is the
  product pq = (V−1)(V−3)/4, which may be worth saying in the note.

## 6. Prior art

**Found.**
1. **Julia Viro (Drobotukhina), arXiv:math/0405364**, "Linking number in a projective space as the degree of a map"
   (read: full extracted text). §6: the self-linking coefficient sl(k) of a zero-homologous oriented knot k ⊂ RP³ is
   the linking number of the two components of its preimage in S³ — this is lk(Γ, −Γ) for k = p(Γ). Theorem 2:
   d(k) = 2·sl(k), where d(k) is the degree of (x, t, y) ↦ t on triples with x, y ∈ k and t on the appropriate
   segment of the line through x and y. Unwinding the definitions, that segment is the image of the short arc
   between the lifts, so the source is the secant complex of Γ over ordered pairs and the map to RP³ has twice the
   degree of the map to S³. Her statement therefore reads: (degree of the ordered secant map to S³) = lk(Γ, −Γ), which
   is Theorem L once ∂C(V,4) is recognised as the unordered secant complex. The proof of her Theorem 1 cones the
   curve from a regular value v and counts intersections = preimages, as in your section 4; she remarks that the
   construction extends to piecewise cycles; the proof of Theorem 2 is only said to be "similar". Sign conventions
   were not matched.
2. **O. Viro, arXiv:1901.07686** (read: full text). Cites the same invariant from Drobotukhina's 1990 paper (§7) as an
   obstruction to a projective knot being affine. Its wording "linking number modulo 2" and the value sl(5₉) = 3
   cannot both be literal, and an odd value is incompatible with W7 if sl = lk of the lifts; I could not resolve the
   normalisation without the 1990 paper.
3. **Bihan, arXiv:2610.29808** (read: pp. 1–4, 9–13, 16 of v2). Theorem A is the n₀(u) formula; Corollary 3.6 says that
   for n = 2 the degree is the winding number of the polygon C₁…C_N. Theorem L is the n = 4, cyclic-polytope analogue
   of that corollary. No linking number, knot or cyclic polytope statement in the pages I saw.
4. **Bihan, arXiv:2611.34336** (read: pp. 1–5, 7–8, 10, 16, 18 of v1). Theorem 2: |deg F| < ½·min(M(n,N), M(k,N)); states
   "We do not know the maximal topological degree when n, k ≥ 3". No linking number.

**Not found:** the identity deg = ½·lk(Γ, −Γ) for vertex maps on C(V,4); any bound on lk of a spherical V-gon with its
antipode (equivalently, the maximal self-linking of a V-stick zero-homologous knot in RP³).

**Searched:** web: Gale evenness / facets of C(n,4); "linking number of a curve on S³ with its antipodal image /
self-linking in RP³"; Drobotukhina self-linking; "cyclic polytope" + degree + "linking number" + polygon; Hattori–Masuda
multi-fans; Bihan 2611.34336. alphaXiv: one topical search (antipodal linking, projective self-linking, cyclic polytope,
multi-fan) — nothing relevant. Hattori–Masuda (arXiv:math/0106229): abstract and excerpts only; the degree/winding
number of a multi-fan is the general framework for n₀(u), and I saw nothing about linking numbers, but I did not read
the paper. Seen as excerpts only: Banchoff's notes on self-linking of curves on S³ (torus-knot value pq), O. Viro's
"Self-linking number of a real algebraic link". Nothing found under "secant varieties".

## 7. What I did not do

- Did not read Drobotukhina's 1990 paper, Ziegler's book, or Hattori–Masuda beyond the abstract; read the two Bihan
  papers only on the pages listed.
- Did not verify the maximality claim (V−1)(V−3)/4, nor anything from `n4-neighbourly/` or
  `topdeg-locality-2026-11-28.md` (not supplied), nor the R³ literature bound lk < mn/2 quoted in section 6.
- Did not compare deg with an actual count of positive roots of the polynomial systems.
- Did not test the N = 6, 8, 10, 12, 14 entries (not cyclic polytopes on N vertices) or V > 14 for the theorem
  (hull check goes to V = 16).
- The Gauss-integral certificate (distance between the inscribed polygons minus 4× the chord deviations) is a
  floating-point estimate, not interval arithmetic. Every value rounds to the exact integer; in the 180-map run and on the published
  systems the distance to it is at most 1.2·10⁻⁶. One run was not certified at ≤ 512 pieces per arc and was
  certified at 1024.
- Did not run `oracle.py` or `pattern.py` (SAT search; not part of the claims under review).
- Not out of time: everything in the instructions was attempted.
