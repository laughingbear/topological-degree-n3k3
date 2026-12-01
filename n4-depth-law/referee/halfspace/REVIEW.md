# Referee report — review-halfspace-2026-11-30 (claims A–F)

Referee's code and raw outputs: `referee-halfspace-2026-11-30.zip` (file names below refer to it).
All counts in this report come from runs in that zip. "Exact" means Python integer or `Fraction` arithmetic.

## Headline

1. **The Pair Lemma and the Triple Lemma ("Not claimed") are false for even V.** Explicit integer maps for
   V = 8, 10, 12, 14 are given in §5, verified by three independent exact/float implementations including the authors'
   own `fr.deg`. For odd V they survive: a SAT computation in the chirotope relaxation *proves* the Pair Lemma for
   V = 7, 9, 11, 13 and the Triple Lemma for V = 7, 9, 11.
2. Every pen-and-paper claim (A1, A2, B1, B2, C2, C3, D1, D2, E) is correct; corrections are cosmetic.
3. C1 is true. A complete proof with the sign conventions derived is in §3. The definition of "generic frame" must be
   strengthened.
4. All computer claims F1–F5 that I re-ran reproduce. C4 is supported by an independent search but its "maximum over
   frames" is not certified.

## 1. Summary table

| Claim | Verdict | One line |
|---|---|---|
| §0 setting, Lemma W, Lemma A | consistent, one mis-statement | Tests pass (801 vertices, 786 deletions). The link of an edge at cyclic distance 2 is a 3-gon, not a 4-gon. |
| A1 | CONFIRMED | Proof correct line by line. 3,496 exact tests, 2,518 of them with U containing a whole facet. Also holds on cross-polytope spheres, dimensions 2–6. |
| A2 | CONFIRMED WITH CORRECTION | Needs ℓ ≠ 0. Vectors on {ℓ = 0} need no special treatment (15,156 exact tests with three vectors on the plane). |
| B1 | CONFIRMED | Follows from A2 and Lemma W for V ≥ 5. |
| B2 | CONFIRMED | Every step and the arithmetic check. |
| C1 | CONFIRMED WITH CORRECTION (proof supplied) | Convention "low, ε = sign(θ′(s)φ′(t) − φ′(s)θ′(t))" is the derived one. Genericity hypothesis must be strengthened. 11,887 frames, 0 failures. |
| C2 | CONFIRMED | Corollary of C1 (same genericity). |
| C3 | CONFIRMED | Each edge subtends less than π. |
| C4 | NOT REFUTED, not certified | My search (2.4–4.8 million planes per map) finds the same maximal windings; `fr.W` is a heuristic lower bound, not a proof. |
| D1 | CONFIRMED | 1,900 exact tests against direct degrees. |
| D2 | CONFIRMED | Evenness is not a consequence of D1 alone; it needs n_0 = n_4 for C^σ. Checked over all 2^V patterns on 61 maps (V ≤ 12). |
| E | CONFIRMED | lk = +p in the standard orientation. The polygon bound is Bihan's Theorem D; no argument is given in the text. |
| F1 | REPRODUCED, statement incomplete | Equality also occurs on `V12_d9_5cheap` (pairs and triples) and `V11_d8` (pairs). S({1,8,10,11}) = 11 confirmed. |
| F2 | REPRODUCED | 18 violations, all at even V; none at odd V. |
| F3 | REPRODUCED | 166/220, 302/364, 274/364 confirmed; all sets at odd V. |
| F4 | REPRODUCED on 8 of 23 maps | Exact witnesses for every hyperplane; worst cases agree with the logs. In ties `uexact.py` tests one side only. |
| F5 | REPRODUCED for V ≤ 12, encoding correct | Independent encoding gives max = f_b(h) for V = 5..12, all h. V = 13–15 not re-run. Logs for V = 9–12 are mostly absent from the authors' zip. |
| Pair Lemma | **REFUTED for even V** (8, 10, 12, 14); proved for odd V ≤ 13 | S(pair) = 2b attained. |
| Triple Lemma | **REFUTED for even V** (8, 10, 12, 14); proved for odd V ≤ 11 | S(triple) = 3b − 2 attained. |
| (H) | no counterexample | Proved for V ≤ 12 by my SAT runs (V = 13 by the authors' logs); bound attained at h = 2 for V = 8, 9, 10, 12, 14. |

## 2. Pen-and-paper claims

### Section 0 and the assumed lemmas
- **Orientation.** With facets ordered (i, i+1, j, j+1) mod V (so the wrap-around facet uses (C_{V−1}, C_0, …)), n_0..n_4
  are independent of u, n_0 = n_4 and n_1 = n_3, on 76 maps (V = 5..14), exact. All 14,542 link degrees w_T were
  independent of u.
- **Link formula.** w_T = Σ_{G⊇T} s_G[P_G ⊆ T] is the degree of the link map with the induced orientation: if τ orders
  G∖T so that (T, τ) is a positive ordering of G, then det(C_T, C_τ) has sign s_G. For a triangle T the link is S⁰ and
  the formula is still independent of u.
- **Lemma W.** The description of the link of 0 is right (triangles {1,j,j+1}, j = 2..V−2, and {V−1,1,2} form the cone;
  the fan is {V−1,j,j+1}, j = 2..V−3). Two adjacent fan triangles that both cover a point are folded, hence of opposite
  sign; so |w| ≤ ⌈(V−4)/2⌉ = b for both parities. No violation in 801 vertices; tight on 27 maps.
- **Lemma A.** Not read (repository not consulted); 786 deletions tested, 0 violations, 135 tight.
- **Mis-statement.** "w_xy is the winding number of … a 4-gon if x, y are not adjacent". For cyclic distance 2 the
  edge lies in 3 facets and its link is a triangle (`out/edge_links.txt`). Nothing claimed depends on this.

### A1 — CONFIRMED
Each step checked:
- Substituting the link formula gives S(U) = Σ_G s_G Σ_{T: P_G ⊆ T ⊆ G∩U, T≠∅} (−1)^{|T|−1}. Legitimate: every subset of a
  facet is a face, and for T = G the formula returns s_G, consistent with w_G := s_G.
- The three cases of the inner sum are right: [A ≠ ∅] if P_G = ∅; (−1)^{|P_G|−1}[A = P_G] if ∅ ≠ P_G ⊆ A; 0 otherwise.
- In C^{(U)} the facet sign is s_G(−1)^{|G∩U|} and u is covered iff P_G(u) = G∩U. The same u is generic for both maps.
- The proof uses one u for all w_T, which is allowed because each w_T is independent of u.

Generality: the argument uses only that links of faces are closed oriented pseudomanifolds (so w_T is well defined).
Tested on boundaries of cross-polytopes in dimensions 2–6: 720 exact tests of A1 and A2, 0 failures
(`general_sphere.py`).

Tests on C(V,4) (`test_basic.py`, exact, every w_T from its own random u, deg(C^{(U)}) from another u):
978 sets U with no facet inside, 2,518 sets containing a facet (including U = all vertices); 0 failures.

Note: the comment in `incl.py` that "facets inside U have u-dependent term" is wrong; w_G = s_G is not u-dependent and
the skip was unnecessary.

### A2 — CONFIRMED WITH CORRECTION
Correction: ℓ must be nonzero (otherwise U = ∅ and no u with ℓ(u) > 0 exists). The proof is otherwise complete:
with ℓ(u) > 0, P_G = G∩U ≠ ∅ forces ℓ(u) < 0 because the U-part of the sum is strictly negative and the rest is ≤ 0;
a facet disjoint from U covering u would give ℓ(u) ≤ 0. Vectors with ℓ = 0 only ever contribute "≤ 0", so the remark
is right. Tests: 12,285 + 2,871 half-spaces with three vectors on the hyperplane, 4,544 + 4,560 generic ones (second
number: U contains a facet); 0 failures.

### B1 — CONFIRMED
h = 0 is A2 with U = ∅; h = 1 is A2 with U = {x} plus Lemma W, and f_b(1) = b. Lemma W's proof works from V = 5.

### B2 — CONFIRMED
Checked: x ∈ U lies strictly off the hyperplane, so the three spanning vectors survive; C∖x is a map on C(V−1,4) with
b′ = b − 1; the other side has V−3−h = 2b−h ≥ h > h−1 vectors, so the smaller side has h−1 ≤ b′; f_{b−1}(h−1) =
(h−1)(2b−h)/2; ⌈(V−4)/2⌉ = b for odd V; b + (h−1)(2b−h)/2 = h(2b+1−h)/2. The hypothesis used is (H)_{V−1} for all
h′ ≤ b′, i.e. all of (H)_{V−1}. The step only goes from even V−1 to odd V.

### C2, C3 — CONFIRMED
C2 follows from C1 because 2·deg is even (it inherits C1's genericity hypothesis). C3: the angle swept along an edge is
< π in absolute value, so |p| < V/2. Both held on all 11,887 frames.

### D1, D2 — CONFIRMED
D1: coordinates of u in the basis (σ_k C_k) are σ_k c_k and the determinant is multiplied by ∏σ_k, so the facet
contributes s_G ∏σ_k [σ|_G = e_G] = t_G[σ|_G = e_G]. D2: the monomial ∏_{k∈G}σ_k can only come from G itself, with
coefficient t_G ∏e_G/16 = s_G/16; Σ_G t_G = n_0 − n_1 + n_2 − n_3 + n_4 and n_2 = F₊ − F₋ − 2deg − 2X give
(F₊ − F₋ − 4X)/16. "deg(C^{−σ}) = deg(C^σ)" does not follow from D1 ("Hence"); it is n_0 = n_4 applied to C^σ.
Tests: D1 on 1,900 random σ; over all 2^V patterns on 61 maps: mean, 305 facet coefficients, vanishing of sampled
coefficients of sizes 1, 3, 5, 6.

### E — CONFIRMED
Γ_a(t) = −Γ_a(t′) forces t = t′ + π and then e^{ipt} = −e^{ipt} for even p, impossible. Both curves are parallel (p,1)
curves on the torus r = cot a, with no antipodal crossing, so by C1 lk = p·1 = +p. Speed is
√(p² cos²a + sin²a) → 1. Numerically, inscribed polygons (V = 31, 55, 79) have deg = p/2 for p = 2, 4, 6
(`out/claimE.txt`). The final remark "|lk| < V(V−3)/2" is 2|deg| < number of facets, which is Theorem D of Bihan,
arXiv:2610.29808; the text gives no argument for it.

## 3. Claim C1 — complete proof

**Conventions.** R⁴ = C² with coordinates (x₁,y₁,x₂,y₂), z_k = x_k + i y_k; S³ oriented as the boundary of the ball
(outward normal first). Linking numbers are intersection numbers lk(K, K′) = Σ·K′ with ∂Σ = K, a point counting +1 when
(TΣ, TK′) is a positive frame. Let A = {(e^{it}, 0)} = {z₂ = 0} and B = {(0, e^{it})} = {z₁ = 0}.

*Calibration.* The disc D = {(z₁, √(1−|z₁|²))}, oriented by (x₁,y₁), has ∂D = A and meets B once, at (0,1), where
B′ = ∂_{y₂}. The outward normal there is ∂_{x₂}, and (∂_{x₂}, ∂_{x₁}, ∂_{y₁}, ∂_{y₂}) is an even permutation of the
standard frame. So lk(A,B) = +1.

The assumed lemma is used in the form deg = +½·lk(Γ, −Γ) with this orientation (the tests below confirm the sign).

**Step 1 (frames).** For g ∈ GL⁺(4) join g to the identity by g_τ. The radial projections of g_τΓ̃ and −g_τΓ̃ stay
disjoint (x = −λy with λ > 0 is a linear condition), so lk is unchanged. Hence assume g = id.

**Step 2 (coordinates and orientation).** On S³∖(A∪B) use (φ, θ, ρ), ρ = log r ∈ R; this is a diffeomorphism onto
T² × R, and φ, θ, r are unchanged by radial projection, so they can be read on Γ̃. With z₁ = cos a·e^{iφ},
z₂ = sin a·e^{iθ} (r = cot a), at φ = θ = 0 the vectors n = (c,0,s,0), ∂_φ = (0,c,0,0), ∂_θ = (0,0,0,s),
∂_a = (−s,0,c,0) (c = cos a, s = sin a) have det(n, ∂_φ, ∂_θ, ∂_a) = −cs < 0. Since r decreases in a,
**(∂_φ, ∂_θ, ∂_ρ) is a positive frame.**

**Step 3 (windings are linking numbers).** H₁(S³∖B) ≅ Z, generated by A, and lk(·,B) and "winding of φ" are both
homomorphisms taking A to 1. So p = lk(Γ, B); likewise q = lk(Γ, A). The curve −Γ (orientation carried by the
antipodal map) has the same p and q.

**Step 4 (genericity).** Assume (G): the antipodal crossings are finitely many, lie in the interiors of edges, and
have θ′(s)φ′(t) − φ′(s)θ′(t) ≠ 0. Then: (i) r(s) ≠ r(t) at a crossing, since r(s) = r(t) would put Γ(s) = −Γ(t);
(ii) two points of one edge are never antipodal, since z₁ along an edge stays in an open half-plane.

**Step 5 (the homotopy).** Γ^τ := Γ shifted by ρ ↦ ρ + τ, τ ≥ 0; Γ′ := −Γ fixed. Γ^τ(s) = −Γ(t) iff φ(s) ≡ φ(t)+π,
θ(s) ≡ θ(t)+π and ρ(s) + τ = ρ(t). So Γ^τ meets Γ′ exactly at the **low** antipodal crossings (r(s) < r(t)), each at the
single time τ = ρ(t) − ρ(s) > 0.

**Step 6 (the limit).** For τ large, Γ^τ lies in the solid torus N = {ρ > max_{Γ′} ρ} ∪ A, disjoint from Γ′. H₁(N) ≅ Z
is generated by A and detected by the winding of φ, so Γ^τ ~ p·A in N and lk(Γ^τ, Γ′) = p·lk(A, Γ′) = p·q.

**Step 7 (one crossing).** Let M be the track (τ, s) ↦ Γ^τ(s) across one crossing time. A rectangle oriented by (s, τ)
has boundary (bottom) − (top), so if ∂Σ = Γ^{before} then Σ + M_{(τ,s)} bounds Γ^{after}. Hence
lk(Γ^{after}, Γ′) − lk(Γ^{before}, Γ′) = M_{(τ,s)}·Γ′ = sign det(∂_ρ, V₁, V₂) in the positive frame of Step 2,
where V₁ = (φ′(s), θ′(s), ·) and V₂ = (φ′(t), θ′(t), ·). This determinant is φ′(s)θ′(t) − θ′(s)φ′(t), so the jump is
**−ε(s,t)**.

**Step 8.** p·q = lk(Γ, −Γ) − Σ_{low} ε(s,t) = 2·deg − J. ∎

**What had to be corrected.** "Generic frame" as defined (neither planar polygon through 0) is not sufficient. A frame
on the boundary between two values of J satisfies that definition and has a crossing at a vertex (ε undefined) or a
tangential one (ε = 0). Add condition (G).

**Do the data discriminate the convention?** Since ε(t,s) = −ε(s,t), "high instead of low" and "opposite sign" are the
same alternative, 2·deg = p·q − J. In my test (`c1.py`: integer maps and frames, exact winding numbers, 60-digit
roots) the claimed identity held on 11,887/11,887 frames over 81 maps; the alternative held only on the 5,064 frames
with J = 0 and failed on all 6,823 with J ≠ 0. 1,617 frames had no crossing at all.

## 4. Computer claims

**C4.** `fr.W` enumerates common transversals of 4 edge lines and tries 36 random perturbations of each. I agree that
every chamber of plane-space has such a transversal in its closure (walk along the walls until four contacts; a line
leaving an edge through its endpoint meets the adjacent edge line). But 36 random probes do not guarantee that all
16 or more adjacent chambers are hit, so the output is a lower bound on the maximum. My search (`c4.py`): 2 million
uniform planes, my own transversal enumeration with 1,440 probes each at six scales, and plateau walks. Largest
|winding| found: 2, 2, 2, 3, 3, 3 for V = 9..14, against exact degrees 3, 3, 3, 6, 7, 6. So max p·q ≤ 4, 4, 4, 9, 9, 9
< 2·deg in every case, and I found no frame contradicting C4.

**F1–F3** (`f123.py`, exact). All numbers reproduce. Additions: (i) pair equality 2b−1 also on `V11_d8` and
`V12_d9_5cheap`, triple equality 3b−3 also on `V12_d9_5cheap`; (ii) the F2 violations split 3 + 3 + 4 + 4 + 4 over
`V12_d9_5cheap`, `V12_d8_w4`, `V14_d15_86`, `V14_d15_84`, `V12_d10_57`; the even cyclic maps have 10, 14, 18, 22
violations at V = 8, 10, 12, 14.

**F4** (`f4.py`). For cyc9, V10_d4_6cuts, rnd10_0, ucov10_1, V11_d8, cyc11, V12_d10_57, rnd12_1 I searched each
hyperplane independently and re-evaluated the best direction exactly at u = K·(αC_x + βC_y + γC_z) + C_p for
K = 10⁹ and 10¹⁵. Every (hyperplane, side) pair has a witness with coverage ≤ f_b(h), and the worst case per h equals
the logged one on all 8 maps.
- *Completeness of the cell enumeration.* Every cell is a convex spherical polygon with at least 3 sides (a great
  circle not through a pair of poles cuts every lune), so it has an angle > 60° at some vertex and one of the 12
  probe directions falls in it. Cells smaller than about 10⁻⁵ can be missed. For the claims made this does not
  matter: the minimum is bounded below by |deg|, and every "exact" case listed has f_b(h) = |deg|.
- *The push.* Correct: for facets containing the three hyperplane vectors only the side matters, and 10⁻⁹ is far
  below the probe radii.
- *Gap.* When both sides have h = b (odd V), `uexact.py` keeps only one side. My runs test both; (U) holds on both.

**F5** (`f5_mine.py`, `run_hq.py`).
- *Encoding.* The clauses forbid exactly "all three Grassmann–Plücker terms of one sign". P4/N4 encode
  "s_G = ±1 and all four coordinates of C_0 in the basis G negative", so M_4(0) = n_0 at −C_0 = deg for a real map.
  `need` simplifies to (V−3) − h, i.e. at most h points on one side of (0,a,b). I confirmed the semantics by imposing
  the true chirotope of 12 real maps as assumptions: degree and smallest side are reproduced (`out/f5_validate.txt`).
- *Does UNSAT imply the statement for real maps?* Yes: the relaxation only drops constraints; rotation i ↦ i+1
  preserves the facets and the orientation rule, so any 3-vector hyperplane can be taken through vertex 0; a
  reflection of R⁴ handles negative degrees; f_b is increasing on h ≤ b.
- *Re-runs.* Authors' `hq.py`: V = 9, 10, 11, all h: SAT at f_b(h), UNSAT at f_b(h)+1. My independent encoding
  (different cardinality encodings): V = 5..12, all h, same result, including V = 12, h = 2 (UNSAT at 8 after 1,426 s).
  So (H)_V is a theorem for V ≤ 12, modulo solver correctness.
- *Problems with the record.* The zip's logs cover only V = 13 (h = 2, 3, 4), V = 12 (h = 3, 4), V = 14 (h = 4, 5) and
  V = 15 (h = 4, 5). There is no log for V = 9–11, for V = 12 at h ≤ 2, or for V = 13 at h = 1 and h = 5. The
  `depth*.txt` logs come from a script that is not in the zip. The header of `hq.py` says `qb.py` is in `logs/qsum/`;
  it is in `code/`. No UNSAT certificates were kept.

## 5. Attacks on the conjectures

### Pair Lemma and Triple Lemma: false for even V
Found by hill-climbing (`attack.py`, 45 s per case, 245,000–440,000 map evaluations each), then verified exactly
(`verify_counter.py`: all 4×4 minors nonzero, degrees and every w_T independent of u) and by a third implementation
plus the authors' `fr.deg` (`verify_third.py`).

| V | b | U | S(U) | conjectured bound | deg(C) → deg(C^{(U)}) |
|---|---|---|---|---|---|
| 8 | 2 | {1,5} | 4 | 2b−1 = 3 | 3 → −1 |
| 10 | 3 | {0,2} | 6 | 5 | 6 → 0 |
| 12 | 4 | {0,6} | 8 | 7 | 10 → 2 |
| 14 | 5 | {0,4} | 10 | 9 | 15 → 5 |
| 8 | 2 | {1,3,5} | 4 | 3b−3 = 3 | 3 → −1 |
| 10 | 3 | {0,6,8} | 7 | 6 | 5 → −2 |
| 12 | 4 | {1,3,9} | 10 | 9 | 8 → −2 |
| 14 | 5 | {1,3,5} | 13 | 12 | 15 → 2 |

Smallest pair example (rows C_0..C_7), w_1 = w_5 = 2 = b, w_{15} = 0:

    [[-96,-768,-1826,257],[-835,-28,-1411,-1145],[920,1152,-1014,893],[-303,-1153,1566,355],
     [98,1565,-39,-1241],[83,-1017,-1632,543],[-918,992,450,1404],[991,-1045,95,-1384]]

All eight maps are in `out/counterexamples_verified.txt`. In every pair example w_x = w_y = b and w_xy = 0, which is
the even-V phenomenon the authors recorded in F2. Lemma W gives S(pair) ≤ 2b unconditionally, so 2b is the true
maximum for even V ≥ 8. The V = 12 and V = 14 pair examples have maximal degree D(V).

### Odd V: both lemmas proved for small V
`pairsat.py` encodes S(U) = deg(C) − deg(C^{(U)}) in the chirotope relaxation (all 6-set Grassmann–Plücker relations;
both degrees read at vertex 0 ∉ U; U up to rotation). The encoding reproduces exact values of S(U) on real maps
(`out/pairsat_validate.txt`) and is SAT at V = 8 and 10, as it must be.
- Pair Lemma: UNSAT for S ≥ 2b at V = 7, 9, 11, 13 (all pair classes). **Proved for odd V ≤ 13.**
- Triple Lemma: UNSAT for S ≥ 3b−2 at V = 7, 9, 11. **Proved for odd V ≤ 11.**
Hill-climbing at V = 7, 9, 11, 13 reached the bounds and never exceeded them.

Remark: outside the stated range, the Pair Lemma also fails at V = 6 and the Triple Lemma at V = 5 and 6. (exact check in `out/counterexamples_V5_V6_verified.txt`)

### (H)
- Proved for V ≤ 12 by the SAT runs above.
- General hill-climb on |deg| − f_b(h_min) (`attack.py H`, V = 7..16, 40 s each, 11,000–200,000 evaluations): no
  counterexample. This search is weak; it mostly returns to maximal maps.
- Targeted search (`attack_h.py`): maps with exactly h vectors in an open half-space, maximising |deg|, 40 s and
  190,000–325,000 evaluations per case. h = 2: V = 8, 9, 10, 12, 14 reach f_b(2) = 2b−1 and never exceed it;
  V = 11, 13, 15, 16 reach 6, 8, 9, 10 against bounds 7, 9, 11, 11. h = 3, V = 14: 11 against 12.
  So the open cases V = 14, h = 2 and 3 of F5 were attacked directly without success.

## 6. Novelty of A1 / A2

I did not find A1 or A2 stated in the literature. What I checked:
- Bihan, *Topological degree of fewnomial maps*, arXiv:2610.29808 (the apparent source of the problem; I read roughly
  the first two thirds): facet-sum and Gale-dual formulas, the bound |deg| < ½·M(n,N), no formula for changing the
  sign of a column and no link-degree formula.
- Searches on simplicial degree, local degree and links, oriented-matroid reorientation with inclusion–exclusion:
  nothing matching.

My assessment: the case |U| = 1 (the degree jumps by the link degree when one vertex passes through the origin) is a
standard local-degree fact. A1 is that fact iterated, or equivalently Möbius inversion over the subsets of each
facet; A2 is inclusion–exclusion over the open stars of the vertices in the half-space. I would expect a referee to
call it elementary and possibly folklore, but I cannot point to a prior statement or a name. This is a limited
search, not a certificate of novelty.

## 7. Errors, gaps and unclear statements, most serious first

1. **Pair Lemma and Triple Lemma are false for even V** (§5). Any proof strategy for (H) that passes through them
   must be restricted to odd V, where they hold at least up to V = 13 and 11.
2. **C1: "generic frame" is under-defined.** Add: antipodal crossings finite in number, interior to edges, with
   nonzero ε. C2 inherits this.
3. **C4: the maximum over frames is not certified.** `fr.W` gives a lower bound; the claim "p·q ≤ 9 < 14" rests on a
   randomised probe. My independent search agrees, but a proof needs every chamber adjacent to each transversal.
4. **F5: the evidence in the zip does not cover the claim.** No logs for V = 9–11, V = 12 at h ≤ 2, V = 13 at h = 1, 5;
   the script behind `depth*.txt` is missing; no UNSAT certificates. (My re-runs fill V ≤ 12.)
5. **F5 is stronger than stated.** The UNSAT results prove (H)_V for real maps at those (V, h); the text lists
   (H) only as a conjecture and does not say so.
6. **§0: link of an edge at cyclic distance 2** is a 3-gon, not a 4-gon.
7. **A2: ℓ ≠ 0** is needed.
8. **F1: list of equality cases incomplete** (`V12_d9_5cheap`, `V11_d8`).
9. **F4: one side only in ties** (`uexact.py`); cells below ~10⁻⁵ can be missed (harmless for the claims made).
10. **D2: "Hence … deg(C^{−σ}) = deg(C^σ)"** does not follow from D1; it is n_0 = n_4.
11. **E: "|lk| < V(V−3)/2"** is given without argument or reference (it is Bihan's Theorem D; it also follows from
    Lemma A by induction).
12. **`incl.py` comment** that facet terms are u-dependent is wrong; the skip of facet-containing U was unnecessary.
13. **Range of V.** §0 says V ≥ 7, B1 says V ≥ 5. The Pair and Triple Lemmas fail at V = 5, 6, so any statement
    quoting them needs the range.
14. **`hq.py` header** points to the wrong location of `qb.py`.

## 8. What I could not check, and why

- **The published repository** (`n4-linking`, `n4-two-removal`): not read, per the instruction that everything needed
  is in the zip. Lemma A, Lemma W and deg = ½·lk were only tested numerically (the sign of the last one is confirmed
  by the C1 tests).
- **F5 for V = 13, 14, 15**: not re-run (the authors' own times are 1,000–3,900 s per case; my V = 12, h = 2 run took
  1,426 s). The authors' `hq.py` at V = 12, h = 2 (K = 8) had not finished after about 25 minutes on a shared core when I
  stopped it; my encoding had already returned UNSAT.
- **F4 on the other 15 maps** of `umaps.json`: not run (time).
- **C4**: no certificate that the maximal winding number is 2 or 3; this needs an exact chamber enumeration.
- **`hunt.py` and its logs** (how the C4 maps were found): not audited beyond confirming the six final maps.
- **`loc.py`, `flag.py`, `prof.py`**: read, not re-run; no claim depends on them.
- **Triple Lemma at odd V = 13 and Pair Lemma at odd V ≥ 15**: SAT not attempted (time).
- **SAT solver correctness**: UNSAT answers (the authors' and mine) are trusted without proof logs.
- **Novelty**: a few web searches and a partial read of one paper.
