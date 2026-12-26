# REPORT B203: cold review of the open ends of B196, B198, B200, B201 (2026-12-25)

## 1. Summary
I checked five items whose sources were missing in the earlier reviews. **R38:** I went through P672 section 4 and its Lemmas 1 to 3 line by line. Every configuration that gets bounded by the two-cluster count is a subset of the original one, moved by invertible linear maps and by positive scalings of single vectors. Nothing else is used: no perturbation, no added point, no limit. The constant C0 = M(5/7, rho) depends only on the balls. So the closure claim holds, and with B200's derivation of the rest, R38's equivalence is correct. **L2:** the Lean hypothesis of `linking_bound` is stronger than "no nonnegative relation on a facet": all four images of every facet must be linearly independent, and z must avoid the span of every three. B201's perturbation repair is enough. I tested it exactly on 701 maps that break the Lean hypothesis. **R59:** I rebuilt B187's inscribed family with my own exact code and recounted it with exact round-sphere certificates checked against every point: 11,778 members on 5,350 points, and one size beyond B187 (26,626 on 10,724). My own selection gives slightly more (12,159; 27,391). B200's remark is right: the counts are exact, but the growth is not proved. I reduce the growth to one explicit open lemma. **N2:** the data file I was given is a different object (a 12-vertex sphere with a degree-13 map, 51 facets), not the 48-facet degree-11 polytope record that the claim is about. So "6 of 11, cost 5" is NOT REPRODUCED. On the file I do have, the same procedure gives 7 of 13 with chain cost 6. **O3:** all five named leaders, two 600-cell controls and one extra (240, 2400, 601) are REPRODUCED by my own exact hull and degree code, and all of them are real simplicial polytopes.

## 2. Verdict table
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1. R38: P672 s.4 uses only subsets, linear maps, positive scalings; C0 independent of eta | pages/P672.md s.0-4; density-note-2 Prop 1 | **CORRECT** (so R38's equivalence, with B200's part, is CORRECT; one hidden condition, repaired) | derived: every step of Lemmas 1-3 and the Theorem; recomputed: exact subset test (200 subsets, 0 violations) | every map listed in 3.1 is an invertible linear map, a positive scaling or a deletion; C0 = M(5/7, rho) = ceil(4k0/((1-k0)rho^2)) |
| 2. L2: does `linking_bound` cover every join from a shape and a general vertex map? | Final.lean l.259-284, README | **CORRECT WITH REPAIR** (B201's repair suffices) | read: the Lean statement (not built); derived: the gap and the repair; recomputed: 701 exact counter-instances to the hypothesis | Reg needs every facet's 4 images independent; a dependent but admissible facet (or a dependent triple) breaks it for every z; perturbing the images keeps the degree and restores Reg |
| 3a. R59: 11,778 edge-disjoint faces on 5,350 points on a round 3-sphere | sources/B187 REPORT 4.4, check/two_lines_nested.py | **REPRODUCED** (all sizes 70 to 5,350, plus 10,724) | recomputed with own construction code, own face test, own sphere certificates; construction parameters read from B187's code | rule counts equal B187's at every size; every member certified on the round sphere against ALL points |
| 3b. growth "about n log n" | R59, P688 | **UNCLEAR** (GUESS, as R59 says) | derived: closed form of the counts | counts = 0.75N(m-3) - 2^(m-2) + 2 exactly, i.e. every attempted (hub, row) succeeds; unbounded growth needs this for all m (open lemma) |
| 3c. B200: ledger row "two skew lines + hubs: only O(n) faces — shown false by R59" is overstated | ledger s.4 | **B200 RIGHT** | derived | finite exact counts cannot refute O(n); the row belongs to "open" or needs rewording (proposal in 3.3) |
| 4. N2: 12-corner record, best cyclic order reaches 6 of 11, chain cost 5 | R1 REPORT l.106-113 | **NOT REPRODUCED** (data of the claim absent) | recomputed on the given file: D_cyc = 7 of 13, chain cost 6 | sources/V12_deg13.txt is the 51-facet V12 sphere with a degree-13 map, not R1's 48-facet degree-11 polytope |
| 5. O3 leaders (96,672,169), (120,960,241), (25,115,26), V = 21 (105, 25), V = 30 (180, 44) | pages/O3-step1.md | **REPRODUCED**; real convex polytopes | recomputed with own hull and degree code | all corners are vertices, every facet strict against all points, F = E - V, degree the same at 6 directions |

## 3. Details

### 3.1 Claim 1 (R38: closure of P672 section 4)
Here a configuration is a finite set of vectors in R^5 in general position, inside an open half-space. A face is a triple on which some linear functional vanishes while being positive on all other vectors. A missing pair is a pair of vectors that is not an edge (an edge is defined the same way, with a pair in place of a triple). lambda2^eta(n) is the largest two-cluster family over configurations with at most n vectors and at most eta·n² missing pairs.

**Derived again, step by step.**
- *Theorem, setup.* Dividing each vector by f(x) > 0 is a positive scaling. Coordinates (z, f, w) come from an invertible linear map (z is generic, so the t-values are distinct and z, f are independent). The vectors become (t, 1, w).
- *Block count.* Members with two vertices in one block: at most K·(n/K+1)²/2 (a pair lies in at most one member). Bad pairs of blocks (Lemma 2(a)): at most 2K of them, each with at most (n/K+1)² pairs. Every other member has its three vertices in three blocks i < j < k whose three pairs are all good. There are at most K³ such triples.
- *Lemma 2(a), derived again.* Charge each bad pair to its shorter block. If {i,j} and {i,j'} with i < j < j' were both charged to i, then D_ij' ≥ l_j ≥ l_i > D_ij'. So each block is charged at most once from each side, and there are at most 2K bad pairs.
- *Lemma 2(b), derived again.* If l_i ≤ D_ij or l_k ≤ D_jk, we are done. Otherwise l_j ≤ D_ij and l_j ≤ D_jk, and by reflection l_i ≤ D_ik = D_ij + l_j + D_jk.
  - If D_ij > D_jk: l_i < 3D_ij.
  - If D_ij ≤ D_jk: l_i ≤ 3D_jk, and so l(I_i ∪ I_j) = l_i + D_ij + l_j ≤ 5D_jk.
- *Lemma 3, derived again (both cases).*
  - Case l(Y) ≤ 5g: the shear z1 → z1 − m·z2 is linear. Dividing S by t > 0 is a positive scaling. The product of the cross sizes is at most l/(2g + l) ≤ 5/7.
  - Case l(S) ≤ 5g: the same shear, then (z1, z2) → (z2, −z1) (determinant +1), then dividing Y by |t| (positive). Again ≤ 5/7.
- *Lemma 1, derived again.*
  - z1 → t·z1 followed by dividing every a by t: linear, then positive. After it, |b1| ≤ k0 and |a2| ≤ 1, also when max|b1| = 0.
  - B is cut into M classes. Taking one class is a deletion.
  - G = (z1 − c·z2, s·z2, d·w) is invertible.
  - Dividing a by 1 − c·a2 ≥ 1 − k0 > 0 and b by s > 0: positive scalings. The bounds are s/(1 − k0) = rho/2 and k0/(Ms) ≤ rho/2. These need s = (1 − k0)·rho/2 and M ≥ 2k0/(s·rho) = 4k0/((1 − k0)·rho²).
  - d is a linear factor; it may depend on the configuration, but lambda2 never sees it.
  - Hence C0 = M(5/7, rho) depends only on rho, not on eta, n, K or X.
- *Missing pairs.* A subset keeps every edge whose two ends it contains, by the same functional. Invertible linear maps and positive scalings keep all faces (compose the functional with the inverse map; the sign of a scaled vector's value is unchanged). Every configuration fed into lambda2 has at most n vectors and at most missing(X) ≤ eta·n² missing pairs, so it is admissible for lambda2^eta(n). The definition counts missing pairs against the parameter n, not against the subset's own size, and that is what makes the argument work. So Prop 1 holds with lambda2 replaced by lambda2^eta and the same C0.
- *Hidden condition.* This is MY repair; B200 had flagged the point. (DN) is stated for simplicial shapes. B200's "if" direction treats a shape as a configuration, which needs no 5 vertices on a common hyperplane. A simplicial shape that violates this can be perturbed slightly. All facet certificates are strict, so the face lattice and hence T_D, lambda and missing(P) do not change.
- *Quantifiers.* "(2C) restricted to such shapes" in ledger R38 must be read as lim_{eta→0} limsup_n lambda2^eta(n)/n² = 0. It must not be read as "o(n²) for each fixed eta".

**Recomputed.** my/subset_edges.py: exact hulls of 40 random sets near S³ (20 to 40 points) and 200 random subsets. Every edge with both ends in the subset stays an edge. 0 violations.

### 3.2 Claim 2 (L2: the Lean statement)
**Read.** `linking_bound` (Final.lean, lines 259-284) assumes L, L′ ≥ 3, cyclic vertex lists a, b in R⁴, a point z, and `H : ∀ i j, Reg (a i) (a (i+1)) (b j) (b (j+1)) z`. Here `Reg` means five nonzero determinants: D(a_i, a_(i+1), b_j, b_(j+1)) and the four obtained by replacing one entry with z. The conclusion is 4·|Σ_ij cov| ≤ L·L′, where cov is the sign of D if z is a strictly positive combination of the four vectors, and 0 otherwise. The statement uses only D, Covers, cov and Reg (Signs.lean, Final.lean). grep finds no sorry, admit, axiom, native_decide, unsafe or extern. The ten SHA-256 sums match the list. Lean is not installed here, so I did not build the project.

**Derived: the gap.** In the join of an m-gon and an n-gon, the facets are {a_i, a_(i+1), b_j, b_(j+1)}. A general vertex map only needs 0 ∉ conv(images of each facet). Two things that this allows break H:
- The four images of a facet are dependent but lie in an open half-space. Then the first determinant is 0.
- Three images are dependent, for example b_0 ∈ span(a_0, a_1). Then D(a_0, a_1, b_0, z) = 0 for EVERY z, so no choice of z rescues H.

So `linking_bound` does not apply directly.

**Repair (B201's, made precise).**
- 0 ∉ conv of four vectors is an open condition (the distance from 0 is continuous and positive). For a small enough perturbation of the images, the straight-line homotopy keeps the piecewise-linear map nonzero on every facet, so the degree does not change.
- Generic perturbed images make every 4-tuple independent. A z off the finitely many spans of three vectors then gives H.
- For the perturbed data, the facet sum at that z equals the degree. This step is standard and not formalised, as the README says; B201 derived it and I only read it.
- `linking_bound` then gives |deg| ≤ mn/4.
- The original facet sum is also the degree: a dependent facet contributes 0 (sign 0) and its image cone is too thin for a generic ray to hit.

**Recomputed.** my/lean_demo.py, exact integers.
- The ordered tuples (a_i, a_(i+1), b_j, b_(j+1)) carry one common orientation sign, checked against the combinatorial orientation of the join sphere for (3,3), (4,5) and (6,7).
- 701 random admissible maps (4- to 6-gons; for each facet, the unique dependency was checked exactly to have mixed signs) with nonzero degree and a dependent facet or triple:
  - H fails at all 5 directions tried;
  - the facet sum is the same at all 5;
  - after perturbing the images (×10⁶, ±3), H holds, the degree is unchanged and 4|deg| ≤ mn.

### 3.3 Claim 3 (R59, B187's inscribed family)
**Construction.** I found it in B187's REPORT 4.4 and took the parameters from check/two_lines_nested.py:
- N = 2^m columns i/N on L1 = {(s,0,0)}.
- Levels l < m − 3. At level l there are 2^l hubs with c = (2a+1)/2^(l+1), T0 = 256^(L−l), w = (3/4)/2^(l+1), z = w²/(1 + c² + T0²), and hub = ((1 − z)c, z·T0, z).
- Each level has its own rows on L2 = {(0,t,1)} at T0 + sqrt(1+T0²)·sqrt(1 − u²), with u = (k + 1/2)/(2M). These come from floating point and are rationalised with denominator ≤ 10⁹. There are two more far rows at −256 and 256^(L+2).
- I re-implemented this myself (my/insc.py).

**Own exact face test (derived).** A member is a triangle {hub, s_i, t_j} with a sphere through its three points and every other point strictly outside.
- The spheres through the three points form the pencil f0 + lambda·pi, where pi is their plane.
- On L1, every such sphere restricts to a monic quadratic in s that vanishes at s_i. If it is positive at s_(i−1) and at s_(i+1), its second root lies strictly between them, so every other column is outside. The same holds for the rows on L2.
- Every hub is tested in integers. The test is an interval for lambda.
- Round-sphere certificate: inverse stereographic projection gives exact points on S³. f(x)·(1 − X4) is an affine function of X that vanishes on the three corners. I check that it is > 0 on ALL n points, for every member.

**Own selection.** For each hub, a maximum matching between columns and rows (each used at most once per hub), using only pairs (s_i, t_j) not yet taken. I also re-implemented B187's selection rule, with every choice decided by my test.

**Recomputed (my/insc_all.log).**
| m | points n | B187 rule (mine) | B187 claimed | sphere-certified | own matching | certified |
|---|---|---|---|---|---|---|
| 5 | 70 | 42 | 42 | all | 45 | all |
| 6 | 152 | 130 | 130 | all | 139 | all |
| 7 | 318 | 354 | 354 | all | 375 | all |
| 8 | 652 | 898 | 898 | all | 943 | all |
| 9 | 1,322 | 2,178 | 2,178 | all | 2,271 | all |
| 10 | 2,664 | 5,122 | 5,122 | all | 5,311 | all |
| 11 | 5,350 | **11,778** | 11,778 | all | 12,159 | all |
| 12 | 10,724 | 26,626 | – | all | 27,391 | all |

All families are edge-disjoint (the hub–column, hub–row and column–row pairs are each distinct). B187 had the round-sphere test only up to n = 652; mine covers every size.

**What the counts show (derived).**
- Every B187 count equals 0.75·N·(m − 3) − 2^(m−2) + 2 = Σ_l 2^l·(2M_l − 2). So every attempted (hub, own row) pair gives a face, at every size up to m = 12.
- The number of points is n = 2.625N − 2m − 4.
- If this "every attempt succeeds" pattern holds for all m, then members/n ≈ 0.29·(m − 3) → ∞, which is order n log n.
- This is the one open lemma behind R59's growth. B187's scale-separation sketch (thin slivers of higher levels) is a plausible route; I did not prove it.

**Hidden condition (MY note).** The points are not in general position: each line lifts to a circle, and the polygon on L1 is a 2-face. Every member has a strict certificate, so a small perturbation along the sphere gives a simplicial inscribed shape with the same family.

**B200's remark.** B200 is right. Exact counts up to any finite n are consistent with O(n) and a large constant, and R59 itself calls the growth a GUESS. Proposed wording: "two skew lines + hubs, inscribed: only O(n) faces — CONTRADICTED by exact data to n = 10,724 (members/n 0.60 → 2.48, rising by about 0.28 per doubling; closed form if every hub–row attempt succeeds); unbounded growth OPEN (one lemma)". Move the row from section 4 to section 6, or keep it with this wording.

### 3.4 Claim 4 (N2, 12-corner record)
**Found.** sources/V12_deg13.txt is a closed, orientable, simplicial 3-manifold with 12 vertices and 51 facets:
- 63 edges; the missing pairs are 03, 14 and 25; F = E − V.
- Every vertex link is a 2-sphere.
- The file gives 12 map vectors (floats, converted to integers exactly, ×2^90). No 4-subset of them is dependent.
- The degree is 13 at 8 directions.
- The file has no polytope coordinates. The hull of the map vectors is a different complex (35 facets). This fits P647's "13 (V12 sphere)".

R1's claim is about another object. R1's geo.load reads "V12_polytope_deg11.json": a polytope with F = 48 and degree 11 (R1 tables). best_V12.json (degK = 11, degK2 = −6) belongs to that map; applied to this file's map, its labelling gives −3.

**Recomputed on the given file.**
- D_cyc = max over all labellings of C(12,4) of |deg| = **7**. This is exact: my/cycmax.cpp runs all 11! = 39,916,800 labellings with label 0 fixed in 5.5 s. I checked that the facet set is invariant under rotation and reflection. My hull gave the orientation of C(12,4).
- Histogram: |deg| = 7 occurs 54 times, 6 occurs 1,014 times.
- The best labelling was re-checked in Python at 4 directions (degree 7).
- The cheapest integer 4-chain from K to that cyclic surface costs 6. The LP gives 6 and the MILP gives 6 (HiGHS, gap 0). The chain was re-checked exactly: its boundary is exact, <c, tau> = −6 = 7 − 13, and it uses 3 surrounding 5-sets with coefficients −1, −4, −1.
- So on this file the best cyclic order reaches 7 of 13 (deficit 6), and the chain cost equals the deficit. This again fits R1's GUESS "cost = deficit".
- The claimed "6 of 11, cost 5" is NOT REPRODUCED: its data are not in the folder.

### 3.5 Claim 5 (O3 leaders)
my/o3check.py with my/hull4.py:
- I wrote the loader from the file format. There are two formats: an older one where the header gives the number of free orbits and the group file has no orbit section, and the j4 format where the header lists orbit types.
- Points are the group matrices times the representative, rounded to integers ×2^40. The map is rounded but NOT perturbed.
- The hull is exact beneath-beyond. Exactly coplanar 5-tuples occur in intermediate steps (rounded symmetric data); I handle them with retries in other orders. The final hull is checked for strictness of every facet against all points and for every ridge lying in exactly 2 facets.

| file | V | E | F | deg (6 directions) | claimed | 4deg − E |
|---|---|---|---|---|---|---|
| w_Z5_2_1_3_5 | 25 | 115 | 90 | 26 | (25,115,26) | −11 |
| w_Z7_5_2_3_3 | 21 | 105 | 84 | 25 | V=21: 105, 25 | −5 (ratio 1/17 = 0.059) |
| w_Z10_3_4_8_3 | 30 | 180 | 150 | 44 | V=30: 180, 44 | −4 (ratio 2/26 = 0.077) |
| w_2TxC4_1_0_2 | 96 | 672 | 576 | 169 | (96,672,169) | +4 |
| w_2TxC10_1_0_1, h_2To10_1_0 | 120 | 960 | 840 | 241 | (120,960,241) | +4 |
| o_600, w_2I_1 (controls) | 120 | 720 | 600 | 191 | 600-cell | +44 |
| h_2Oo10_1_0 (extra) | 240 | 2400 | 2160 | 601 | (240,2400,601) | +4 |

In every case all V points are corners, the orientation is coherent and the degree is the same at all 6 directions. These are real simplicial convex polytopes with exact integer coordinates.

## 4. Not checked
- I did not build the Lean project (no lean or lake here). The step from the facet sum to the topological degree I only read.
- In R38 I only read B200's part (the deduction from Prop 1), as the task asked; I did not re-derive it.
- The growth lemma for R59 (every hub–row attempt succeeds for all m) is unproved. B187's hand sketch I only read.
- N2 for the actual V12 polytope record (deg 11, F = 48): its data are absent. The 88.5 M-node count was not checked.
- O3 table rows (192,1248,311), (192,1920,481), (528,5280,1321) and (408,6528,1633): no winner file with these headers is in the folder. The counts 2,664 / 1,247 and the cover-search limit 0.133 were not checked either.

## 5. Files (all in /home/claude/rv/B203/my)
- hull4.py: exact hull, orientation and degree. test_hull.py runs the cyclic and random controls.
- subset_edges.py → subset_edges.log (task 1): `python3 -I subset_edges.py`.
- lean_demo.py → lean_demo.log (task 2; about 3 min): `python3 -I lean_demo.py`.
- insc.py → insc_all.log (task 3): `python3 -I insc.py m both sphere` for m = 5 to 12. m = 11 takes about 3 min, m = 12 about 11 min.
- v12.py, v12_prep.py, cycmax.cpp (`g++ -O2 -o cycmax cycmax.cpp && ./cycmax < cyc_in.txt`), v12_chain.py → cycmax.log, v12_chain.log (task 4). Run in that order; v12.py writes v12_data.json.
- o3check.py → o3check.log (task 5): `python3 -I o3check.py ../sources/o3-step1-2/<file> ...`.
