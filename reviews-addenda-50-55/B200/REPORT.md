# REPORT B200: the density notes (ledger R37 to R40) and two open items of P688 (B186's improvement, R59)

## 1. Summary
I checked four claims. Claim 2 (Theorem R): I derived the whole proof again and found no gap. Claim 3 (the neighbourly shapes of note 2): every entry was recomputed with my own exact program, and all of them hold. On the same point sets the true maxima are larger in two cases (18 at V = 12 and 27 at V = 15). Claim 1 (the equivalence in R38): the step "Prop 1 implies the equivalence" is correct, but Prop 1 itself rests on P672 section 4, which is not in my folder, so the claim as a whole stays UNCLEAR. Claim 4(a) (B186's improvement of Prop DP): I derived it. It is correct, provided that R12 holds (I only read R12). Claim 4(b) (B187's inscribed family, R59): NOT REPRODUCED. My folder holds no description of the construction, only the phrase "hubs at nested scales" and the counts. R37 and the other PROVED items of note 1 v2 do not use Theorem R or the equivalence.

## 2. Verdict table
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1. (DN) ⇔ (2C) for nearly neighbourly configurations | ledger R38, note 2 Prop 1 | **UNCLEAR** (the deduction is CORRECT; the inequality is READ ONLY) | derived: L19 both halves, both directions of the deduction from Prop 1; read: Prop 1's inequality (the closure claim about P672 section 4) | the proof needs P672 section 4 to use only subsets, invertible linear maps and positive scalings, with C0 independent of eta; that cannot be checked here |
| 1'. first part of R38: (DN) gives a constant below 3/16 | note 1 v2 Prop 8 | CORRECT | derived | arithmetic holds (0.155 < 0.1875); superseded by R52 (c* ≤ 1/6), and (DN) is not shown to give a constant below 1/6 |
| 2. Theorem R (when any two points share a proper face) | note 1 v2 section 4 (v1 is only a "replaced" stub) | **CORRECT** | derived, every step | no gap; it also holds when C has infinitely many extreme points |
| 3. neighbourly V = 9, 12 with full Latin squares of order 3, 4; the other table rows | note 2, ledger R40 | **REPRODUCED** | recomputed (own exact code, two roundings) | all pairs are edges, F = E − V, every family triangle is a face, no pair is used twice, in all 11 files the note uses; exact ILP gives 18 at V = 12 and 27 at V = 15 on the same sets |
| R37: missing ≥ 3N/2 − 7V/2 | note 1 v2 Prop 3+ (a) | CORRECT | derived | uses Lemma 1 only; does not use Theorem R or the equivalence |
| 4a. B186: Prop DP with A, A′ planar gives C(n + n k^(1/2)) for all k ≤ n | P688 verdict table | **CORRECT** (provided R12 holds) | derived; R12 read only | replace the k² term by R12 for (A, A′, B), using f0(conv A + conv A′) ≤ k² |
| 4b. B187: 11,778 edge-disjoint faces on 5,350 points of a round 3-sphere | P688, ledger R59 | **NOT REPRODUCED** | recomputed only route 2's power formula (exact); my own float prototype is not B187's construction | the construction is not described in my folder; finite counts cannot support "O(n) is false" |

## 3. Details

### Claim 1 (R38, note 2 Prop 1)
Definitions (note 2): L^eta(n) and lambda2^eta(n) are the largest values of L and of the two-cluster count lambda2_O over configurations with at most n vectors and at most eta·n² missing pairs (a missing pair is a pair of corners that is not an edge).

**Derived again.**
- L19, upper half: lambda ≤ T_D + 6F/D. The degrees of the edges add up to 6F, so at most 6F/D edges have degree ≥ D, and each of them lies in at most one triangle of the family. Every other family triangle counts in T_D.
- L19, lower half: T_D ≤ (3D − 5)·lambda. Take a maximal edge-disjoint subfamily of the T_D triangles. Each chosen triangle has 3 edges of degree ≤ D − 1, each lying in D − 1 triangles, so it blocks at most 3(D − 2) + 1 = 3D − 5 triangles.
- "If" direction. Divide Prop 1 by n²: L^eta(n)/n² ≤ (5/(2K))(1 + K/n)² + K³·C0·lambda2^eta(n)/n². Take the limsup in n, then let eta → 0, then K → ∞: lim_eta limsup_n L^eta(n)/n² = 0. A shape P with V corners and at most eta·V² missing pairs belongs to the class itself, so T_D(P) ≤ (3D − 5)·L^eta(V). This is (DN).
- "Only if" direction. Take X in the class and let V′ be its number of corners (extreme rays). Put s = eta^(1/4).
  - If V′ ≤ sn: lambda ≤ V′(V′ − 1)/6 ≤ s²n²/6.
  - Otherwise X has at most eta·n² < eta^(1/2)·V′² missing pairs, and lambda ≤ T_D + 3V′²/D (F ≤ V′²/2). (DN) with eta′ = eta^(1/2) applies as V′ ≥ sn → ∞.
  - Together: limsup_n lambda2^eta(n)/n² ≤ s²/6 + G_D(eta^(1/2)) + 3/D. Let eta → 0, then D → ∞: the limit is 0.
- Pieces of the closure claim that I derived: a subset keeps every edge whose two ends it contains (a supporting hyperplane of conv X exposing [a, b] also exposes it in conv Y). Invertible linear maps of R⁵ and positive scalings of single vectors keep the face lattice of the cone, so they keep the number of missing pairs.

**Only read.** The inequality of Prop 1, i.e. that the proof of P672 section 4 uses nothing but subsets, linear maps and positive scalings (no perturbation, no added points, no change of the configuration through a limit), and that C0 does not depend on eta. Also read: lambda2_O counts edge-disjoint 2-faces of the cone of that same two-cluster configuration. This is needed for lambda2_O(X) ≤ lambda(the polytope of X).

**Hidden conditions.**
- General position: T_D, F and L19 are stated for simplicial shapes. Faces with strict certificates survive a perturbation, but a vector lying on an edge without being a corner can break that edge.
- The cluster radius eps of (2C) is fixed.

**Status.** "Prop 1 ⇒ equivalence" is proved. The equivalence becomes proved once a reader with P672 confirms the closure claim.

**Prop 8 (first part of R38).** 1/8 + 1/200 + 1/200 + 1/50 = 0.155 < 3/16. Sparse case: 3/16 − 3eta/8. Small V: (3/16)(1 − 3/V0). CORRECT. Remark: R52 now gives c* ≤ 1/6 < 3/16 without any condition. The sparse branch of Prop 8 (through Q1) lies below 1/6 only when eta > 1/18, so (DN) is not known to beat R52.

### Claim 2 (Theorem R; found in note 1 v2 section 4)
Every step was derived again.

**"If" direction.**
- Case (i): the plane of conv S′ supports C. For s in S′, a supporting line l of conv S′ at s exists because s lies on the boundary of conv S′; the plane through l and v leaves conv S′ and v on one side.
- Case (ii): the plane through two of the three parallel lines (or rays) has the third one strictly on one side.
- Both cases give exposed faces. The "only if" direction uses arbitrary faces, which is the weaker hypothesis, so the use in Cor 7 is sound.

**"Only if" direction.**
- Milman (S is closed) gives ext C ⊂ S.
- Step 1. A 2-face with at most 3 extreme points is a triangle, so any two extreme points span an edge. Two different edges meet at most in a common end, and K5 cannot be drawn on bd C ≅ S². So C has at most 4 extreme points: a tetrahedron.
- Step 2, set-up. Let u, w be two extreme points outside F. A segment [u, a] lies in a common proper face, hence in bd C. It meets aff F only at a, so it lies in the closed disc D = bd C minus relint F, and u is an interior point of D.
- Step 2, crossing. If w lies in the sector between a_1 and a_2, then for i ≠ 1, 2 the segment [w, a_i] crosses [u, a_1] or [u, a_2] at a point inside both segments. It is not u, because u is extreme. It is not a_1 or a_2, because [w, a_i] meets F only at a_i.
- Step 2, consequence. The smallest face containing that crossing point contains u, w, a_i and a_1 (or a_2). It is 2-dimensional and different from F, so it meets F in a 1-dimensional face. Hence [a_1, a_i] is an edge of F: a_i is a cyclic neighbour of a_1 within any finite choice of extreme points. With 5 chosen points, a_4 is a neighbour of neither a_1 nor a_2, a contradiction. This also works when F has infinitely many extreme points.
- Step 2, four extreme points (j = 4). [w, a_3] cannot cross [u, a_1], because [a_1, a_3] is a diagonal of F. So G1 ∋ u, w, a_2, a_3 and G2 ∋ u, w, a_1, a_4, and each has exactly 4 extreme points by the step before.
- "An edge lies in only two 2-faces" (my own proof for convex bodies in general):
  - 2-faces of a 3-dimensional convex body are exposed.
  - At a relative interior point of an edge, the normal cone is pointed and of dimension ≤ 2.
  - A normal in its interior exposes the intersection of the faces exposed by its two boundary rays, so only those rays give 2-faces.
- Third point t outside F. The faces belonging to (u, t) and to (w, t) cannot run through a_2a_3 or a_1a_4: those would be G1 or G2, which do not contain t. So both run through a_1a_2. That edge lies in F and in only one more 2-face, which would then hold 5 extreme points with a_3, a_4 outside: a contradiction. So exactly two extreme points lie outside F.
- Shape of C. Three planes meeting pairwise in the lines a_1a_4, a_2a_3, uw: if their normals are independent the lines pass through one point, otherwise they are parallel.
- Step 3. A point of S inside a 2-face forces S into that face. A point s inside an edge e forces S into e together with the 2-faces at e, so there must be exactly two of them, and together they contain ext C.
  - Pyramid: the 2-faces at an apex edge are triangles, holding ≤ 3 extreme points of F, fewer than 4.
  - Prism type: an edge of a triangle fails (one corner is missed); the lateral edges pass.
  - Tetrahedron: points inside two opposite edges share no face. Edge sets of K4 that meet pairwise are triangles or stars.
- Application to Cor 7: a supporting plane of Q supports conv S_B, and the face is proper because S_B is not coplanar.

**Not redone.** The authors' enumeration of the polyhedra with 4 to 7 corners. The type counts they quote (1, 2, 7, 34) are the standard ones.

### Claim 3 (note 2, R40)
**Method.**
- My own code, mine/hull4.py: the decimal coordinates are read as exact fractions and scaled to integers. Facets are all 4-sets with the other points strictly on one side (Bareiss integer 5×5 determinants). A general-position test is run over all 5-sets.
- Sanity check: F = V(V − 3)/2 on cyclic shapes with V = 7, 8, 10.
- mine/check_neigh.py: neighbourliness, F = E − V, every triangle in exactly 2 facets, family checks, and an exact maximum over 0/1 choices (scipy.milp / HiGHS; the solution is checked again for edge-disjointness).
- mine/check_page2.py: the coordinates and families printed in note 2 itself, once with the decimal values and once rounded to integers·2^−40 (the facets are the same).

**Results.**
- In every file, no 5-set of corners lies in one hyperplane.

| V | file | what was checked | result |
|---|---|---|---|
| 9 | page = q_9_0_1_0 | F = 27, E = 36; family of 12, no pair twice | a Steiner triple system made of edge-disjoint 2-faces |
| 9 | q_9_0_2_1 | 9 faces, one corner per class of three | full Latin square of order 3, confirmed |
| 9 | q_9_0_3_1 | 9 faces, classes by residue mod 3 | full Latin square of order 3, confirmed |
| 12 | page = q_12_0_2_1 | F = 54, E = 66; 16 faces, one corner in each of {0..3}, {4..7}, {8..11} | full Latin square of order 4, confirmed |
| 12, 15, 18, 21 | all other rows | neighbourly; families of 17, 25, 20, 27, 24, 33 | all are face families, confirmed |

- New, EXACT: the true maxima for the same point sets.
  - Free family: 12 (V = 9), **18** (V = 12, two files), **27** (V = 15), 27 (V = 18), 33 (V = 21). So "18 in a first run, floating point only" is now an exact 18 on a neighbourly 12-corner shape.
  - Families with one corner in each class: 9/9, 16/16, 20/25, 24/36.
  - These are maxima for these point sets only, not over all neighbourly shapes.
- q_12_999_1_0 (not cited by the note) is not neighbourly (32 pairs missing), and its list of 19 contains non-faces.
- The authors' exact.py was read after my runs. It does the same check with the 2^−40 rounding. So R40 can be marked EXACT with two codes.

### R37 and what depends on what
- Prop 3+ (a), derived:
  - N ≤ |P||P′|, |P||B|, |P′||B|, because the pairs of the members are different.
  - A layer of k points has at least max(0, C(k, 2) − 3k + 6) ≥ k²/2 − 7k/2 missing pairs, for every k (Lemma 1, derived; other corners of W in the same hyperplane only enlarge the planar graph).
  - Summing and using a² + b² + c² ≥ ab + bc + ca ≥ 3N gives missing ≥ 3N/2 − 7V/2.
- Dependencies: Theorem R is used only in its own last sentence and in the "Reading" of section 4. Lemma 1, Cor 2, Prop 3, Prop 3+, Prop 4, Theorem 5, Cor 6, Cor 7 and Prop 8 use neither Theorem R nor the equivalence of note 2.

### Claim 4a (B186's improvement of Prop DP)
P688 gives only the statement, so I derived it myself.
- **Prop DP again.**
  - Splitting rule: deleting points keeps edges whose two ends remain, and families restrict to families.
  - (P0, P0′, B) gives at most 2n: the sum polygon conv P0 + conv P0′ (parallel planes) has at most 2n corners, and a corner of a Minkowski sum has only one decomposition.
  - (A, A′, B) gives at most k².
- **Improvement.** Apply R12 to (A, A′, B), with A and A′ the two planar sets in R12's own roles, and f0(conv A + conv A′) ≤ k²: the term is at most 8(k + 4n + 2√2·k√n). The middle terms (DP-a) give 8(k + 4n + 2√2·n√k) each. For k ≤ n the total is at most **122n + 68n√k**.
- Parallel cases (A ∥ A′, or A ∥ P0′) are handled by the corner-count argument above, with bound 2k or k + n.
- So DP-c's limit k ≤ n^(3/4) disappears: O(n^(3/2)) for every k ≤ n when A and A′ are planar.
- This rests on R12 (P680, not in my folder) and on its general-position hypotheses.

### Claim 4b (B187's inscribed family, R59)
- **No description.** My folder has no description of the construction beyond "two skew lines + hubs, hubs at nested scales" and the counts. The code is on the PC.
- **What the counts suggest (only an observation).** The point counts fit 2·2^m + h_m with h_m = (5/8)·2^m − 2m − 4 hubs, and the member counts follow M_(m+1) = 2M_m + (3/2)·2^m − 2. This hints at a recursive "two copies plus about 2m new hubs" design. It is a guess about their design.
- **Exactly checked: route 2's formula D** (mine/check_powerD.py, 2000 random rational instances, 0 mismatches): power = F + z(ds² − dt²) − ds², with min F as stated.
- **Derived from it: the hollow of one hub.** The hollow (the cavity: the Delaunay tetrahedra whose circumsphere contains the hub) is the ellipse (1 − z)(S − S0)² + z(T − T0)² < z(1 − z)(1 + S0² + T0²) + ds². Its half-axes are √z·ρ and √(1 − z)·ρ, with ρ² = 1 + S0² + T0².
- **My own heuristic (not a proof).** If the hollows do not overlap, the hub triangles are O(N). So an n log n family has to use overlapping hollows.
- **My float prototype** (mine/insc_proto.py: lattices of hubs at heights H/4^l) reached family/n of only 0.11 to 0.35, with no growth. It is not B187's design and is evidence of nothing.
- **Verdict:** NOT REPRODUCED.
- **The ledger overstates.** Section 4 lists "two skew lines + hubs, inscribed: only O(n) faces" as shown false by R59. Exact counts at finite sizes cannot refute an O(n) statement; R59 itself calls the growth a GUESS.

## 4. Not checked
- P672 section 4 (needed for Prop 1 of note 2): not in my folder.
- R12 / P680 (needed for claim 4a): read only.
- The authors' list of polyhedra with 4 to 7 corners.
- B187's construction and counts: no description, no code.
- Note 2 Prop 2 ("pieces"): not asked.
- Prop 4 and the float tables of note 1 section 6: not asked.

## 5. Files (all in /home/claude/rv/B200)
- NOTES.md, REPORT.md.
- mine/hull4.py: exact facets.
- mine/check_neigh.py: rerun with `for f in authors-files/density/dens3/q_*.txt; do python3 -I mine/check_neigh.py $f; done`. Log in mine/check_neigh.log; about 3 s in all.
- mine/check_page2.py: `python3 -I mine/check_page2.py`.
- mine/check_powerD.py: `python3 -I mine/check_powerD.py`.
- mine/insc_proto.py, mine/insc_single.py: float prototype only, e.g. `python3 -I mine/insc_proto.py 64 16 3`.
