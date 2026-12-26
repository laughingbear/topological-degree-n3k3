# B193 REPORT: cold review of R53, R62 and R74 (2026-12-25)

## 1. Summary
I checked three things:
- the corner identity and Theorem 2 of P686 §4 (R53);
- the identity (4.1) and Theorem D of P692 §4, with the conclusion drawn from them (R62);
- B192's counting lemma 2a + 3b = k − 3 and the "impossible half" of the degree-8 fan-shape statement (R74).

I derived every step again by hand. I also tested every equation and inequality with my own exact programs (integer determinants, fractions), written from the statements; there were no authors' files in my folder.

**Bottom line: all three claims are true.** I found no wrong line. There are two small weak spots, both in Claim 2:
- (i) P692's reason for Σ_s I_s/s ≤ M is not enough by itself. My repair: each missing edge is destroyed at most once while the shape grows.
- (ii) The ledger's "at every size" should read "at every size ρV, ρ fixed" (this is P692's own wording); for sizes o(V) nothing follows.

P686's proof of Theorem 2 leaves out three easy steps; I supply them. The hypothesis V ≥ 7 for I ≤ 3M is needed: at V = 6 a missing edge can be new for 4 corners (seen in my data).

## 2. Verdicts
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1a. identity w_v = (m_v − 2 − q_v)/2 + (N1 − N3)/2 | P686 §4, R53 | **CORRECT**, REPRODUCED | derived (incl. w_v = W_v(u), P686 step 2); recomputed at 11,196 corners | Euler counts of the hole ball + side rule for border/inner triangles |
| 1b. Theorem 2: 4d ≤ E − 2V + I + E3 + q/2 (d ≥ 0) | P686 §4, R53 | **CORRECT**, REPRODUCED | derived; recomputed on 1170 maps (smallest slack 2) | N1 ≤ q_v + n_3 + n_4 ≤ q_v + ℓ_v + 2i_v − 2; three easy steps left out by the page |
| 1c. I ≤ 3M for V ≥ 7 | P686 §4, R53 | **CORRECT**, REPRODUCED | derived (my own two-tetrahedra argument); recomputed (largest multiplicity 3 for V ≥ 7; 4 occurs at V = 6) | the projected point lies in two different tetrahedra of 4 other corners |
| 2a. 2H + even = 8D + I − V, D = A_1 + q/2 ≥ 0 | P692 (4.1), R62 | **CORRECT**, REPRODUCED | derived (10-row table checked by hand); recomputed at every u in 1170 maps | chain identity K(P) − K(P−v) = Σ∂(v∪T) + sign table |
| 2b. D_s − D_(s−1) = (even_s + s − I_s)/(2s) | P692 Thm D, R62 | **CORRECT**, REPRODUCED | derived; recomputed for every subset of 46 shapes (V = 7..12) | Σ_v D(P−v) = (V−4)D + H, plus (4.1) |
| 2c. "near 1/6 the product rule holds for almost all pairs at every size" | P692 Consequences (ii), (iii), R62 | **CORRECT WITH REPAIR** | derived; heredity and monotonicity recomputed | right for sizes ρV (error O(η/ρ²)); the stated reason for Σ I_s/s ≤ M is incomplete |
| 3a. counting lemma 2a + 3b = k − 3 | B192 §3, R74 | **CORRECT**, REPRODUCED | derived; side-sign facts recomputed on 7403 real edges, k = 3..12 | λ of a fan pair = the signs of the triangle's sides; a diagonal is negative exactly once |
| 3b. impossible half at k = 8 (only 3 fan classes pass) | B192 §3, R74 | **CORRECT** (real shapes), REPRODUCED | derived; own enumeration of all triangulations k = 4..11; hill-climb SEARCH as a control | 2a + 3b = 5 forces a = b = 1; exactly 3 of 12 classes admit it |
| 3b′. the same "with free point signs" | B192 step 1 | READ ONLY | read | I did not derive the oriented-matroid form of step 1 |

## 3. Details
### Claim 1 (P686 §4)
**Setting and hidden conditions.**
- All points are corners and in general position (no 5 on a hyperplane).
- The vectors are in general position (no 4 dependent).
- u is generic: no det(C_a, C_b, C_c, u) = 0. This is what makes ū generic modulo C_v.
- Signs: orientation × det. "d ≥ 0, otherwise reflect" means q is counted for the sign of d. The identity itself does not change under the global flip (p ↔ q, N1 ↔ N3, w ↔ −w).

**Steps derived.**
1. *The hole.* N_v is the set of facets of conv(P−v) visible from v. It is a 3-ball whose boundary is the link of v, with no inner corner, because every corner of P stays a corner. Euler's formula and 4|N_v| = 2(inner triangles) + (2m_v − 4) give:
   - |N_v| = m_v − 3 + i_v;
   - inner triangles = m_v − 4 + 2i_v.
2. *Sides.*
   - A border triangle τ: the face v + τ of S = v ∪ T is the K-tetrahedron v + τ, with the same outward side, so λ = its sign.
   - An inner triangle lies in two hole tetrahedra on opposite sides, so it is positive from exactly one side.
3. *W_v(u) = Σ c(T)* (P686 step 2).
   - Modulo C_v, the condition "c_j > 0 for j ≠ v" says that ū lies in the cone of the projected triangle.
   - link(v) = ∂N_v as chains, and inner triangles cancel.
   - For one T the signed count is constant. It equals the common value of the four λ_i if the projected vectors span positively; by Cramer, that happens exactly when all (−1)^i det(T−i) agree. Otherwise it is 0. So it equals c(T).
4. *The identity* is pure counting once w_v = N4 − N0: Σ_a a·N_a = p_v + m_v − 4 + 2i_v and p_v = 2m_v − 4 − q_v give 2(N4 − N0) = m_v − 2 − q_v + N1 − N3.
5. *Theorem 2.*
   - 8d = 2Σw_v − (A_1 + A_3) and A_1 + A_3 ≥ −q, so 4d ≤ Σw_v + q/2.
   - A tetrahedron with a(T) = 1 and at least two border triangles has a negative border triangle. Each border triangle lies in exactly one T. So N1 ≤ q_v + n_3 + n_4.
   - n_3 + 2n_4 = n_1 + 2n_0 + 2i_v − 2: this is Σ(j − 2)n_j with the counts of step 1.
   - **Omitted on the page, supplied here (no repair needed):**
     - (a) n_1 ≤ ℓ_v. A T with three border triangles at the apex a closes the cycle around a in the link, so va has degree 3; and a determines T.
     - (b) n_0 = 0 unless m_v = 4. A closed surface inside the link sphere is the whole sphere. The case m_v = 4 is checked directly.
     - (c) n_3 + n_4 ≤ n_3 + 2n_4.
   - Summing w_v ≤ (m_v − 4 + ℓ_v + 2i_v)/2 over the corners gives the theorem.
6. *I ≤ 3M (V ≥ 7), my argument.*
   - If ab is not an edge, project along ab. The point p = π(a) lies in the interior of a projected tetrahedron of 4 other corners (Carathéodory, plus "segment meets conv(rest) ⟺ non-edge").
   - Take a 5th corner r: the ray from π(r) through p leaves the tetrahedron through a triangle. So p lies in a second tetrahedron, r + 3 of the old corners.
   - A corner whose removal makes ab an edge lies in all such 4-sets, so there are at most 3 such corners. No condition beyond general position is needed.

**Recomputed (`work/test12.py`).** 1170 maps on shapes with 6 to 14 corners: random points on a sphere and in a cube, cyclic and perturbed cyclic; random, trigonometric and climbed maps; 3 directions each. Every equation and inequality above held exactly, at every corner and every u.
- The N1 bound was tight at 680 of 11,196 corners.
- Theorem 2 had smallest slack 2. The largest |d| was only 15, so near-extremal maps were not tested.

### Claim 2 (P692 §4)
- **(4.1).**
  - D = ½#(positive, odd number of negative coefficients) + ½#(negative, even). This uses A_1 = A_3, which holds because A_1 does not depend on u.
  - D(P) − D(P−v) = Σ_T g(v,T) + (q_v − #{λ_v > 0})/2.
  - Summing over v: H = 4A_1 − Σ(g − ½[λ_v>0]).
  - Table: g − ½[λ_v>0] = (a − 3)/2 + ½[number of positive λ even], checked in all 10 cases.
  - Σa − 3·#pairs = V − I − 4q, with E = p + q + V.
  - Result: 2H + even = 8D + I − V.
- **Theorem D.** Σ_v D(P−v) = (V − 4)D + H, because the tetrahedra of K away from v keep their orientation on P − v. For the averaged form: a random s-set with a random corner removed is a random (s−1)-set. Valid for s ≥ 6.
- **Conclusion.**
  - Σ_(s=6..V) even_s/s = 2(D_V − D_5) − (V − 5) + Σ I_s/s ≤ 2D + M ≤ 12ηV², using the gap identity (3D + M ≤ 12ηV²; recomputed exactly).
  - **Gap:** "Σ I_s/s ≤ M since a smaller shape misses only edges that P misses" gives only about 3M/2.
  - **Repair (mine, unreviewed):** grow the shape by random corners. I_s/s is the expected number of edges destroyed by the s-th corner. A destroyed edge is a non-edge of P that is never created again, so Σ_s I_s/s ≤ M.
  - **"Every size"** (derived): a pair (v,T) of Q is a pair, with the same λ, of every Q′ with v ∪ T ⊆ Q′ ⊆ Q. So even_s/(s)_5 cannot increase with s, where (s)_5 = s(s−1)(s−2)(s−3)(s−4). Summing over [s0/2, s0] gives even_(s0) ≤ about 62ηV², which is a share O(η/ρ²) of the pairs at size s0 = ρV.
  - So the conclusion holds for sizes proportional to V. The ledger's "at every size" is too strong for sizes o(V).
  - "Odd number of positive λ" = "χ(S) = product of the five φ(S−i)". This does not depend on the order of S, but it fixes an orientation convention, which the page leaves implicit (with mine the constant is +1 in all tested pairs).
- **Recomputed.**
  - (4.1), Theorem D (with D(P−v) recomputed from P − v), D ≥ 0, the term-by-term form of D and the gap identity, in all 1170 maps.
  - Over all subsets of 46 shapes (`work/test_avg.py`): Theorem D for each subset, the averaged identity, 594,117 heredity checks, Σ I_s/s ≤ M, and the monotonicity. No failure.

### Claim 3 (B192 §3 hand proof)
- **Step 1.** Modulo the span of v̂, û (homogeneous coordinates), the other corners form a pointed 3-cone whose extreme rays are the link corners in cyclic order. So χ(v,u,x,y,z) is + for every cyclically ordered triple, after choosing the direction of the cycle. Derived for real shapes; the oriented-matroid version is read only.
- **Step 2.** λ_x = χ(v,u,y,z,x)·φ(v,u,y,z) = [yz], and likewise λ_y = [zx], λ_z = [xy].
  - Border sides carry the ring facet's sign, because the facet vu i i+1 has inner point x.
  - A diagonal is traversed in opposite directions by its two triangles.
- **Step 3.** The patterns give 0, 2 or 3 negative sides. With a positive ring the diagonals are exactly the negative sides, so 2a + 3b = k − 3. In general: negative sides = k − 3 + negative ring facets.
- **Step 4.** At k = 8, (a,b) = (1,1). My enumeration of all 132 triangulations (12 classes) leaves exactly (1,2,2,3,1,3,1,5), (1,2,4,1,3,1,3,3) and (1,3,1,4,1,3,1,4), as claimed. At k = 10, 32 of 82 classes pass, as B192 says.
- Condition (i) enters only through the forced fan, which is R74's PROVED part.
- **Recomputed on 7403 real edges (k = 3..12)**, with both ends joined to all corners and 3 random maps each (44,418 fan checks, no failure):
  - the fan is a triangulation of the link polygon;
  - χ is constant on cyclically ordered triples;
  - λ equals the side sign;
  - border sides equal ring signs;
  - diagonals are opposite in their two triangles;
  - the counting identity holds.
- **Control search** (SEARCH, proves nothing alone):
  - the two failing degree-8 classes seen never reached cost 0;
  - the passing class (1,2,2,3,1,3,1,5) did. That is a real exact shape with vectors for which ring + full fan holds, re-verified exactly.

## 4. Not checked
- The oriented-matroid ("free point signs") form of B192's step 1, and every SEARCH and SAT statement of R74: the possible half, the 287 of 294 edges, the costs.
- R52 and R61 themselves, beyond the steps that Claims 1 and 2 use (I did re-derive P686 steps 1 to 3 and the gap identity).
- Near-extremal maps: the largest |d| in my tests was 15 at V = 14. The tests are of identities and inequalities on generic data, not of sharpness.
- Shapes with more than 14 corners (subset averages: up to 12).
- Lean files and the literature.

## 5. Files (all in `work/`; run with `python3`, from `work/`)
- `geo.py`: exact determinants, facets, orientations.
- `analyse.py`: holes, λ, W_v, all corner quantities, with asserts.
- `test12.py` (args: seed, number of shapes, kinds, V min, V max, maps per shape, climb steps). Runs: `11 240 sphere,cube,pertcyc 7 13 3 150` (run_A.log), `12 90 cyclic,pertcyc 8 14 3 150` (run_B.log), `21 60 sphere,cube,cyclic 6 7 3 0` (run_C.log); per-map results in `log_test12_seed*.json`.
- `test_avg.py` (seed, n, V min, V max): `7 40 8 10` and `8 6 11 12` → test_avg.log.
- `tri.py` → tri.log.
- `claim3geo.py 2 400 pertcyc,sphere,cyclic,cube 9 15` → claim3geo.log.
- `claim3search.py 2 120 15000` → claim3search.log.
- `trig.py`, `anneal.py`: experiments to find large-degree maps (not needed for any verdict).
