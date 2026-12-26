# REPORT B202: finishing B195 (R17 exact split and closing lemma, P682a part 3, (MI), R51 chain form)

## 1. Summary
I checked the four items of TASK.md against the source texts that B195 lacked (AE13, A13, A12, AE12 with code, C12, B183's folder, helper 2a's folder) and the pages.
**R17's exact split holds in its strong form**: the walls of one fan that meet B(c, r2/2) are pairwise within beta0. I derived this from non-crossing within a fan and full chords, and checked the geometric step with my own exact program. So a bundle cluster has no transverse wall at scale r2/2. B195's weaker form is superseded: B195 did not have the non-crossing step.
**The closing lemma of P682c part 8 is false as stated.** Its key inequality needs the chord between two members to meet the hub border at an angle of at least phi0/4, and nothing proves this. I built an exact abstract configuration that breaks the conclusion: two hubs, parallel walls, no wall ends, and in every row a facing pair at distance 1/(2 rho).
The bundle count of part 8 is still true, but only because it is CLEAN step (4)'s own density count. The route through the closing lemma does not prove it.
**P682a part 3:**
- 3.1 (Prop 2 instance) is correct. I derived it and reproduced it exactly for n <= 20.
- 3.4: Lemma DC and its "also" part are correct as written in the page's min convention. **B195's sign repair there is itself wrong** (it is the max-convention version).
- The parts that rest on Lemma K, Prop C, A11's model and "epochs" stay READ ONLY. Those texts are still not in my folder.
**(MI)** is stated in B183/claim/1b-REPORT.md section 5. B195's exact M3 instance really contradicts it as written. I rebuilt it for n = 4 to 64: X(U) = 0, one hub, a family of n members, no switches and no wall ends.
The same instance does not contradict either repair in P684 section 6, because its parallelogram Q_gamma leaves U and holds (n - 1)^2 crossings. But the two repairs are different statements.
**R51:** two of B195's three missing conditions are needed for helper 2a's own text: the hemisphere and "each polygon used once". The fixed plane is needed too, with a simple remedy.
The "top branch" condition is NOT needed for 2a's form, which works pair by pair. It is needed only for B195's extra claim that the polygons of one hub are disjoint.
One more genericity condition is needed (b2 != p'2). My exact tests confirm each of these points. 2a's wording needs to change; none of 2a's numbers depends on it.

## 2. Verdicts
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1a exact split, strong form: walls of each fan meeting B(c, r2/2) pairwise within beta0; then either every pair crosses in B(c, r3/2), or all walls are within 4 beta0 of f, with no transverse wall | AE13 sec. 0 (one line), ledger; used in P682c part 8 | **CORRECT** (at scale r2/2) | derived; geometric step recomputed (t1_dichotomy) | two full chords of one fan at angle >= beta0 would cross within r3/3 of c; B195's "< tau0 transverse walls" is superseded |
| 1b closing lemma: "consecutive members of one F1-cell that do not face away are >= T apart, up to C(rho T + c0)^2 E" | AE13 sec. 4 = P682c part 8 | **WRONG as stated** | derived the failing line; exact counterexample (t1_closing_counter) | "Sum j_c sin >= abs(grad g_c) sin(phi0/4)" needs a chord angle >= phi0/4 to the hub border; short chords run nearly along it |
| 1c closing lemma, other steps | same | Lemma J + (J1) step CORRECT; gradient comparison CORRECT WITH REPAIR; "near-parallel" class and Tube step UNCLEAR | derived | repair: cite P677 Step 5(c) first half (true for every regular member); gamma = 5 beta0 + 2/R2 unexplained; Tube Lemma (b) needs bundle walls on both sides over length T |
| 1d bundle count "<= C rho L^2/T + C(H + E)" | P682c part 8 | conclusion TRUE; proof via 1b FAILS | derived | it is CLEAN (4)'s count N_bun <= (kappa/10) rho^2 L^2; part 8's derivation also has an extra C rho L, absorbed |
| 2a 3.1 Prop 2 instance: relaxation 3n^2/4 + n/2; only row n/2 in the window, n - 1 arcs | P682a part 3 = AE12 3.1 | **CORRECT**, REPRODUCED | derived (R > ~9.4 n suffices) + recomputed n = 6..20, perturbed too | exact cell sets c - a in {k, k + 1}; v_(k+1).nu beats v_k.nu for k < n/2 |
| 2b whole-sphere count O(n) (FLOAT in AE12) | AE12 sec. 2 | order REPRODUCED, numbers NOT REPRODUCED | recomputed exactly with perturbation | 21-22, 30, 38-39, 46-48 against 24, 28, 39, 47; the instance is degenerate, so counts depend on the perturbation |
| 2c 3.3 relabelling: PROVED part; bound 2 + 2K; Sum a'_j rho_j ~ n^2 log(1/eps) | P682a 3.3 | CORRECT given A11 Cor 1.1; model and "epochs" READ ONLY | partly derived | Fact F derived (see 2d); A11's model is not in my sources |
| 2d 3.4 Lemma DC and "also" part (G convex, zero at the ends, positive inside) | P682a 3.4 | **CORRECT as written** (min convention), REPRODUCED; B195's sign repair WRONG | derived + recomputed (t2_lemmaDC_sign) | 1080 components of {G > 0}: all contain a kink of h_K; control {G < 0}: 130 of 223 do not |
| 2e 3.4 "side F-wall crossed t times needs >= t/2 - 1 F'-walls" | P682a 3.4 | CORRECT | derived (from Fact F as derived) | floor((t - 1)/2) inner components, one crossing each |
| 2f 3.4 reduction (gaps crossed only by side walls; (H) fails at density n^2/R^2) | P682a 3.4 | READ ONLY | read | rests on Lemma K and Prop C, not in my sources |
| 3a (MI) as written | B183/claim/1b-REPORT sec. 5; P684 sec. 6 | **WRONG** (B195's example REPRODUCED) | rebuilt exactly, n = 4..64 (t3_MI) | X(U) = 0, H = 1, Sw = E = 0, family n |
| 3b P684 sec. 6, "false unless Q_gamma in U" with its two repairs | P684 sec. 6 | CORRECT; the repairs need a choice | recomputed | Q_gamma leaves U and holds (n - 1)^2 crossings (R_gamma: n(n - 1)/2) |
| 4a 2a's per-pair correspondence (segment of p meets int R(p', b) iff member) | 2a REPORT (2) | CORRECT for witnesses with y3 > 0, b2 != p'2, P in x2 = 0 | derived + recomputed (t4_chain) | 258 of 260 instances equal in both hemispheres; the 2 others are exactly the b2 = p'2 cases |
| 4b "best flat P = one convex chain stabbing m^2 polygons, matching per segment" | 2a REPORT (2); P684 table; ledger R51 | **NEEDS REWORDING** (CORRECT WITH REPAIR) | derived + recomputed | missing: second hemisphere (lower chain), fixed plane, each polygon once, b2 != p'2; NOT missing: the branch condition |

## 3. Details
**Words.** Fan = family of walls (F1 = P-walls, F2 = P'-walls). Hub c: concave piecewise linear g_c, D_c = {g_c >= 0}. A member is an exposed point of a hub border in an open overlay cell.
r2, r3 = R2/rho, R3/rho, with r3/r2 fixed; sin beta0 = 3 r2/r3. A cluster = fat regular members in one grid disc of diameter r2/2 (centre c), with inner normals in one sector.

**1a (derived).**
1. Every member of a cluster is good: no wall end within r3. Also abs(m - c) <= r2/4, so B(c, r3/2) lies in B(m, r3).
2. Hence every wall meeting B(c, r3/2) is a full chord of it. Take two walls of ONE fan that meet B(c, r) (r = r2/2) at angle beta. Their lines meet at distance <= r/sin(beta/2) <= 2r/sin beta from c.
3. If beta >= beta0, that distance is <= r3/3 < r3/2. The point lies on both full chords and is not a wall end, so the two walls would cross. Walls of one fan do not cross. So all such pairs are within beta0.
4. Let f1, f2 be the directions of the two fans at c. If angle(f1, f2) >= 3 beta0, every F1-wall and every F2-wall meeting B(c, r) are >= beta0 apart, so they cross in B(c, r3/2). Then X_cl >= a a', which is stronger than A13's a a'/16.
5. Otherwise every wall of both fans meeting B(c, r) is within 4 beta0 of f = f1. So no wall meeting B(c, r2/2) is transverse.
Limit: walls that meet B(c, r3/2), or B(m, r3), but not B(c, r2/2) can still be transverse. The closing lemma deals with such walls, at distance up to T.
Recomputed: t1_dichotomy.py. Of 36 000 random rational pairs with sin >= 3r/R, all meet strictly inside B(c, R) (worst abs(x)^2/R^2 = 0.31). In 800 greedy non-crossing families, no pair reaches sin >= 3r/R. Control (threshold r/(4R)): 485 pairs meet outside the disc.

**1b (failing line and counterexample).**
- The line "F1-cells are convex, so ... Sum over F2-walls V on the chord of j_c(V) sin angle(V, chord) >= abs(grad g_c(m)) sin(phi0/4)" is not proved.
  - What follows from concavity is Sum >= grad g_c(m).u (u = the chord's unit direction). That is >= abs(grad) sin(phi0/4) only if the chord meets the hub border at m at an angle >= phi0/4.
  - This holds when the chord is close to the bundle direction f. It fails for consecutive members at a distance comparable to the cell width: within a cluster, member differences lie within 2 eta of the hub's tangent line (P677 Step 4).
- Counterexample (t1_closing_counter.py, EXACT; abstract local-T* model):
  - Walls: F1 at y = k and F2 at y = k + 1/2, all full horizontal lines, so E = 0 and X = 0.
  - Hubs: g = x - phi(y) with phi convex, a kink at every wall and constant jumps, so (J1) holds with delta = 1. Hub c has large kinks a at F2-walls; hub d has large kinks a at F1-walls.
  - In every row, m = (phi_c(k + 3/8), k + 3/8) and m'' = (phi_d(k + 7/8), k + 7/8) are both exposed and consecutive in the F1-cell, in different F2-cells, with m facing m''. Their distance is about 1/2, and sin^2(chord, tangent) = 4e-7 (a = 1e-3) or 4e-11 (a = 1e-5).
  - The family has 2K members. For small a the members are good, regular and fat, and they form a bundle cluster.
  - The lemma allows no such pair (E = 0). So the lemma is WRONG as stated.
- A possible restriction (mine, UNREVIEWED): keep only chords at angle >= phi0/4 to the hub border at m, and count the short chords separately. I did not finish that count.

**1c.**
- Lemma J and (J1): j_c(V, x_t) <= j_c(V, z)/delta = abs(g+(z)) sin theta_V/(delta sin phi-) <= 2 abs(grad g_c(m)) theta_V/(delta sin(phi0/2)), with Sum theta_V <= tau. Derived.
- The factor 2 needs P677 Step 5(c), first half: no wall crosses the window arc of a REGULAR member at an angle < phi1, so abs(grad) changes by a factor <= 2. That part does not use thinness. This is my repair by citation.
- The class "angle <= gamma = 5 beta0 + 2/R2 to the chord" presupposes that the chord lies within beta0 + 2/R2 of f. That is not derived.
- The Tube Lemma (b) (A12 sec. 5, with AE12's repair gamma + 4 tan theta and the outer gaps) confines a transverse wall only between two near-parallel same-fan walls that are full chords on both sides. Over a stretch of length T >> r3 this is not given, for example for a wall beyond the outermost bundle wall.

**1d.**
- Given the T-separation, the bundle count follows: between two back-to-back pairs there is a facing pair, so members per cell are <= 2 length/T + C; the number of F1-cells is <= C(rho L + c0 + E).
- The result is C rho L^2/T + C rho L + C(E + c0), and C rho L <= rho^2 L^2/Z.
- Since 1b fails, this route fails. The conclusion "(small) rho^2 L^2 + C(H + E)" is true anyway, because it is Theorem 2.3's own N_bun <= (kappa/10) rho^2 L^2.

**2a (Prop 2 instance).** I took the instance from AE12's report and from the header of AE12/prop2_exact.py; there is no other statement of it. I read that file before writing my code, which uses a different method (all cell conditions against all points).
- In cell (a, c) of row k: R v_k.nu = LHS = -2 s_a x1 + 2 s_c x2 + s_a^2 - s_c^2, with abs(LHS) < 3 on the unit square. So x2 - x1 = c_k - d_k LHS/R, where d_k = 1 + c_k^2 <= 1.5625.
- (a) Relaxation, by the intermediate value theorem on the anti-diagonal: exactly the cells with c - a in {k, k + 1} are met (R > ~9.4n). The diagonal ones give sum_k (n - abs k) = 3n^2/4 + n/2, a linear family.
- (b) True M3, rows k < n/2: v_(k+1).nu > (1/n - 3 d_k/R)/d_(k+1) > 3/R > v_k.nu, so p_k is not the minimiser and the row is empty.
- (c) Row n/2: all lower rows are below by about (k - j)/(n d_j), so its n/2 + (n/2 - 1) = n - 1 cells are true arcs.
- Recomputed (t2_prop2.py):
  - n = 6, 8, 10, 12, 16, 20: 30, 52, 80, 114, 200, 310 diagonal cells present; all relaxed incidences = diagonal + (k + 1)-diagonal (for example 59 at n = 6); true arcs only in row n/2, n - 1 of them.
  - The same holds for n = 8, 12, 16 with a random rational perturbation of the v_k, and for R = 16n and R = 2n.
- Whole sphere (t2_sphere.py, strict exact hull edges, rational perturbation 1e-7): 21/22, 30/30, 38/39, 46/48 members for n = 8, 12, 16, 20 (two seeds). Row n/2 always has 2n - 1 members, as in AE12's FLOAT run.

**2d.** The page uses the min convention, where U = {h_K > h_B}. Where h_K is affine, G = h_K - h_B = affine - concave is convex: zero at both ends and positive inside is impossible. So the page is right.
- B195's "G is concave, use h_B - h_K" is the max-convention reading; it does not apply to this page.
- B195's other remark stands: for a wall segment that may end inside U, the component must have both ends on bd U.
- Fact F (not stated in my sources) in the form used: on a P'-wall, h_P' is affine along the wall, so each such component contains a P-wall crossing.

**3.** (MI), quoted from 1b-REPORT sec. 5:
"Window U; all walls of both fans are straight full chords of U with directions in an angle of width alpha around f, except a set of bad walls. ... Wanted: members on transverse pieces <= kappa X(U) + C(kappa)(H + Sw + E)."
- My t3_MI.py uses the max convention (as P680c/P684 do; in the min convention the same points have one wall only).
  - P = {(i, 0, -i^2)}, P' = {((2j + 1)/2, eps (2j + 1)/2, -((2j + 1)/2)^2)}, eps = 1/(100n), b = (0, 10^6, -10^4).
  - Window U = [-1, 2n + 1] x [-1/(4 eps), 1/(4 eps)].
- Results for n = 4, 8, 16, 32, 64: 2(n - 1) walls, all full chords of U, within angle eps of vertical; X(U) = 0; 2n - 1 member cells on one hub; largest family n; one transverse piece; H = 1; Sw = E = 0.
- So the right side of (MI) is C(kappa) and the left side is n: (MI) as written is false, for every alpha >= eps.
- Q_gamma is about 2n/eps high, against a window height of 1/(2 eps). It holds (n - 1)^2 crossings, and the triangle (x, y, c1) holds n(n - 1)/2.
- **Meaning for P684 sec. 6.** Its line "(MI) as written is false unless each Q_gamma lies in the window" is right, and now holds in exact M3. The two repairs it offers are not the same:
  - "Require Q_gamma in U" leaves long transverse pieces (extent > alpha diam U) unpaid, like this one. That is the density term Lam/(r sin alpha) of Cor 1b-1.
  - "Count X on the union of the Q_gamma" keeps every piece. But it counts crossings far outside U, possibly many times over nested windows, and Lemma CC needs the walls in the angle on all of Q_gamma.
  - P684 should name one of them as the open statement, and should not present the repaired (MI) as a single inequality.

**4.** 2a's statement, derived:
- With p2 = 0, p.y = p1 s + p3. On C_p' n C_b the map (s, h) -> (s, (b - p').y) is affine with determinant b2 - p'2. So (p, p', b) has a witness with y3 > 0 iff the open chain segment of p meets the open image polygon. This works pair by pair, on both branches.
- Recomputed (t4_chain.py: strict exact hull edges with the hemispheres of each normal cone, against 2a's form computed geometrically from clipped polygons and segments). Seed 7, 200 instances with sizes 6, 5, 5:
  - 1815 members: 702 have witnesses only in y3 < 0, 376 in both hemispheres. Both branches occur: 574 upper members with b2 > p'2 and 538 with b2 < p'2.
  - The two forms agree in 198 of 200 instances; the 2 others are b2 = p'2.
  - 362 upper and 337 lower polygons are met by two or more segments, and 308 pairs have incidences in both hemispheres. Polygons of one hub overlap 812 times across branches and never on the same branch.
  - Seed 8 (60 instances, sizes 8, 6, 6): 60 of 60 agree.
  - Shift control (100 instances, P in x2 = c0 != 0): the x2 = 0 polygons are wrong in 72 cases; after translating B by -(0, c0, 0), in 0.
- **Proposed wording (mine):** "For fixed P', B in general position (b2 != p'2) and P in the plane x2 = 0 (any plane can be brought there by a linear map of all three sets, or a common translation of P and B):
  - the members with a witness y3 > 0 are the incidences of the upper chain g+(s) = max_p (p1 s + p3) with the m^2 convex polygons R+(p', b);
  - the members with a witness y3 < 0 are the incidences of the lower chain g-(s) = max_p (p1 s - p3) with the polygons R-(p', b) of the chart (s, h, -1).
  - A family uses on each segment a matching, and each pair (p', b) at most once over both chains.
  - So the best flat P of size N is a convex polygon whose two chains stab two systems of m^2 polygons; one chain alone gives the optimum up to a factor 2."
  B195's "factor of at most 4" should be 2 here: the branch split is not needed in 2a's form.
- 2a's searches do not use the chain form. gen, pgen and verify2/exact.py test triples in all directions with full family packing; bestp.cpp tests all directions with all three pair conditions, but was never run.

## 4. Not checked
- Lemma K, Prop C (proof), A11's model and "epochs", R12a: still not in my folder. So 3.3's model part and 3.4's reduction stay READ ONLY.
- E12's own Prop 2 text: absent. I used AE12's description of the instance.
- Whether part 8's bundle count can be rescued through the closing lemma restricted to long chords, with a separate count of short chords: not done.
- 2a's search numbers (its families): not re-verified. They do not depend on the chain form.
- Authors' code: AE12/prop2_exact.py was read before my code, because it holds the only definition of the instance. I read 2a's verify2.py, exact.py and bestp.cpp only after my t4 run. All other code is my own. B183's and AE13's code were not run.

## 5. Files (all in /home/claude/rv/B202/code; Python 3, exact Fractions or integers, run with python3 -I, one process at a time)
- t1_dichotomy.py SEED TRIALS: two-lines bound and non-crossing families. Runs `1 20000`, `2 20000` (under 2 s each). Log: t1_dichotomy.log.
- t1_closing_counter.py K a_num a_den e_num e_den: the counterexample to the closing lemma. Runs `12 1 1000 1 10000`, `40 1 100000 1 1000000`. Log: t1_closing_counter.log.
- t2_prop2.py n [R_factor] [pert]: the Prop 2 instance (relaxation and window). Log: t2_prop2.log (n = 6..20, perturbed, R = 16n and 2n; under 10 s in all).
- t2_sphere.py n seed: whole-sphere exact count. Log: t2_sphere.log (n = 20 takes about 2 min).
- t2_lemmaDC_sign.py SEED TRIALS: sign of the Lemma DC "also" part, with control. Log: t2_lemmaDC_sign.log (`1 300`, `2 3000`).
- t3_MI.py n...: the (MI) instance. Log: t3_MI.log (`4 8 16 32 64`, under 1 s).
- t4_chain.py SEED TRIALS N m [shift]: hull members against 2a's chain form. Logs: t4_chain.log (`7 200 6 5`, `8 60 8 6`, `9 100 6 5 shift`; written before the overlap counter was added) and t4_chain_overlap.log (`7 200 6 5` with the overlap counter, 10 s).
- NOTES.md (notes after each task) and this REPORT.md.
