# Cold review B195: first-way results still marked UNREVIEWED (P682c part 8, P682a parts 2-3, P680c part 9, P684)

## 1. Summary
I checked the five claims of TASK.md against the pages in my folder only. Two things hold up well, both derived again by hand and
recomputed with my own exact code: the plane-picture conditions and the slope rule (claim 3), and the "stronger form" of Theorem S (claim 5).
The corner form of Lemma AA and the two additions of reader LT (claim 2) also follow, given the reviewed Lemma AA and local T*.
The chain form of R51 (claim 4) has **no argument in P684**: there is only one line in the table. It does follow from Lemma 5 of P680c part 10,
but only with three conditions the line leaves out: one hemisphere and one branch, a fixed plane for P, and each polygon used once.
My exact tests reproduce the correspondence it rests on (200 of 200 instances).
The "exact split" of R17 (claim 1) cannot be checked: its derivation (AE13 sections 1 to 3) is not on the page. The strong form,
"all walls aligned, no transverse wall", does not follow from the dichotomy that is on the pages (P682c Prop 2.2). The form I can derive allows a
bounded number of transverse walls. B183's counterexample to (MI) is real: I built it in an exact M3 configuration (0 crossings in the window, a family of n members on one hub).
But (MI) itself is not stated in my pages.
Small errors: a side example in P680c 3.1 that is not a crossing; a factor in the row bound of P682c part 8; sign words in P682a 3.4.
None of this changes a ledger status, apart from the repairs listed below.

## 2. Verdicts
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1a "exact split" (all walls cross nearby, or bundle with no transverse wall) | P682c part 8 (ledger R17) | **UNCLEAR** | derived the 3/4-form from part 7; split itself absent | derivation not on the page; the 3/4-form gives "< tau0 transverse walls", not "none" (my repair) |
| 1b row bound | P682c part 8 sec. 4 | CORRECT (with remark) | derived | per-cell bound sums to cells + 4X + E, the stated cells + 2X + E needs the sharper (X + E)/2 per cell |
| 1c closing lemma, bundle count | P682c part 8 sec. 4 | READ ONLY (partly derived) | skeleton and counting derived; Lemma J, (J1), Tube Lemma only read | key step uses lemmas not in my pages |
| 1d parallelogram model | P682c part 8 | not a claim (GUESS) | read | later excluded in one window by P684 (Fact 1b-4, Theorem S Cor. 3) |
| 2a Lemma AA, corner form | P682a part 2 (R18) | **CORRECT** | derived (T* as black box) | the inner ring circle costs one more (H) count; the rest is AA's proof |
| 2b T* with (H) on segments and circles, (a) and (b) | P682a part 2 | CORRECT; list of (H)-uses READ ONLY | derived (a), (b) | P677 not available for the full list |
| 2c 3.1 Prop 2 instance | P682a part 3 | NOT CHECKED | — | its statement is "above", not on my pages |
| 2d 3.3 relabelling | P682a part 3 | READ ONLY | one line derived | rests on A11, Fact F, R12a |
| 2e 3.4 Lemma DC | P682a part 3 | CORRECT (generic position) | derived | — |
| 2f 3.4 "every component of l ∩ U holds a crossing" | P682a part 3 | CORRECT WITH REPAIR | derived | wrong sign words (G is concave; use h_B − h_K); both ends of the component must be on bd U |
| 2g 3.4 reduction, assessment | P682a part 3 | READ ONLY | read | rest on Lemma K, Fact F, Prop C, Tube Lemma |
| 3a Prop R, necessity of R1 to R4 | P680c part 9 3.1 (R30) | **CORRECT**, REPRODUCED | derived + recomputed | 572 top crossings, 0 failures |
| 3b Prop R, sufficiency | P680c 3.1 | CORRECT WITH REPAIR | derived + local reconstruction recomputed | needs a simply connected domain (my repair; true for Phi(top region)) |
| 3c bend formulas | P680c 3.1 | CORRECT, REPRODUCED | derived + recomputed | — |
| 3d example "(−1,2) against (0,1) violates 3.2" | P680c 3.1 | **WRONG** (example only) | derived | it is not a crossing (V stays above W); valid example: (0,2) against (1,3) |
| 3e slope separation 3.2 | P680c 3.2 | **CORRECT**, REPRODUCED | derived + recomputed | exact formulas for all four slopes |
| 3f lattice 3.4 | P680c 3.4 | r = 1: CORRECT given the lattice facts; rest READ ONLY | partly derived | — |
| 4 chain form of R51 | P684 table (no proof); P680c Lemma 5 | **CORRECT WITH REPAIR**, REPRODUCED | derived from Lemma 5 + recomputed | missing conditions: one hemisphere and top branch (only 250 of 854 members), fixed plane, each polygon once |
| 5a Theorem S, stronger form | P684 sec. 1 / table | **CORRECT** | derived | only Step 2 uses members, and only along one arc |
| 5b B183 on (MI) | P684 sec. 6 | counterexample CORRECT, REPRODUCED; "(MI) as written" UNCLEAR | built exactly | (MI) is not stated in my pages |
| extra: Theorem S in local form (B183) | P684 sec. 6 | CORRECT | derived | V ≤ 4A + 3a′_U + 1 checked term by term |

## 3. Details
**Words.** Chart y = (s, h, 1). K = conv P + conv P′, its corners k = p + p′. A cell label is kappa = (k1, k2). The top region is where k2 > 0.
Phi(s,h) = (s, h_K(s,h)) = (s, c). A wall W is the line d·(s,h,1) = 0, where d is the corner jump from below to above (above = larger h).
t_W = d2 > 0 is its jump, and w_W = −d1/d2 is its slope in (s,h).

**Claim 3 (P680c part 9).** *Necessity.* On a cell, c = k·y, and along W h = w s + beta, so the (s,c)-slope of W is kappa1 + kappa2 w (R3).
The two cells agree, because the jump is d = t(−w, 1, −beta) (R1). R2 and R4 are the top region and the normal fan.
*Sufficiency.* The inverse is h = (c − kappa1 s − k3)/kappa2. Across a wall piece whose image is c = sigma s + gamma, the offsets satisfy (gamma − k3)/kappa2 = (gamma − k3′)/kappa2′.
Then h agrees on the wall, the wall becomes a straight line of slope w in (s,h), and the jump is constant along W. At every vertex, h0 is kept wall by wall, so the offsets close around vertices.
R1 with t > 0 gives local convexity. R4 gives the fan condition and makes the inverse injective: two points over one (s,h) would both equal h_K there.
**Gap:** the integration needs a simply connected domain, and a label with several components must count as several points.
Repair (mine): assume a simply connected domain. Phi(top region) has this property, because its vertical sections are upper half-lines.
*3.2.* Take A = the wall higher on the left, delta = w_U − w_A > 0, kappa = the bottom cell and sigma = kappa1 + kappa2 w_A. Then the four slopes are
slope_A(left) = sigma − t_U delta, slope_A(right) = sigma, slope_U(left) = sigma + kappa2 delta, slope_U(right) = sigma + (kappa2 + t_A) delta.
These give the order and both gap identities, exactly, using only kappa2(bottom) > 0.
*Wrong example.* V above W on the left needs slope_V(left) < slope_W(left), and V below W on the right needs slope_V(right) < slope_W(right). With (−1, 2) and (0, 1) the second fails (2 > 1).
The statement it was meant to show (the list of properties is necessary, not sufficient) is still true: take (0, 2) and (1, 3).
*Recomputation* (claim3_plane_picture.py; random integer P, P′; h_K evaluated by brute force at points next to each crossing, step sizes shrunk until the tie pattern is right):
300 instances with 8+8 points and 60 with 12+12 points. Of 2344 crossings, 572 are in the top region. At all of them R1, R3, 3.2, both gap identities, both bend formulas and the offset rule hold.
Control: with all kappa2 < 0 the gap identities fail at all 141 crossings, so the test can fail.

**Claim 4.** P684 states the chain form in one table line, with no proof. Derived from P680c Lemma 5: P lies in {x2 = 0}, H(s) = max_p (p1 s + p3), and c_b = b·y − h_P′.
On N_b ∩ {p′2 > b2}, Phi_b = (s, c_b) is strictly decreasing in h and affine on each C′(p′).
So a top member (p,p′,b) with a witness in the chart is the same thing as segment p of the graph of H crossing the open polygon Pi(b,p′).
There are at most m polygons per hub (one per p′), they are pairwise disjoint for one hub, and they do not depend on P. A family uses, on each segment, a matching in b and p′, and uses each polygon at most once.
**Missing conditions:** (a) it counts only members with a witness y3 > 0 and p′2 > b2. The other hemisphere uses the lower chain of the same P, and the bottom branch has its own polygons. So "the best flat P" is a chain problem only up to a factor of at most 4, and the chains are coupled.
(b) The plane of P is fixed: for {x2 = c0} the map becomes (s, c_b − c0 h), so the polygons change. (c) The condition "each polygon used once" must be stated.
*Recomputation* (claim4_chain.py): members from an exact 3D hull of (P+P′) ∪ B, compared with the segment–polygon incidences.
In 200 of 200 instances (N = 6, m = 5) the two sets are equal (774 members), with 1244 polygons and no overlap within a hub.
Controls (claim4_controls.py): with P not flat the two disagree in 50 of 60 instances. With P flat, only 250 of 854 members are of the covered kind.

**Claim 5.** *Stronger form.* The members of the family enter the proof of Theorem S only in Step 2. There are f − 1 different walls W_i, because a steep arc crosses each wall of slope in [−1, 1] at most once.
And s_i < s_(i+2), because the P′-cells increase strictly along the arc. Steps 1 and 3, A, V and the count of "last" pairs (≤ 3n) use only arcs and walls.
Cauchy–Schwarz gives Σ f_a ≤ A + 3n + 8V + (32VX)^(1/2). On the way I also derived the toll lemma, the threshold M > (7 + √41)/2, and X_a ≥ m²/(32v) for m ≥ 8v.
I also checked that the region between a and a+ lies in U. So no condition between hubs is needed.
*(MI).* Exact M3 instance (claim5_MI_example.py): P = {(i, 0, −i²)}, P′ = {(j + 1/2, eps(j + 1/2), −(j + 1/2)²)}, eps = 1/(100n), one hub b = (0, 10⁶, −10⁴), and the window U = {|h| ≤ 1/(4 eps)}.
For n = 4, 8, 16, 32 there are 0 crossings in U, and the one hub carries a family of n members in U. Any bound of the form kappa X(U) + C(H + Sw) fails, as B183 says.
The statement of (MI) is not in my pages, so I cannot confirm "as written".

**Claim 2.** *Corner form.* Light rings are bounded by 4 a_j a′_j. In heavy rings, a cell whose chosen corner lies in R_j meets the inner circle (length pi) or the outer circle (2 pi), or lies in R_j.
Each circle costs C(rho_j + c0) cells by (H) on the band B_j, which contains both circles. Inside R_j local T* applies. With AA's constants the light part is 0.48 eta n².
*(b)* Take maximal disjoint windows (arc radius 4r4 = r3/2, turning > tau) centred at good members. Every good member that turns badly is within arc distance r3 of a centre.
The disc of radius r3 has at most 2 pi R3 + c0 full chords per family, so at most C(R3 + c0)² cells, and there are at most 2 pi/tau + 1 windows per hub.
*Lemma DC*: if alpha_b′ were in (alpha_b, beta_b), it would lie in int D_b (generic position). *3.4 sign words*: if h_K is affine on a component, G = h_K − h_B is concave, so the contradiction must be run with h_B − h_K.

**Claim 1.** From P682c Prop 2.2 (my averaging): in case (ii), more than 3a/4 F1-gap walls lie within 2 beta0 of f and more than 3a′/4 F2-gap walls within 3 beta0. But up to a/12 gap walls, and any number of other walls, may be transverse.
A transverse wall is a full chord of B(c, r3/2) and crosses every aligned gap wall of the other family there, so tau transverse walls give X_cl ≥ 3 tau k/(4 k1).
**My repair:** the split that can be derived reads "paid by kappa X, or a bundle with fewer than tau0 = 16 k1 M/(3 kappa) transverse walls".
*Row bound:* the regions of a convex F1-cell cut by non-crossing F2-pieces number at most 1 + (X(bd i) + E(i))/2.
*Closing lemma:* the derivation is in NOTES.md. The core step uses Lemma J, (J1) and Tube Lemma (b), which are not on my pages.

## 4. Not checked
- AE13 sections 1 to 3: the derivation of the exact split.
- Lemma J, (J1), Tube Lemma, Lemma K, Fact F, Prop C, A11's model and P677's steps: not in my folder.
- P682a 3.1, which refers to text that is not here.
- The definition of (MI).
- The optimality searches of helper 2a (R51 search part).
- The lattice bound r ≥ n − i (P680c 3.4).
- B183's switch count 6n − 12.
- The rest of P684 and P682, which were reviewed elsewhere.
- No authors' code was available (no authors-files/ folder), so all code here is my own.

## 5. Files (all in /home/claude/rv/B195; Python 3, exact integers and Fractions, one process each)
- claim3_plane_picture.py SEED TRIALS N [top|bottom]: Prop R and 3.2 at all crossings. Runs: `python3 -I claim3_plane_picture.py 100 300 8` (28 s), `... 500 60 12`, and the control `... 100 100 8 bottom`. Log: claim3_log.txt.
- claim4_chain.py SEED TRIALS N M: hull members against chain–polygon incidences, and same-hub polygon disjointness. Run: `python3 -I claim4_chain.py 7 200 6 5` (50 s). claim4_controls.py SEED TRIALS N M runs the controls (`... 11 60 6 5`, 53 s). Log: claim4_log.txt.
- claim5_MI_example.py n...: the exact (MI) counterexample in M3. Run: `python3 -I claim5_MI_example.py 4 8 16 32` (1 s). Log: claim5_log.txt.
- NOTES.md: notes written after each claim.
