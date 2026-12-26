# B249, cold reader: route "rows, proof attempt" (P726 follow-up), 2026-12-25
Reader: Claude. No human has read this. Own programs (my.py, exM.py, fam.py, run2.py), whole numbers and fractions; faces are tested by the cone of functionals in R^5, not by hulls. Maximum families by an integer program (optimality reported by the solver). Remarks marked OWN have no second reader.

| item | verdict |
|---|---|
| 1 W, BP | CORRECT WITH REPAIR (degenerate cases, wording) |
| 2 AP | CORRECT; holds on the border too; it is only "y is not a corner" |
| 3 C | CORRECT, and sharp |
| 4 O, O1 | CORRECT; the term 2r can be dropped |
| 5 F' | CORRECT (3N can be 2N) |
| 6 Example M | numbers CORRECT; "2r by Theorem O" is WRONG as a reason |
| 7 necessity | PROVED; "not sufficient" is WRONG for Pi |

## 1. W and BP
Identities checked by hand: w_x = o + t_x d, w_y = o + t_y d, phi_z - K = eps + t_z sigma, both convex. Signs right: the faster hub is lower where d.eta <= G. Two zeros give sigma = 0, eps = 0, and conversely. All hubs (o + t d, t) have the same o, d, so the same base points; then phi_z - K is linear in t, so only the slowest and fastest hub of a line are ever visible (OWN).
Repairs. (a) State BP with zero sets {phi = K}, {eps = 0}, {sigma = 0}. If o is a corner of conv(A), or d a corner of Q, or a hub touches in a whole cell, the zero set has an interior and is not the border. (b) "One side per row" holds if d is not in the plane of Q; otherwise the wall is two half circles from pole to pole, or only the poles.
## 2. AP
The proof is right. Border: for o anywhere in the closed conv(A), eps >= 0; phi_y = K gives sigma <= 0, hence phi_x <= K, against the strict member condition phi_x > K. One-line proof (OWN): w_y = (1 - s) o + s w_x, s = t_y/t_x, so the vector y is a positive combination of x and of A and is no corner of the cone. So "one may assume all apexes outside" is the usual assumption that every hub is a corner; it excludes no difficult case. Theorem H: h is linear, h = 0 on x and y, so h(o) = 0, while h < 0 on the closed conv(A). Right, for hubs in the SAME hyperplane; with K hyperplanes only for pairs inside one of them.
## 3. C
For o outside conv(A), cone(A - o) is pointed, its extreme rays are the silhouette vertices, and they give the sides of its dual E_o. So f_A(o) is the right number. A side (part of a great circle) meets the border of a convex region at most twice. o must be outside; inside there are 0 changes by AP. S_d has at most r sides, also when d is in the plane of Q. SHARP: polygon gadget (hubs at 6 and 3 on the axis, t = 4 and 1) with 5 hidden points of A added: a = 10, f = 5, r = 5 or 9, 10 changes = 2f. f = 9, r = 5: 10 = 2r.
## 4. O, O1
Checked: a cell without a pole meets a half great circle in one arc, whose ends are on the cell's border; the arcs are disjoint because the half circles meet only in the poles; cell and lune are convex, so each (a, row) is one piece; non-extreme points have empty cells; ties in u put the pole on borders, and then there is no pole cell; r = 1 (no border) and r = 2 (two half circles) are fine; no unbounded case occurs on the sphere. The pole and conv(Q) play no part: the rows always share the poles e1 and -e1, whether or not conv(Q) contains 0.
**Sharper (OWN).** A pole cell is cut into r pieces and is met by r half circles, so it is already paid for by the sum. For a, r >= 2: members <= v + sum lambda_j - (number of pole cells) <= a + sum lambda_j, v = corners of conv(A). For general position this is the exact number of (corner, row) pairs. O1 becomes a + k r.
O uses neither hubs nor ratios: it only counts the pairs (a, b) that can occur.
| family | (a,r,N) | members, all | largest family | (a,row) pairs = sharp bound | bound O | sum lambda |
|---|---|---|---|---|---|---|
| grid, equal t | 16,16,16 | 240 | 71 | 256 | 290 | 242 |
| grid, t in 0.8 to 1.2 | 16,16,16 | 234 | 69 | 256 | 290 | 242 |
| lens m = 4 | 16,4,4 | 48 | 16 | 64 | 74 | 50 |
| lens m = 5 | 25,5,5 | 80 | 20 | 125 | 137 | 102 |
| helix, free t | 14,14,14 | 95 | 26 | 103 | 133 | 91 |
| helix, equal t | 14,14,14 | 60 | 19 | 103 | 133 | 91 |
The grid and lens families are my own constructions from the description in P723 (P680 is not in the folder), so they need not equal the originals; my lens at m = 5 gives 20, not m^2 = 25. In flat A with a chain of order a, O says nothing.
Random: 3,819 shapes (general, k = 3 planes, coplanar A, helix, apex placed on corner, edge, facet or inside of conv(A)), 57,282 members, 8,997 changes: 0 violations of O, sharp O, BP, C, AP, (2a), F'. Sharp O is an equality in 3,792 of them.
## 5. F'
On a half circle with eta' fixed, G is constant, so t_x G is a constant for each hub: slopes, order of the A-cells, m(x) and (2a) do not see t_x. In one cell and row all functions are linear, so a member's place is one arc with one reach. Different members of a hub on one side have different a (abscissas distinct after a small move of A), so different reaches. Sum: k_x(k_x + 1)/2 added over x <= a Pi. Four classes (chart, side) give the factor 4. Left out: 2N (outer rows); N for step A is not needed when members are strict faces by definition. OWN: with half circles instead of charts, outer rows need not be left out and the main term is 2(2NaPi)^(1/2) with no N term. Tested in this form, no violation. Pi must be that of the counted FAMILY (as in P688).
## 6. Example M (rebuilt)
| r, N | kappa | t | changes | pairs of hubs | candidates | (a,row) pairs with a candidate | largest family |
|---|---|---|---|---|---|---|---|
| 6, 3 | 1 | 0.845 to 1.129 | 24 | 2 | 36 | 12 | 12 |
| 10, 8 | 1/20 | 0.9959 to 1.0037 | 140 | 7 | 160 | 20 | 20 |
| 20, 20 | 1 | 0.978 to 1.022 | 760 | 19 | 800 | 40 | 40 |
All changes on base points. The largest families are proved optimal by the solver and reach 2r exactly.
**Repair.** "By O a family has at most 2r members" does not follow: O gives 38, 71, 162 here, O1 for one plane gives a + 3r = 4r. The reason is the count of (a,row) pairs that carry a candidate, 2r (or, for A exactly in one plane, the sharp O1: a + r).
## 7. Necessity, and what is new
- For sizes <= n and a family of c n^2 members: sum lambda_j >= c n^2 - 3n (from O), Pi >= about c^2 n^2/32 (from F'). PROVED. It gives a positive share of the rows, not "most" rows.
- **WRONG: "both necessary, not sufficient".** One line per member always suffices, so Pi <= |family|. Hence Pi of order n^2 is by itself equivalent to a family of order n^2, and "bound Pi by o(n^2)" (main work, step 2) is the goal itself in this class, by the common rules no progress. Only sum lambda_j is a real extra condition; it is not sufficient (flat A with equal ratios: order n^2, but P723 allows n^(3/2)).
- M3 with P' planar: F' is R55 and weaker than P723. O beats P723 only when sum lambda_j is below n^(3/2), e.g. P in k < n^(1/2) planes parallel to P'. New: free ratios with A in o(n) planes parallel to the plane of Q.
- Only B planar: F' does not carry over (the hub regions are no longer convex). **O does (OWN, not in the report):** with rows = cells of the flat B, a member uses a pair (p, b) once and its direction lies in the cell of p and the row of b. So members <= |P| + sum over neighbours in B of lambda_j(P), the same with P'. If P or P' lies in k planes parallel to the plane of B: <= |P| + k|B|. EXACT test: 3,523 random shapes, 61,779 members, 0 violations. Whether R13 already contains it I could not check.
## Run
`python3 exM.py` (5 s), `python3 run1.py` (3 s), `python3 run2.py` (80 s). Not checked: originals of L46 and P680; the reporter's own programs were read, not run; sizes above 25.
