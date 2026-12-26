# B444, cold reader, Part 1: plane lemma, sharp form (2026-12-25)
Verdicts: (i) CORRECT AFTER REPAIR (wording only). (ii) CORRECT. (iii) CORRECT; the bound M <= 4 is SHARP for free families; the p x m form is better than Euler gives (below).

## Checked by hand
1. Each pair (b_j,c_k) lies in exactly one member (j,k). Two members with the same a_i and b_j have the same k = j-i, so the M^2 segments a_(j-k) b_j are different too.
2. Coinciding points. b_j = b_j' : members (j,k),(j',k) share two corners, not free. Same for c. a_i = b_j or a_i = c_k: a_i b_j' c_k' and b_j c_k' a_(j-k') (resp. with c) share two corners. b_j = c_k: that member is no triangle. a_i = a_i' is excluded when |i-i'| <= M-1 (common b_j), but is ALLOWED when |i-i'| >= M. Then there are fewer than 3M-1 points; the M^2 segments stay different and the graph bipartite, so the bound only gets stronger.
3. Two edges. Edges lie in their members, so they meet at most in the one common corner. If the common corner is the third corner (a_i for b-c edges; c_k for a-b edges), it does not lie on either edge, BECAUSE a member is a real triangle. This step is missing in the text. If the common corner is an endpoint, the edges meet only there, so no overlap on a line. Every point is the end of some edge, so "a point on another edge" is the same case.
4. Rays. All rays of the two groups lie in a 3-dimensional subspace; cones over two rays are arcs shorter than a half circle on its 2-sphere (the three rays of a member are independent, so b_j != -c_k). Item 3 holds word for word; a graph on a sphere is planar. Points at infinity do no harm. b_j = -b_j' is allowed and harmless: that pair is no edge.
5. (ii): two lines through one point lie in one plane; also when they coincide or the point is at infinity.
6. (i) M = 2 occurs: b = (+-1,0,0), c = (0,+-1,0), a_0 = (0,0,1), a_1 = (-5,5,-1), a_-1 = (5,-5,-1).

## Repairs
Old (i): "the straight edges b_j c_k lie in the plane and do not cross". New: "the straight edges b_j c_k lie in the plane; two of them meet at most in a common endpoint, since their members share at most one corner, and a shared corner a_i lies on neither edge (members are real triangles)". Same sentence for a-b edges in (iii), with c_k.
Old (iii): "on 3M-1 points". New: "on at most 3M-1 points (a_i = a_i' is possible for |i-i'| >= M)".

## Sharper (iii), PROVED, no Euler
b_1,b_2,b_3 are all joined to a_i for 3-m <= i <= 0, that is m-2 points (different, since they share b_1). For m >= 5 this is K_(3,3). So a, b in one plane: p <= 2 or m <= 4. a, c in one plane: p <= 4 or m <= 2. Euler alone allows 3 x 5, 3 x 6, 4 x 5.
In ANY free complete grid: no plane holds three b and three c points (any three, no progression needed); no 3 x 5 sub-grid (rows x columns, common step d) has its a and b points coplanar, no 5 x 3 its a and c points.

## Tested (EXACT certificates: whole-number coordinates, strict separating functional for each pair of members)
Free grids with all a, b in one plane exist: 3 x 3, 3 x 4, 4 x 4, 5 x 4, 6 x 4 (rays); 3 x 3 and 4 x 4 also with ordinary points. 3 x 5 search never got below one bad pair (26 runs), as the proof says. Graph planarity, all allowed coincidences a_i = a_i' included: 3x6, 3x7, 4x5, 4x6, 5x5 never planar. Circles of three were NOT tested: "sharp" means free only.
Files: planar.py, s.cpp, saff.cpp (ordinary points), cert.py, out_*.txt.
4 x 4, ordinary points, homogeneous coordinates, order a_-3..a_3, b_1..b_4, c_1..c_4 (last coordinate 0 = the plane):
[(2611, 8107, 5241, 0), (783, 4228, 9028, 0), (8873, 3880, 2495, 0), (3396, -9389, -560, 0), (5594, 7660, -3166, 0), (7536, -6497, -998, 0), (5394, 6277, -5613, 0), (5233, 4697, 7110, 0), (559, 8966, -4393, 0), (8177, 5754, -141, 0), (5624, 3444, -7517, 0), (8152, -5653, 1160, 495), (8344, -2412, 2479, 4291), (7993, 2624, 2918, -4551), (4080, 6981, -1419, -5710)]
