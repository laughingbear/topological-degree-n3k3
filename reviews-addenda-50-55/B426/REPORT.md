# B426: second reading of P823 (Lemma 0, Theorems C, D, A). UNREVIEWED report by one reader (Claude)

| statement | verdict | how |
|---|---|---|
| Lemma 0 | CORRECT | derived again; 3,917 good splits of 60 random spheres (6-8 corners): 0 failures |
| Theorem C, r = 5 | CORRECT; the half-space hypothesis is automatic (R1) | derived again; 1,905 random systems, good <=> convex in all |
| Theorem C, r = 4, no half-space | CORRECT, and it is an equivalence | derived again; 587 systems, good <=> complete fan in all (284 good) |
| Theorem C, r = 4, half-space | CORRECT with repair (7), better wording in R2 | derived again; 1,740 good systems all two layers; 20,880 exact special points |
| Remark after C ("not proved here") | TRUE, now proved (R3) | own proof; 1,740 exact cases |
| Lemma D1, Theorem D, constants, general form | CORRECT | derived again; D1 tested exactly |
| Corollaries (i)-(iv) | (i), (iv) CORRECT AFTER REPAIR (5); (ii), (iii) CORRECT | derived again |
| Sharpness of D | CORRECT; the page only cites, own proof in R4 | exact test of 4 families |
| Section 1 (K(m), 1.1-1.5) | CORRECT | arithmetic derived, all tested m = 2..7 |
| Lemma 2.1 | CORRECT | derived; all 2^14 sets for m = 2 |
| Theorem A (1), (3) | CORRECT | read closely, tested m = 2..7 |
| Theorem A (2) | CORRECT AFTER REPAIRS (1)-(3) | removal order run step by step, m = 2..7; all splits m = 2..7 |
| "What Theorem A kills" | CORRECT AFTER REPAIR (4) | read |

## Repairs
R1. r = 5 outside every half-space gives c = 1 everywhere, impossible: finitely many cones of dimension <= 4 do not cover R^5. So "every split good" alone gives convexity. Also say: closed but not open half-space cannot happen (the at most r-1 vectors on its border are independent, so w can be moved).
R2. r = 4, half-space: every point inside P lies in exactly two open simplices of K, every point of the border in exactly one.
R3. Orient K. The tetrahedra have signed cover number 0 and total 2, so generic points inside P lie in one + and one - tetrahedron. A triangle inside P has its two tetrahedra on opposite sides: otherwise 2 of them on one side, 0 on the other, and the other side needs 2 more, which (general position, no two triangles in one plane) also cover the first side: 4 there. So both have one sign. Round an edge or corner inside P all triangles are inside P, so the whole star has one sign. A point inside P lies in at least one + and one - simplex, by c = 2 in exactly one of each. So the + part and the - part are two straight triangulations of P with the same border. Conversely such a pair gives c, hence all cuts right.
R4. Let n = sk, A = (i,0,0), B = (0,j,1), i, j = 1..n. For each cell (x,y), 0 <= x,y < k take c on the segment from (xs+1/2,0,0) to (0,ys+1/2,1), and members a = xs+i, b = ys+s+1-i, i = 1..s. Every point strictly between the planes lies on exactly one line through a point (alpha,0,0) and a point (0,beta,1). A member covers the open rectangle between c and (a,b) once, so different cells do not meet except in common corners. In one cell the ratio of the two weights over (alpha,beta) is const*(a-u)(b-beta)/((a-alpha)(b-v)): it falls in a and rises in b, so with a rising and b falling the members do not meet. This gives s k^2 = (abs A abs B abs C)^(1/2) members; k = s gives n^(3/2) with abs A = abs B = abs C = n.
R5. The number V(V-1) counts ordered pairs; there are V(V-1)/2 cuts.

## Overstated
O1. Table, Theorem C: "all cuts through one point right = straight" needs the point not outside (vectors in no closed half-space) and general position. From a point outside, a convex shape has all cuts right but is not a fan there.
O2. Table, Theorem A: "striped sphere that is NOT STRAIGHT" is not proved. The page proves only (iv): for large m no star-shaped position with the a's and b's in two planes.
O3. "Rank <= 3: not enough (Theorem A)": shown only as "V^2/25 members are possible with rank 3 good", not that K(m) fails to be straight.
O4. Constant 8 sqrt 2 is an upper bound; R4 gives constant 1. The page does not say the constant is unknown.
O5. "Probably known" for C and the n^2 order with one line and two planes (P822) not checked here.
Programs: base.py tA.py tA2.py tC.py tC2.py tC3.py tD.py t0.py g.py
