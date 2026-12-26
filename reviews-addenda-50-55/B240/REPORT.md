# REPORT B240: cold reading of claim T1 (one flat set P' or P in M3)

## (1) Verdict in five lines
1. T1 is CORRECT with small repairs; I derived every step again and found no wrong step.
2. The constant 19 is right (4*104^(1/3) = 18.81). C can be taken as 18, and 19 can be lowered to 11.9 (optional).
3. Repairs: a lemma for sets not in general position, the complete count in step 3, and a convention in step 2.
4. T2 is CORRECT.
5. The case "only B flat" is really not covered by this proof; that this case is harder is not shown.

## (2) Step by step
| step | verdict | reason |
|---|---|---|
| general position | CORRECT WITH REPAIR A | the claim says "arbitrary", the proof assumes general position; "members survive a small move" is true only for strict members |
| 0 rows | CORRECT | move P' (and B with it), turn space: h_P' depends on x2 only. The borders between points of P' are great circles through the poles (+-1,0,0), so the cells are strips, at most a'. P can be moved a little so that all first coordinates differ, also from those of B; P' only inside its plane |
| 1 index | CORRECT | on a line the slope of b - K in cell i is b1 - alpha_i. In the other chart only the third coordinates change sign: same order, same m(b) |
| 2 reach, (2a), (2b) | CORRECT WITH REPAIR B | b - K is concave on the line with its top at the change-over point m(b). Missing cells: several numbers sit at one point, which lies in only one component. m(b)=0 needs a convention. m(b)=a: D_b has no right end |
| 3 full crossings | CORRECT WITH REPAIR C | the count O(N) is true, but the page counts only hub changes; the highest and lowest points of D_b and the equator are not mentioned |
| 4 average reach | CORRECT | (2a) holds at every height of a row, the reach is piecewise constant, so averages add to <= a per row. At least f/2 pieces have average <= 2aa'/f; the reach is a whole number, so some height has reach <= R. R >= 1 because every reach is >= 1 |
| 5 one hub | CORRECT | all cells on the right side have index > m(b). A member outside I_b forces a crossing of a wall between I_b and its outside, in its own row. The border of convex D_b meets a wall at most twice. Walls <= 3a, degrees add to <= 6a, each cell lies in at most R windows: sum of d(m) <= 6aR |
| 6 same m | CORRECT | by (2b) at most one such hub per row; one member per (b, row) |
| 7 sum | CORRECT | each hub has one m, so the kept members are a sum over m, and both bounds hold for each m. m = 0..a-1: sum (R+2d) <= 13aR. f^2/4 <= 13aa'N*2aa'/f gives f^3 <= 104(aa')^2 N |
| four types | CORRECT | left side = mirror x1 -> -x1. f belongs to one side and one chart; R is chosen anew for each type. A hub with members on both sides is simply counted in both types |
| P and P' exchanged | CORRECT | K is symmetric in P and P' |
| T2 | CORRECT | an edge stays an edge when other points are deleted. Hoelder: sum a'_i^(2/3) <= k^(1/3) a'^(2/3). For k = o(n): k^(1/3) n^(5/3) + kn = o(n^2) |
| "B flat not covered" | CORRECT as a limit of the method | invertible linear maps and positive scalings keep the middle ray of three rays in a half-plane in the middle (P680b Lemma 1 (H)). This shows that T1 cannot be carried over by exchanging roles. It does not show that the flat-B case is false or harder |

Lemmas used: P680a 3.2 (at most two changes per hub wall) needs only that D_b is convex; min/max is the change w -> -w. Part 2's rule "<= 6n changes" is what is used. P688 Lemmas 1, 2 are used within their conditions (P' flat, one chart). Theorem F' itself is not used, only its idea of leaving out the outer rows.

## (3) Repairs in full
**A. Sets not in general position.** If all points lie in a plane, the hull is a polygon and there are at most 2N members. Otherwise:
- Delete hubs that are in no member; members stay. So every hub left is a corner of the hull Q.
- Leave out the members whose sum point p+p' coincides with a hub. A corner p+p' of Q comes from only one pair (p,p'), so at most N members of a family are lost.
- Take o inside Q and replace every b by b + e(b - o), e > 0 small. Let [x,b], x = p+p', be a member and w a direction that shows exactly this edge. Other points of P+P' on the edge are q+q' = x + t(b-x), 0 < t <= 1. Then w.(b-o) > 0. Correct w by a change of size about e so that x and the new b are again equally high. In the new direction q+q' lies lower than x by e*t*w.(b-o) > 0 (up to order e^2). No other hub lies on the edge.
- So all these members are now strict (only x and b are highest), and a small general move of P, B, and of P' inside its plane, keeps them. Cost: N members, absorbed in C*N.

**B. Step 2.** Number the change-over points 0,...,a-1, point k between indices <= k and > k, point 0 at the left end (-infinity) of the line. If m(b)=0, D_b contains the whole left ray, so only the leftmost component can hold point 0. The segment to v then holds the numbers m(b),...,c-1, and (2a) follows with bound a.

**C. Step 3, count.** One family member per pair (b,row), since a row is a point of P'.
- The equator x3=0 lies in the two outer cells of P' only. So bounded rows never reach the equator, except at the poles (+-1,0,0). D_b runs to such a pole only if b1 > all alpha_i (or b1 < all of them), and then it has no right (left) end at all. In general position the border does not pass through a pole.
- The outer cells belong to the same two points of P' in both charts: at most 2N members.
- The right side of D_b is a graph x1 = g(x2) over an interval, without horizontal parts (b1 is no alpha_i). Highest and lowest points: 2 per hub and chart, at most 4N pairs (b,row).
- In every other bounded row where b has a member, the right side either is visible all through the row (full piece), or has a hub change in the row. Hub changes: at most 2 on each of at most 3N hub walls, each touching two hubs: at most 12N pairs (b,row).
- Together at most 18N members are left out, for both charts and both sides.

**D. Optional, better constant.** A bounded row lies in one chart only. So the row numbers a'_1, a'_2 of the two charts add up to at most a', and a'_1^(2/3)+a'_2^(2/3) <= 2^(1/3) a'^(2/3). The factor 4 becomes 2*2^(1/3) = 2.52, and the bound 11.9*(aa')^(2/3)N^(1/3) + 18N (+N from repair A).

## (4) Computation (FLOAT, not a proof)
`python3 -I check.py` (4 s, one process): 180 random instances (points of P on a sphere or on a cap, P' on a parabola in the plane, hubs just above K), sizes up to 40/40/80, right type, chart x3=1. 24 heights per bounded row, 80880 horizontal lines; greedy families of full pieces, 1231 members in all. Tested: (2a), (2b), steps 4, 5 (also with the exact number of walls leaving I_b), 6, 7 and sum d(m) <= 6aR. 0 violations. Largest f/((aa')^(2/3)N^(1/3)) = 0.156, far below 4.71. "Full" was tested at the 24 heights only.

## (5) Not checked
- Whether n^(5/3) is the true order (known example: n^(3/2)). Novelty: no search made.
- The exactness of P680a Theorem 2.1 and the step from M3 to general (2C): only read. T1 is a statement about M3; it does not prove (2C) for a flat set.
- Repairs A to D are my own and have no second reader. Repair A was not tested by a program. The left type and the second chart were done by hand only.
