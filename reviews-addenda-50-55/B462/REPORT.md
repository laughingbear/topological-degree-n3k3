**VERDICT: LINK HOLDS AFTER REPAIR** (for "B in one plane"; two small gaps in the written proof, both closed below; loss at most n members and a factor 2, no loss in the exponent).

# Report B462 (cold reader, 2026-12-25)

## 1. What follows, with all hypotheses
Notation: every size bound n is for EACH of the three sets.
- **M3, B flat.** P, P', B finite in R^3, sizes <= n, B in one plane, nothing else assumed. Q = conv((P+P') u B). Member (p,p',b): [p+p', b] is an edge of Q (geometric edge; other points may lie inside it, a hub may equal a sum). Family: no two members share (p,p'), (p,b) or (p',b). lambda_B(n) = largest family.
- **(PP)** as in P825 3.1: f = min of <= n arbitrary affine p on R^2, g = min of <= n arbitrary affine q, <= n arbitrary hubs (t,h) with t > 0. Member: a point v strictly inside the cells of p and q, F_x(v) = 0, F_x'(v) < 0 for all other hubs, F_x = f + t_x g - h_x. Same pair rule. lambda_PP(n) = largest family. (Fewer than n pieces or hubs: fill up with ones whose constant or h is huge.)

**Theorem.** lambda_B(n) <= 2 lambda_PP(n) + 2n. So o(n^2) for (PP) gives o(n^2) for M3 with B flat, and lambda_PP(n) <= C n^(2-d), 0 < d <= 1, gives lambda_B(n) <= (2C+2) n^(2-d). Only (PP) configurations with all t_x as close to 1 as we like are needed.

## 2. Proof, with the repairs worked in
**Step 1 (strict edges, B stays flat).** Let T be a family. Leave out all hubs without a member in T; remaining edges stay edges (their ends are still there). Every remaining hub is a corner of Q. If at most 2 hubs remain, |T| <= 2n (at one hub all p differ). Otherwise Q has at least 3 corners, so it is not a segment, and each member edge [c,b] has an affine w >= 0 on Q that is 0 exactly on [c,b].
*Drop* the members whose sum c is a hub. A corner c of Q in P+P' is a corner of conv(P+P'), so it has only ONE decomposition p+p'; the pair (p,p') is used once. So at most |B| <= n members are dropped.
Let o be the centre of gravity of the hubs. An edge has only two corners, so some hub has w > 0 and w(o) > 0. Replace every hub b by b_s = b + s(b - o), s > 0 small; the plane of B is kept. Let l be affine with l(c) = 0, l(b) = 1 and put
 w' = w + r l, r = s w(o) / (1 + s(1 - l(o))) > 0.
Then w'(c) = 0 and w'(b_s) = 0. All points with w > 0 keep w' > 0 for small s. A sum z != c with w(z) = 0 is z = c + a(b - c), 0 < a <= 1, and w'(z) = r a > 0. The sum c occurs once. Another hub b' has w(b') > 0 (it is a corner, not b, and not c because of the dropping), so w'(b'_s) > 0. So every kept member is now STRICT: some affine function is 0 at c and b and > 0 at every other label (sum or hub). Finitely many members, so one s serves all.
**Step 2 (vectors).** Move P and B together and turn space so that B lies in {z3 = 0}. In that plane choose the second axis not parallel to any b - (p+p') that lies in the plane. Vectors of R^5, coordinates (y1,y2,e1,e2,e3): p -> (1,0,p), p' -> (0,1,p'), b -> (1,1,b1,b2,0). A strict member is exactly a linear Y that is 0 on its three vectors and > 0 on all others (then its value on p+p' is Y(p)+Y(p'); given w, choose Y(p) = w.p - min over P, likewise for P'). The three vectors are independent: a relation would give b = p+p'.
**Step 3 (tilt).** Replace b -> (1, 1 + eps b1, b1, b2, 0). By independence the solutions Y form a 2-dimensional space that moves continuously, so all members survive for all small eps > 0 (finitely many members, one eps).
**Step 4 (linear map).** Keep y1, y2; new last coordinates e1' = e3, e2' = e1 - (y2 - y1)/eps, e3' = e2 (invertible). Result:
 - p -> (1, 0, p3, p1 + 1/eps, p2),
 - p' -> (0, 1, p'3, p'1 - 1/eps, p'2),
 - b -> (1, 1 + eps b1, 0, 0, b2).
This is exactly the form of P825 3.3 with t = 1 + eps b1 > 0, h = b2; there p, q are arbitrary vectors of R^3. Different points stay different.
**Step 5 (sign of the last component of Y).** Write Y = (y1, y2, eta). Being >= 0 on all vectors with equality exactly at the member means y1 = -min p.eta, y2 = -min q.eta (each reached once) and y1 + t y2 + h eta3 >= 0 with equality only at its hub.
 - eta3 > 0: scale to 1; v = (eta1, eta2) is a (PP) point for f, g and hubs (t,h).
 - eta3 < 0: scale to -1; v is a (PP) point for the pieces with constant term changed in sign (f, g are again minima, so concave) and hubs (t, -h). **The same t > 0.** So the second sign is also a (PP) configuration.
 - eta3 = 0: the good Y of a member form an open cone in a 2-dimensional space, so another Y with eta3 != 0 exists, unless eta3 = 0 on the whole space. That happens only if the first two components of p + t q vanish: p3 + t p'3 = 0 and p1 + t p'1 = b1. For eps -> 0 this would force b - (p+p') parallel to the second axis, excluded in step 2 (so excluded for small eps).
Pairs (p,p'), (p,b), (p',b) become (p,q), (p,x), (q,x): a family stays a family. The kept family splits into two families of (PP). So |T| <= 2 lambda_PP(n) + n, or |T| <= 2n. QED

## 3. The written proof (P825 3.4, first point), line by line
| line | finding |
|---|---|
| hubs (1,1,w), move of P and hubs together, plane of B = {w3 = 0} | right for every position of the plane (through a sum, parallel to anything, all points in one plane or line): only a linear change is used |
| "A member is a strict face {c,b,x}" | **GAP 1.** False for an edge with other points inside it and when a hub equals a sum. Repair: step 1; costs at most n members |
| "with independent vectors, so all survive" | right (dependent only for b = p+p'); one eps for all: right |
| linear map, the shifts +1/eps and -1/eps, t = 1 + eps w1, h = w2 | right (order of coordinates: w2 last, w3 first) |
| "one of the two signs carries at least half" | right for eta3 != 0. **GAP 2.** eta3 = 0 is not mentioned; repair in steps 2 and 5. That the second sign again has t > 0 and concave f, g should be said: true |
| "settles O-B as well" | right for B flat; see section 4 |

**No equator or chart problem:** all directions w of the sphere are treated together in R^5; the chart appears only in step 5, and the lost great circle is empty of necessary witnesses.

## 4. What is settled and what is not
- **Ledger item O-B is not worded precisely.** Its title is "One planar set (M3)". Its supporting results use different flat sets: R27, R48, R56 have B flat, R55 has P' flat, R51 has P flat. These are two different cases: b is the MIDDLE group (b against p+p'); P and P' are the outer ones and may be exchanged.
- **B flat:** settled as soon as (PP) is.
- **P (or P') flat: NOT given by this link.** The same map, with P as the flat group, gives hubs with t near -1, that is f - |t| g - h, not (PP) (checked: 326 of 326 members, always t < 0). But Theorem H, as quoted in P829 (proof of Theorem K-aff: a = (1,0,p), b = (0,1,q) with q in a plane, x = (1,t,w), hubs in t = c + l.w, c + l.p > 0, l.q < 1), applies directly to M3 with P' flat: c = 1, l = 0. It gives at most 4(2|X||A||B|)^(1/2) + 19|X|, order n^(3/2). **So if Theorem H is right (P726, not in my folder, not checked by me), this half of O-B is already settled, and R55's "sharpest open form" is out of date.** Then all of O-B follows from (PP). I advise to rewrite O-B as "only B flat" and to cite P726 for the other half.
- **One flat group in (2C)** (P825 Theorem F''): NOT settled by (PP). In (PP) the two other groups lie in the hyperplanes y2 = 0 and y1 = 0; in Theorem F'' they are arbitrary vectors of R^5. There only the bound with the number of levels L is known.
- Not settled either: M3 in general, (2C), (LOW*). The converse (O-B gives (PP)) is not claimed; the map gives only t near 1.

## 5. The chain backwards, and the exponents
| known for signs (+) | then for (PP) | then for M3 with B flat |
|---|---|---|
| lambda_+(n) = o(n^2) | o(n^2) (Theorem R) | o(n^2) |
| <= C n^(2-d) for all n, 0 < d <= 1 | <= C' n^(2 - d/(1+d)) (P830, PHASE3) | the same exponent 2 - d/(1+d) |
| linear (LIN, d = 1) | <= C' n^(3/2) | <= C'' n^(3/2) |

I went through Theorem R and PHASE3 again. The two cones separate; step i has at most C 4^i configurations of size m = n/2^i and costs C n^(2-d) 2^(id); the rest is n^2/2^I + n; 2^I = n^(d/(1+d)) balances. Correct. The last link costs only the factor 2 and + 2n. If the exponent 2 - d is known for ALL of (PP), O-B gets 2 - d itself.

**Common heights or "no circle of three"?** Only the common-height case is needed. All members of an M3 family are edges of ONE polytope Q; after the map they are members for one f, one g and one set of hubs (two sets of data, one for each sign). All later cuts only delete pieces and hubs, so the heights stay common. So "no circle of three / no crossing" plays no role for O-B. A bound for that wider class would also do, since a common-height family belongs to it. For families that have only "no circle of three" this chain gives nothing: they need not come from one Q, and steps 1 to 5 were not made for them. (The exact definition of that class is not in my files.)

## 6. Exact test (test_link.py, check2.py, check3.py; fractions)
Own M3 test: project along b - c, all other points must lie in an open half-plane (geometric edge). Own (PP) test: exact interval on the line F_x = 0, then all strict inequalities at an explicit v. Two seeds, 15 kinds of instances each (random, spheres, plane of B not central, crossed arcs, tilted arcs, integer grids, hubs = sums, all points in one plane, B on a line, everything on a line).
| instances | members mapped (seed 1 / 2) | lost |
|---|---|---|
| random, spheres, arcs, n = 6 to 12 (best greedy family 22 at n = 12) | 2506 / 2439 | 0 / 0 |
| not in general position (grids, hubs = sums, all flat), at least 3 hubs with members | 1782 / 1828 | 0 / 0 |

- Signs, seed 1 (4288 members): only eta3 > 0: 1609; only eta3 < 0: 2119; witnesses of both signs: 560. No member with only eta3 = 0. Members in instances where at most 2 hubs have members were counted but not mapped (trivial case of step 1).
- Seed 1, degenerate kinds: 143 members were dropped because the sum is a hub; in greedy families 73 members were dropped, never more than |B| in one instance (asserted). Without the repair of step 1, 120 of the kept members die: the repair is needed.
- B on a line: at most 2 hubs ever have members, as step 1 says.
- Cross-check of the M3 test: z3 (exact), 3088 cases: agreement except 25 cases with b = p+p', where there is no edge at all (z3 was asked only for a supporting plane). The float LP disagrees in 25 cases too.

## 7. Unclear or not checked
- Theorem H (P726) itself; only its quoted statement was used, and only in section 4.
- P680 parts 5 to 10, P688, P677, P726 are not in the folder; which set is flat in "Test case P' general, N = m^(3/2)" is therefore not certain.
- M3 with weights, M3-beta: not looked at.
- Whether the loss of up to n members (hub = sum) can be avoided: not studied; it does not matter for the order.
- No literature search. Large families of order n^2 do not exist in the tests, so the tests check the map, not the question.
