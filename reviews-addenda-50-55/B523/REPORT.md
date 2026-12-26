# B523: P924 part D (Theorem G) and P926 section 7

**Theorem G stands; I could not break it. One consequence sentence of P924 is false as worded, because it leaves out shared edges (repair 2). P926's own Theorem has the right wording.**

## (a) Verdicts
| statement | verdict | how |
|---|---|---|
| Theorem G, zero-one part | CORRECT AFTER REPAIR (wording) | DERIVED AGAIN |
| g(m) <= ceil(m/M)^2 g(M) | CORRECT | DERIVED AGAIN |
| Quoted theorem (Fox-Zhao, Theorem 2) | quoted correctly | ONLY READ, by machine summary |
| P924 D3, "(RPS) for grids <=> ..." | **WRONG as worded**, correct after repair 2 | DERIVED AGAIN |
| P926 s.7, o(m^2) | CORRECT AFTER REPAIR | DERIVED AGAIN, P926 Theorem taken as given |
| P926 s.7, common heights / convex shape | CORRECT, one step unwritten (repair 4) | DERIVED AGAIN |
| P926 s.2(a); circle lemma (P922 s.1) | CORRECT | DERIVED AGAIN |
| Lemma S, Lemma 2, Theorem V, Prop. E (heights) | CORRECT | DERIVED AGAIN |
| Theorem S | CORRECT AFTER REPAIR | DERIVED AGAIN |
| Theorems L0, L | CORRECT, no gap found | DERIVED AGAIN by hand only |
| "Where cuttings stop", Ramsey remark in Prop. E, Fox-Pach-Suk | NOT CHECKED | only read |

The quoted theorem (https://arxiv.org/abs/1307.4679) is finite: A in [N]^d, |A| >= delta N^d, N large; then A contains all a + t v_i with t a POSITIVE integer. G needs only t != 0. "Infinitely many m" is enough, because the theorem holds for every large m.

## Clean Theorem G
A *grid family*: 4m-1 named points, which may coincide, and a set I of pairs (j,k) in [m]^2 whose members a_(j-k) b_j c_k are different triangles. X is a property that survives deleting members, deleting points, renaming, and adding unused points. g(m) = largest |I| with X, over all positions.
**Theorem.** g(m) <= ceil(m/M)^2 g(M). Either g(m) = m^2 for all m, or g(m) = o(m^2).
*Proof.* If m >= M, cover [m] by ceil(m/M) intervals of length M inside [m], overlapping at the end. The window (j0+j, k0+k) has members a_(j0-k0+(j-k)) b_(j0+j) c_(k0+k): an M x M grid, renamed. If m < M, add unused points. Now let g(m) >= delta m^2 for infinitely many m, and fix M. For such an m, large enough, I contains (j0+dj, k0+dk) for all 1 <= j,k <= M, with d >= 1. Those members are a_(j0-k0+d(j-k)) b_(j0+dj) c_(k0+dk). As d != 0, the 2M-1 hubs, M rows and M columns have different names. So g(M) = M^2. QED
- Coinciding points are allowed, so cyclic grids a_((j-k) mod m) b_j c_k are covered too.
- Without the quoted theorem, one impossible M gives limsup g(m)/m^2 <= 1 - 1/M^2, a constant < 1. I found no elementary way to o(m^2).

## (b) Repairs
1. P924 D3. Old: "Let X be any property of families that survives deleting members and points, does not depend on the names of the points and allows unused points (free; circle-free; common heights)". New: "Let X be any property of families of different triangles that survives deleting members and points, does not depend on the names of the points and allows unused points (free; free and circle-free; no shared edge and common heights; points may coincide)".
2. P924 D3. Old: "for SOME M the full M x M grid has a crossing or a circle of three for every position of its 4M-1 points". New: "for SOME M the full M x M grid has, for every position of its 4M-1 points, a member that is no real triangle, a crossing, a shared edge or a circle of three".
 *Counterexample to the old words:* all a_i = a, all b_j = b, all c_k = c. All members are one triangle, so there is no crossing and no circle, for every M. With 4M-1 different points and real triangles no edge is shared and the old words are right.
3. P926 s.7 (header: same change, there written "has only o(m²) members"). Old: "every circle-free part of an m x m grid has o(m^2) members". New: "every circle-free part of an m x m grid in which no two members share an edge (automatic if the 4m-1 points are different) has o(m^2) members". The definition of "circle-free" in P924's header does not exclude shared edges.
4. P926 s.7, common heights, add: "Take rays from an inner point of the shape: different corners give different rays, and the corners of a triangular face are independent. If y_T <= 1 supports the shape exactly in T, then h = 1 gives common heights. Other corners of the shape may be deleted."
5. P924 Theorem S. Old: "A, B, C disjoint groups, v = |A|+|B| >= 3". New: "A, B, C disjoint groups in general position, v = |A|+|B| >= 3". If c lies in the plane of a, b, b', the arcs ab, ab' can overlap. I have no counterexample to the bound; G does not use it.
6. P924 Lemma S: move its closing bracket into the statement: the pair (a,b,c1),(a',b',c2) crosses. Theorem S needs this pair.

## (c) Not reached
P926 sections 1 to 6 except 2(a) (read only). The 1978 paper was not seen. The Steiner-system quotation (arXiv 2201.04554, Theorem 1.1, by machine summary) fits, with g-2 in place of g; harmless.

## (d) Tests (all exact; t1.py to t5.py)
| test | cases | failures | control |
|---|---|---|---|
| renaming, d of both signs, M <= 6 | 6,042 | 0 | unequal steps: 4,474 break |
| window covers | 1,760 | 0 | name-dependent X: inequality fails 95 of 400 times |
| P926 2(a), M = 2m-1, m = 2..7 | all pairs of points | 0 | M = m: 1 to 21 pairs of hubs may coincide |
| no square, d >= 1, m = 1..7 | 1,3,7,12,17,24,32 | inequality holds | - |
| no corner, d >= 1, m = 1..8 | 1,3,7,11,17,22,29,37 | holds | d != 0: 1,3,6,10,14,20,25,32 |
| no 3 x 3 grid, d >= 1, m = 1..8 | 1,4,8,15,24,32,44,57 | holds | d = 1 only: 45, 60 at m = 7, 8 |
| Pak's full grids free, m = 2..5 | 462 pairs | 0 | random points: 31 of 120 cross |
| Lemma S | 250 | 0 | other class: 145 of 250 do not cross |
| Lemma 2, box corners | 38,400 | 0 | a3 too large: 14,400 fail |
| Prop. E, s = 2, 3 | 2 | 0 | c_ij far away: 3 and 31 violations |

The conditions on X are needed: "only hubs >= 0" has share -> 1/2; "N <= (number of points)^2/20" has share 0.80. These sizes test the bookkeeping; they say nothing about o(m^2) itself.

## (e) Sentences that claim more than is proved
- The P924 "<=>" sentence, and P926's header and s.7 without "no shared edge".
- "(RPS) and the wall hold for grids" is right only as: o(m^2) members of ONE m x m grid.
- Too modest: "any rate in o(m^2)" is listed as not following. Gowers (Annals 2007) gives an explicit bound for the quoted theorem (abstract, by machine summary), so an explicit, useless rate should follow.
