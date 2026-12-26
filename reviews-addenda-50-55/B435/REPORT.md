# B435 report: P742 and P743
Verdict: no main statement is wrong. "Read only" items are listed at the end. No operation left running.

| Statement | Verdict |
|---|---|
| P742 s1 formula; bound |D_v|+|W|; counts k-2, k-2, k-3; bound 2k-5 | CORRECT, derived again |
| P742 Step A (|I| <= c+|W|), Step B (c=0, k>=4), sharp bound k-3 (<=1 at k=3) | CORRECT, derived again |
| "missing edges: k-3 false, V=8, 23 edges, k=3, I=2" | CORRECT, found by own search (22 to 26 edges) |
| P742 Claim C | CORRECT AFTER REPAIR 1 |
| P742 s2 pair cost near 1/6 | conditional on R61 (not in folder); deduction from it CORRECT after repair 2 |
| P742 s3 | consistent; pair rule, LOW* not defined in the page |
| P743 W1, W2, W3 | CORRECT |
| P743 W4 | CORRECT, and stronger (repair 3) |
| P743 s3 groups lemma | CORRECT (Q simplicial, so k>=5) |
| P743 s0 long edge c^2V/(20(k+1)), grown c^2V/60 | CORRECT AFTER small REPAIR 4 |
| P743 s4 Theorem N, fixed groups | CORRECT; superseded by s0, which is stronger |
| P743 T_Delta <= (4k+10) Delta V^(3/2), fixed groups | CORRECT (notation repair 5) |
| P743 "wider class", c^2V/60 | now derived: CORRECT (addition A) |
| P743 s1 | arithmetic correct given L46 |

## Repairs
1. Claim C. The page shows only that an extremal piece K contains a T with C_v or -C_v in its cone; it needs the signs. Divide by C_v. T has affine orientation sign(T)*sign(lambda), where lambda*C_v is the point of its cone. The border of K, seen from its plus neighbours, winds positively. Hence K contains a positive T with C_v or a negative T with -C_v, i.e. one counted in x_v or m_v. Also state the convention: T is positive if it counts +1 in cost(v), which is OPPOSITE to its orientation in the surface of P-v. With the other convention the inequality is false on abstract stacked holes (exact examples). The proof gives the stronger 3cost(v) <= 2V-7+x_v-2m_v.
2. Write max(k-3,1) for k-3. "At most 4.5V long edges" must be (4.5+O(s))V: the degrees add up to 3V(V-3), and dividing by (2/3-2s)V+3 can exceed 4.5V.
3. W4: with A' = ceil(A) there are at most V/A borders and at most VA/2 pairs in blocks, so D >= c*sqrt(V/(2K)) exactly for every K>0; neither "about" nor "K <= V/2" is needed.
4. s0: the count "< 2V tetrahedra at y" uses the Fact, which needs at least 5 corners at that moment. With 4 corners present the four images are the whole shape and at most 2 final tetrahedra have them (normal is u or -u), still < 2V; with fewer than 4 the case is empty. The starting simplex must be built by pairs, otherwise the root has 5 children and "k=2" fails.
5. T_D uses D both as threshold and as largest degree; write Delta.

## Additions (own proofs, one reader needed)
A. Wider class: if x sees only facets at p and p stays a corner, mapping x to p carries the facets not containing both x and p one-to-one onto the old facets (p+t visible => t is horizon => x+t is new). So the Fact holds and the s0 proof works word for word.
B. Grown shape (also wider class) with all edges: the last edge px has degree V-2. So for all-edge shapes, the only case the pair rule needs, the grown theorem is trivial.
C. P742 s4 GUESS on bounded sets is true with all edges: removing x changes the degree of vw to at most k(vw)+k(xv)-4 (or leaves it). Hence for |S|=m, V-m>=5, L the largest degree of an edge inside S: |sum cost(v) - cost(S)| <= (2^m-m-1)L.

## Tests (exact, own programs)
- t1/t1b: 55,000 shapes, V=7..13 (cyclic, near-sphere, lexicographically grown), 220,000 maps; 3.4M all-edge and 5.0M missing-edge pairs; formula, bounds, Steps A, B, Claim C: 0 failures. |I|=k-3 reached on real polytopes for k=4,5,6. Addition C degree rule: 24M, 0 failures.
- t5: Claim C on 400 abstract stacked holes, 280,000 maps: 0 failures, equality reached.
- t2: 560 group shapes and 474 fixed-group trees (V<=18): type counts, 2 per triangle, W1, W2, T: 0 failures.
- t3: 1,800 grown shapes, V=9..18, N=2..6: Fact, both cases, cluster counts, W1: 0 failures; F_far*N/V^2 <= 0.35 (allowed 10).
Tests cannot reach the constants of the theorems (trivial at these V).

## Not checked
R61, L2, L12, L13, L14, L46 and the 1/8 consequence; P741 data; the EXACT counterexamples to the first proof (3 far tetrahedra at V=20, 13 edges at V=8); s5 to s8 (only E-V=F <= possible edges in s7); authors' files.
