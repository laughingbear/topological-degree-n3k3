# REPORT B281, cold review of P765
**Overall: both theorems hold. One repair, in the finite step of Theorem 2: a list of conditions is incomplete as written. Theorem 1 and its corollary do not depend on it and can be used now.**

1. **Theorem 1 - CORRECT.** Derived in full by hand.
 - x off the ring of ab: no tetrahedron at ab contains x, all stay facets of P-x and already close up, so the degree is unchanged.
 - x on the ring: 2 of k tetrahedra go, the remaining k-2 leave a gap, s >= 1 new ones fill it, new degree k-2+s = k-1+r, r = s-1 >= 0. New degree 4 with k != 4 forces k = 3 (s = 3) or k = 5 (s = 1).
 - An edge of degree k is met by its k ring corners only: +1 terms sum to at most 3E3+5E5. Edges at x sum to 2 beta. -1 terms are dropped. V >= 6 is enough.
2. **Corollary (CR) <=> (NB) - CORRECT.** Forward: remove cheap corners down to V0-1 corners (parts keep all edges present), beta <= C(V0,2)+eps V(V+1)/2. Back: (NB) read as uniform over all shapes with V corners, eps/7, then the mean. Small V harmless. Not circular.
3. **C2 - CORRECT** (derived). The V-4 tetrahedra have V-1 corners in all, so each gluing adds a new corner; this gives the match "one inner face <-> corner in one hole tetrahedron <-> degree 3 at x".
4. **Theorem 2 - CORRECT, using the repaired finite step.** Every +1 edge has s >= 1, s != 2, lies in D_x, and falls in exactly one of (i),(ii),(iii).
 - (i) at most 3b-6 for b >= 3, 1 for b = 2; b >= 2 always since n_1 >= 2. So 3b is right for small b.
 - (ii) tips = 3n_1+2(b-n_1)+n_3+4n_4 <= 2b+3n_1-4 <= 5b-4.
 - (iii) deg_P(uv) = 5, a != a', p and q exceptional; at most 3b pairs pq (same planar graph).
 - Sum 12b (12b-16 for b >= 3). Calm corner <= 24 beta/V: right.
5. **Finite step (1) - CORRECT AFTER REPAIR.** Ring of uv is x,p,y,z,q; to exclude: (y,z) = (a,w),(w,a),(a',w),(w,a'),(w,w'), 5 patterns (the page counts 6; its sixth may be (w',w), which is the same up to names). This list is complete.
 - With the hole tetrahedra pqau, pquv, pqva' and the five surface tetrahedra at uv only, ALL these patterns are POSSIBLE (SAT).
 - REPAIR: say that "named tetrahedra of the surface" includes xuap, xuaq, xva'p, xva'q. They are there because u and v are normal: u lies only in pquv and pqua, so uap, uaq are border triangles of D_x (same at v). With these four, all 5 patterns are UNSAT, drat-trim verified. Two of them (at u only) are not enough.
 - If the author's files already have them, only the text needs the change; if not, use this.
6. **Finite step (2) - CORRECT.** 16 cases complete: the fan at pq is a path of distinct corners, two windows of four overlap in 3,2,1,0, two ring orders each by (1). All 16 UNSAT with the page's conditions alone, drat verified. It does need the ring order from (1): without it the cases are SAT.
 - The conditions pass to parts: a bad 6-split would make some pair a non-edge; three-term rules and one-sidedness restrict.
7. **Controls - passed.** Rules alone (8-11 corners), fans of 3-6, single windows, orders (a,a') and (a',a) come out possible. My clauses hold on 50 random parts and 194 real windows of exact shapes, and on all 89 real cases of (iii) in the lists (sign table rebuilt from facets; both ring orders occur, 55/34).
8. **Data - confirmed** by my own program: 316 shapes, 6850 corners, no failure; max c/b 2.43, max sum c/beta 3.27, 89 real cases. Exact hulls of P and all P-x for 25 BEST shapes, V 10-34 (550 corners): no failure; hole = peeled link every time. V 35-60 of BEST not run.
9. **Section 3 - CORRECT as a judgement, wording.** (CR), (CR-set), (NB) are equivalent (CR-set re-derived). "No easier statement" is fair but is a judgement, not a theorem: an equivalent form can still be easier to attack. Point 3: I derived G(s) = (s-2)beta(s) - s beta(s-1) and the telescoping sum; the neutral value 2beta/s holds on the 1/s-weighted average over sizes, not at each size - say so. Point 4 (T6) is an informal remark, READ ONLY.
10. **Section 4 - CORRECT.** (CALM) <=> (NB): (NB) => (CALM) is only the mean of b; (CALM) => (CR) needs Theorem 2, then Prop. 4. Ends <= b, branchings <= b-2, pieces <= 2b-3: right.

**READ ONLY:** P652 Prop. 1 and 4 as quoted (Prop. 4 re-derived; Prop. 1 confirmed on data only); the remark on the exception in P821 section 2; "false already at V = 10, Gale-sewn"; the author's code (not in the folder).
Files: t4.py, sat.py, sat.log, sat1.py, sat2.py, hull.py, real89.py.
