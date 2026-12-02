# Scoping the next proof: which half-space shapes does the upper bound need? (2026-12-01, 13:45–15:25 PT, Opus)

**Status: computer exploration from one session. NOT cold-reviewed, NOT published.** Asked by Bear ("scope out the next
proof"). Code and logs: `math-lab/review-gap2thm-and-scope-2026-12-01.zip`, folder `scope/` (`scope-all.txt` is all
code and logs in one file; `COMMANDS.txt` gives the command for each log). Scripts there expect the published repo at
`/home/claude/topological-degree-n3k3`. Hand-proved inputs: h ≤ 2 (add. 7), Theorem P (add. 8), Theorems Q and
P′ (add. 9), Theorem G (12-01, unreviewed).

## 1. The covering reformulation (exact, simple)
At odd V = 2b + 3 we want |deg C| ≤ D(V) = f_b(b) = f_b(b+1) for every map. If U is a half-space set of C, then
deg C = S(U) (A2). So **C is settled as soon as SOME half-space set U of C has a hand-proved bound |S(U)| ≤ D.** Call such a
map *covered*. Hand-proved bounds by shape (odd V):
- f_b(h) for h ≤ 2, for sparse U (Thm P), for Theorem Q shapes, for {−2,0,1,3} (Thm G);
- ⌊Σ_y β(y, U∖y)/2⌋ for every U (Thm P′).
Only sets with |U| ≤ b + 1 are needed: the complement of a half-space set is one too. Two facts cut the problem down:
- **Depth.** Let the depth be the least size of a half-space set (the Tukey depth of the origin). At odd V the depth is
  ≤ b, because a hyperplane through any three vectors splits the other 2b, so one open side holds ≤ b of them. Rotating
  ℓ shows that every size from the depth up to V − depth occurs.
- **Maps of depth ≤ 2 are covered** by the h ≤ 2 theorem. **Only maps of depth 3..b matter.**

So max C(V,4) = D(V) at odd V would follow from this statement:
**Covering statement:** every map has a half-space set of size ≤ b + 1 whose shape has a proved bound ≤ D.
This is a statement about labeled vector configurations. The geometry fixes the family of half-space sets, and the
labeling (which vector is which vertex of C(V,4)) fixes their shapes.

## 2. The deepest configurations
- The extremal map of the published lower bound, C_i = (−1)^i (cos t, sin t, cos 3t, sin 3t) with t = πi/V (the
  "trig map"), has **depth b** (V = 9, 11, 13, 15) and degree D.
- **In its natural labeling, its half-space sets of size b are exactly the sparse b-subsets of the cycle** (30 at
  V = 9, 55 at V = 11, 91 at V = 13). Theorem P therefore covers it. Its (b+1)-sets are sparse, Theorem Q shapes, or
  shapes with one adjacent pair and gaps of 2 (`log_exhaustive.txt`, t1).
- **The depth-b family is NOT unique.** The 27 random depth-3 configurations at V = 9 and the 5 random depth-4
  configurations at V = 11 have the same size profile as the trig map: (30, 63) and (55, 121) sets of sizes b and b+1.
  But their size-b sets are not the independent b-sets of any Hamiltonian cycle, and the pair multiplicities differ
  (`uniq.py`, `log_uniq.txt`). So they are genuinely different families, and all of them are covered (§3).

## 3. Exhaustive results, V = 9 and 11 (every labeling; `log_exhaustive.txt`)
| configurations | labelings each | covered by h ≤ 2 + P + Q alone |
|---|---|---|
| V = 9: trig map + 27 random depth-3 configurations | 40,320 | **all** |
| V = 11: trig map (depth 4) + 5 random depth-4 configurations + 15 random depth-3 configurations (12 set profiles) | 3,628,800 | **all** |

- Ablations at V = 11 (trig map): P alone leaves 8,804 labelings uncovered; P + P′ leaves 706; **P + Q leaves 0**.
  G and P′ are not needed. Q + G + P′ without P also leaves 0.
- The minimum number of covering half-space sets over all labelings is 3 at both V = 9 and V = 11.
- Negative controls: an empty predicate leaves all 40,320 uncovered; "Q only" leaves 2 uncovered at V = 9.
- **So at V = 9 and 11 the published Theorems P and Q cover every configuration tested, in every labeling.**

## 4. Adversarial search at V = 13, 15, 17 (deepest configuration; hill climbing over labelings; not exhaustive)
| V | allowed shapes | uncovered labelings found | what they all contain |
|---|---|---|---|
| 13 | h ≤ 2, P, Q, P′, G | 19 distinct families / 300 restarts; best proved bound D + 1; \|deg\| of these maps 0–3 | **block of 4 + one far vertex, {0,1,2,3,8}**: P′ gives 16, pattern maximum 14 < D = 15 |
| 13 | + **B** (below) | **0 / 300** | |
| 15 | h ≤ 2, P, Q, P′, G | 300 / 300 (excess 2) | (multi-block shapes) |
| 15 | + B | 12 / 300 (excess 2–4; \|deg\| ≤ 6) | {0,1,2,5,6,9,10}: three blocks spaced 3 apart, pattern maximum 22 > 21 |
| 15 | + B + **B\*** (below) | **0 / 300** | |
| 17 | + B + B\* | 6 / 150 (excess 3; \|deg\| ≤ 4) | **{0,1,2,3,5,6,10,15}: a block of 4 and a pair separated by a gap of 2**, plus two far vertices. Pattern maximum not computed (h = 8; no answer within the 25-minute limit). In the survey, two blocks at distance 2 with far singletons satisfy the law in 17 of 20 classes |

300 random labelings at V = 13 and at V = 15 are all covered. The uncovered labelings are rare and found only
adversarially, and the maps they give have tiny degree: they are proof gaps, not threats.
Lower depth is easier: depth-3 and depth-4 configurations at V = 13 keep ≥ 26 and ≥ 11 covering sets even
adversarially (`log_adv13_low.txt`).

## 5. The families that would close the gaps (pattern level, from the published survey, odd V ≤ 15, h ≤ b + 1)
- **B: one block of any length ℓ ≥ 2 plus isolated vertices, each at distance ≥ 3 from the block** (Theorem Q with the
  pair replaced by a block). The depth law holds at pattern level in **all 137 classes, 0 failures**, and the pattern
  maximum is ≤ h(V − 2 − h)/2, Theorem Q's value, in all of them. With a vertex at distance 2 from the block it fails
  in 34 classes (pairs: the reason for Theorem G).
- **B\*: several blocks pairwise at distance ≥ 4, isolated vertices at distance ≥ 3 from the blocks.** Holds in all 23
  classes. At distance 2 or 3 it fails, as for Conjecture R. This is exactly the "restricted extension (blocks far
  apart, distance ≥ 4?)" that the adjacent-sets review outcome said to test first.
- (Even V, family B: 2 of 183 classes exceed h(V−2−h)/2, at V = 12, h = 5.)

## 6. What this says about the next proof
1. **Next proof target: Theorem B**, i.e. Theorem Q with a block of any length in place of the pair; then B\*. Both are
   sign-pattern statements, so no geometry is needed. Theorem Q's machinery (Lemma M, shared facet signs, Lemma B, a
   sum of a few orderings) is the natural tool. First step: ask the solver which ordering sum suffices for a block of
   3 and of 4 plus far vertices, as was done for Theorem G today.
2. With P, Q, B, B\* (and G, P′) the deepest configuration has no uncovered labeling found up to V = 15.
3. **The route does not close by itself.** At V = 17 a shape with a gap of 2 between two blocks is needed. Gaps of 2
   often need geometry (Theorem G's windows) or GP relations, though not always at pattern level (17 of 20 classes
   hold). The list of needed shapes grew with V
   (V = 13: B; V = 15: B\*; V = 17: block–gap 2–block). So the covering route gives a sequence of shape theorems, each
   checkable, but it reaches all V only if the families become general enough. Whether they do is the open question.
4. The covering statement is a clean finite check per V. For V ≤ 15 it is already known by computer (max C(V,4) = D(V),
   published), so its value lies in showing which hand-proof families suffice.

## 7. Caveats
- The searches at V ≥ 13 are adversarial hill climbs, not exhaustive. At depth b only the trig configuration was searched
  for V ≥ 13; a random depth-5 configuration at V = 13 was not found in the time allowed. Other depth-b families exist
  (§2), so V ≥ 13 needs them too.
- Theorem G is unreviewed. At V = 9 and 11 it is not needed (§3 uses only P and Q). In the V ≥ 13 runs G was allowed;
  whether it mattered there was not checked.
- Families B and B\* are supported at pattern level by the published survey only (odd V ≤ 15, h ≤ b + 1).
