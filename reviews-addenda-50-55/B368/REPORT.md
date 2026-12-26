# REPORT B368: Theorem J (P984) against its Lean statement
**VERDICT: SAME WITH REMARKS.** `TheoremJ` says what the main statement of P984 says (in fact slightly more), and it is proved. `SortedJ` is the page's second statement in one chart only. Nothing on the page was found wrong beyond what its own list of repairs already says. (One AI reader, cold. No human has read this.)

## 1. The statement, item by item (JThm/Statement.lean, Curve/Statement.lean)
| Page | Lean | Same? |
|---|---|---|
| a = (1,a2,p), b = (0,1,q), x = (1,t_x,w), a2 and t_x free | `va`, `vb`, `vx`; `Aff` = three real numbers | yes |
| t_x - a2 > 0 for all pairs | first half of `Uphill` | yes |
| (DIR) for ALL triples, not only for members | second half of `Uphill`, one `e` for all i, j, x | yes; Lean assumes slightly less (remark 1) |
| member = strict face of the whole system | `Member`: a linear y, 0 at the three vectors, > 0 at all others | yes |
| no two members share two vectors | `Family`, all three pairs written out | yes |
| at most C n^(2-1/60), C fixed first | `∃ C, ∀ n ...`, real exponent `2 - 1/60` | yes; proved with C = 32000 |
| n per group | `card ≤ n` for each group | yes, sizes may differ |

Hidden assumptions: none found.
- `Fintype` only says that the groups are finite. `Type` (lowest universe) loses nothing, since every finite set has a copy there.
- Empty groups: then there are no members, and the bound is trivially true. n = 0 is treated separately and is right.
- Repeated vectors are allowed. A vector that occurs twice is in no member (0 and > 0 at once), as on the page.
- General position is NOT assumed.
- (DIR) makes the three vectors of any triple independent, because a + (t_x - a2) b - x = (0, 0, p + (t_x - a2) q - w). So every member is a true facet.
- Sign check by hand: y(b_j) > 0 says q is the smallest; y(a_i) > 0 says p - a2 g is the smallest; y(x) > 0 says F_x < 0. These are exactly g, f and Gamma = {max F_x = 0} of the page.

**Remarks**
1. The page takes e in the plane of a chart (e.grad). Lean takes any e in R^3. So Lean's theorem covers a little more, and it needs no choice of chart.
2. Lean counts all members together. The page needs "factor 2 for the second chart" (its repair 2); in Lean this is done in Final.lean, `finalU`.
3. The constant is large: 32000 n^(2-1/60) is below n^2 only for n > 32000^60, about 10^270. This is a statement for n to infinity, on the page as well. The sorted bound 70 n^(7/4) is below n^2 from n > 70^4, about 2.4 * 10^7.
4. Lean's theorem is only P984's theorem. The page's remarks T6, T7, "both sides bend" and "where it stops" are not checked by Lean. The uphill condition and b1 = 0 remain real assumptions.

## 2. `SortedJ`
It is the page's second statement inside ONE chart: exponent 7/4, C = 70, same (DIR), direction e = first axis. "Sorted" is asked only of the chosen points of the members, which is weaker than asking it of the curve, so this is no loss. It leaves out:
- **the other chart.** Members are given by points `v` in one plane (`At`), not as `Member` in R^5. No separate lemma states the passage; it stands inside the proof of `finalU`.
- **a general direction e.** This is only a linear change of coordinates.
- **the whole curve.** On the sphere of directions Gamma is a closed curve. By hand: if the members of each b form one stretch of the closed curve, then in each half at most one b can fall into two stretches, and it has at most n members. So the full statement follows with 2(70 n^(7/4) + n). This step is NOT in Lean.
For the page's proof one chart is all that is used.

## 3. Compiled again
- `build.sh` compiled all 14 files (6 Curve, 8 JThm) from copies in `src/` into `build/`. The project's own .olean folder was taken out of LEAN_PATH. All exit codes were 0 (`build.out`). The copies equal the files in proj/ (`diff -r`: no difference).
- Text search in Curve/*.lean and JThm/*.lean: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, macro or notation. The only option set is one linter option (Rate.lean line 9).
- The task's `lean/Statement.lean` does not exist under that name. The two copies are `Statement_JThm.lean` and `Statement_Curve.lean`, equal to the originals.

Axiom print (`src/Check.lean`, full types in `check.out`):
```
'Shapes.JThm.theoremJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shapes.JThm.sortedJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'example_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
```
These are the three standard axioms of Lean.

## Example (not true for a silly reason)
n = 3, e = (1,0,0), five members, no two sharing two vectors:
```
a2 = 2, 1, -1        t = 4, 8, 3
p  = (1,-5,-2), (2,6,-4), (5,5,-2)
q  = (5,6,-1), (4,2,2), (1,0,-3)
w  = (-3,-5,-4), (-2,0,-3), (-1,5,4)
member (a,b,x), counted from 0; y = its linear function
(0,1,0)  y = (25/6, -2/3, 1/6, 1, -1)
(1,0,2)  y = (381/13, 67/13, 114/13, -8, 1)
(1,2,1)  y = (109/11, -1/11, 34/11, -2, 1)
(2,1,2)  y = (5/3, 2, 1/3, -2/3, -1)
(2,2,0)  y = (-44/39, 88/39, 29/39, 1/3, 1)
```
Checked twice: by my program `ex.py` (exact fractions, `ex.out`) and in Lean (`example_ok`: Uphill, Family, 5 members). The last number of y has both signs, so both charts really occur. In 800 random small systems with (DIR), all but one had a member.

## 4. Route of the Lean proof against the page
| Page | Lean | Difference |
|---|---|---|
| Fact 1 | `At.below`, `At.above`, `At.own` (Curves.lean) | strict for all other labels and hubs; no general position |
| Fact 2 | `cross_twice`, `meet`, `two_pieces` | Lean proves: if two curves meet at three heights, they are equal in between. So an order change happens in at most two pieces |
| Lemma 3, events | the event sets are in Count3.lean; the crossings are proved inside `lemma4` | same three events; equal indices allowed where harmless |
| Lemma 3, count | `lemma3` | same split at 1/16. Explicit: m <= 60, or m^3 <= 40 (events 1 and 2), or m^4 <= 60 (events 3) |
| Lemma 4 | `by_names`, `lemma4` | same count and power means, with explicit numbers |
| Corollary, sorted | `sorted4`, `sortedU` | same |
| Return rule | `ret` (Geo.lean) | same idea as Lemma 1 of solver 05 on P982 |
| Three-level lemma | `lev` | same |
| (a) | `Ord.half` | same |
| (b), (c) | `Ord.windows` | only hubs that START in a window are set aside (sum <= n, not 2n), since (c) uses only an earlier member. Few-hub windows are handled by one inequality with a parameter mu, not by eps, lambda, R |
| (d), sizes | `risingU`, `interiorU` | no eps: with n = u^60 the losses are u^105, u^115, u^119 |
| Case II | `chartU` | not "half of E", but the sum of both parts: interior and not interior |

Case I also differs slightly: the page picks one good piece, Lean bounds every piece.

**Did Lean find anything wrong or missing on the page?** No false step. Points where the page's text alone is short:
- Fact 2, "concave, so at most 2 zeros": false as it stands if the function is 0 on a whole segment. Repair (1) of the page (general position) covers it; Lean avoids it.
- (b): an empty lower third. Repair (3) covers it; Lean uses "more than 6n members" at the same place.
- All slopes e.grad q different: repair (1). Lean proves that q's which reach across the piece have different slopes (`ordOf`, field `sl`).
- A member lying exactly in direction e, or on the border between the two charts: the page does not mention it. Small, and covered by moving the vectors slightly. Lean turns the chart, and shows that in direction e all groups have one element (`finalU`).

I also followed the page's own argument by hand (Facts 1 and 2, Lemmas 3 and 4, (a) to (d), case II, the sizes eps^5, eps^(-10), eps^15) and found no gap beyond these.

Files: build.sh, build.out, src/Check.lean, check.out, ex.py, ex.out.
