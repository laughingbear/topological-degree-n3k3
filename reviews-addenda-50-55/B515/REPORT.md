**Theorem 5: CORRECT AFTER REPAIR.** The stated share C(delta)(1/r + r/n) does not follow from Lemma 7. The argument gives C(delta)(r^(-1/2) + (r/n)^(1/2)), which also goes to 0, so every o(n^2) conclusion stands. Lemma 6: CORRECT. Lemma 7: CORRECT.
State: finished. Reader B515, B514 not seen. My proofs are in PROOF.md, UNREVIEWED. Facts 0-2 and Theorems 1-3 were not read as a task.

| Item | Verdict |
|---|---|
| Set-up (labels read off W; T_ab concave, falls along e, <= 0 on Gamma for all a, b) | CORRECT |
| At most 2n - 1 arcs with both sides bent | CORRECT. Bends enter only through S = min(y1+y2), which is convex. F_x - F_y = om_x - om_y is affine, so two hub curves cross at most twice. |
| Ties: graphs, at most 2 common points | CORRECT (also when one or both b1 are equal; coinciding ties go by general position) |
| Cut into hub classes | CORRECT AFTER REPAIR (1) |
| Lemma 6 | CORRECT |
| Lemma 7, "at most 2 bad slots", 4n^3 | CORRECT |
| Lemma 7 for a and a2 by exchange | CORRECT |
| Theorem 5 | CORRECT AFTER REPAIR (2), (3) |

**The points asked about**
- *At most 2 bad slots.* The heights where tie(b0,M) is above tie(M,b') form one interval or two outer rays, and never contain a member of M. A slot with a bad member and a member of M therefore contains a member of M next to the gap, or the first or last member of M. So at most 2 slots.
- *Good triples.* The slot has one hub, so a fixes b'. Three slots are three disjoint height intervals, which is exactly what Lemma 6 needs.
- *What a level depends on.* Not on the active a. b < M compares e.grad beta_b + mu_b d_k, where d_k = e.grad om_k, so only the hub matters. Inside a class, a decided pair has the same order in every slot.
- *Why the rest is o(n^2).* No quoted theorem is used, only 4n^3 against the number of triples.

**Repairs**
1. *Cut.* The class must be good for the b's and the a's at once. The shares of undecided pairs then add up to at most 2 over at least delta r/2 classes, so take 4/(delta r) for both, not 2/(delta r) for b.
2. *Rate.* Lemma 7 sees a wrong pair (b0 < M, b1(b0) <= b1(M)) only through labels above M. If the top j of m labels are wrong against all lower ones, there are about jm wrong pairs but only j^2 m/2 triples. So 4n^3 allows j/m of order (r/n)^(1/2). Undecided pairs lose a square root in the same way.
3. *Meaning.* "b1 falls with the level" should be said slot by slot, with the order of that slot's hub. Then no choice of class is left in the statement.

**A cleaner statement that the same lemmas give (Theorem 5', PROOF.md P4, UNREVIEWED).** Equal ratios, (DIR), both sides bent, one chart. The number of wrong pairs over all slots is at most C n^(11/4), with no delta and no r.
- Proof idea: use Lemma 7 in all r classes, giving 4rn^3 triples. Each pair is undecided in at most one class, giving C n^4/r more. Take r = n^(1/2), then Cauchy twice.
- Consequence: if at least a share s of the label pairs in slots is wrong, the family has at most C s^(-1/2) n^(15/8) + n members. In particular, b1 never falling with the level gives at most C n^(15/8). The same holds for a2.
- This is new and stronger than the claim, so it needs its own reader.

**Tests**
- *T6.* First false line: "On Gamma the corner y* lies on the line y1 + y2 = W". Without common heights there is no W and no Gamma.
- *T7.* There a2 = b1 = 0, so every pair is wrong and about n^4 triples stand against 4n^3. Lemma 6 stays true if u lies over the segment. First false line, in Lemma 7: "good in three slots k1 < k2 < k3 contradicts Lemma 6". Heights are 2-dimensional there: c1 and c3 have first coordinate i(a), but u has -z2 - j0, which is different, so u is never over the segment. The number of slots is not what fails: each hub gives one strip, so there are n.
- *Computed (FLOAT, own code).* t515.py: 2140 linear families from 535 random cases, n = 5 to 10, eps 0.3 and 0.8. t515b.py: 394 cases with all points of Gamma, 8 to 16 a's and b's, 3 to 8 hubs, eps 0.1 and 0.6. Arcs never exceeded 2|X| - 1. No good or bad triple appeared in more than 1 slot (allowed: 2).
- *Limits of that test.* It is weak evidence: only 14 and 408 good triples of the forbidden kind occurred, and the systems are small. The control with b1 falling also never exceeded 1 slot, so the test does not separate the two cases. The hand proof carries the verdict. t1.py was not re-run.

**Not touched.** The open case (b1 and a2 both falling) and the "GUESS" sketch after it. (2C) is not claimed. No ALARM.

Files in /home/claude/blitzT/r3/B515: REPORT.md, PROOF.md, t515.py, t515b.py.
