**Theorem 5: CORRECT AFTER REPAIR.** The main statement holds: b1 and a2 both fall from level to level, up to an o(1) share of pairs; otherwise there are o(n^2) members. Only the error term is wrong as derived: "C(delta)(1/r + r/n)" must be "C(delta)(r^(-1/2) + (r/n)^(1/2))". Lemma 6: CORRECT. Lemma 7 (4n^3): CORRECT.
Reader B514, 12-26, finished 00:16 PT. Facts 0-2 and Theorems 1-3 taken as given. No ALARM; (2C) is not touched.

## Verdict per item
**1. Set-up: CORRECT.**
- Rescaling y2 turns equal ratios into (1,1). On y1 + y2 = W the formulas for alpha, kappa, beta, mu are right.
- On Gamma the corner lies on this line. So label a = largest alpha + kappa W and label b = smallest beta + mu W, and T_ab <= 0 there for all pairs.
- This answers "levels depend on the active a": on this line the choice of b does not involve a at all.
- With t0 = value of y1 + y2 at y_ab: L_abx = om_x - t0, and on the cell of hub x, T_ab = -(mu_b - kappa_a) L_abx. So (DIR) makes T_ab fall along e. W is convex, so T_ab is concave.

**2. "At most 2n - 1 arcs" with both sides bent: CORRECT, one line to add.**
- y1* + y2* is the minimum of y1 + y2 over R(v), since (1,1) lies in the cone of (1,a2') and (b1',1). So it is convex, and F_x is concave.
- The claim's reason needs this step: F_x = F_y alone does not put a point on both curves. Gamma is the lower envelope of the n graphs {F_x = 0}. Two of them meet only on the line om_x = om_y, at most twice. So the hubs along Gamma never read x y x y, and there are <= 2n - 1 arcs.

**3. Ties and levels: CORRECT.**
- Two ties meet on a line (or never), at most twice. Proportional tie functions are removed by moving q (or p) slightly; a2, b1 can stay fixed, so equalities b1(b0) = b1(M) are kept.
- "b < M" is transitive.
- For fixed (b,M) the sign is monotone in e.grad om_k, so the pair is undecided in at most one class.

**4. Lemma 6: CORRECT.** {M at least as good as b0} is convex exactly because b1(b0) <= b1(M), and it is an up-set because b0 < M. {T_aM > 0} is convex and a down-set. u is strictly below the segment, so T_aM(u) > 0, against T_aM <= 0 on Gamma.

**5. Lemma 7: CORRECT.**
- *Bad slots.* Let d = tie(b0,M) - tie(M,b'). It has at most two zeros and is < 0 at every member of M. So {d > 0} is one interval between neighbouring members of M, or one or two outer rays. A slot is an interval of heights. If it contains a member of M and a height in such a gap, it contains a member of M next to the gap. That gives <= 2 slots per gap; for two outer rays, one slot each. So <= 2 slots in all, and <= 2n^3 bad entries.
- *Good slots.* c1, c3 and u satisfy Lemma 6 even if b' differs in k1 and k3. The slots are disjoint, so the heights are in order. b' is fixed by (a, hub of the slot) because the family is linear. So <= 2n^3 good entries.
- *Exchange for a2.* {N at least as good as a0} = {(kappa_a0 - kappa_N) W <= alpha_N - alpha_a0}, convex iff a2(N) >= a2(a0), since kappa falls with a2. The up-set and down-set roles are the same. CORRECT.

**6. Cut into r classes: CORRECT.** Classes of relative density >= delta/2 number at least delta r/2. The undecided shares sum to <= 1 for b and <= 1 for a. So one class has shares <= 2/(delta r) for b, or <= 4/(delta r) for a and b together. In that class there are <= 2n/r arcs and >= delta n^2/(2r) members, so >= delta n/(4r) slots have >= delta n/8 members. This gives order delta^4 n^4/r triples, as claimed. **No quoted theorem is used.**

**7. From triples to pairs: error term WRONG as derived, repaired.**
- *What fails.* A pair b0 < M with b1(b0) <= b1(M) is counted once per label b' ABOVE M in the slot. Pairs with M near the top are hardly counted. Example (orders only, not vectors): s labels, bends falling, but the top h levels all have larger b1 than the rest and fall among themselves. Then there are h(s-h) wrong pairs but only about s h^2/2 triples. With about r n^2/delta triples allowed per slot, h/s can be of order (r/n)^(1/2), not r/n. In the same way, undecided labels at the top (none above another) cost r^(-1/2), not 1/r.
- *Repair.* Take a slot with s labels, U undecided pairs, t triples. Let Z = labels with at most h labels above them. In an order compatible with "<", the label at place j from the top has >= j - h undecided partners if it is in Z. So |Z| <= 2h + 1 + (8U)^(1/2), and
  wrong pairs <= s(2h + 1 + (8U)^(1/2)) + t/h.
  Use U <= n^2/(delta r) (up to a factor 2), average t <= C r n^2/delta, s >= c delta n, and h = (t/s)^(1/2). The average share of wrong pairs over the large slots is <= C(delta^(-3/2) r^(-1/2) + delta^(-2)(r/n)^(1/2)). It tends to 0 for fixed delta (r large, then n large). The same holds for a2.
- *Wording.* "In a slot" must read "on average over the slots with >= c delta n members of the chosen class". "Level" means the order inside that class, not one order for the whole family.
- *Gain (by hand, UNREVIEWED).* The "e.g." gets a rate. If b1 never falls with the level, or fails to fall for a fixed share of the pairs, take r = C delta^(-3): then delta^7 <= C/n, so **at most C n^(2-1/7) members**. If all b1 are equal, no pair is undecided, r = 1, and the count gives C n^(7/4). This agrees with P983 (n^(3/2)).

**8. "First open case: b1 and a2 both falling": CORRECT** as the case that remains. The "why it may be impossible" sketch is marked GUESS; I did not check it.

## Tests
- **T6.** First false line: "at Gamma the label a is the one with the largest alpha + kappa W, the label b the one with the smallest beta + mu W", so T_ab <= 0 for all pairs. Without common heights no corner satisfies all conditions, and neither W nor Gamma is available.
- **T7.** First false line in the text: "two tie curves meet in at most 2 points" (there they are surfaces). In the sheet's example this does no harm, because the ties of the b_j are parallel planes. The step that really breaks there is Lemma 6: heights are points of a plane, "X1 < X2 < X3" has no meaning, and the segment c1c3 need not pass over or under u. The arc count is lost too.
- **Own test, FLOAT** (mytest2.py, eps 0.3 and 0.8, about 10,000 random cases, n <= 11, <= 13 hubs, both sides by exchange). Never more than 2 bad slots per (b0,M,b'), never more than 2 good slots per (a,M,b0); 2 is reached for both. Arcs always <= 2n - 1. *Weak point:* with b1 falling, where 3 good slots are not excluded, the test did not find 3 either. So it does not show that the condition on b1 is needed; the claim's t1.py control speaks to that, and I did not rerun it.

## Done / left
Done: every step of Lemmas 6, 7 and Theorem 5, and what they use. Left: the GUESS sketch; no exact-number test; the repair in item 7 needs a second reader.
Files: /home/claude/blitzT/r3/B514/REPORT.md, mytest.py (first version, too sparse), mytest2.py.
