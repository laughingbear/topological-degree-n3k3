**Theorem 1: CORRECT** (reader B512, done 00:05 PT). Every step was proved again by hand and no gap was found. This is one reader's verdict; "PROVED" needs the second reader. (2C) is not touched: (DIR) and "sorted" are real assumptions.

| Item | Verdict |
|---|---|
| Setting, corner y*, S convex, s_ax affine | CORRECT |
| Fact 0 | CORRECT |
| Fact 1, both halves | CORRECT |
| Fact 2, four different vectors | CORRECT (one line to add, repair 2) |
| Lemmas 3 and 4 of P984 in this setting | CORRECT, they use nothing else |
| Theorem 1, sorted by b or by a | CORRECT |
| Theorem 2 | CORRECT |
| Theorem 3 and consequence | CORRECT (small condition on K, repair 3) |
| Corollary 4 | CORRECT, given Theorem J (quoted; I did not re-read its reduction) |
| Lemma V | CORRECT |
| Lemma R | CORRECT (one hypothesis is never used, repair 4) |
| "Both lemmas survive *exactly* when the middle level has the largest b1" | GAP: a comment, not proved; nothing above uses it |

**What I checked**
- **Corner.** The edges are y1 = max(-a2 y2 - p) and y2 = max(-b1 y1 - q), with slopes at most eps < 1. So they meet in exactly one point y*(v), for every v, and an a' and a b' are both active there. Since (beta,1) = mu a' + nu b' with mu >= 0, nu > 0, y* is a minimum point of beta y1 + y2. If mu = 0 the minimum may be a whole edge, but the value S is still taken at y*. At a member y* is the member's own y, so its a and b are active.
- **S and s_ax.** S is a maximum of the affine functions -mu p - nu q over a fixed set of coefficients, so it is convex. s_ax = rho p_a - sigma w is affine, with sigma, rho > 0.
- **Fact 0.** The relation rho a + mu a' + nu b' = sigma c is right. Subtracting theta(A a + B b') leaves mu a' + (nu - theta B) b' = (sigma - theta) c, so mu = (sigma - theta)A' and sigma >= theta.
  - If a = a', the two forms are the same and D = sigma L. If mu = 0, then sigma = theta.
  - If a' or b' changes along the line, D is continuous and has one of finitely many positive slopes on each piece. So it runs from -infinity to +infinity and has exactly one zero.
  - (DIR) is used for the triples (a,b',x) and (a',b',x), which need not be members. "For all triples" is therefore needed.
- **Fact 1.** Along (a2,-1): a is constant, x changes by c1 a2 - c2 < 0, and beta y1 + y2 by beta a2 - 1 < 0. Along (-c2,c1): x is constant, a changes by a2 c1 - c2 < 0, and beta y1 + y2 by c1 - beta c2 > 0. Both halves follow, strictly for vectors that are not the member's own.
- **Fact 2.** At a crossing both s-values equal the SAME S(v). That is the whole gain over the old E_ax, where g_a depended on a. So all crossings lie on the line s_ax = s_a'x', where D_ax is concave.
- **Lemma 3.** It uses only Fact 1, "the curves are graphs", and all a_i and all x_i different. It uses no common b, no convex cells and no straight walls. I checked the three events and the constants again (5/72 > 1/15).
- **Lemma 4.** It uses at most 2 order changes per pair, hence at most 2 disjoint pieces, and that (a_i,x_k,a_l,x_h) fixes the event inside a slot. Hölder over at most 2n slots gives the stated bound; one b per slot gives n^(7/4). Exchanging y1 and y2 gives "sorted by a", with beta >= all a2.
- **Theorem 2.** A label a or x fixes the member inside the chosen set of a piece, so there are n^4 (or n^3) names, each used in at most 2 pieces. b plays no part.
- **Theorem 3.** König: all degrees <= tau n, so there is a matching of at least M_k/(tau n) (better than claimed). Hölder with K^(3/4) and K^(2/3) is right. For the consequence, at most 1/4 of the members are lost for (a,x) and 1/4 for (b,x). The rest have "x thick, or a and b both thick". A vector has at most n members, so it is thick in fewer than 1/tau pieces.
- **Corollary 4.** With y2' = b1 y1 + y2 one gets a = (1 - a2 b1, a2) and x = (c1 - b1 c2, c2). First entries stay positive, and "t_x - a2 > 0" becomes c2 > a2 c1. (DIR) and members survive when vectors are dropped.
- **Lemma V.** At c1 the line a meets line M to the left of y* (a changes by a2 b1(M) - 1 < 0 along (-1, b1(M))). There b' changes by b1(M) - b1' >= 0, so b' >= 0 at y_aM. Going down line a, b' and x fall together, so L_(aMy) <= L_(ab'y) < 0. The rest is as written. The hypothesis b1', b1'' <= b1(M) is really used here.

**Repairs (wording only)**
1. *eps.* The proof needs only |a2 b1| < 1 for all pairs, a2 < c2/c1 and beta < c1/c2 for all hubs. So it also holds under the sheet's weaker condition |a2| <= eps min(c2/c1), |b1| <= eps min(c1/c2), for any fixed eps < 1. eps does not enter the constants. Hubs with c1, c2 of mixed sign or both negative are outside.
2. *Fact 2.* Add: if s_ax - s_a'x' is a nonzero constant there is no crossing; if it is zero everywhere the curves coincide; if D_ax vanishes on a segment, that segment gives only one order change. So "at most two order changes" holds even without general position. Choose one point per member, off all curves except its own. The second chart costs a factor 2.
3. *Theorem 3, consequence.* The term C K tau n needs K <= c n^4. The last bound should read C'(K^(-1/4) n^2 + n).
4. *Lemma R.* "b1(z1) <= b1(M)" is never used; drop it. "Exactly when" in the comment should be "this proof works when". The order of levels between vectors with different b1 also needs a definition (it depends on the active a).
5. *Last paragraph.* "L_abx >= 0 at both" is true only with x = the hub of that point, and then for every pair (a,b). Say so.

**Tests**
- **T6 (straight spheres): fails as it must.** First false line: the Setting, "a point (v,y) with a = b = x = 0 and all other vectors > 0". There is no common v and y, so no R(v), no S and no D_ax. (Read cone by cone, the first false statement is Fact 1: x(y*) >= 0 for ALL x.)
- **T7 (one dimension up): fails as it must.** Facts 0 and 1 stay true. First false line: Fact 2, "s_ax = s_a'x', a line; at most two zeros". It becomes a plane, D_ax = 0 is a curve on it, and one pair of surfaces can serve many pieces.
- **T8:** n^(7/4) allows the known n^(3/2).

**Computed** (`/home/claude/blitzT/r3/B512/t.py`; a2, b1, c2/c1 all free)
- *EXACT (fractions):* 41,115 cases (a,x | corner a',b'), among them 10,589 with a = a' and 565 with mu = 0. One corner each time. The two-term formula, theta > 0, sigma - theta >= 0 and both halves of Fact 1: no failure. (DIR) is not needed for these.
- *FLOAT:* 61 random systems with (DIR), n = 4..8, |a2|, |b1| <= 0.45, ratios 1/2..2, half of them with nearly tangent envelopes. Fact 1 on 1,501 heights: no failure. All pairs of curves B: at most 2 crossings, and 2 is reached. Lemma V: 36,949 configurations, no failure.
- *Not tested:* Lemma R (its configuration never occurred, so it rests on the hand proof), and growth (systems are small).

**Done:** all items of the task. **Left:** nothing. I did not re-read the proof of Theorem J behind Corollary 4, and did not look into B511.
