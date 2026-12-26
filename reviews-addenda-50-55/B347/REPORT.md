# REPORT B347: second cold reading of P825 (and QUESTION.md, Facts 1 to 3)
**Verdict: no error found that changes a result.** Theorem F'' and helper 7's Theorem 1 are correct as stated. (PP) does contain M3 with planar hubs. Fact 1 needs one line added (pieces with gradient 0). The other repairs are to wording.
**Limits.** No Projects tool here, so P672, P688, T1-S and Theorem H were not read; (2C), M3, F' were taken from `material/LEDGER-older-copy.md` (an older copy). I saw the page's reasons before finishing my own derivations, so this is not a blind re-derivation. No folder of another reader or helper was opened.

| statement | verdict | how | repair |
|---|---|---|---|
| Theorem F'', both forms and constants | CORRECT | derived again; core tested exactly | none needed; see 1 for the tie rule in full |
| "What L is" | CORRECT in general position | derived | without W+z+z' = R^5 the "open interval" can be a single value; L still makes sense |
| F'' "contains Theorem F'" | CORRECT AFTER REPAIR (wording) | compared with ledger R55 only | F'' has an extra + 2 abs(A); say "up to that term" |
| Consequences (a), (b), (c) | CORRECT | derived | none |
| Section 2, Theorem 1 (a^3 family), (1) to (3), copies | CORRECT, EXACT a = 1 to 5 | derived, own program | none |
| "same restriction after a small move"; "factor about 4" | CORRECT | derived; tested a = 1 to 5 | factor (two-group form) 4.83, 3.83, 3.50, 3.33, 3.23 |
| 3.1 to 3.3, vectors to plane, signs | CORRECT | derived; 1137 exact sign tests | write out eta_3 < 0 and = 0 (see 3) |
| 3.4 first point: (PP) contains M3 with planar hubs | CORRECT, proof in 4 | derived in full; 374 of 374 faces kept | add: one (PP) picture gets at least half of the family |
| 3.4 other points | position of P822 and the sign remark CORRECT; T1-S and H remark only read | partly | none |
| QUESTION Fact 1 | CORRECT AFTER REPAIR | derived | leave out gradient-0 pieces (see 5) |
| QUESTION Facts 2, 3 | CORRECT, given ledger R1 | derived | none |
| Helper 7, Theorems 2 and 3 | CORRECT with B346's repairs | derived by hand | none further |
| Helper 8: Prop. S, Theorem A (3n - 2), Lemma 2 | CORRECT with B345's repairs | derived by hand | none further |
| Helper 8: Prop. R (8n(r+1)), N1, N2 | CORRECT with B345's repairs | derived by hand | none further |
| Helper 9: Lemmas 0, 2, 3 (with Step 1), 6 | CORRECT | derived by hand | none |
| Helper 9: Cor. 7, Lemma 4; helper 8 Lemma 1 | no error seen | read line by line | none |
| Theorem P, helper 6, Prop. 5, N3, small tables | NOT CHECKED | | |

## 1. Theorem F''
- **Pi of any shape.** With z-bar, z-bar' independent, the witness is the only point where both sides are tight, so it is a corner, whether Pi is bounded or not. Its open cone consists of directions minimal over Pi at that corner only, so the cones are disjoint. No boundedness is used.
- **Equal directions.** Both tight means both half-planes have the same border line, and the witness lies inside an edge of Pi. At that restriction no third vector of this direction is tight, and no corner cone contains the direction inside. So with one fixed order inside each tie every label is still counted at most once.
- **Opposite directions.** Pi lies in one line (it may be a half-line or a point) on which both are tight everywhere, so any other face at this restriction would have both tight: the pair is alone. Its reach is the smaller of its two sides.
- **y|W = 0.** Then y vanishes on X, so X = {x}, and Pi is a cone at 0. An independent pair would force y = 0. Only equal or opposite pairs remain, one per border ray, with reach 0 or alone. The count holds.
- **Constants.** r < s + 1 gives m(s+1) + mL/s = 2m L^(1/2) + m, and 2A(s+1) + LB/s = 2(2ABL)^(1/2) + 2A. Both right.
- **(b)** Vectors of X outside the subspace in use only add conditions, so they do no harm. **(c)** 3m holds because the link of x is a 2-sphere.
- **Attack.** 60000 small whole-number half-plane sets (2 to 9 sides, full of ties, opposites and cones at 0): the reaches never add up to more than m (largest 7m/9), and an opposite pair was always alone.

## 2. The a^3 family
All identities check: p_l - p_i = (l-i)(l-i-2ej)/(2l); q_l + s = e^2((l-j)^2 - j^2); hub value -(T-t)^2; c.d = 1/(2i) and 2j-1; lam_r(V_r' - V_r) = (r'-r)^2. Every inequality was tested in the plane and in R^5, then again after moving all p, q vectors with the hub restrictions unchanged.

## 3. Signs
y(c) = y1 + p.eta and y(b) = y2 + q.eta give y1 = -f, y2 = -g. Then y(a) = -(f + t g) + h eta_3 >= 0, so F_a <= 0 at eta_3 = 1. For eta_3 = -1 it is the same problem with p3, q3, h replaced by -p3, -q3, -h. For eta_3 = 0: the witnesses of a face form an open 2-dimensional cone, so eta_3 can be made nonzero unless e5 lies in span(a,b,c); a small move removes that case. So a family in R^5 is at most two (PP) families. All vectors lie in y1 + y2 > 0, so order n^2 in (PP) refutes (LOW*) directly, and (2C) by R1.

## 4. (PP) contains M3 with the hub set in one plane: proof
Vectors c = (1,0,p), b = (0,1,p'), x = (1,1,w). Translating P and the hubs together, then a linear map of R^3, puts the hub plane at w3 = 0. A member [p+p', w] is a face {c,b,x}, and c, b, x are independent because w is not p+p'. So all strict faces survive if x becomes (1, 1+eps w1, w1, w2, 0) with eps small. Apply the invertible linear map x3 -> x3 - (x2 - x1)/eps. Hubs become (1, 1+eps w1, 0, w2, 0), p1 becomes p1 + 1/eps, p'1 becomes p'1 - 1/eps. With w2 in the last place this is exactly the form of 3.3, with t = 1 + eps w1 > 0 and h = w2. Pairs stay pairs. By 3 above, one of the two signs carries at least half of the family. QED
So o(n^2) for (PP) gives o(n^2) for M3 with planar hubs. Test: 24 random cases, n = 4 to 6, 374 of 374 faces kept.

## 5. QUESTION.md
**Fact 1, repair.** F'' needs that no vector of Z lies in W. A piece p or q with gradient 0 does lie in W. At most one such p and one such q has a cell, each with at most n members of a family, so first leave out at most 2n members: abs(M) <= 2(2n^2 L)^(1/2) + 4n. The conclusion L >= c'n^2 stays for large n. Parallel gradients are covered by the tie rule.
The rest is right: at a fixed hub the value of f fixes y|W, since g = (h-f)/t; for intervals the least number of levels equals the largest number of disjoint ranges; L_x <= n; so at least (c'/2)n hubs have L_x >= (c'/2)n. d_x must be taken inside the one family M, as (LQ-B) says.
**Facts 2, 3** follow. In Fact 3 the second sign of eta_3 costs only a factor 2.

## 6. For the next reader
Open the old pages I could not reach: P688 (does F' really have no additive term?), and T1-S and Theorem H for the second point of 3.4.
Programs (exact fractions, own): `/home/claude/blitzC/B347/code/` corner.py, fam.py, rest.py, geo.py. In rest.py the family bound of F'' was also tried on small random (PP) cases; the families there reach at most 0.18 of the bound, so that is a weak test.
