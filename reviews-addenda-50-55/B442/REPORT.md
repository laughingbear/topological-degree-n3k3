# REPORT cold reader B442 on PROOFS-line.md (2026-12-25)
Work by Claude; no human has read it. No win for either side; (RPS) in (PP) stays open. Every proof step in sections 1 to 5 derived again by hand. Own programs, exact 128-bit whole numbers (overflow stops the run or rejects the candidate) or Python whole numbers; the author's programs were not opened.

| statement | verdict |
|---|---|
| Sec. 0/1 normal form, conditions for two and three members | CORRECT |
| Lemma 1 | CORRECT |
| Theorem R survives | CORRECT AFTER REPAIR (R1) |
| Remarks on Lemma S, M+, F'' | CORRECT |
| Remark on T1-S (where the old proof breaks) | only read; the quoted line is in P723 |
| Theorem 2 | CORRECT (Theorem D itself: "always" form rechecked, its proof only read) |
| Theorem 3 | CORRECT |
| Lemmas J, K, mirror forms J*, K* | CORRECT (mirror forms use t > 0) |
| Theorem 5: claim and count | CORRECT |
| note (i) | CORRECT AFTER REPAIR (R2) |
| note (ii) | CORRECT in the order n^2 (no crossing for m = 4..7 among ceil(m^2/2) members on about 3m points, n^2/18); the constant 1/12 NOT CHECKED, no source for it in the pages I have |
| note (iii) | CORRECT (with different b's, t > 0) |
| note (iv) | CORRECT AFTER REPAIR (R3) |
| Sec. 6, 7, 8 | NOT CHECKED, except: forbidden paths 1,3,9,19,38 and "all Pak pairs unclear" confirmed; the consequence of Lemma J in sec. 7 is right |

## Repairs
**R1.** Old: "cut ... into R blocks with at most 2n/R + 1 gradients." False if many gradients lie on one line through 0 (all p = multiples of one vector: they cannot be separated by markers). New: "First move the p's and q's a little so that no two are parallel or 0; absence of circles and crossings survives (for three members it is common heights: the rays of each member are independent, so y_t can be corrected, and all other conditions are strict). Then cut ..." Also: 4R classes are enough (block i, sign of e at p, sign of e at q), so L° <= 4R L°_+ + 2n^2/R + n.
**R2.** Old: "with free P_j, R_k: Theorem P is a special case". (M1) says gamma = 1/R_k does not grow with k, so it FAILS as soon as R_k > R_(k+1). New: "with free P_j and non-decreasing R_k", or use Theorem 5' below, which covers free R_k in [2, q/4].
**R3.** Old: "order n^2 in (M1) needs members of depth of order n". (M1) says nothing on members with b_j > c_k t. New: "order n^2 members with b_j < c_k t in (M1) need order n^2 members of depth of order n (depth counted in all of C)".
Wording: "Delta = 1" in section 2 should be "D = 1"; "word for word" for Theorem R is loose (other constants than P829). Section 0 "only beta + gamma > 0 is used": t > 0 is used too in Theorem 5 and the mirror forms; b, c may have any sign (rays (-1,-beta,0,b), (1,-gamma,c,0)).

## Theorem 5' (addition, UNREVIEWED)
Signs (+), different c's, and **(M1')**: c_k < c_k' implies c_k/gamma_k <= c_k'/gamma_k'. Then Theorem 5 holds with the same bound. (M1) implies (M1').
*Proof.* (M1) is used twice. (1) T2 before T1. Let -d = (X,H,Z,tX) be allowed for (T1,T2), X > 0 (X = 0 is excluded by Lemma 1). If gamma_k >= gamma_k2: old proof. If gamma_k < gamma_k2: Q_k2 < Q_k gives H < 0 and (c_k2 - c_k) t X < (gamma_k2 - gamma_k)|H|; P_j < Q_k gives (beta_j + gamma_k)|H| < (c_k t - b_j) X, so |H| < c_k t X/gamma_k. Together c_k2/gamma_k2 < c_k/gamma_k, against (M1').
(2) (a) of Lemma J. If gamma_k3 >= gamma_k2: old proof. Otherwise r = D2/D3 satisfies 1 <= r <= gamma_k2/gamma_k3 <= c_k2/c_k3, so c_k2 u - b_j >= r c_k3 u - b_j >= r (c_k3 u - b_j). The rest and the count do not use (M1). QED
Pak: c_k/gamma_k = q^(2k), so (M1') holds for all R_k; c_k = q^(2k)/R_k grows since R_k <= q/4.

## Computed
- a1: 73,721 triples, definition x1-z2 = x2-z3 = x3-z1 against the conditions of section 1: 0 disagreements (certificates checked). Lemma 1: 212,634 allowed d, 0 failures.
- a2, a3: J, K, J*, K*: 116,137 cases that meet the hypotheses, most of them with a crossing pair (then a circle is automatic); 4,876 more (seeds 1, 2) with all pairs crossing-free, 1,092 of them with equality in (a) or (b): always a circle.
- t5: Theorem 5, about 39,000 greedy circle-free families, n = 5, 6, 7, 9, 12, 16: claim used 6,862 times, never broken; best |F|/bound 0.48 (n = 5), 0.21 (n = 16). Numbers too large for 128 bits were counted as circles, so families for n >= 9 may be smaller than possible.
- a4: the claim as a three-member statement: 39,895 pairwise crossing-free triples, 15,653 with c t = b_j2: 0 failures. Without (M1) 590 of 12,122 are no circles, so some such condition is needed.
- a5: Theorem 5' on triples where (M1) fails: 758 crossing-free, 0 failures; with (M1') broken 22,456 of 22,456 are no circles.
- pak.py: M = 1, m = 4..8: (M1), b < c t, depth 1 hold. Free R_k (random, falling; m = 4, 5, 6): (M1) false, depth 1, all forbidden paths still circles.
- t3: Theorem 3, 4,204 crossing-free families n = 4..14, best ratio 0.58, key step used 1,216 times, 0 broken. thmR.py: 75,779 pairs (p,q), split always gives signs (+), at most 4R classes.
- Not tested by program: Theorem 2, the cutting bound of Theorem R on families.
All tests are small; they test steps, not the order.
