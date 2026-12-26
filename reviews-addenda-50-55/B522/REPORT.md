# B522 report on P834 (Lemma B, Theorem 12, then the rest)
I could not break any main statement. Five repairs are needed; some sentences claim too much (part e).

## (a) Verdicts
| statement | verdict | status |
|---|---|---|
| Example, section 1 | CORRECT | DERIVED AGAIN + program |
| Lemma B | CORRECT AFTER REPAIR 1 | DERIVED AGAIN, without general position |
| "Useful form" | formula CORRECT; "never becomes parallel" WRONG (repair 2) | DERIVED AGAIN |
| (PP) determinant, signs (+) | CORRECT | DERIVED AGAIN |
| Lemma C | CORRECT | DERIVED AGAIN |
| Theorem 12 (a) | CORRECT, 4 and 39 right | DERIVED AGAIN |
| Theorem 12 (b), P or Q flat | CORRECT | DERIVED AGAIN |
| Theorem 12 (b), X flat | CORRECT AFTER REPAIR 3 | DERIVED AGAIN |
| Theorem 12 (c) | CORRECT, given Corollary 11 | DERIVED AGAIN |
| Section 4 | CORRECT AFTER REPAIR 4 | DERIVED AGAIN |
| Proposition 13 | CORRECT AFTER REPAIR 5 | DERIVED AGAIN |
| Section 2 guesses, section 5 table, T6 | NOT CHECKED (gap 4's formula is right) | ONLY READ |

**Lemma B, my proof.** g_x is the maximum over (p,q) of lines with slopes s_pqx. At a meeting point the slope just above is the maximum over the active pairs, just below the minimum; the active pairs are the same for x and y. One strict sign of det orders s_pqx against s_pqy for every pair, so g_x - g_y changes sign strictly, always in the same direction. Hence at most one meeting, also at wall points and corners.

**Theorem 12 (c).** Given eps, use Corollary 11 with c = eps/K(eps). It is uniform and needs only sizes <= n, so small classes and t-values depending on n do no harm. The other eps n hubs have at most n members each. Total <= 2 eps n^2.

## (b) Repairs
**1. Lemma B, det = 0** (t_x = t_y, grad w_x = grad w_y; a general small move could destroy the sign).
- Old: "for every two hubs x, y the sign of det(N_pqx, N_pqy) is the same for all p, q (condition (DET))."
- New: "for every two hubs x, y either det(N_pqx, N_pqy) is not 0 and has the same sign for all p, q, or t_x = t_y and grad w_x = grad w_y (then the curves never meet; small moves keep such pairs) (condition (DET))."

**2. Useful form.** In the page's own example det is never 0, yet there are 265 arcs (5,148 values > 0, 5,148 < 0).
- Old: "(DET) asks that grad q - r_xy never becomes parallel to N_pqx."
- New: "For t_x != t_y, (DET) asks that det(N_pqx, grad q - r_xy) has one strict sign for all p, q; 'never parallel' is not enough."

**3. Theorem 12 (b), X flat.** With the stop n^(1/2) of Corollary 8 and Theorem 5, the K rests can add up to K n^(3/2).
- Old: "if X itself is flat, Theorem 5's argument."
- New: "if X itself is flat, halve P and Q in each class with X_i in full and stop at 2^J = (Kn)^(1/2): the hubs cost C 2^J n, the rests K n^2/2^J, together C K^(1/2) n^(3/2); the other terms as before."
- Possible gain: if the points of X lie in one plane and t is not constant, then w = alpha + t beta + s gamma. A linear change gives w = s gamma, which is (PP), so Theorem 5 gives C n^(3/2) log n without K. This rests on Theorem 5, whose halving I only read.

**4. Section 4, missing case t1 t2 = 0.** Add as a new item:
- "- t2 = 0 (or t1 = 0): a and x (or b and x) restrict one variable only, so v lies on a wall between two cells or on the border of a convex set, and each such pair is used once: at most C(|P|+|Q|+|X|) members. Both 0: v lies on the border of a convex set, same bound."

**5. Proposition 13.**
- Old: "K^2 classes with a2 = A, b1 = B, 1 - AB not 0."
- New: "K^2 classes with a2 = A, b1 = B. If AB = 1, a and b restrict one variable only: at most C(|P|+|Q|) members, as in section 4. Now let 1 - AB be not 0. 'Flat' means: the points lie in one plane (span of dimension 3 in R^5)."
- Reason for the last sentence: a plane that contains only the w's is destroyed when x is scaled by c1.

## (c) Coverage
Taken as given: P833 Theorem 6, Lemma A, Corollaries 7, 8, 11; P832 Theorem 5. Their hypotheses hold where P834 uses them. Not read: ledger R84, R87 to R89; P829 and P830 (word search only).
Elekes' theorem (section 2) exists: "On linear combinatorics, I", Combinatorica 17 (1997). I saw it only second-hand, as Lemma 2.3 of https://arxiv.org/pdf/1206.2717, for m >= C n lines. Look up the form for exactly n lines before use.

## (d) Tests (own programs t.py, u.py, v.py; exact)
| test | cases | failures |
|---|---|---|
| example (5,4,4), (9,8,8), (13,12,12), three more sizes | 25, 113, 265; 9, 97, 21 arcs, all = 2k(m-1)+1 | 0 |
| Lemma B: at most one meeting, arcs <= X | 23,050 configurations, 66,027 hub pairs, 15,347 meetings at break points | 0 |
| control: (DET) false | 16,761 configurations | 7,073 with two or more meetings (most 5) |
| (PP), signs (+) | 39,470 hub pairs, 2,475 with equal t | 0 |
| arcs <= 2m - 1, constant t | 1,500 | 0 |
| rest pairs / n^(3/2), n = 1024, K = 1, 4, 16 | stop n^(1/2): 0.97, 2.68, 7.26; stop (Kn)^(1/2): 0.97, 1.36, 2.42 | supports repair 3 |
| coordinates in Proposition 13 | symbolic | 0 |

Lemma B was tested only with 2 to 5 elements per group. The member bounds were not tested (above n^2 at reachable sizes). Section 4 has no program test.

## (e) Sentences that claim too much
- Plain words, "families have o(n^2) members": add "conditional on P926", as in (c).
- "two hubs can then change places order n times ... (exact example: 25, 113, 265 arcs ...)": these numbers count the arcs of ALL hubs. Two hubs change places 2k times (k = 4: 8 changes, 9 arcs).
- "For K growing with n and no flat group, (c) stops": a slowly growing K still works, because Corollary 11 gives phi(n) n^2 with phi -> 0, and K phi -> 0 suffices. New: "For K growing faster than some unknown slow function, (c) stops."
- "Real gap, not only a missing constant": supported only by the additive picture; no geometric example.
