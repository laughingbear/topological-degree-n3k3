# B400: cold reading of P881, sections 2 to 7
**Result: not broken.** (P-price) + (H) imply the theorem with the stated constant 1/6 - eps/840. No constant is wrong in the unsafe direction. Section 7 needs three clarifications of wording (R1 to R3); without them a program could implement a too narrow (H). Two constants can be improved (S1, S2). Whether (P-price) and (H) hold for a list was not checked.

| item | verdict | reason |
|---|---|---|
| 1. Lemma 1 | CORRECT (not sharp, S1) | (T,v) with B = all corners on v's side is a hole pair when v enters iff T is before v and v before B - v: 4!(L-1)!/(L+4)!. The sum over v covers both sides of T. At most one pair is lost per order (first five corners, v fifth), so the loss is <= 1. 3D >= 1.5(V-6) + 1.5 sum gives 8.5V - 9. Unit prices 175, 21, 3.5, 1 right |
| 2. Section 3 | CORRECT | per corner v: V-4 hole tetrahedra, V-5 inner faces; j = 1 is one-to-one with ordered degree-3 edges (V >= 6) |
| 2. Clean budgets | CORRECT | star (v,t) sees face v+T-t as hidden face, the other three as sides; all six lines derived. Only j = 1 has a seat on a degree-3 edge |
| 2. Unclean budget | CORRECT | n >= z-j; n >= 1 if r = 0. The 4q incidences (v in a negative surface tetrahedron) all lie at unclean pairs, so n(127-4be)/4 sums to exactly (127-4be)q, with no sign condition. 48 + 4be + (127-4be) = 175: no double use |
| 3. Lemma 2 | CORRECT (not sharp, S2) | F1 is paid only by the -8r reserve, F2 only by level 2, F3 only by level 3, F0 only by the 48. A pair that is F1 and also unclean in its own four stars is paid once |
| 4. Lemma 3 | CORRECT | 70*8.5 = 595, 70*9 = 630; 90V >= 630 for V >= 7. Holds for every sign of d |
| 5. Lemma 4 | CORRECT | W has k-3 tetrahedra and k corners, so each gluing adds one corner and S_c is connected; Helly argument right. Fix n(C) once per C if there is a choice. An occurrence with all named corners contains n(C); for F0 it contains one of the places with 3 units |
| 5. min(3, .) | CORRECT | all rho <= 3 and all charges are integers |
| 6. Section 7 | CORRECT WITH REPAIR (R1 to R3) | see below |
| 6. k = 4, k = 6 | CORRECT | k = 4: the inner side is negative from one ear; an ear has j <= 2, so that ear is not clean. k = 6 needs no special case, provided (H) is run for every k >= 4 |

**Repairs (text for section 7).**
- **R1 (replace "a ring side at it may also be written as an inner side").** "At a border triangle that is not clean, every label and every sign is admitted, also those that cannot occur with a clean triangle: each of its sides may be a ring side, a side of the p-fan or a side of the q-fan, with either sign, and no tetrahedron with this side as diagonal need exist; the signs p+t, q+t are free; the weight is OM in every case." *Reason:* the relabelled chain at cc' starts at a p-border triangle and ends at a q-border triangle, and has no diagonal. A side of the p-fan at a border triangle of the q-fan never occurs with true labels. A program that forbids it, or that asks for the diagonal, misses every star with a negative ring tetrahedron.
- **R2 (add to (P-price), type table).** "The label of a side enters only through the sign of p q c c' as seen from the tetrahedron, never through 'inner' or 'in the surface'. Signs at border triangles that are not clean are not used." *Reason:* a relabelled side is not really inner; the exclusion must hold for the real tetrahedron.
- **R3 (proof of the Theorem).** Replace "with the true labels" by: "with the true labels, except that each ring side cc' with p q c c' negative is written along its whole chain as a side of the p-fan, negative towards its p-face. Both border triangles on cc' have a negative surface face, so they are not clean; no clean triangle and no true diagonal is touched. Listed objects never assert that a side is inner, so no pattern appears." The last sentence must be true of the list used (true of the objects named in section 7).
- Trivial: say that for d <= 0 the first inequality is clear (eps <= 140), d = 0 included.

**Improvements (optional, safe).**
- **S1.** Lemma 1 is an identity: 2D of a 4-simplex is 2 + [even], which cancels the lost first-five terms exactly. So **2V^2 - 12d = 8.5V - 9/2 + (5/2)q + sum def + (3/2) sum_even pi(L)**; 630 becomes 315, and 90 becomes 45.
- **S2.** F0 and F1 are seen in **at most 4 stars, not 8**. For fixed e there is only one x: for F0, T-e is a face of the planar link of e; for F1 with the pair (c,T), T-e is a face of the link of e in P-c, and the ring adjacencies of x survive in P-c. Two x and a new vertex inside that face would give K_(3,3). So F0 costs 24, leaving 151, and F1 costs 4. The unclean budget becomes 4 OM <= al + be z + de(j-2) - (c0/2)[j=1] + 70 def + 21[even] - **4r** + n(**151** - 4be)/4; or double the charges of F0 and F1 at the old price. This slackens (H).

**Derived again by hand:** everything in the table. **Only read / taken as known:** 7V + (5/2)q + 3D + sum def = 2V^2 - 12d, the recursion for 2D, the sign relations of P707 section 6, P707's table and pattern list.

**Tested by program** (test.py, test2.py, test3.py; exact integers; 8,400 pairs shape + vectors, V = 7 to 11, 194,104 stars of degree 4 to 9, d from -6 to 6; no failure): S1 as an identity with d counted separately; section 3 counts; seats of clean pairs; tree and S_c connected; Lemma 4 against all connected parts; at most 4 stars for F0 and F1 (4 is reached); chains at ring and inner sides (2,800 cases); negative ring side implies two unclean triangles; Lemma 3 with 57,600 random weight sets under the stated budgets and 9,600 under the budgets of S2.
**Limits of the tests:** in the 2,800 cases where kinds were counted, b2, h, bi never occurred (hand proof only), M and Xb rarely (57 and 19 seats); 46 unclean types met; no star of degree > 9.
