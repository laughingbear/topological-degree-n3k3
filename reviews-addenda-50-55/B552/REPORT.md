# REPORT, reader B552, on PAGE.md
## Verdict: HOLDS (Theorem 1 and Theorem 2). No step fails, no repair of the mathematics is needed.
Wording remarks W1 to W4 at the end change nothing in the proof. W1 should go in before the claim is quoted next to (2C).

## 1. Step 0 (proved by hand)
- y_t: a triangular 2-face is exposed, so y_t is 0 at its three corners and > 0 at every other corner. Facets need not be tetrahedra: only the 2-face is used.
- (i) y_t >= 0 on X with zeros exactly at the member's corners in W, so these corners form a face of conv X. Every point of X is a vertex of conv X. Two corners: an edge of the polygon, each used once. Three corners: y_t = 0 on W, X is these three, one member. A segment gives one pair. So at most |X|+1.
- (ii) Exactly one corner x in W. conv X a segment or point: at most 2 hubs, each in at most (n-1)/2 members (other corners disjoint). Otherwise y_t(v) = y_t(x0)+s y_t(x1) > 0, since at most one term is 0. The functional l on W with l(x0)=l(x1)=0, l > 0 on the rest of X descends to W/v: all other hubs lie in l > 0. Hubs x, x' are parallel mod v only if v lies on the line xx'; that line meets the line x0x1 in at most one point, so finitely many s are bad. After scaling: (0,0,1,tau), different tau of any sign.
- Corners outside W: u_c = image in R^5/W, not 0 exactly because c is not in W; none can fall into the hub plane. Images can be opposite (v may be inside S); Lemma 1 removes this. Two used corners cannot give the same ray: if they lie in different members, d would have both signs on one ray; if in one member, that member would contain v in its span.
- (iii) A relation of a,b,c mod v, put into y_t, gives a true relation; so the images are independent. d_st = y_s - y_t vanishes at v, is -y_t < 0 on corners of s only, y_s > 0 on corners of t only, 0 on the shared one. On hubs d = x tau - chi, so the sign orders the hubs in time. d_st + d_tu = d_su exactly. Members with the same hub need no condition and none is used later.
- Losses: (|X|+1) + n (two hubs or two dropped hubs) = O(n). E only touching or cutting S plays no role.

## 2. Step 1, Lemmas 1 and 2 (proved by hand)
- Lemma 1: pair part right (at most one shared corner, not a hub because the hubs differ). Triple part: equal shared corners force the same corner in all three members, third equation follows. Different ones: a c12 + g c13 = 0 with c12, c13 both in member 1, so a = g = 0, then b = 0. Two shared corners only: a subset of this. Hub planes with c3 <= 0 (u_c = 0 in Theorem 2) are covered.
- Lemma 2: constants rechecked ((eps/4)n^2 + n <= (eps/2)n^2; 4M(M-1) boxes; M <= 9/eps gives 648). Angle claim right for all four sign patterns.

## 3. Theorem A (proved by hand; whole finite proof rederived)
- Order of constants: beta, kappa, s, then delta_0..delta_s, then N >= 1/delta_s; i is chosen after all of them. No circularity. Filling to 2^k costs at most a factor 4 in eps; dummies carry no members.
- Energy: E_i <= 2, telescoping, some gain <= 2/s. Pythagoras holds as f_i(p,I) is the mean of f_{i+1}(p,J).
- Cells/sampling: p_i is uniform in P, q_j uniform in Q, D independent of all p's. All K^2 pairs: Hoelder twice in each (C,D), Jensen over (C,D): >= eps^(K^2).
- (a) 3kappa N^2 members per side. (b) at most 2m|J| members per I and row: 2m/R. (c) f_i(p_r,I) > 2kappa by the cell, f_{i+1}(p_r,J') = 0; P(t_ij in J | p_i,p_r) <= delta_{i+1}, as q_j is independent of (p_i,p_r); the sum over J is a mean over (p_r,J'); Chebyshev. The q half uses the g part, so both halves together cost the gain 2/s once. (d) mean of N/|D| = number of cells; indices J counted through all of T, so neighbours across a border of I are covered.
- Sum: beta/4 + beta/8 + beta/4 + beta/4 = 7beta/8 < beta (also by sympy).
- End: neighbouring times have J-numbers differing by >= m+1, so the m intervals after the first lie strictly between; (b) keeps the outer ones inside I; (c) was demanded for all 2K corners and all 2m neighbours. So "all corners, all gaps, at once" is proved.
- Use on the page: P1, Q1, T of the cleaned family have at most n elements each (pad), t is injective on rows and columns because no two members share two corners, hubs H_c are those of the cleaned family. Hypotheses satisfied; K = 3, m = 1 is enough.

## 4. R2, (*), Lemma N (proved by hand)
- R2: at the witness W.u_p <= a_p, W.u_q <= a_q (equality if shared), W.u_r > a_r strictly, since r is not in (t;p,q). So strict conclusions are right; the zero of Phi lies strictly between any earlier and any later hub of r.
- F1 = P - beQ, F2 = Q - siP, be si < 1 (half plane): checked symbolically. (*) both ways.
- Lemma N: needed hubs: p' before and after e and before and after B; q' before and after e and A; one of each in the gap next to e. All are there by Theorem A (outer gaps included). g = h is allowed. The reversed case uses max(g,h).

## 5. Circle lemmas, steps 4 and 5 (proved by hand)
- Appendix B, items 1 to 8 and (I0) to (I5) rederived (symbolically too). Free corners, free hubs, any signs. R and M do carry V to W, W', V' with the orders and extra pairs of the table.
- Step 4: the four orders, and the gap next to e away from O, match the four lemmas.
- Step 5: both proofs right. The first uses N and V'' only; the exchange "transpose and reverse time" keeps (1,1) = "-". The short one does not use t33.

## 6. Section 0, sentence by sentence
1, 2: proved. 3: proved (rows M not needed; the side remark on P944 looks right, the flat position being a special case). 4: mathematically right for vectors in an open half space (drop unused vectors; used ones are extreme), but see W1; what P944 section 7, P944 Theorem 1, "M3 weak form" and P832 say was not supplied: not checked. 5: list of what is not given is complete as far as I can see.

## 7. T7 (5-space)
First false line: step 1, "R^4/(hub plane) = R^2"; it is R^3. By numbers on example D (n = 8, 64 members, 31 corners, each group of rank 3, i.e. flat): step 0 holds, y_t(v) > 0; directions of b0, b1, c0 have rank 3; no corner is ever between a b and a c direction. Lemma N is false there: p=b3, p'=b1, q=c_-6, q'=c_-9: e,A,B = 3,5,6, hub 4 of p' and q' in the gap, hubs 2 and 7 around. V is false there: p=b0, p'=b3, q=c_-5, q'=c_-7: A,O,e,a,B = 2,4,5,6,7 and d(O,e)+d(e,a) = d(O,a) with the right signs. So the theorem itself is false in 5-space (n^2 members), as it must be. The page's T7 table is right. T6 (P822) was not supplied: not checked.

## 8. Programs (all in this folder, exact numbers)
| program | what | output | status |
|---|---|---|---|
| circ.py | V, W, V', W', raw encoding (shapes of p, q normalised) | "unknown" after 60 s each | proves nothing |
| circ2.py | the same in a normal form without loss (p'=e1, q'=e2, p=(1,-1,..), q=(-c,1,..), t_e=0), each lemma run separately | unsat for all four, three solver settings, and again with q* / p* included; <= 2.2 s | exact computation |
| controls.py | circle allowed: configurations with all 10 pairs not crossing | exist for all four, rechecked with fractions; the named triple is the only circle | exact computation |
| controls.py | drop either extra pair | satisfiable, all four: both pairs are needed | exact computation |
| controls.py | wrong place of p (between p' and q') | satisfiable for V, W; unsat for V', W' (that control says nothing for these two) | exact computation |
| lemN.py | Lemma N, both cases, 8 orders | unsat; satisfiable without gap hubs, without hubs on both sides, and for A<e<B | exact computation |
| ident.py | all identities | 0 | exact computation |
| step5.py | all 9! orders | 684 satisfy N, 18972 satisfy V'', none both; N everywhere plus V'' only on the five parts without t33 that the short proof names: also none | exact computation |
| thmA.py | (a) to (d), Pythagoras, cells, end, K = 2, N = 16, 40 structures, full enumeration | all bounds hold; 23552 good samples have the claimed conclusion | search |
| lem2.py | Lemma 2 | 299 cases, all boxes good | search |
| shapes.py, shapes_big.py | 732 real polytopes with a flat group (E cutting, E touching, opposite corners, non-simplicial facets) | no failure in step 0, R2, N, V''; N had its full hypotheses only 46 times, first run not counted | search |
| d5.py | example D | section 7 | exact computation |

Note on t33: V'' is not needed on the four parts that contain t33. Lemma N is still needed for the cell (2,2) with neighbours t32, t23: dropping it as well leaves 288 orders. The page does use it (s22), so its remark "t33 is not used" is right.

## 9. Wording remarks (not errors)
- W1. Section 0, point 4: in (2C) as defined, any 5 vectors are independent, so a group of 4 or more vectors is never flat there. Suggested: "the case of one flat group in the setting of (2C) without the general-position condition". A small move to general position makes the group only nearly flat, which is open.
- W2. Section 0, point 5: "iterated-logarithm rate" should say log* (n0 is a tower whose height is a power of 1/eps), not log log.
- W3. Step 2: say that P1, Q1, T are padded to n elements without members before Theorem A is used.
- W4. kappa means two different things in Appendices A and B.

## 10. Not checked
P944 section 7 / Theorem 1, P832, M3, P822 (not supplied); T6; anything about rates beyond W2.
