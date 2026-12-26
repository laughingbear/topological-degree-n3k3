# B363: do the Lean statements in Priced say what P881 says? (2026-12-25)

## Read this first: which text of P881 was compared
I had no Projects tool, so I could NOT read the project page P881 (nor P707) itself.
I used the local copy /home/claude/lean707/cert1/P881.md (18:05, headed "draft for the reader"; the copy in cert1/B401 is byte-identical;
the copy in cert1/B400 is an older draft with other constants). For P707 I used cert1/B400/P707.md.
**That copy of P881 ends with section 7. It has no section 8.** The CERT1 numbers were therefore compared with the file cert1/CERT1/F1.json, not with the page.
Someone with the Projects tool must compare the page with cert1/P881.md, and section 8 with `cert1` (Statement.lean, last definition).
I did not read P849, the round log, or the reports of B400 and B401.

## Verdict
No wrong statement found. `section7` is the theorem of P881 section 7 (local text), GIVEN two assumptions, `PPrice L` and `HFin W L`, for a list `L` that the Lean files leave open.
So Lean does not yet prove the bound 1/6 - 1.54e-5. It proves "the bound follows from the two assumptions".

| | question | verdict |
|---|---|---|
| a | PricedBound, Section7, cert1_from | SAME WITH REMARKS |
| b | lemma1 / Lemma 1 | SAME |
| c | Budget, Wts, cert1, wtP, Clean | SAME WITH REMARKS (section 4); section 8 NOT COMPARED with the page |
| d | F0 to F3, places, place, dmg | SAME |
| e | Star, CleanOn, PatList, PPrice | SAME WITH REMARKS (the list is not in Lean) |
| f | HFin / (H) | DIFFERENT on purpose: weaker than (H), implied by it through a hand step |
| g | Lemmas 2, 3, 4 | SAME WITH REMARKS |
| h | contradictory or junk definitions | none found |
| i | axioms, sorry, tricks | clean |

## Every difference (files in Priced-copy)
1. **Section7, Statement.lean: extra hypothesis `W.eps <= 70`.** P881, Theorem: "If weights and numbers obey section 4, ... provided 595 + 4 al + 5 be + 2 de - c0/2 >= 45." No such condition there. It is used only for V = 7, where Lean uses the known bound 12d <= 2V^2 - 7V instead of stars. Harmless: CERT1 has eps = 0.0129.
2. **`Budget.c00`: extra hypothesis c0 >= 0.** Not in section 4 of the page. Lean proves only "number of ordered degree-3 pairs <= number of hole pairs with j = 1", where section 3 says "Hole pairs with j = 1: 2 E3". Harmless: c0 = 0.888803.
3. **`Star.h8`: stars only for V >= 8.** P881 speaks of all V >= 7. This makes both assumptions weaker; V = 7 is covered by item 1.
4. **`Budget.om` asks j >= 1.** The page says "for every possible (sign of lambda_v, a, j, n)". j = 0 is impossible for V >= 8 (proved: `inn_pos`). CERT1 satisfies the inequality for j = 0 too.
5. **`PatList` is a parameter.** Neither the 149 patterns nor the type table is written in Lean. P881: "For each listed pattern". `occ` may be any predicate, even one that mentions the damage. For such a list (P-price) is true for free (scratch theorem `taut_price`), and for the empty list as well. This is not a logical error: the implication is true for every L, and the whole load then falls on `HFin`. But "P881 is checked" can be said only after ONE explicit L is fixed and BOTH assumptions are proved for the SAME L.
6. **`PPrice` and `HFin` are asked for every star, whatever the sign of d.** Section 1 says "d > 0". The proof needs both C and its mirror image, and the sign model of the page does not use d > 0. So this asks no more than the page's method gives.
7. **`HFin` is not (H).** (H): "For every tree with labels as in P707". HFin: for every real star and every damage function with values 0 to 3. See below.
8. **`lemma3` (Section7.lean)** takes `PPrice` and `HFin` as hypotheses; the page says "whenever all G >= 0". The first display of Lemma 3 is not a separate statement (it is inside the proof, from `sum_weights` and `sum_dmg`). The constants 595 and -315 agree.
9. **`lemma4` (Place.lean)** says "at most two" tetrahedra where the page says "one or two". The same, because the empty set cannot satisfy `InAll` (the whole tree contains C).
10. `lemma1` holds for V >= 6; the page has V >= 7. Stronger.

## Details
**a.** All corners joined, V >= 7, |d| <= (1/6 - eps/840)V^2. General position is asked only for surface tetrahedra and the counting point, so Lean proves more. eps = 32347/2500000, eps/840 = 1.5403e-5, which fits the "1.5e-5" in the page title.

**b.** 17/2 V - 9/2 + (5/2)q + sum def + (3/2) sum pi(level). The sum runs over ordered pairs (T,v) with v not in T, so a 5-set can enter five times. For V = 5 this gives 5 * 1/5 = 1 = [even], as the page needs. pi = 1/5, 1/30, 1/105, 1/280 checked in Lean. def = 2,0,1,2,0 agrees.

**c.** The six clean budgets, the seven table rows and the unclean budget agree number by number. `n >= z - j` is written `4 <= a + n + j`. `patn` is (5) or (1); (5) can never be unclean, so r = 0 occurs only for (1) with n >= 1, as on the page. `wtP` gives OM exactly to the triangles that are not clean, in all four stars of the pair. The leftover branches cannot occur for clean triangles, except at edges of degree 3: a clean triangle there gets 0, an unclean one OM >= 0. These edges are left out of the sum, so this only helps the right direction (`deg3_wtP`). CERT1 equals F1.json in all 15 numbers; the smallest slack is 6e-7.

**d.** F0 and F1 have the end a in T and b outside, and are used for both orders of the ends: each fact counts once in a star. F1 also asks c /= b. A hole pair whose lone corner is p or q is not a fact, as on the page. F2 sits at T itself, 3 units for each end. F3 puts c on the ring and uses the place of all five ring corners. The ring is the set of corners of the surface tetrahedra at pq. F0 costs 3 at each of at most two places.

**e.** `CleanOn` covers all fan triangles at O, listed or not, as the bold text of section 7 demands. O is non-empty, connected and part of the tree. The damage is not capped, as on the page. `dmg_ge` (Catch.lean) shows that O catches the charge of every fact whose ring corners are corners of O. For F0 it guarantees **3 units, not 6**.

**f. What the step from (H) to HFin hides** (page: "Given a real star, write its tree ..."; P707 sections 5 and 10):
 1. circular order of the ring; which sides belong to the p-fan and which to the q-fan (ac, bd);
 2. an inner side is negative from exactly one side; the signs p+t, q+t agree on both sides of a glued triangle;
 3. ring sides with a negative tetrahedron pqcc' are relabelled along the whole chain, and the ends of the chain are unclean;
 4. after relabelling, every occurrence of a pattern or an excluded type in the labelled tree is a real occurrence `L.at`. So `L.occ` must be at least as wide as the matcher of the tree program (all turns, mirror images, exchange of p and q), and for types it must use the label as written, that is the sign of pqcc' seen from the tetrahedron;
 5. the kinds of clean triangles and all weights are unchanged;
 6. k = 4.
Items 1, 2, 3, 5, 6 are true facts about real stars, and I found no gap in the page's argument for them. Item 4 cannot be checked before L is written down. With such an L, (H) implies HFin.
Item 4 pulls L wide; PPrice pulls it narrow. This is the place where a mistake could hide.

**g.** `count_F0`, `count_F1`: at most four stars (`one_end` replaces the K_(3,3) argument by a count). `count_F2`, `count_F3`: the star is determined by the pair. The total 24q + 4(neither) + 3 + 1 agrees with the page.

**h.** `Star` is satisfied by real shapes (tested with 8 to 11 corners). `place`, `places` fall back to the empty set only when no place exists, and Lemma 4 excludes that for all facts used. pi(0) = 24/0 = 0 is never met, since a level is at least 1. The subtractions 4 - a and j - 2 are over the reals. X.card = 7 against 8 is handled (item 3).
If a real star had G < 0 with CERT1, the two assumptions could not both hold. I searched for one: none found.

**i.** All eight copies were compiled again in B363/b: exit 0. `#print axioms` for lemma1, lemma3, lemma4, pair_budget, cert1_budget, sum_weights, sum_dmg, section7, cert1_from, dmg_ge: only propext, Classical.choice, Quot.sound. grep over Priced, BelowSixth, LeanShapes, TwoPolygons: no sorry, axiom, native_decide, unsafe, implemented_by. The macros are short tactic names only. The copies are identical to proj/Priced.

## Exact test (t.py, integers and fractions, run seed 1, 200 s)
1,088 random shapes with all edges and 8 to 11 corners, 194,641 stars evaluated (many while searching for a small G):
- Lemma 1 holds as an equality on all 1,088; "j = 1: 2 E3" holds on all;
- the charges of F0 to F3 stay below the prices of Lemma 2, and the first inequality of Lemma 3 holds, on all 1,088;
- G with damages cut at 3 is never negative; the smallest value is 3.0009.
Limit of the test: most stars were unclean, and almost no clean stars of high degree occurred. It says little about (P-price) and (H) there.

## Errors in P881
None found in the statements of the local text. Two places to make clearer:
- section 7, (P-price), "F0 to F3 with their prices": for F0 the price inside a part O must be 3, not 6, since only one of the two places is sure to lie in O;
- the page could say that c0 >= 0 (Lean asks it).

## Not checked
The live project pages P881 and P707; section 8 of P881; that (P-price) or (H) is true; the 149 patterns and the type table; the solver and tree program runs; the Lean proofs beyond recompiling Priced (the older base files were not compiled again; none of their sources is newer than its compiled file).

# Second pass, page text of 19:07 (file P881-page-1907.md)
I read the whole file and went through a to i again. The file was built by the coordinator from the draft plus the changed passages; it was not compared byte by byte with the live page, and I could not do that either.
This part replaces the first section's remark "section 8 NOT COMPARED".

| | verdict now | change |
|---|---|---|
| a | SAME WITH REMARKS | stays |
| b | SAME | stays |
| c | SAME WITH REMARKS | section 8 now compared: SAME |
| d | SAME | stays |
| e | SAME WITH REMARKS | stays |
| f | DIFFERENT on purpose (weaker than (H)) | stays |
| g | SAME WITH REMARKS | stays |
| h | none found | stays |
| i | clean | stays (sections of the page do not matter here) |

- **Section 8 against `cert1`.** All 16 numbers are equal as exact fractions (15 fields, and eps = c0/2 - al - be = 32347/2500000), compared by program. eps/840 = 1.54033e-5, so the constant 1.54e-5 in the status line is rounded down, the safe way. The file F1.pat has 149 patterns. The "least total 9116*10^-7" and both program runs are not in Lean and were not checked by me; my smallest real value of G (3.0009) does not contradict it.
- **F1, longer text** ("the one positive sign of pattern (1) is at a corner of T, not at c"). Same in Lean: `Pat` asks for x in T with posSet = {x}. A pair whose only positive sign is at c has s = true, a = 0; it is not `patn`, counts as F1, has def = 2, and gets OM.
- **(P-price), longer text** (an unlisted fan triangle with its three corners in O lies on a tetrahedron of O). The argument is right: the border tetrahedron contains the three corners, so the sets S_c meet pairwise, so O contains a tetrahedron with all three corners, and a fan triangle lies on only one tetrahedron. Lean's `CleanOn` speaks of the triangles at tetrahedra of O, which by this argument covers these too. A proof of `PPrice` must supply this small step.
- **Theorem, "2V^2 - 12 |d|" and "For d <= 0 reflect the vectors".** Same as `PricedBound` with the absolute value. `section7` applies the one-sided bound to the map and to its mirror image, with no case split; d = 0 is included.
- **Still not on the page:** eps <= 70 (used for V = 7 only) and c0 >= 0. CERT1 satisfies both.
- **Main open point unchanged:** the list L is not written in Lean. `PPrice` and `HFin` must be proved for one and the same L.
- **Errors in P881:** none found in sections 1 to 8. The wish stays: say in (P-price) that F0 counts 3 units inside O, not 6.
