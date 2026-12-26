# B364: does the Lean theorem say what page P881 says? (fresh reader, 12-25)

## Verdicts
1. **YES.** `priced_bound` is the Theorem of P881 with the data of section 8, for the class of the page (a little more general). Constant right: eps/840 = 1.5403*10^-5. The hypotheses can be satisfied (proved in Lean, `ex.lean`).
2. **NO assumption left.** Axioms: propext, Classical.choice, Quot.sound, nothing else.
3. **PARTLY.** (P-price): yes, for the 149 patterns as on the page and for a type list that is not the one described in R3. (H): proved for all REAL stars, not for all abstract labelled trees as the page states it. Neither touches the final theorem.
4. **YES.** 149 of 149 patterns and prices equal F1.pat (own parser), all weights equal section 8.
5. **YES.** Every tetrahedron of a real star is treated, every field of `Cx` is filled by a proof, nothing in `real_bound` is vacuous.
6. The sentence may be written, with the additions listed at the end. No error was found that touches the theorem.

## 1. The theorem
* `PricedBound` (Statement.lean:141): for X with `Config X`, V = |X| >= 7, `AllEdges X`, `General X C z`: |shapeDegree| <= (1/6 - e/840) V^2 over the reals. FinalP.lean:109 gives e = 32347/2500000. I restated it with everything written out; Lean accepts it (`ax.lean`). The printed term uses only Mathlib's <=, absolute value, card and power.
* `Config` (LeanShapes/Defs.lean:21): corners as vectors (p,1) of 5-space, any five independent, all in an open half-space. Every point set in general position in R^4 gives one, so no shape of the page is lost.
* `IsFacet` (Geom.lean:15): four corners on which a linear function vanishes while it is positive on the others. `EdgeOf` (Hole.lean:12): a pair inside a facet. `AllEdges` (BelowSixth/Statement.lean:22): every two corners; so every point of X is a corner.
* `General` (Final.lean:153): only the four image vectors of each FACET are independent, and z lies on no wall of a facet. This is weaker than "all w_c general" on the page, so the Lean theorem is stronger. The proof moves the vectors a little without changing the degree (`exists_total`).
* `shapeDegree` (Final.lean:158): sum over facets whose image cone contains z of (orientation) * (sign of the determinant), which is d = A_0 of the page. Own exact evaluation (`deg.py`; V = 7, 8, 9; 60 random maps each, 3 counting points): independent of z, all edges present, V(V-3)/2 facets; largest |d| seen 1, 2, 1. So it is not constantly 0.
* **Real examples** (`ex.lean`, no sorry, standard axioms): `cyc_all` (cyclic shape has all edges for every n >= 7), `cyc_general` and `cyc_gen4` (a general map), `cyc_star` (`Star` holds for the edge {0,1}, n >= 8), `applied` (the theorem used for n = 8).
* V = 7 is done apart, by the known 12|d| <= 2V^2 - 7V (Section7.lean:95-99); stars are used from V = 8 on (`Star.h8`).

## 2. Assumptions
* Own run of `#print axioms` for priced_bound, hfin_cert1, pprice_cert1, section7, cert1_from_H: the three standard axioms each time.
* Search in Priced, BelowSixth, LeanShapes, TwoPolygons: no sorry, axiom, native_decide, implemented_by, extern, unsafe, csimp, opaque, no option that skips a check, no new notation or global instance. Options used: recursion depth, heartbeats, two linter switches. Four tactic macros, harmless.
* Finite parts use `decide +kernel`: the Lean kernel computes them, the compiler is not trusted.
* No source is newer than its compiled file. I compiled 14 hand files again from source and ran `leanchecker` on FinalP, MainP, C1CoverP, C1P7, Pr0, TyQ3: no complaint. I did not replay all files (others run that).
* Controls (kernel): the checks return false for c0 raised, for pattern 0 with price 2 or without its surface entries (same certificate), and for root form sR95 with a higher target or without its forbidden combinations.
* Stale comments, only words: Statement.lean:130 and 133 and PPriceAll.lean:64 still say ASSUMPTION.

## 3. (P-price) and (H): differences from the page
Same as on the page: weights of a triangle (`wtP`), clean / not clean, budgets (`Budget`, checked line by line and again by numbers in `wts.py`), facts F0 to F3 and their charges 3 per place, 1, 3, 1 (`F0`, `F1`, `half`, `F3`, `dmg`), damage 0 to 3, patterns only on a connected part with clean border triangles (`PatList.at`), exchange of p and q, both senses of the circle.
* **D1, the main one.** `HFin` (Statement.lean:136) speaks about REAL stars with V >= 8 and any admissible damages. Page (H) speaks about EVERY labelled tree. `HFin` follows from page (H) by the translation, not the other way round. Lean has no theorem "for every labelled tree". The page's (H) as written is therefore not proved in Lean; what the proof of the Theorem needs from it is.
* **D2, type table.** `badTy` = label well formed, sign word not in the table `TyT` of P707. I computed the table of R3 myself (`typetab.py`): 2,200 types in both. Excluded with every sign word: 684 in Lean (the number in P707), 480 by the words of R3. The two tables differ for 532 types:
  - 332 types, all with at least two ring sides: Lean only excludes more. `RelW` (TypP.lean:21-25) uses that a side called ring side IS in the surface. Page section 7 says the label enters "never through 'inner' or 'in the surface'". So the page and the Lean list disagree here.
  - 200 types with no border triangle: Lean keeps sign words that R3 excludes (harder for the finite check, not easier); those with ring sides may also lose some. Over all types: 2,848 sign words excluded only in Lean, 1,400 only by R3.
  - For the 64 types without ring sides and without border triangles, B401's `table.bin` agrees with my R3 table in all 64.
  Every exclusion in the Lean list is proved to cost at least 3 (`tyP_ok`, `badTy_price`), so this is a difference of lists, not a gap.
* **D3.** The Lean proof is coarser than the page's program: a tetrahedron with damage 1 or 2 is free of all rules, as if it had 3. That proves more than needed. The least total 9116*10^-7 of the page is NOT reproduced; Lean shows only ">= 0".
* **D4.** The places of Lemma 4 are chosen (`place`, `places`) as any one, or any at most two, tetrahedra with the property of the lemma. Same meaning.
* `LCert1` = 149 patterns with their prices, or a bad type with price 3 (ends in either order).

## 4. Data (`cmp.py`, `wts.py`)
* All 149 objects equal: number of corners, tetrahedra, triangles with kinds, surface triangles, ring sides (with the rule "side in both fans = ring side"). Prices: 130 times 1, 8 times 2, 11 times 3; no mismatch.
* Lean keeps the four corners sorted, so "ac side of the q-fan" is not written. Nothing is lost: each pattern is connected and lists a triangle, and all listed and glued triangles fit the diagonals of the file (checked for all 149).
* The numbers after "pattern" in F1.pat run to 169 with gaps; Lean counts 0 to 148 by position. Say this if a pattern is quoted by number.
* cert1: 15 of 15 numbers equal the page; wI1 = 10^7 times the page, 12 of 12. Smallest slack in the budgets 6*10^-7 (line Xb + 3M), so exact fractions matter; they are exact. 597.33 >= 45.

## 5. From a real star to the labelled tree
* `rel_existsP`, `rel_exists_entryP` (LabP2.lean): EVERY tetrahedron gets a label; the program's rules (`okL`) are claimed only if its triangles are clean.
* `Good` = clean and damage 0; all others go through `free_val` (MainP.lean): damage 1, 2, 3 costs at least one unit; without damage there is an unclean border triangle of weight OM. Its other border triangles count min(OM, clean weight) or OM (`bval`), any signs, no pattern reported.
* Ring side with negative p q c c': label "side of the fan at p" through `BadR` in `TP` (Lab.lean). Its two border triangles are unclean, as on the page.
* `real_bound` starts at a leaf of the real tree (`ex_leaf`) and sums over the whole ball; `node_all` proves that a part is the tetrahedron plus its disjoint branches. Degree 4 = no glued face = field `f1`, proved by `freeR1_ok`. The ball is not empty because the degree is not 3.
* `Cx` in FinalP.lean:66-92: all 19 fields have proofs. `no` and `ty` come from the hypothesis of `HFin`; the finite fields from `D1_ok`, `TPs_ok`, `TRs_ok`, `cvP`, `cvR`, `freeE1_ok`, `freeR1_ok`, `mn_ok`. `cr` asks only for roots with exactly one glued face, enough for a leaf.

## 6. What may be written
Allowed: "**P881 with CERT1, all edges present: |d| <= (1/6 - 32347/2100000000) V^2 for V >= 7 is checked in Lean 4 with Mathlib (`Shapes.P707.Priced.priced_bound`), no assumption left.**"
Beside it:
* Only Lean's three standard axioms; the finite parts are computed by the Lean kernel, no solver or C++ program is trusted.
* Not "(P-price) and (H) are proved in Lean" without more words. Write: "(P-price) is proved for the 149 patterns and the type table of P707; (H) is proved for every real star, in the form the Theorem needs, not for every abstract labelled tree; the least total 9116*10^-7 is not part of the Lean proof."
* Proved in another way than on the page: Lemma 1 (removing corners one by one instead of a random order), "a hole pair is used in at most 4 stars" and the other counts, Lemma 4 (counting glued triangles), (H) (induction over the real tree with a state table).
* NOT covered: shapes with missing edges (P883), CERT2 and the constant 3.11*10^-5 (P882).
* The charges of F0 to F3 are in Lean as written on the page, but only as steps of the proof.
* To correct on the page: the status line "NOT Lean-checked"; and R3 with the sentence "never through ... 'in the surface'", or a note that Lean uses the larger list of P707 (684 types).

## Limits of this review
I read the hand files (parts of Pair, Sums, Place, Charge and PieceP only at the statements) and samples of the generated files. The type comparison rests on my reading of the coding in Typ0.lean; 1,668 of 2,200 types agree exactly, which supports it. My files: ax.lean, ex.lean, cmp.py, wts.py, typetab.py, deg.py. One control run was too slow in one piece; I stopped it (my own process) and ran the controls one by one.
