# B401: own programs for the computer part of P881 section 7 (interim list), 2026-12-25
One command for the final data: `bash run_final.sh FINAL.pat weights.json [D]` (type table, budgets, k = 4, (H), then (P-price) for every pattern; output dp-final.txt, cp-final.txt). Details in NOTES.md.

## Results on the interim list
- **(P-price), amended text: all 116 patterns PROVED** (116 of 116, about 2.5 minutes; solver verdicts, no DRAT certificates).
- Controls (patterns 0 to 64): dropping one listed object makes the pattern possible in 314 of 341 cases (the other 27 objects are not needed). In all 57 patterns with rho < 3, rho + 1 is not provable, so those rho are best possible in the sign model.
- **First text of P881 (unlisted border triangles not used): about half of the patterns failed**, and this was a real failure: ex3.txt (pattern 0, V = 9, damage 0) and ex2.txt (pattern 2, V = 8, damage 2 < 3) are real shapes with real vectors. Reason: an unlisted border triangle that is not clean. The amended text cures it.
- **Type table** (tetrahedra with all border triangles clean): every excluded choice needs damage >= 3; no choice has least damage exactly 1 or 2.
- **(H)** interim list with the P707 weights/10: VIOLATION, total -0.07 (expected: 18 patterns missing). Star in dp-final.txt.
- (H) with the full P707 list and the same weights: fixed point, least total 0.01 = 1/10 of the P707 unit, the value of P707.
- Of the 134 P707 patterns, 17 are not provable at rho = 1 with the priced facts: 32 42 48 78 87 88 93 97 101 106 112 113 114 115 120 122 124; 104 (10 corners) not decided within 100 s, see p104.txt.

## Tests of the programs
- dp against brute.py (stars listed from polygons, own matcher; clean triangles only): same least totals for degree 5 and 7, with and without patterns, also with 8-fold weights where a star of degree 5 pays damage 3; both say no all-clean star of degree 6. Degree 8: brute force only shows that nothing beats 1/8, dp says 0.38.
- dp with triangles that are not clean and damage 3 against bell.py (value iteration, no patterns): 4 of 4 random weight sets agree. This test found a bug in my first dp (closed trees whose root has a triangle that is not clean); repaired. bell.py had the same gap in its first form and was repaired in the same step, so on this one point the two are not fully independent. All dp results above are from the repaired program.
- Real shapes (V = 7 to 10): 1,569 tetrahedra with all border triangles clean, 0 contradictions to the type table; 408 occurrences of 4 patterns, 0 with damage < rho. V <= 8: 10,156 geometric occurrences of 42 patterns, none with signs below rho.
- Not tested on real shapes: most patterns, above all the large ones.

## Remarks on section 7 (amended)
1. "Pattern (5) or (1) for every fan triangle at a tetrahedron of O, also an unlisted one whose fact is forced": sound, but one line is missing: a forced fan triangle t lies on exactly one tetrahedron X of the tree; X is in every S_c, c in t; O meets each S_c, so by Helly O and the S_c share a tetrahedron, which holds t, so it is X. So X is in O and t is clean by assumption.
2. In (H) a ring side at a not-clean triangle may have "either sign". I give ring sides the sign + only and use "side of the p-fan, negative" for bad ones, as in the proof. A ring side with sign - has the same weights and can only match more patterns, so nothing is lost.
3. F1: pattern (1) must be read as "the one positive sign at a corner of T". The text of F1 could say so.
4. Section 4: my reading of the OM budget is a = 0..4, j = 1..4, max(0, z-j) <= n <= min(z, 4-j).
5. dp ignores the types for k = 4 (stronger than asked).
**Doubts left:** none about the amended statement itself. I did not check Lemmas 1 to 3.
