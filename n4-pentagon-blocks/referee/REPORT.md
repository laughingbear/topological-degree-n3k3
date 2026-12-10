# Cold review — batch of 2026-12-09 (B1 pentagon-block bound / B2 pentagon potential / B3 heptagon values)

Referee: Claude (Fable 5.1), 2026-12-09 afternoon. Package `batch-review-2026-12-09-pkg.zip`, SHA256 `c1e9597b…eb20c1` (matches).
Everything below was recomputed with my own code (`referee-batch-2026-12-09.zip`: `gpsat.py`, `b1_degree_check.py`, `b1_blocks.py`,
`b2_own_chain.py`, `attack_real.py`, shell drivers, and every log). The shipped scripts were also run; their outputs are in `logs/shipped_*.log`.

## Verdicts

| Item | Verdict |
|---|---|
| B1 (i) staircase at u = −C_0, no facet through 0 | **CONFIRMED** |
| B1 (ii) cell counts ±1 iff sink (circuit = piercing), sign = sink sign | **CONFIRMED** |
| B1 (iii) block step (Theorem 26.2 instance; partial columns ≤ 1) | **CONFIRMED** (and loose by ≥ 1 per block, see 3c) |
| B1 (iv) tail, closed form floor((V−4)(V+1)/6), table | **CONFIRMED** |
| **Theorem 27.1** `|deg| ≤ floor((V−4)(V+1)/6)` on C(V,4) | **CONFIRMED WITH FIXES** (writing only: table entry at V = 9, Remark 2, general-position sentence, mirror sentence) |
| B2 (a) 570 / 570, disjoint, closure of the 232 targets | **CONFIRMED** |
| B2 (b) neither potential a function of ≤ 7 signs | **CONFIRMED** |
| B2 (c) no valid potential on ≤ 9 signs; exactly 7 sets of 10 | **CONFIRMED WITH FIXES** (common core is 6 signs, not 7: `0123` is missing from one of the seven sets) |
| B2 (d) tetrahedron indicators | **CONFIRMED** (strengthened: no valid potential at all factors through the 5 τ's, or τ's + base signs) |
| B3 (a) L_7(k) = 3, 5, 6, 8, 9 (k = 1..5); and k = 6: 11 | **CONFIRMED** |
| B3 (b) closed m-gons m = 3..6: 3, 6, 6, 9 | **CONFIRMED** |
| B3 (c) conjecture | window part holds at k = 6 (11); **closed-polygon part REFUTED at m = 7**: the maximum is **10**, not 9 (m = 8 gives 12 as predicted) |

Nothing in B1 is refuted. No real vertex map with |deg| > U(V) exists for V ≤ 15 — in fact none exists even in the GP relaxation (SAT certificates below), where the maximum of the staircase sum for V = 9..15 is exactly 6, 6, 10, 10, 15, 15, 21 = b(b+1)/2, Conjecture B's value.

---

## 1. B1 set-up (CLAIMS (i)–(ii), draft §2)

**On paper.** (i) With the vertex map in general position (every 4 of the V vectors independent), −C_0 is a regular value: it lies in no cone spanned by 3 of the other vectors, and no facet through 0 can cover it (αC_0 + … = −C_0 contradicts independence). The facets of C(V,4) are {a,a+1,b,b+1} (Gale); those avoiding vertex 0 are exactly the (V−3)(V−4)/2 staircase cells 1 ≤ i, i+2 ≤ j ≤ V−2 (2(V−3) facets contain 0; V(V−3)/2 − 2(V−3) checks). The Vandermonde sign shows that the ordering (i, i+1, j, j+1) gives every staircase facet the *same* induced orientation (for every other vertex m the number of facet labels above m is 0, 2 or 4), so eps(i,j) = ±chi(C_i,C_{i+1},C_j,C_{j+1}) with one global sign — enough for |deg|.
(ii) −C_0 ∈ cone(C_i,C_{i+1},C_j,C_{j+1}) ⇔ the circuit of the five vectors has all coefficients of one sign ⇔ (Cramer, with the in-place replacement convention) chi(cell) = g and the four replacements = −g, i.e. a sink of sign g. The piercing reading is the same circuit read as "a point of the arc −C_j→−C_{j+1} equals a point of the triangle (C_0,C_i,C_{i+1})". Correct.

**Numerically** (`b1_degree_check.py`, 2,000 Gaussian maps for each V = 7..13, 14,000 maps): deg by the regular-value count over all 2(V−3)+(V−3)(V−4)/2 Gale facets at 3 random u — equal at all 3 u in 14,000/14,000; equal to the count at u = −C_0 in 14,000/14,000; a facet through 0 covered −C_0 in 0 cases; full-fan linking count (all V arcs of −Γ against all V−2 fan triangles) = 2 × staircase sum in 14,000/14,000; staircase sum from my circuit sink test = from my piercing test cell by cell in 14,000/14,000; deg = +(staircase sum) with the same global sign in every map. **Agreement rate 100 %; no sign discrepancy.** (A first pass showed 1 failure at V = 7 in the *full-fan* linking count only; cause: arcs sharing a vertex with the triangle give a 4×5 matrix with a duplicated column, whose cofactors come out ≈1e−17 instead of 0. A relative tolerance fixes it; the staircase/regular-value comparison never failed.)

## 2. B1 block step (draft §3)

**(a) Theorem 26.2** as used: for a real pentagon P = (A_0..A_4) in general position and real columns c_0..c_k, Σ_{t=1..k} w_P(c_{t−1},c_t) ≤ k+1, w = signed sinks of rows 1–3 seen from A_0. I rebuilt the chain from scratch (`b2_own_chain.py`, no code shared with `c6_chain_own.py`): 3,840 six-point GP sign maps; 3,486,720 seven-point maps; 460,800 transitions; weights {−2: 28, −1: 14,940, 0: 385,680, 1: 59,188, 2: 964}; L_5(k) = k+1 for k = 1..12; least potential φ ∈ {0,1} with 570 ones, 0 violations ⇒ L_5(k) ≤ k+1 for all k. Same numbers as the shipped `p322_pentagon_chain.log`. Independently, my SAT encoder (`gpsat.py win 5 k T`): k = 1: 2 SAT / 3 UNSAT; k = 3: 4 SAT / 5 UNSAT. Since every real configuration is a GP sign map, the theorem holds for reals.
The full columns of block t are an instance: rows 3t+1..3t+3 are rows 1–3 of (C_0, C_{3t+1..3t+4}) with the same origin C_0; the cells (i,i+1,j,j+1) with j = 3t+5..V−2 are the columns (C_j, C_{j+1}) of the path C_{3t+5}→…→C_{V−1}, consecutive; general position of all V vectors covers every 7-subset; k_t = V−3t−6 ≥ 1 exactly for t < B (checked in `b1_blocks.py`). Column j = 3t+5 is the first with all three rows present (row 3t+3 needs j ≥ 3t+5). Correct.

**(b) Partial columns.** Column 3t+3 has one cell of the block (row 3t+1); column 3t+4 has two, rows 3t+1 and 3t+2 (verified from the cell set for V = 7..400). Adjacent rows in one column: a sink of sign g in row i forces chi(C_0,C_{i+1},C_j,C_{j+1}) = −g (replace C_i), while a sink of sign g' in row i+1 forces chi(C_0,C_{i+1},C_j,C_{j+1}) = +g' (replace C_{i+1}, one transposition); hence g' = −g. Pure sign argument, no geometry needed. Numerically: 200,000 random 6-point cells: both +1: **0**, both −1: **0**, opposite: 2,543, one zero: 19,959, both zero: 177,498; plus 0 violations over all adjacent pairs in the 14,000 maps of item 1.

**(c) Tail and arithmetic** (`b1_blocks.py`, from the cell set, V = 7..400): tail r = 1 → one cell; r = 2 → three cells in two columns (rows V−5, V−4 adjacent in column V−2) → ≤ 2; block t bound (k_t+1)+2 = V−3t−3; Σ_{t<B}(V−3−3t) + r = floor((V−4)(V+1)/6) for **every V in 7..400**. Table: U(9, 11, 13, 15, 17, 21, 31, 101) = 8, 14, 21, 29, 39, 62, 144, 1649 and U(19) = 50 — all as claimed. U(V) ≥ (V−1)(V−3)/8 everywhere.
GP-relaxation certificates (`gpsat.py stair V T [rows]`, every SAT model re-verified by an independent checker): a single block (rows 1–3) can **never reach the proof's bound V−3**: block maxima are 3, 5, 5, 7, 7, 9, 9 for V = 8..14 (bound 5..11), i.e. V−4 (odd V) / V−5 (even V); block 1 (rows 4–6): 3, 5, 5, 7 for V = 11..14 (bound 5..8). So the block step is safe and loose by ≥ 1 per block. Real hill-climbing (`attack_real.py block`) reached the same values 3, 5, 5, 7, 7, 8, 9.

**(d) Mirror.** The argument bounds Σ eps from above; applied to the reflected configuration (C_i ↦ RC_i, det R = −1, which negates every chi and hence every sink sign), it bounds −Σ eps. Equivalently, Theorem 26.2 and the adjacent-row bound are both invariant under the global sign flip. Correct; one sentence in the draft should say which (see §4).

## 3. B1 attack

Real vectors (`attack_real.py b1`, 40 restarts × 400 steps × 64 candidates per V): largest |deg| found 6, 6, 8, 10, 12, 14, 16 for V = 9..15 (known maxima 6, 6, 10, 10, 15, 15, 21; U = 8, 11, 14, 17, 21, 25, 29). Never above U; the climber is weaker than the known constructions at V ≥ 11.
GP relaxation (stronger: the proof's steps (iii)–(iv) are sign-level, so **any** GP sign map with staircase sum > U(V) would refute the block step): whole staircase ≥ U(V)+1 is **UNSAT for V = 9..15**; exact maxima 6 (V=9), 6 (10), 10 (11), 10 (12), 15 (13), 15 (14), 21 (15) — equal to b(b+1)/2, b = floor((V−3)/2). Single block: see 2(c); largest single-block total found anywhere: V−4.

## 4. B1 scope and writing — fixes needed

1. **Table, column "Theorem M", row V = 9: "< 9.6" is wrong.** (3·81 − 99)/16 = 144/16 = **9.0** (9.6 is 144/15). The shipped `u_of_v.py` prints 9.0. Consequence worth one sentence: at V = 9, U(9) = 8 is the same integer bound Theorem M already gives (|deg| < 9); U first improves on M at V = 11 (14 vs 15). All other M entries (15.125, 22.75, 31.875, 42.5, 68.25, 158.875, 1843.25) and all U and Theorem-C entries check.
2. **Remark 2 is wrong as written: Γ ≠ Σ_t P_t.** The chords C_0C_{3t+1} cancel between consecutive pentagons, but the last pentagon P_{B−1} ends at C_{3B+1} and Γ continues C_{3B+1}→…→C_{V−1}→C_0. Correct 1-chain identity: Γ = Σ_{t<B} P_t + Q, where Q = (C_0, C_{3B+1}, …, C_{V−1}) is a closed (r+4)-gon (quadrilateral, pentagon or hexagon for r = 0, 1, 2); Q is also disjoint from −Γ (Lemma A applies to its chord). Also, the closed walk of all V columns of −Γ against P_t is *not* an instance of the pentagon chain (the column point −C_0 is not in general position with P_t); the two arcs through −C_0 pierce no fan triangle, so lk(P_t, −Γ) is the gain of the open path C_1→…→C_{V−1} (V−2 arcs), ≤ V−1 by Theorem 26.2 directly. Suggested text: "Γ = Σ_{t<B} P_t + Q with Q the closed (r+4)-gon (C_0, C_{3B+1}, …, C_{V−1}); each summand is disjoint from −Γ (Lemma A), and |lk(P_t, −Γ)| ≤ V−1 by Theorem 26.2 applied to the open path C_1 → … → C_{V−1} (the two arcs of −Γ through −C_0 pierce no fan triangle); so lk(Γ, −Γ) ≤ B(V−1) + lk(Q, −Γ): same leading term V²/6, weaker linear term." Theorem 26.4 itself is not in the package: **NOT CHECKED**. (For the record, my SAT runs give the pentagon's closed m-gon maxima = m for m = 4, 6, 8 and ≤ m−1 for m = 3, 5, 7, so a closed-walk bound of m is tight at even m.)
3. **General position.** Theorem 27.1 says "every vertex map"; the proof uses "any four of the C's independent" (regular value, Cramer, Lemma 25.1). Add: "the degree is defined and locally constant on the open set of vertex maps with 0 ∉ conv(C_G) for every facet G, in which general-position maps are dense; so the bound for general position extends to all vertex maps."
4. **Mirror sentence.** Replace "The mirror image bounds −deg" by "Applying the same argument to the reflected map (C_i ↦ RC_i, det R = −1), which negates every chi and hence every sink sign, gives −Σ eps ≤ U(V); so |deg| ≤ U(V)." (Or: both inputs of §3 are invariant under reversing all signs.)
5. **Scope.** "Cyclic polytopes only" is right: Gale's facet list and the fan structure from one vertex are used. Precisely, the theorem is about vertex maps on the boundary complex Δ(V,4) of C(V,4). The sentence "Bihan's constant for arbitrary Newton polytopes stays in [1/8, 3/16]" leans on Theorem M, which the package states for simplicial 3-spheres; say "for simplicial 4-polytopes (Theorem M)" or cite whatever extends it, since non-simplicial Newton polytopes are not covered by what is in the package.
6. Minor: Remark 1's arithmetic (1/3, 3/8, 3/10, 2/7, 1/4; 3/8·V²/2 = 3V²/16, 1/3·V²/2 = V²/6) checks. "Lemma numbers to be verified" — Lemma 25.1, Theorem 25.4, Theorem 26.4 are not in the package: NOT CHECKED.
7. Worth a remark in the addendum (not a fix): the block bound V−3t−3 is never attained even in the GP relaxation (block maxima V−4 / V−5 at V ≤ 14), so U(V) is loose by at least B ≈ V/3; the leading constant 1/6 is what the pentagon atom gives, the linear term is not.

**README text**: no change needed except that the draft table's V = 9 Theorem-M entry be corrected to 9.0 wherever it is reproduced.

**Corrected statement (no change to the inequality):** *Theorem 27.1. For every vertex map on the boundary complex of the cyclic polytope C(V,4), V ≥ 7, with 0 outside the convex hull of the image of every facet (in particular for every map in general position), |deg| ≤ U(V) := floor((V−4)(V+1)/6).*

## 5. B2 (pentagon potential)

Shipped scripts run (`p323_phi_fit.py` 14 s, `_fit2`, `_fit3` 16 s): φ values {0: 3270, 1: 570}; no determining set of size ≤ 4; the 15 single-sign means as printed; τ counts 240 ×5; φ not a function of the τ's, nor of τ's + base signs; future excess {0: 3270, 1: 570} → ψ with 570 zeros, 0 violations, (φ=1 & ψ=0) = 0; neither φ nor ψ determined by 7 signs; weight-2 edges 964, targets 232 (all with φ = 1), sources 232; sizes 1..9: 0 sets, size 10: 7 sets. All reproduced.
**My own code** (`b2_own_chain.py`, independent chain build): (a) least potential 570 ones, greatest {0,1} potential 570 zeros, both valid (0 violations), disjoint; 964 weight-2 transitions, 232 distinct targets; the closure of the targets under weight-1 edges has 570 states and equals {φ = 1}. **570 / 570 confirmed.** (b) neither φ nor ψ is a function of any ≤ 7 signs. (c) my least-fixed-point test (targets of w=2 forced to 1, propagate along w=1, reject if a w=2 source becomes 1 — the least solution of a monotone system, so existence ⇔ the least solution is consistent): **0 sets of size ≤ 9, exactly 7 of size 10**, the same seven as shipped:
`{0123,0124,012J,0134,014J,0234,023J,034J,123J,234J}`, `{0123,0124,012J,013J,014J,0234,023J,034J,123J,234J}`, `{0123,0124,012J,014J,0234,023J,024J,034J,123J,234J}`, `{0123,012J,0134,013J,014J,0234,023J,034J,123J,234J}`, `{0123,012J,0134,013J,014J,023J,034J,1234,123J,234J}`, `{0123,012J,0134,014J,0234,023J,024J,034J,123J,234J}`, `{0124,012J,014J,0234,023J,024J,034J,1234,123J,234J}`.
**Discrepancy:** CLAIMS says every one of the 7 contains 0123; the seventh does not (it contains 0234 instead — the seven sets are closed under the pentagon's mirror 1↔4, 2↔3, which swaps 0123↔0234, 012J↔034J, 013J↔024J, 0124↔0134, 123J↔234J; the first set is self-mirror, the others form three mirror pairs). **Corrected (c):** "every one of the 7 contains the six signs 012J, 014J, 023J, 034J, 123J, 234J; 0123 and 0234 each occur in six of the seven."
(d) τ_T true on 240 states each; φ not a function of the 5 τ's nor of τ's + base signs — and, stronger, **no valid {0,1} potential whatsoever** factors through the τ's or through τ's + base signs (same fixed-point test on those keys). So the "sum c_T τ_T" remark is settled negatively in the strongest sense.
**Definition.** "Valid potential" (w ≤ 1 + f(s') − f(s), f ∈ {0,1}) is the right notion: for any such f, every k-step walk has Σw ≤ k + f(end) − f(start) ≤ k+1, free start included; the chain's least φ satisfies it by construction (fixed point of φ ← max(φ, max-plus(φ, w−1)), 0 violations). Restricting to {0,1} loses nothing: an integer potential of width ≤ 1 is {0,1} up to a shift, and a real potential in [0,1] rounds to one (w=2 forces f(s)=0, f(s')=1; w=1 forces f(s') ≥ f(s)); and L_5(k) = k+1 shows width < 1 is impossible.

## 6. B3 (heptagon)

**My encoder** (`gpsat.py`, GP on every 6-subset of all points, exact two-sided sinks, rows 1..5 of the heptagon, totalizer cardinality; every SAT model re-verified by an independent plain-Python GP check and sink recount):
- windows: k = 1: 3 SAT / 4 UNSAT; k = 2: 5 / 6; k = 3: 6 / 7; k = 4: 8 / 9; k = 5: 9 / 10; **k = 6: 11 SAT / 12 UNSAT** (prediction 11 right).
- closed: m = 3: 3 / 4; m = 4: 6 / 7; m = 5: 6 / 7 (UNSAT in 85 s); m = 6: 9 / 10; **m = 7: 9 SAT, 10 SAT, 11 UNSAT (239 s), 12 UNSAT → maximum 10, prediction 9 wrong**; **m = 8: 12 SAT, 13 UNSAT (377 s), 14 UNSAT → maximum 12**, prediction right.
**Shipped `p320_cyclic_sat.py`** on all 19 logged cases: identical results and sizes (vars/clauses equal to the log line by line; e.g. n=7 m=5 cyc T≥7 UNSAT in 104 s vs 106 s logged). Also run on the new cases: m=7 cyc T≥10 SAT, T≥11 UNSAT (230 s); m=6 win 11 SAT / 12 UNSAT — same as mine.
**Real vectors** (`attack_real.py hept`): largest gains found 5, 6, 8, 9, 11 for k = 2..6 — every window value L_7(k), k ≤ 6, is attained by real vectors, none exceeded.
**Conjecture (c):** the window formula j·ceil(k/2) + (j−1)[k even] is consistent with everything computed (k ≤ 6). The closed formula j·floor(m/2) fails at (j, m) = (3, 7): the heptagon's closed m-gon maxima are 3, 6, 6, 9, **10**, 12 for m = 3..8 (floor(3m/2) for m = 4, 6, 7, 8; one less at m = 3, 5). For the pentagon (j = 2) the closed maxima are m at even m and ≤ m−1 at odd m (m = 3..8), consistent with 2·floor(m/2). The closed part of (c) needs restating or dropping.

## 7. Literature (brief)

Bihan, *Descartes' rule of signs for the topological degree* (arXiv:2611.34336): Theorem 2 gives |deg F| < ½·min(M(n,N), M(k,N)) with M(d,N) the maximal facet count, i.e. for n = 4 the Upper-Bound-Theorem value N(N−3)/4 — constant **1/4**, sharp only for n = 2 or k = 2; no cyclic-polytope-specific bound, no 1/6 or 3/16. Bihan, *Topological degree of sparse polynomial maps* (arXiv:2610.29808): facet-sum and Viro-type formulas, no bounds. J. Viro (math/0405364) expresses lk in RP³ as half the degree of a map on a configuration space; no quantitative bound in V. Searches for a bound on the linking number of a V-gon in S³ with its antipode, or on the self-linking number of a V-stick knot in RP³, as a function of V, found nothing. I could not search X directly from here. **No prior statement of a V²/6 bound (or any constant below 1/4 beyond the authors' own 3/16) found.**

## Numbers at a glance

- deg = staircase sum: 14,000 / 14,000 maps (V = 7..13), 0 sign discrepancies; adjacent same-sign sinks: 0 in 200,000 cells.
- U(V) = floor((V−4)(V+1)/6) from the block sum: V = 7..400 all; U(9..21 odd) = 8, 14, 21, 29, 39, 50, 62; U(31) = 144; U(101) = 1649.
- GP-relaxation staircase maxima V = 9..15: 6, 6, 10, 10, 15, 15, 21 (U = 8, 11, 14, 17, 21, 25, 29). Block-0 maxima V = 8..14: 3, 5, 5, 7, 7, 9, 9 (proof bound V−3).
- Pentagon chain: 3,840 states, 460,800 transitions, weights {−2: 28, −1: 14,940, 0: 385,680, 1: 59,188, 2: 964}, L_5(k) = k+1, φ: 570 ones, ψ: 570 zeros, 964 / 232 / 232; sizes ≤ 9: 0; size 10: 7; τ's: 240 each.
- Heptagon: L_7(1..6) = 3, 5, 6, 8, 9, 11; closed m = 3..8: 3, 6, 6, 9, 10, 12.

## Suggested next path

Publish Addendum 27 after the four writing fixes (§4: table entry, Remark 2, general position, mirror). Then the cheap improvement the certificates point at: the single-block maximum is V−3t−4 (odd V) or V−3t−5 (even V) in the relaxation for V ≤ 14, not V−3t−3 — proving "partial columns + full columns ≤ k_t + 2" (one unit better per block, a 7-point-plus-columns chain statement, SAT-checkable) would give U'(V) ≈ (V−4)(V+1)/6 − V/3, same constant 1/6, better linear term. For B3, restate (c)'s closed part (m = 7 gives 10) before pre-registering anything on it.
