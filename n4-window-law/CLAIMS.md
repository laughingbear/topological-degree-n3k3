# Addendum 23 — claims in one page

Setting and notation: README §1 (C(V,4), view from 0, cells (i,c) = {i,i+1,c,c+1}, signed sinks σ, rows 1..2j = rung j, gain of a column
c ≥ 2j+2, full = gain j, relation system G_j ⊂ all GP: the three-term GP relations of every 6-subset of {0..2j} ∪ {c,c+1} and of
{0,1,2j,2j+1,c,c+1}, {0,2j−1,2j,2j+1,c,c+1}, for each column c of the window).

| # | Statement | Rungs | Proof | Reviewed |
|---|---|---|---|---|
| 23.1 | No two adjacent positive sinks in a column; no row is a positive sink of two consecutive columns; a full column has j non-adjacent positive sinks and no negative sink (j+1 patterns); two consecutive full columns are A,B or B,A | every j | by hand | yes (REPORT-1 §1) |
| 23.2 | In G_j: g(c) = g(c+1) = j ⇒ g(c+2) ≤ 1 (c ≥ 2j+2). Hence no chirotope / real map has gains j, j, ≥ 2 in three consecutive columns | every j ≥ 2 | Lemma 23.3 (gap lemma): by hand for distance 2 and away from the last row; blocks TOP/WALK/BOTTOM/PLUS at the last row, machine-checked at each order type, transferred by Lemma 23.4 | yes (REPORT-1 §4; fixes applied: distance-2 case, transfer lemma stated) |
| 23.3 | Gap lemma: c, c+1 full, rows i < i′ positive sinks of c+2 ⇒ row i+1 or i′−1 is a negative sink of c+2 | every j ≥ 2 | as above | yes |
| 23.4 | Transfer: a block's active part is invariant under order-preserving relabelling of the rows; one checked instance per order type suffices | every j | argument + reviewer's fingerprints (2j = 6..20) | yes |
| 23.5 | In G₃: k consecutive columns (c₀ ≥ 8) gain ≤ 3, 6, 7, 10, 11, 14 for k = 1..6; exact in G₃ and under all GP | j = 3 | k = 3, 5 by solver-free certificates (28 + 1,812 refuted sink patterns); k = 1 by 23.1; k = 2, 4, 6 by adding | yes (REPORT-1 §2, §3: reviewer's own checker and own SAT) |
| App. | 2 2 2 is impossible at rung 2 (hand proof, 18 steps) | j = 2 | by hand | yes (REPORT-1 §5) |

Not claimed: "x j j" and "j x j" except at j = 3 (inside 23.5); three-column words without two full columns for j ≥ 4; windows of
k ≥ 7 columns at j = 3; rung 3 of the prefix law (verified only at V ≤ 18, Addendum 22); first columns c < 2j+2; realisability of the
extremal sign assignments by real maps.
