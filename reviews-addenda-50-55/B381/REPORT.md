# B381 — cold review of step5/cp-break/REPORT.md

Reader: B381. I read CP-STATEMENT.md and the report, wrote my own programs first, and opened the author's check_A.py, construct.py and sweep_A.py only afterwards (to learn the JSON format and to regenerate sequences). No web search, no other agents. Everything of mine is in /home/claude/blitz-D-2026-12-26/readers/B381/.

Status words: PROVED = I derived it again by hand. EXACT = my own program, whole numbers or fractions. READ ONLY = read, no error found, not derived again.

**Overall: no error found in any of the five claims. The theorem (A') stands with the constant as printed. Two wordings in the report are stronger than what is established (see "Repairs and remarks", points R1 and R2). Two extra exact values came out of my runs: class (A) at m = 8 is 8, and the monotone class at m = 11 is 14.**

## Table

| # | claim | verdict | what I did |
|---|---|---|---|
| 1a | Lemma 1 (exactly one central triangle for 1 <= p < q < m) | CORRECT. PROVED | Derived again: only the side {p, p+1} joins X to Y among the sides (needs q < m, so that {m, 1} joins Z to X); parity count; a second XYZ triangle lies in one of the three parts, whose corners are in X∪Y, Y∪Z, Z∪X. Machine sanity check on all triangulations, m = 4..9. |
| 1b | Lemma 2 (a monotone flip moves the central triangle only through edge ab or edge ac; a never falls, b never rises, c never falls) | CORRECT. PROVED | Derived all four cases again (ab with third corner v in X or in Y; bc forbidden; ac with v > c allowed, v < a forbidden). Machine sanity check: all 1287 monotone flips at m = 9 (and all for m = 4..8), all (p, q): at most one corner moves, always in the stated direction. |
| 1c | Corollary: at most \|I\| + \|J\| + \|K\| - 2 central triangles with a in I, b in J, c in K; the moments with a in I form one stretch | CORRECT. PROVED | a is non-decreasing in time, so {a in I} is one stretch; same for b, c; the common part is one stretch; in it each change moves exactly one corner strictly one way inside its interval, so at most (\|I\|-1) + (\|J\|-1) + (\|K\|-1) changes, hence at most that many + 1 different triangles. |
| 1d | Counting: choice of p and q, number of pairs, per-class bound 16·m·max/min, sum < 8m/h, total 2mh + 128m²/h, h = ceil(8·sqrt m) | CORRECT. PROVED | Every inequality derived again (written out below). Also a numeric check over all fat triples for seven pairs (m, h) up to m = 200 (own_count_check.py). |
| 1 | THEOREM (A'): at most 32·m^(3/2) + 2m members | CORRECT, constant as printed. PROVED | From 1a–1d. Remark: the bound is below the trivial m(m-1)/6 only for m above about 37 000, so it says nothing at the sizes of the exact tables. |
| 1e | "these are the triangulations of the cyclic 3-polytope read as flip sequences" | RIGHT (with the wording in R3), and NOT NEEDED for the theorem. READ ONLY + EXACT counts | The proof uses only the direction of each flip. The identification is from memory of the literature (not looked up). My counts of distinct maximal sequences (as sets of triangles) from the fan at the first corner: 6, 25, 138, 972, 8477, 89405 for m = 6..11, the same numbers as the report's. |
| 2 | Monotone class, maximum family 4, 6, 8, 10, 12 for m = 6..10 | CONFIRMED. EXACT | own_exh.cpp (written before reading the author's): all monotone sequences, max family by exact branch and bound. m = 5..8 from all starting triangulations AND from the bottom fan only (same maximum); m = 9, 10 from the bottom fan (enough, see R4). Extra: m = 11 gives 14 = 2m - 8 (own_exh_mono_big.cpp, 2.5 minutes). |
| 3a | RULE for (A): members = A·R + ceil(R/2) - 1 at m = 2A + 4R - 2, about m²/32 | CONFIRMED for every size tested. EXACT (machine check); for ALL sizes: READ ONLY, not proved | own_check_A.py (legal flips of a triangulation, new diagonal computed by me and compared, no diagonal comes back, members occur, no pair of corners in two members). Passed: all 8 stored sequences (m = 6..38, members 2, 4, 6, 10, 13, 17, 25, 50); regenerated with construct.py and passed: all 580 pairs 2 <= A <= 30, 1 <= R <= 20 (m up to 138), plus (48, 32): m = 222, 8551 flips, 1551 members. Negative tests: my checker rejects damaged data. |
| 3b | Example separating the two conditions (hexagon, start {13, 35, 15}, flips 13->25, 35->24, 25->14, 24->13) | CORRECT. PROVED and EXACT | By hand and by checker: all four flips legal; the four quadrilaterals 1235, 2345, 1245, 1234 are different; 13 comes back at the fourth flip. Also PROVED: (A) implies "four corners flip at most once" (a second flip of the same four corners either restores the removed diagonal or needs it present again). |
| 4 | (A) exact: 2, 4, 7 for m = 5, 6, 7 | CONFIRMED. EXACT | own_exh.cpp, all starts, all sequences (states = triangulation + removed diagonals + triangles seen). Extra: m = 8 gives 8 (2.9 million states, under a minute); the author had called m = 8 too large. Cross-check without the search: the stored real-height families (7 at m = 7, 8 at m = 8) lie in (A) and equal the largest number of triangles on m points with no shared pair (2, 4, 7, 8 for m = 5..8, own_packing.py). |
| 5 | r2_m10.json: the family of 12 occurs for its z, s, t; no two members share two corners | CONFIRMED. EXACT (fractions) | own_r2.py: z strictly convex, counter-clockwise; for every triangle the set of theta in (0, 1) where all 7 other corners are strictly above its plane (each test linear in theta); 52 triangles occur (file says 52); all 12 members occur; no shared pair; at the midpoint of each of the 23 gaps between breakpoints the live triangles form a triangulation (check on my own sign conventions); my own maximum for this Occ is 12. Same checks pass for r2_m6..m9 and m11..m14 (families 4, 7, 8, 10, 14, 16, 19, 19; my own maximum computed only up to m = 11). |

## The proof of the theorem, derived again (claim 1d in full)

Corners 1..m. h a whole number >= 1 (so G = 2^u·h and H = 2^v·h are whole numbers; h = ceil(8·sqrt m) is one).

1. Thin members. A member a < b < c with b - a <= h is fixed by (a, b), because no two members share two corners; there are fewer than m·h such pairs. Same for c - b <= h. Together at most 2mh.
2. Fat members (b - a > h and c - b > h). Each lies in exactly one class G < b - a <= 2G, H < c - b <= 2H with u, v >= 0, and G < m, H < m.
3. p = least multiple of G that is >= a, so a <= p <= a + G - 1 < b. q = least multiple of H that is >= b, so b <= q <= b + H - 1 < c. Hence 1 <= a <= p < b <= q < c <= m, so (p, q) is admissible for Lemma 1 and the member is central for (p, q). Also a > p - G; b <= a + 2G <= p + 2G; b > q - H; c <= b + 2H <= q + 2H.
4. Number of p: multiples of G below m, at most m/G. For a given p: q is a multiple of H in [p + 1, p + 2G + H - 1], that is among 2G + H - 1 consecutive numbers, so fewer than 2G/H + 2 values.
5. For a given (p, q): I = (p - G, p], J = (p, p + 2G] ∩ (q - H, q], K = (q, q + 2H], sizes G, at most min(H, 2G), 2H. Corollary: at most G + min(H, 2G) + 2H - 2 members.
6. Per class at most (m/G)·(2G/H + 2)·(G + 3H). If H <= G: 2G/H + 2 <= 4G/H and G + 3H <= 4G, product <= 16·m·G/H. If H > G: 2G/H + 2 < 4 and G + 3H < 4H, product < 16·m·H/G. So at most 16·m·2^|u-v|.
7. Let U be the number of admissible exponents (2^(U-1)·h < m). The sum of 2^|u-v| over 0 <= u, v < U equals exactly 4·2^U - 3U - 4 < 8·2^(U-1) < 8m/h.
8. Total at most 2mh + 128·m²/h. With h = ceil(8·sqrt m): 2mh < 16·m^(3/2) + 2m and 128·m²/h <= 16·m^(3/2). If h >= m there are no fat members at all. ∎

Side remark (PROVED): steps 2–7 never use the family property. They bound ALL triangles of a monotone sequence with b - a > h and c - b > h by 128·m²/h. Only step 1 uses "no two with two common corners". This agrees with the author's own remark.

## Repairs and remarks

No repair is needed for correctness. These are wording points.

- **R1 (status of the m²/32 rule).** The first Summary bullet ("CP cannot be decided by combinatorics of flips alone") is written as a fact. What is established is a machine check at finitely many sizes (every size I tried, up to m = 222). A quadratic lower bound for all m needs the hand proof that the report itself lists as not written. Suggested wording: "for every tested size (all 580 pairs A <= 30, R <= 20, and m = 222) the rule gives A·R + ceil(R/2) - 1 members; for all sizes this is a RULE, not yet a proof." I read the mechanism paragraph and found no error, but did not derive it. The padding remark (a new corner on a side keeps everything) is correct: the old side becomes a diagonal that never flips.
- **R2 (strength of the theorem at small m).** 32·m^(3/2) + 2m is larger than m(m-1)/6 for all m up to about 37 000. The theorem proves the ORDER m^(3/2) for the monotone class; it gives no information at m <= 14. Worth one sentence in the report.
- **R3 (cyclic polytope sentence).** Exact wording that I can stand behind: a monotone flip sequence is an increasing chain in the order on triangulations of the m-gon generated by the flips {i,k} -> {j,l}; the flip on i < j < k < l is the tetrahedron ijkl; maximal chains (from the fan at corner 1 to the fan at corner m), up to reordering independent flips, are the triangulations of the cyclic 3-polytope with m corners. A monotone sequence in the report's sense may be a piece of such a chain. This is from memory of the literature (higher Stasheff–Tamari orders), not looked up. It is used only to describe the exhaustive search and the meaning for real heights, not in the proof.
- **R4 (why the bottom fan is enough for claim 2).** PROVED: a triangulation with no allowed monotone flip is the fan at corner m (look at the triangle on side {1, m}: if its third corner x is not 2, the diagonal {1, x} can flip; continue along the fan). Mirror statement for the fan at corner 1. So every monotone sequence extends to one from the fan at 1 to the fan at m, and extending only adds triangles. My runs from all starts (m <= 8) agree with the runs from the bottom fan.
- **R5 (small slip, no effect).** In the Corollary the per-(p, q) count in the theorem proof is written without the "- 2"; harmless.
- **R6 (new exact values, single run each, unreviewed).** (A) at m = 8: 8. Monotone class at m = 11: 14. The first is also forced by r2_m8.json plus the packing bound.

## What I did not check

- A hand proof of the rule for (A) for all sizes (none exists; mechanism paragraph READ ONLY).
- The five-point rule (class "A+"), the SAT runs, straight_4_3_exact.json, the linear-program statement for m = 18.
- Task 2 as a search: that the stored families are the true R2(m) for m >= 9 (they are lower bounds only); my own maximum over the stored Occ for m = 12, 13, 14.
- Task 3 (3 x m grid) entirely.
- The row "most edge-disjoint triangles on m points" for m >= 9 (matches the formula I remember; computed by me only for m = 5..8).
- The known facts quoted from CP-STATEMENT.md (one interval per diagonal for real heights) — taken as given.
- The literature behind R3 (no web search allowed).
- The author's C++ programs exh.cpp and exh_mono.cpp: not read at all.

## Files (all in /home/claude/blitz-D-2026-12-26/readers/B381/)

own_exh.cpp (classes (A) and monotone, m <= 10), own_exh_mono_big.cpp (monotone, m = 11), A_m8.out, own_check_A.py, run_check_stored.py, run_check_large.py, run_check_sweep.py, own_r2.py, own_packing.py, own_lemma_check.py, own_count_check.py.
