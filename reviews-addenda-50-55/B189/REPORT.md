# REPORT, reader A, round 15 (review B189), 2026-12-24
Cold reading of ROUTE-A-REPORT.md sections 1 to 3 and P693 section 4. Own programs only (work/, all written by me; no
author code was in my folder). Details and all numbers: NOTES.md. Nothing written outside this folder.

## Verdicts
| # | claim | verdict |
|---|---|---|
| 1 | Step 1, sign step at a degree-5 edge (1.3) | **CORRECT** (proved again by hand, every line; own program: IMPOSSIBLE) |
| 1' | SEARCH remark in 1.4 "at the sign level even the ring can be dropped" | **WRONG** (EXACT integer counterexample) |
| 2a | Lemma 2.1 | **CORRECT** |
| 2b | Lemma 2.2, level = 3 + min(n12, n14, n24) | **CORRECT AFTER REPAIR**: true level is min(3 + min n_e, V - 6); equal for V >= 9 only |
| 2c | data: 58 exceptions | **CORRECT** (EXACT, own scan) |
| 2d | data: "1394 degree-5 edges", "48 of 966 / 10 of 428", "level formula holds at every edge" | **WRONG** bookkeeping: 39 edges counted twice; formula fails at V = 7 |
| 3a | Theorem 3: E5 <= 1237 eta V^2 + Exc (+ lower terms), all edges | **CORRECT** (every factor derived again) |
| 3b | the version for every m | **CORRECT AFTER REPAIR** (edges per fact at level L >= 5) |
| 4 | P693 section 4, pattern A | **CORRECT** (arithmetic and every listed constraint; one wrong label; list incomplete but nothing missing excludes A) |

## 1. Step 1 (derived again; EXACT/SEARCH by own SAT model)
- By hand: normalisation; (a) all ten chi(v,u,x,y,z) = + from the five ring facets; (b) lambda table, the fan argument
  (two diagonals, two negative sides in all, so the triangle 134 resp. 245 carries both, [13] = [24] = -, [14] = [25] = +,
  A/B table); (c) both level-2 product rules, Q1234 = Q1245 = -kappa a; (d) every permutation sign in the three
  three-term rules recomputed by inversion counts, Q1345 = aq and Q2345 = Q1235; (e) product of the five Q = -kappa,
  rule needs kappa. No gap. Read only (not derived): S4 11.1 / 11.2 (fans from neighbouring corners, W = {1234, 1245}).
- Own program `work/s1sat.py`: unknowns chi on all 21 five-sets, phi on all 35 four-sets, ALL 3-term GP relations (rank 5
  and rank 4). Uniform rank-4 and rank-5 oriented matroids on 7 elements are realisable, so answers are real answers.
  Result: IMPOSSIBLE (also with extra true geometry and u-level 2). With the link rule removed there are exactly 864
  complete sign systems and none obeys the link rule (checked directly, `s1enum.py`). The exact list of 1.4 with only the
  three GP rules of (d): IMPOSSIBLE, and dropping any single item makes it POSSIBLE (agrees with the report). u-level 2
  alone instead of v-level 2: IMPOSSIBLE (mirror proof OK).
- **Remark 1' is wrong:** keep the ring facets, drop ring positivity: POSSIBLE in every model I tried, and realised with
  integers (`s1real.py`, verified without SAT by `s1realcheck.py`): ring signs (+,+,+,-,-), all six patterns, W seen from v
  and u, product rule for v1234, v1245, u1234, u1245 and the link five, every 6-set split 3-3. In the sign model exactly
  the 10 ring sign vectors with one or three '+' are possible; only "all five +" is excluded. The proof does not use the remark.

## 2. Step 2 (lemmas derived again; data EXACT, `work/s2scan.py`, Bareiss integer determinants, own brute-force hulls)
- Lemma 2.1 and the Radon "Fact" re-derived (affine function vanishing on the plane). OK.
- Lemma 2.2: for i = 3, 5 the side of i holds i and all V - 7 other corners, so the level is min(3 + min n_e, V - 6). This
  equals 3 + min n_e iff V >= 9. Counterexample to the unrestricted formula: `degrec7.txt` (V = 7, all edges): all 7
  degree-5 edges have level 1 (attained at i = 3 or 5), not 3. Harmless for large V; the statement needs "V >= 9".
- Scan, all-edge shapes: Lemma 2.1, the side counts of Lemma 2.2 for all five i, W = two tetrahedra on a common
  triangle, fan centres = two different corners of that triangle: 0 failures (V = 7 included).
- n12s: 100 shapes, V = 12, all edges: **924** degree-5 edges, **48** exceptions, all level 4 (types (1,2,2) x26, (1,1,3) x22).
  All-edge records: E3_V12..23 251 edges, odd_V12..18 173, degrec7 7: **10** exceptions (E3_V21 (2,4,8) level 5; E3_V22
  (3,8,4) level 6; E3_V23 (2,12,2) level 5 and (8,4,4) level 7; odd_V15 (1,6,1), (1,5,2); odd_V16 (1,7,1), (6,2,1); odd_V17
  (6,2,2); odd_V18 (7,2,2)). So 58 exceptions: confirmed.
- **Totals:** E3_V12..14_with_map.txt are the same shapes as E3_V12..14.txt (checked). 924 + 424 + 7 + 39 = 1394 and
  pairs 4620 + 4399 + 236 = 9255: the report's totals are reproduced exactly when those three shapes are counted twice.
  Distinct: **58 of 1355** (4.3%); its split "48 of 966, 10 of 428" is wrong (48 of 924, 10 of 431), and "1329
  non-exceptional" (= 1394 - 58 - 7) includes 39 duplicates (distinct: 1290 at V >= 12). Conclusions unchanged.
- degrec8..16 have missing edges (M = 1..33); the lemmas fail there, as expected (not claimed).
- Only read, not checked: the survivors / second-ring SEARCH (needs the author's realtest.py), the projection remark.

## 3. Step 3 (every factor derived again)
- q <= 4.8, D <= 4, broken level-1 pairs <= def + 8D <= 32 (all edges): OK.
- Theorem D (re-derived from (4.1), which I only read): sum_{s>=6} even_s/s = 2(D_V - D_5) - (V - 5) + sum I_s/s <= 2D + M.
  OK (sub-shapes of a shape with all edges keep all edges, so I_s = 0).
- Probability C(V-L-4, s-5)/C(V, s): OK. EXACT (`work/s3sum.py`): sum_{s=5}^{V} C(V-L-4,s-5)/(s C(V,s)) =
  24/(L(L+1)(L+2)(L+3)(L+4)) exactly; from s = 6 it is smaller only by 1/(5 C(V,5)). So 240 and 840 are right.
- Edges per false fact: ring 6, fan pair 4, level 2 one, level 3 one (B - w = {v,u}). 6(4.8) + 4(32) + 240 + 840 = 1236.8. OK.
  The K_{3,3} argument for the wider P693 claim: OK.
- **Gap in the m-version:** a level-L link-five fact (i, X - i, B) can serve every edge vu inside B - i with link X. For
  V >= 9 a corner has at most one partner u with lk(vu) = X (two would make the stars cover lk(v), m_v = 7), so at most
  floor((L-1)/2) edges: 1 for L = 3, 4, but up to (L-1)/2 for L >= 5. Repair: weight 8 max(1, floor((L-1)/2)) at level L
  (or prove that two edges never share a link five). The main bound uses L <= 3 only and stands.
- Sharper (optional): N_2/30 + N_3/105 <= 2D + M jointly, and B1 <= def + 8D; optimising gives 968 eta V^2 + Exc.

## 4. P693 section 4 (arithmetic and constraints derived again)
- Shares sum to 1; mean degree 6; sum z = E/3; Odd = 2E/3 = V^2/3 (tight); E3 = 2V^2/9 in [V^2/6, V^2/3]; z parity and
  3z <= k - 3 for (3,0), (8,1), (9,0). Per corner: #B = 1, 4, 4 gives 4 n_B; #A = 0, 2, 3 gives 4 n_A; sum z = n_A; leaves =
  degree-3 edges = 4V/9 within [V/3, 5V/9] for a tree with V/3 A's of degree 3 and no two B adjacent. K >= 12 step OK
  (K = 11 gives exactly 2E/3 and the pattern "degree 3 with 2/3, degree 12 with z = 1" meets the counts). S8 (2), (3),
  (4) at 1/6: met. S4 (I1): sum w_e - sum w_v = 7V^2/6 - 2V^2/3 = V^2/2 = p - q: met.
- Label: "3 E3 <= 2F (I5)" should cite S4 11.5; S4's (I5) is the odd-orthant inequality.
- Missing from the list but known, all met by pattern A or not about degrees: P692 Thm C shares; S4 (I1); S4 11.6 (heights
  LP passed for (8,1), (9,0)); S12 Cor. 1 (scale V only). P692 section 5 says E3 "about V^2/6": only ">=" is proved; pattern A
  shows the wording must be "at least". What would exclude pattern A (degree 8, 9 edges dying at level 1, P693 sec. 3)
  is SEARCH, not a known constraint. Not checked by anyone: a per-corner stacked sphere with this degree list and A/B labels.

## What I derived again / only read
Derived again: all of 1.1 to 1.3; Lemmas 2.1, 2.2; every factor of section 3 (incl. Theorem D from (4.1)); all of P693
sec. 4. Only read: S4 11.1, 11.2, Lemma W, section 4 SEARCH; P692 (4.1) and Thm C identity; S8 Thm 1; the SEARCH parts of
ROUTE-A 2 (survivors, killers).
