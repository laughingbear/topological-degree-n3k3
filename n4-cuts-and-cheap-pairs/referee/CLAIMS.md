# Claims for cold review — topological degree, n = 4, night of 2026-11-28 (19:00–21:00 PT)

Nothing here is published. Everything is to be checked INDEPENDENTLY: your own code for the exact checks, and your own
SAT encoding where you can afford it. The working records are in `records/` (context only; where they disagree with
this file, this file is the claim).

## 0. Setting and sources of the benchmarks
- Public repository https://github.com/laughingbear/topological-degree-n3k3 , folders `n4-linking/` (Theorem L) and
  `n4-two-removal/` (commit 1c85454: Lemma A, Theorem T = (T2-adj), definitions). These are the already reviewed
  statements; the definitions below are theirs. Problem: F. Bihan, arXiv:2611.34336.
- A **map** on the cyclic polytope C(V,4): vectors C_0, …, C_{V−1} in R⁴, all 4×4 minors nonzero. Facets (Gale's
  evenness): F_ij = {i, i+1, j, j+1}, indices mod V, the two edges disjoint.
- **Degree**: for generic u, deg = Σ over facets F_ij with u in the open cone of C_i, C_{i+1}, C_j, C_{j+1} of
  sign det(C_i, C_{i+1}, C_j, C_{j+1}) (rows in the cyclic order, the closing edge written as (V−1, 0)). Independent of
  u. Equal to ½·lk(Γ, −Γ), Γ the closed polygon through the C_i/|C_i| on S³ (Theorem L, reviewed 11-28).
- **Cost of a neighbouring pair**: a_j = deg(C) − deg(C without C_j, C_{j+1}), the remaining V − 2 vectors in the same
  cyclic order, same formula; for deg(C) < 0 change the sign of everything. b = ⌊(V−3)/2⌋. A pair is **cheap** if a_j ≤ b.
- (T2-adj) [published, computer-assisted for 7 ≤ V ≤ 13]: min_j a_j ≤ b.
- **Cuts**: the largest number of edges [C_i, C_{i+1}] (i mod V) whose endpoints lie on opposite sides of a hyperplane
  through 0, over all hyperplanes missing the C_i.
- Known maxima of the degree on C(V,4) (published, `n4-neighbourly/`): 3, 3, 6, 6, 10, 10, 15 for V = 7..13.
- Mikhalkin–Orevkov: arXiv:1708.03971 (Theorem 1), arXiv:1710.00013 (Theorem 1). Pach–Pollack–Welzl, Algorithmica 9
  (1993) 561–571.
- "SAT" below = chirotope relaxation: one Boolean per 4-subset (sign of the minor), all 3-term Grassmann–Plücker
  relations, the degree expressed through the signs (M_4(v): signed number of facets not containing v in whose basis
  C_v has four negative coordinates). UNSAT is claimed as a proof; SAT is only a candidate unless a real map is given.
  **No UNSAT certificate (DRAT) has been checked by anyone.**

## A. Exact integer maps (file `data/maps.json`; our evaluation: `logs/verify_maps.log`, program `code/verify_maps.py`)
For each map: all 4×4 minors nonzero, and
| name | V | degree | costs a_0..a_{V−1} | sum | cheap pairs | cuts |
|---|---|---|---|---|---|---|
| O1 | 10 | 4 | 2,3,2,3,2,3,2,3,2,3 | 25 | 10 | **6** |
| O2 | 13 | 5 | all 2 | 26 | 13 | **6** |
| O3 | 12 | 7 | 4,3,4,3,4,3,4,3,3,3,4,2 | 40 | 12 | **8** |
| S1 | 14 | 15 | 5,7,5,8,5,6,6,5,7,5,8,5,6,6 | **84** | 6 | 14 |
| S2 | 14 | 15 | 5,8,5,8,5,6,6,5,8,5,8,5,6,6 | **86** | 6 | 14 |
| S3 | 12 | 10 | 6,4,4,5,4,5,4,4,6,4,7,4 | **57** | 7 | 12 |
| C1, C2 | 12 | 9 | 5,5,5,4,4,5,5,5,4,5,4,4 | 55 | **5** | 12 |
| K1 (published map, control) | 11 | 8 | 4,5,4,5,4,5,4,5,4,4,5 | 49 | 6 | 10 |
- **A1.** The table is correct (bold entries are the ones the claims below rest on).
- **A2.** K1 reproduces the published values (`n4-two-removal/`: degree 8, costs as listed, sum 49).

## B. "Conjecture O" is false
Conjecture O (ours, 19:15 PT): a map on C(V,4) with at most 2m cuts has |degree| ≤ m(m−1)/2.
- **B1.** O1, O2, O3 are counterexamples (6 cuts allow 3; 8 cuts allow 6). O2 also violates the weaker bound m²/2.
- **B2 (SAT, `code/otest.py`, logs `o_*.log`).** Largest degree with at most 2m cuts ("degree ≥ d at every vertex" +
  "for every triple a, b, c and every one of the 8 side choices for a, b, c, the cyclic sign sequence
  x ↦ χ(a, b, c, x) has at most 2m changes"):
  4 cuts: degree 2 UNSAT for V = 7..12 (degree 1 SAT);
  6 cuts: degree 4 UNSAT for V = 7, 8, 9; degree 5 UNSAT for V = 10, 11, 12; degree 6 UNSAT at V = 14;
  8 cuts: degree 7 UNSAT for V = 10, 11; degree 8 UNSAT at V = 12.
  Together with A: the maximum at 6 cuts is exactly 4 for V = 10 (O1); at 8 cuts exactly 7 for V = 12 (O3).
  (V = 11, 12 at 6 cuts: degree 4 is SAT but only V = 10 was realised.)
- **B3.** The cut condition is encoded soundly: every real map with at most 2m cuts satisfies the clauses (argument:
  a hyperplane in general position can be moved until it contains three of the vectors without any other vector
  changing side). Controls: `logs/ocontrols.log` (26 lines).

## C. Dictionary with Mikhalkin–Orevkov (no theorem of ours; check the facts)
- **C1.** For the published cyclic systems C_i = (−1)^i γ(πi/V), γ(t) = (cos t, sin t, cos 3t, sin 3t), V = 9, 11, 13, 15:
  every hyperplane through 0 in general position cuts exactly V − 1 or V − 3 edges of the polygon (`code/sect.py`,
  floating point signs; `logs/sect.log`).
- **C2.** Mikhalkin–Orevkov's maximally writhed knot of even degree d lifts to S³ as two antipodal torus knots of type
  (d/2, (d−2)/2) with linking number d(d−2)/4; with d = V − 1 this is the curve and the linking number 2·D(V) of our
  cyclic systems, and their condition "every generic real plane cuts the knot in d or d − 2 points" is C1.
  (Check against the two arXiv papers; the statement about the linking number of the lifts is our own computation
  from their description T(d, d−2)/(−1), not a quotation.)
- **C3.** For even V and C^alt_i = (−1)^i C_i (again a map on C(V,4)): |deg(C)| + |deg(C^alt)| ≤ V(V−3)/4.
  Proof offered: at a fixed generic u, deg(C) counts (with signs) facets whose basis gives u four positive coordinates,
  deg(C^alt) counts facets where the sign pattern of the coordinates of u is (+,−,+,−) or (+,−,−,+) in the order
  (i, i+1, j, j+1), according to the parity of j − i; the same for −u; these four sets of facets are pairwise
  disjoint and there are V(V−3)/2 facets. Machine check: 12,000 random maps (in the session, not in the bundle).

## D. The averaged statement (S′) is false at V = 14
(S′) (ours, 11-28 afternoon, unpublished): Σ_j a_j ≤ V(b+1) − 1.
- **D1.** S1 and S2 violate it at V = 14 (limit 83). (T2-adj) is not violated by them (minimum cost 5 = b).
- **D2 (SAT, two-view test `code/t2sum2.py`; logs `sum_V8_V10.log`, `s_a.log`, `s_b.log`).** At the top degree the
  largest sum is exactly 18 (V = 8, d = 3), 35 (V = 10, d = 6), 57 (V = 12, d = 10): "≥ 19", "≥ 36", "≥ 58" UNSAT, and
  S3 attains 57. At V = 10, d = 5: "≥ 34" UNSAT. (18 and 35 are relaxation values; we did not realise them tonight —
  the record of 11-28 afternoon says they are attained.)
- **D3.** Consequence claimed: no upper bound of the form Σ_j a_j ≤ V(b+1) − 1 can hold for all V; in particular
  (T2-adj) cannot be derived from a bound on the sum for V = 14.

## E. How many pairs must be cheap
SAT (`code/cheapcount.py`, two views; logs `c9.log`, `c10.log`, `c11*.log`, `c12a.log`, `o13*.log`, `t12.log`): degree d
seen from the vertices 0 and ⌊V/2⌋; a selector per pair with "selected ⇒ cost ≥ b + 1"; at least V − k selected.
UNSAT ⇒ every real map of that degree has at least k + 1 cheap pairs.
- **E1.** Smallest number of cheap pairs in the relaxation: V = 9, d = 0..6: 9, 9, 8, 8, 7, 9, 9. V = 10, d = 0..6:
  10, 9, 8, 8, 7, 6, 6. V = 11: d = 10: 11; d = 9: 11; d = 8: 6; d = 7: 7; d = 6: at least 7. V = 12, d = 10: 6.
  V = 13, d = 13: at least 5.
- **E2.** Real maps: V = 11, d = 8 with exactly 6 cheap pairs (K1); **V = 12, d = 9 with exactly 5 cheap pairs (C1, C2)**.
  Hence: every map on C(11,4) of degree 6..10 has at least 6 cheap pairs, and 6 is attained; on C(12,4) there is a map
  with only 5.
- **E3 (not a claim, flagged as such).** V = 13, d = 12: a SAT candidate with at most 4 cheap pairs
  (`data/model_cheap_V13_d12_k4.json`) that we could not realise. If you can realise it or prove it non-realisable,
  say so.
- **E4.** The implication-only encoding is sound (a real map with at most k cheap pairs satisfies the clauses with the
  selectors set on its expensive pairs; auxiliary variables of an unselected pair are unconstrained).

## F. Things we are NOT claiming
Any proof of (T2-adj) beyond V = 13; that the number of cheap pairs keeps falling; anything about spheres other than
C(V,4); that the SAT values at V = 9, 10 in E1 are attained by real maps; the floating-point climbs in `records/`
(trigonometric curves, `ordclimb.py`) — they are context and turned out misleading.

## Files
- `data/maps.json` — the nine integer maps. `data/model_*.json` — SAT sign patterns (format: list of [4-subset, ±1]).
- `code/` — our programs. `t2enc.py` here is a reduced copy of the published encoder (`n4-two-removal/`), class `Enc`
  only. `oexact.py` + `verify_maps.py`: exact evaluation. `otest.py`, `ocontrols.py`: section B. `t2sum2.py`,
  `t2sum3.py`, `shunt.py`, `minhunt.py`: section D. `cheapcount.py`, `cc2.py`, `cc3.py`, `one.py`, `creal3.py`,
  `realise.py`: section E. `lab.py`, `order.py`, `sect.py`: section C. Needs numpy and python-sat.
- `logs/` — the outputs our claims were read from (each SAT claim names its log).
- `records/` — the three working notes of the night.
