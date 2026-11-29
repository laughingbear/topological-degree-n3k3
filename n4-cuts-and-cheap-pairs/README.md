# n = 4: what does not control the degree on a cyclic polytope (2026-11-29)

Sixth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336; definitions, Lemma A and Theorem T as in [n4-two-removal/](../n4-two-removal/README.md),
the linking-number formula as in [n4-linking/](../n4-linking/README.md).
Found with Claude. Every statement below was checked in an independent cold review before publication
(`referee/REVIEW.md`: own exact code, own SAT encoder, a different solver, and for 25 of the unsatisfiable answers a
proof checked by `drat-trim`). Where the review corrected our wording, the corrected wording is used here. Not peer-reviewed.

**In one paragraph.** The fifth addendum reduced the constant 1/8 on cyclic polytopes to one statement (T2-adj): on
every map on C(V,4) some pair of neighbouring vertices can be removed at a cost of at most b = ⌊(V−3)/2⌋. It is verified
for V ≤ 13. Here we test three natural routes to a proof for all V, and all three fail. (1) Bounding the *sum* of the
pair costs: an explicit integer map at V = 14 exceeds the bound that would be needed (section 2). (2) Bounding the
degree by the number of times a hyperplane can cut the polygon: false, because a polygon cut at most 6 times by every
hyperplane can have arbitrarily large degree, a family found by the referee (section 3). (3) Showing that many pairs are
cheap: the forced number of cheap pairs is small and falls as V grows, to 5 at V = 12 (section 4). None of this
contradicts (T2-adj), which concerns the minimum cost only. Section 5 records how our extremal polygons line up with
Mikhalkin–Orevkov's maximally writhed knots.

## 1. Definitions and conventions

A **map** on C(V,4) is a list of vectors C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero; facets {i, i+1, j, j+1}
(indices mod V); deg as in [n4-two-removal/](../n4-two-removal/README.md) §1, equal to ½·lk(Γ, −Γ) for the closed
polygon Γ through the C_i/|C_i| on S³.

- **Cost of a neighbouring pair:** a_j = deg(C) − deg(C without C_j, C_{j+1}), the remaining V − 2 vectors in the same
  cyclic order. For deg(C) < 0 use the mirror image; at degree 0 we use the sign convention s = +1 (C itself).
- A pair is **cheap** if a_j ≤ b = ⌊(V−3)/2⌋. (T2-adj) says: at least one pair is cheap.
- **Cuts:** the largest number of polygon edges [C_i, C_{i+1}] (i mod V, the closing edge included) whose endpoints
  lie on opposite sides of a hyperplane through 0, over all hyperplanes missing every C_i.
- **SAT tests** use the chirotope relaxation of the fifth addendum (one Boolean per 4-subset, the three-term
  Grassmann–Plücker relations). Every real map satisfies the clauses, so **unsatisfiable is a proof** that no such map
  exists; a satisfiable answer is only a candidate until a real map is exhibited. "Degree d unsatisfiable" below means
  "M_4(v) ≥ d at every vertex v is unsatisfiable", which excludes |deg| ≥ d through the mirror image.
- "Two-view" tests impose the degree only as seen from the vertices 0 and ⌊V/2⌋. They are weaker (sound) relaxations:
  an unsatisfiable answer is still a proof; the satisfiable values they produce are values of the relaxation.

## 2. The averaged statement (S′) is false at V = 14

(S′): Σ_j a_j ≤ V(b+1) − 1. It would imply (T2-adj) immediately (the average cost would be below b + 1, so the minimum
would be at most b). By the relaxation bounds below it holds at the top degree for V = 8, 10, 12; it fails at V = 14.

**Proposition 2.1.** The integer maps `S1_V14_deg15_sum84` and `S2_V14_deg15_sum86` in `data/maps.json` are maps on
C(14,4) of degree 15 with pair costs

    S1: 5, 7, 5, 8, 5, 6, 6, 5, 7, 5, 8, 5, 6, 6   (sum 84)
    S2: 5, 8, 5, 8, 5, 6, 6, 5, 8, 5, 8, 5, 6, 6   (sum 86)

so Σ_j a_j > 83 = V(b+1) − 1. Their minimum cost is 5 = b: they satisfy (T2-adj).

**Consequence (as corrected in the review).** No bound on Σ_j a_j that is uniform in the degree, and no bound at degree
15, can give (T2-adj) at V = 14. A bound on the sum that depends on the degree is not excluded by these maps.

**Largest sums at the top degree (two-view relaxation, `t2sum2.py`).** At (V, d) = (8, 3), (10, 6), (12, 10) the
relaxation allows sums of at most 18, 35, 57 ("≥ 19", "≥ 36", "≥ 58" unsatisfiable, the three values satisfiable); at
V = 10, d = 5, "≥ 34" is unsatisfiable. All four unsatisfiable answers have checked DRUP proofs (referee).
Attained by real maps: 57 at V = 12 (`S3_V12_deg10_sum57`, costs 6, 4, 4, 5, 4, 5, 4, 4, 6, 4, 7, 4) and 18 at V = 8
(the referee's map, `referee/runs/climb_cheap_V8_s21_rand_T3_sum.json`). At V = 10 the best real sum found is 34;
whether 35 is attained is open. The largest sums 18, 35, 57 fit V(5V − 22)/8, which grows faster than V(b+1) ≈ V²/2;
that is how the failure at V = 14 was predicted before the map was found.

## 3. The number of cuts does not bound the degree

Our cyclic record polygons are cut in at most V − 1 edges by every hyperplane (section 5), and we conjectured that cuts
control the degree. **Conjecture O** (ours): a map with at most 2m cuts has |deg| ≤ m(m − 1)/2. It is false.

**Proposition 3.1 (our counterexamples, exact integers, `data/maps.json`).**

| map | V | cuts | degree | Conjecture O allows |
|---|---|---|---|---|
| `O1_V10_cuts6_deg4` | 10 | 6 | 4 | 3 |
| `O2_V13_cuts6_deg5` | 13 | 6 | 5 | 3 (also > m²/2 = 4.5) |
| `O3_V12_cuts8_deg7` | 12 | 8 | 7 | 6 |

**Proposition 3.2 (referee: six cuts, unbounded degree).** Let γ(t) = (cos t, sin t, cos 3t, sin 3t) and, for odd V,
T_V: C_i = γ(2πi/V), i = 0, …, V − 1 (consecutive points of γ, in order). Then
- T_V has at most 6 cuts, for every V and every choice of points in cyclic order on γ: for a hyperplane h·x = 0,
  h·γ(t) is a trigonometric polynomial of degree 3, so it has at most 6 zeros on the circle.
- |deg T_V| = (V − 3)/2 for V = 7, 9, …, 41 (integer maps round(10⁹·γ(2πi/V)), all minors nonzero, exact arithmetic;
  `referee/trigfam.py`, `referee/log_trigfam.txt`). Not proved for general V. Deleting one vertex gives even V with
  |deg| = (V − 4)/2 and 6 cuts (V = 8, …, 20).

So no function of the number of cuts bounds the degree. Heuristically: −γ(t) = γ(t + π), so the polygon and its antipode
are inscribed in the same curve, and their linking number grows with the number of edges while the plane sections do
not see it. Our O2 is the mirror image of T_13 (same chirotope, `referee/famcmp.py`).

**Exact maxima for few cuts (SAT, `otest.py`; "degree d unsatisfiable" in the sense of §1).**
- 4 cuts: degree 2 unsatisfiable for V = 7, …, 12; degree 1 is attained by real maps (referee:
  (cos t, sin t, cos 2t, sin 2t) sampled at V = 11 and 13, `referee/new_maps.json`). So the maximum with 4 cuts is
  exactly 1 at V = 11.
- 6 cuts: degree 4 unsatisfiable for V = 7, 8, 9; degree 5 for V = 10, 11, 12; degree 6 for V = 13 (referee) and
  V = 14. With O1, O2 and the referee's T_11, T_12, T_13, T_14 the maximum with 6 cuts is exactly 3, 4, 4, 4, 5, 5 for
  V = 9, …, 14. **Degree 6 with 6 cuts first occurs at V = 15** (the referee's integer map `R15` in
  `referee/new_maps.json`, a realised SAT model; again the chirotope of the mirror image of T_15).
- 8 cuts: degree 7 unsatisfiable for V = 10, 11; degree 8 for V = 12; with O3 the maximum with 8 cuts at V = 12 is exactly 7.
- Three of these lines say nothing about cuts: degree ≥ 4 at V = 7, 8 and degree ≥ 7 at V = 10 are unsatisfiable without
  any cut condition (known maxima 3, 3, 6), and at V = 7 "at most 6 cuts" is no condition.

The cut condition is encoded soundly (a cell of the hyperplane arrangement is a pointed cone; an extreme ray lies on
exactly three of the hyperplanes because all minors are nonzero; the clauses forbid too many sign changes for every
triple and every one of the 8 side choices); the referee's encoder reads back the exact cut number on 27 real maps.

**Prior art (referee §6).** The number of cuts is the projective version of Kuiper's geometric degree of a knot
conformation (Ozawa's supertrunk; Adams et al., arXiv:2008.06483, Definition 1.3) and the per-conformation version of
Mikhalkin–Orevkov's plane section number (arXiv:1710.00013). No bound of self-linking in terms of it was found for
polygons or topological knots; Proposition 3.2 shows there is none.

## 4. How many neighbouring pairs must be cheap

(T2-adj) needs one cheap pair. We asked how many are forced. Test (`cheapcount.py`, two views): degree d, and at least
V − k pairs selected with "selected ⇒ cost ≥ b + 1". Unsatisfiable means every real map of degree d has at least
k + 1 cheap pairs.

**Proposition 4.1 (smallest number of cheap pairs in the two-view relaxation).**

| V | degree | smallest number of cheap pairs (relaxation) |
|---|---|---|
| 9 | 0, 1, 2, 3, 4, 5, 6 | 9, 9, 8, 8, 7, 9, 9 |
| 10 | 0, 1, 2, 3, 4, 5, 6 | 10, 9, 8, 8, 7, 6, 6 |
| 11 | 6, 7, 8, 9, 10 | ≥ 7, 7, 6, 11, 11 |
| 12 | 9, 10 | ≤ 5 (real map below), 6 |
| 13 | 13 | ≥ 5 |

A plain entry k means: "at most k − 1 cheap pairs" unsatisfiable and "at most k" satisfiable; "≥ k" means only the
first was run; "≤ 5" means a real map with 5 exists and "at most 4" is undecided. All reproduced by the referee. Checked
DRUP proofs: V = 11 at d = 7, 8, 9, 10; V = 12, d = 10; V = 13, d = 13 (the V = 9, 10 entries and V = 11, d = 6 were
reproduced without a proof file). The relaxation can give smaller numbers than real maps do.

**Proposition 4.2 (real maps, exact integers).**
- `K1_V11_deg8_known_sum49` (the published `n4-two-removal/data/map_average_V11_d8.json`): degree 8, exactly 6 cheap
  pairs. With 4.1: every map on C(11,4) of degree 6, …, 10 has at least 6 cheap pairs, and 6 is attained.
- `C1_V12_deg9_cheap5`: degree 9, costs 5, 5, 5, 4, 4, 5, 5, 5, 4, 5, 4, 4, **exactly 5 cheap pairs** (b = 4).
  `C2_V12_deg9_cheap5` is the same example in other coordinates (identical chirotope); it is one example, not two.
- Referee, exact: 8 cheap pairs at V = 9, degrees 2 and 3.

So the real minimum number of cheap pairs is known only as: V = 9: 7 or 8 (over all degrees); V = 10: 6 or 7;
V = 11: 6 at degrees 6..10; V = 12: at most 5. In these maps the expensive pairs cost exactly b + 1.

**Not realisable (referee, §4.3).** A satisfiable sign pattern at V = 13, degree 12, with at most 4 cheap pairs
(`data/model_cheap_V13_d12_k4.json`) comes from no real map: in every three-term Grassmann–Plücker relation the term
whose sign is alone must dominate each of the others, these are linear inequalities in the logarithms of the minors,
and a positive rational combination of 629 of them is identically zero (`referee/bfp.py`; the certificate is
re-derived and checked in exact arithmetic by the separate program `referee/verify_farkas.py`). Whether another sign
pattern with at most 4 cheap pairs at V = 13 is realisable is open.

**Reading.** "About half of the pairs are cheap" is wrong: the forced number is small and falls with V (7–8, 6–7, 6, ≤ 5
for V = 9..12). (T2-adj) needs it to stay at least 1. This is a warning about the proof strategy, not a counterexample.
A weaker statement still gives the constant 1/8: "some neighbouring pair costs at most b + 1", which yields
D(V) ≤ D(V − 2) + V/2 + O(1).

## 5. The cyclic polygons and Mikhalkin–Orevkov's maximally writhed knots

Our record maps on C(V,4), V odd, are C_i = (−1)^i γ(πi/V) with γ as in §3 ([n4-bounds/](../n4-bounds/README.md)).

**Proposition 5.1 (every hyperplane cuts V − 1 or V − 3 edges).** For every odd V and every hyperplane h·x = 0 in
general position, the number of edges of this polygon cut by it is V − 1 or V − 3.
*Proof (referee).* Put f(t) = h·γ(t). Then f(t + π) = −f(t), and f has at most 6 zeros per period, hence 1 or 3 in
[0, π) for generic h. The sign of h·C_i is (−1)^i f(πi/V), so edge i is cut unless f changes sign between πi/V and
π(i+1)/V (the closing edge included, since (−1)^V = −1 = f(π)/f(0)). The uncut edges are the intervals containing an
odd number of zeros: 1 or 3 of them. ∎

**Agreement with maximally writhed knots.** Mikhalkin and Orevkov (arXiv:1708.03971, Theorem 1; arXiv:1710.00013,
Theorem 1) characterise real algebraic knots of degree d in RP³ with maximal writhe: their knot type is
T(d, d − 2)/(−1), and every generic real plane meets them in d or d − 2 real points. For even d the lift to S³ consists
of two antipodal torus knots of type (d/2, (d − 2)/2) with linking number d(d − 2)/4. With **d = V − 1**:
- the linking number of our polygon with its antipode is 2·D(V) = (V − 1)(V − 3)/4 = d(d − 2)/4: **the numbers agree**;
- Proposition 5.1 is their plane-section condition "d or d − 2": **the section numbers agree**.

**What is not claimed.** We do not claim that our polygons are those knots or curves. Each is a V-gon with long chords
(it runs (V + 1)/2 times around the unknotted curve γ), not an algebraic curve, and Mikhalkin–Orevkov's theorems are
about real algebraic knots. The knot type of our polygons is not proved; the referee checked that the Alexander
polynomial agrees with that of the torus knot at t = −1, 2, 3 for V = 5, …, 13 (`referee/knot.py`), which is evidence
only. Their inequality bounds the writhe by counting all crossings and does not give our bound on the degree.

**Remark 5.2 (alternating twist).** For even V and C^alt_i = (−1)^i C_i (again a map on C(V,4)),
|deg(C)| + |deg(C^alt)| ≤ ⌊V(V − 3)/4⌋. *Proof.* Fix u in general position. deg(C) counts, with signs, the facets in
whose basis u has four positive coordinates. In the alternated basis the coordinates of u are
((−1)^i x_i, (−1)^{i+1} x_{i+1}, (−1)^j x_j, (−1)^{j+1} x_{j+1}) (the closing edge alternates too because V is even), so
the facets counted by deg(C^alt) at u and at −u are together those where u has the pattern ±(+,−,+,−) (j − i even) or
±(+,−,−,+) (j − i odd). Counting at u and −u, the four families of facets are pairwise disjoint, and there are
V(V − 3)/2 facets. ∎ The bound is weak (implied by the known maxima for V ≤ 12); checked by the referee on 11,926 exact maps.

## 6. Reliability

- Every map in `data/maps.json` was evaluated in exact integer arithmetic by two independent programs (ours:
  `verify_maps.py`, log `logs/verify_maps.log`; the referee's: `referee/exactA.py`, log `referee/logA.txt`, degree at ten
  directions u and cuts by enumerating every cell of the arrangement).
- Every unsatisfiable answer used here was obtained by two independently written encoders (ours: sequential counters,
  CaDiCaL 1.5.3; the referee's: totalizers, Glucose 4). **25 of them have a DRUP proof checked by `drat-trim`**
  (`referee/runs/drat.log`): the first machine-checked certificates in this repository. A checked proof certifies the
  CNF, not the encoding; the encoding is covered by read-back controls on real maps and the agreement of the two encoders.

## 7. Files

- `data/maps.json` — the nine integer maps (O1–O3, S1–S3, C1, C2, K1). `data/model_*.json` — satisfiable sign patterns
  (lists of [4-subset, ±1]); `model_cheap_V13_d12_k4.json` is the non-realisable one of §4.
- `verify_maps.py`, `oexact.py` — exact evaluation: `python3 verify_maps.py data/maps.json`.
- `otest.py`, `ocontrols.py` — §3 (cut condition in the SAT relaxation; 26 controls).
- `t2sum2.py`, `t2sum3.py`, `shunt.py`, `minhunt.py` — §2. `t2enc.py` is a reduced copy of the encoder of
  [n4-two-removal/](../n4-two-removal/README.md) (class `Enc` only).
- `cheapcount.py`, `cc2.py`, `cc3.py`, `one.py`, `creal3.py`, `realise.py` — §4.
- `sect.py`, `lab.py`, `order.py`, `trig.py`, `trig2.py`, `ordclimb.py` — §5 and exploratory floating-point searches
  (context only; the climbs turned out misleading and nothing here rests on them).
- `logs/` — the outputs our claims were read from.
- `referee/` — the independent review: `REVIEW.md` (verdict table, corrections, new findings, what was not checked),
  `README.md` (one command per result), programs, logs and `runs/`, unchanged (some scripts contain an absolute path to
  the reviewed bundle; point it at `../data/maps.json`). `referee/exactA.py` stops with "u not generic" on the two 4-cut maps Q11, Q13 of
  `referee/new_maps.json` (one of its fixed directions is special for these symmetric maps); `verify_maps.py` evaluates
  them: degree 1, 4 cuts, all minors nonzero. The claims as the referee received them: `referee/CLAIMS.md`
  (it refers to working notes not included here).

Needs Python 3 with numpy and python-sat; the referee's programs also scipy, sympy, mpmath, and `drat-trim` for the
proof checks.

## 8. What is not claimed

- No proof of (T2-adj) beyond V = 13 (an exhaustive computation for V = 14, 15, 16 is running separately).
- That the number of cheap pairs keeps falling, or that the relaxation values in §4 at V = 9, 10 are attained.
- |deg T_V| = (V − 3)/2 for general V (checked for V ≤ 41).
- That our cyclic polygons have the knot type of the maximally writhed knots.
- Anything about spheres other than C(V,4).
