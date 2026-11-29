# Referee report — review-2026-11-28-night.zip (claims A1–E4)

Cold review, own code throughout (`README.md` lists one command per result). The authors' programs were read only to audit
what they encode, and their logs only to compare answers afterwards. `records/` was not used as evidence.

## 0. Bottom line

- **No claim is broken.** Every exact value in section A and every UNSAT answer named in B2, D2 and E1 was reproduced with an
  independently written encoder and a different solver; 21 of the claimed UNSAT answers now also have a machine-checked proof
  (DRUP, `drat-trim`) — the bundle had none.
- **Conjecture O is false in a much stronger sense than claimed.** The polygon inscribed in the authors' own curve
  γ(t) = (cos t, sin t, cos 3t, sin 3t), sampled in order (C_i = γ(2πi/V), odd V), has **at most 6 cuts for every V and
  |degree| = (V−3)/2** (exact integers, V = 7, 9, …, 41). So the degree is not bounded by any function of the number of
  cuts. The authors' O2 is this polygon (same chirotope up to mirror image); they did not notice.
- **Task 6, cuts:** a map with 6 cuts and degree 6 exists at V = 15 (exact integer map below) and at no V ≤ 14 (UNSAT at
  V = 13 is new; V = 14 is the authors').
- **E3:** the V = 13 candidate is **not realisable** (exact rational certificate, 629 inequalities, verified separately).
- Not improved: no 12-vertex map with 4 cheap pairs, no 14-vertex map with fewer than 6 (local search only; see §5).
- Corrections needed in the wording are listed in §3; the most substantive are C2 ("this is the curve"), the proof text
  of C3, D3, and the fact that C1 and C2 are one example, not two.

## 1. Verdict table

| claim | verdict | how checked |
|---|---|---|
| A1 | CONFIRMED | `exactA.py`: integer arithmetic; all 4×4 minors nonzero; degree from the CLAIMS formula at 10 vectors u (two fixed, six random, two next to −C_0 and −C_{⌊V/2⌋}), identical at all of them, and identical to the degree with the geometric orientation of the exact moment-curve hull; all V pair costs; cuts by enumerating every cell of the hyperplane arrangement (all triples × 8 side choices) plus 20,000 random hyperplanes as a lower bound. Every table entry agrees. |
| A2 | CONFIRMED | K1 is entry-for-entry `n4-two-removal/data/map_average_V11_d8.json`; degree 8, costs (4,5,4,5,4,5,4,5,4,4,5), sum 49 as in `data/exact_maps.txt`. |
| B1 | CONFIRMED | From A1: degrees 4, 5, 7 against 3, 3, 6; O2: 5 > 4.5. |
| B2 | CONFIRMED | All 16 UNSAT answers and all SAT answers reproduced (own encoder, Glucose 4). 11 of them have a checked DRUP proof (§2). The two "exactly" statements follow. |
| B3 | CONFIRMED | Argument is correct (a cell of the arrangement is a pointed cone; an extreme ray lies on exactly three of the hyperplanes because all minors are nonzero; all 8 side choices at that ray are cells). My cut clauses, built from the same statement, read back the exact cut number on 27 real maps (cap = cuts: SAT, cap − 2: UNSAT). |
| C1 | CONFIRMED, and true for every odd V | 60-digit signs, all cells, V = 5, 7, …, 21: only V−1 and V−3 occur. Three-line proof in §4.4. |
| C2 | CONFIRMED WITH CORRECTION | Both attributions are in the papers; d(d−2)/4 is right. "This is the curve" is not established in the bundle (§3, W1). |
| C3 | CONFIRMED WITH CORRECTION | The inequality is proved; one sentence of the proof is wrong as written and easily repaired (§3, W2). 11,698 random and 228 structured maps, exact integers, no violation. |
| D1 | CONFIRMED | From A1: sums 84 and 86 against 83; minimum cost 5 = b. |
| D2 | CONFIRMED | "≥ 19", "≥ 36", "≥ 58" and "V = 10, d = 5, ≥ 34" UNSAT, the three "≥ 18/35/57" SAT. All four UNSAT answers have checked proofs. 18 at V = 8 is attained by a real map (new, §4.6); 35 at V = 10 I could not realise either (best real sum 34). |
| D3 | CONFIRMED WITH CORRECTION | True for a uniform bound and at degree 15 only (§3, W3). |
| E1 | CONFIRMED | Every number reproduced: for each (V, d) the UNSAT at one below the stated value and the SAT at the value (list in §2). |
| E2 | CONFIRMED WITH CORRECTION | Exact: K1 has 6 cheap pairs, C1 and C2 have 5. C1 and C2 have the same chirotope (0 of 495 minor signs differ): one example in two coordinate systems. |
| E3 | (not a claim) RESOLVED | The stored candidate has no real realisation (§4.3). Whether another sign pattern with ≤ 4 cheap pairs at V = 13, d = 12 is realisable stays open. |
| E4 | CONFIRMED | Read line by line in `cheapcount.py`; also checked that no cardinality call can hand back a too-small variable counter (pysat returns `nv = 0` for trivial constraints; `t2enc.atleast` intercepts those cases, `otest.py` and `cheapcount.py` take a maximum). My encoder guards only the root literal of each counter and gives the same answers. |

## 2. SAT reproduction: exactly what was run

Encoder `renc.py` / `q.py`, written from the definitions: Grassmann–Plücker clauses generated from the identity (checked
numerically, and against 40 real chirotopes); facet orientation taken directly as the sign of det(C_i, C_{i+1}, C_j, C_{j+1})
in the cyclic order of the surviving labels (no moment curve, no floating point); facet terms as 5-literal conjunctions;
hand-written two-sided totalizers; Glucose 4.1 (pysat `glucose4`; authors: sequential counters, CaDiCaL 1.5.3).

**Controls before use** (`log_ctl_basic.txt`, `runs/batch1.log`):
- With χ fixed to the chirotope of a real map the encoder returns exactly the exact degree from every vertex, every pair
  cost from every admissible vertex, and the exact cut number: the nine maps of the bundle and 18 random maps, V = 7..14.
- Known maxima (CLAIMS §0): "M_4 ≥ D at every vertex" SAT and "≥ D+1" UNSAT for V = 7, 8, 9, 10, 11, 12
  (D = 3, 3, 6, 6, 10, 10). V = 13 only in the weaker form "degree exactly 16 from the views 0, 6": UNSAT.
- Published (T2-adj), two-view form (k = 0): UNSAT at every degree 0..7 for V = 9 and V = 10 (16 queries).

**B2 — all reproduced.** UNSAT: 4 cuts, degree ≥ 2, V = 7..12; 6 cuts, degree ≥ 4, V = 7, 8, 9; 6 cuts, degree ≥ 5,
V = 10, 11, 12; 6 cuts, degree ≥ 6, V = 14; 8 cuts, degree ≥ 7, V = 10, 11; 8 cuts, degree ≥ 8, V = 12.
SAT: 4 cuts, degree ≥ 1, V = 7..12; 6 cuts: degree ≥ 3 (V = 7, 8, 9), ≥ 4 (V = 10, 11, 12), ≥ 5 (V = 13);
8 cuts: ≥ 6 (V = 10, 11), ≥ 7 (V = 12).

**D2 — all reproduced.** UNSAT: (V, d, sum) = (8, 3, ≥ 19), (10, 6, ≥ 36), (10, 5, ≥ 34), (12, 10, ≥ 58).
SAT: (8, 3, ≥ 18), (10, 6, ≥ 35), (12, 10, ≥ 57).

**E1 — all reproduced** ("≤ k" = at most k cheap pairs; views 0 and ⌊V/2⌋ as in the claim).
V = 9, d = 0..6: ≤ 8, 8, 7, 7, 6, 8, 8 UNSAT and ≤ 9, 9, 8, 8, 7, 9, 9 SAT.
V = 10, d = 0..6: ≤ 9, 8, 7, 7, 6, 5, 5 UNSAT and ≤ 10, 9, 8, 8, 7, 6, 6 SAT.
V = 11: d = 10: ≤ 10 UNSAT, ≤ 11 SAT; d = 9: ≤ 10 UNSAT, ≤ 11 SAT; d = 8: ≤ 5 UNSAT, ≤ 6 SAT; d = 7: ≤ 6 UNSAT, ≤ 7 SAT;
d = 6: ≤ 6 UNSAT (1,304 s). V = 12: d = 10: ≤ 5 UNSAT, ≤ 6 SAT; d = 9: ≤ 5 SAT. V = 13: d = 13: ≤ 4 UNSAT; d = 12: ≤ 4 SAT.
Smaller k than the ones listed were not run separately; they follow by monotonicity (fewer cheap pairs allowed = more
clauses).

**Not reached:** none of the claimed answers. Not run: V = 12, d = 9, "≤ 4" (stopped after about 8 minutes; the authors
report it undecided too); the intermediate k of the authors' linear searches.

**Proof-checked UNSAT answers** (`runs/drat.log`; Glucose 4 DRUP proof, verified by `drat-trim`): 25 in all.
- B2 (11): 4 cuts, degree ≥ 2, V = 9, 10, 11, 12; 6 cuts, degree ≥ 4, V = 9; 6 cuts, degree ≥ 5, V = 10, 11, 12;
  6 cuts, degree ≥ 6, V = 14; 8 cuts, degree ≥ 7, V = 11; 8 cuts, degree ≥ 8, V = 12.
- D2 (4): all four.
- E1 (6): V = 11: d = 8 "≤ 5", d = 9 "≤ 10", d = 10 "≤ 10", d = 7 "≤ 6"; V = 12, d = 10 "≤ 5"; V = 13, d = 13 "≤ 4".
- Controls (3): degree ≥ 7 at V = 9, 10; degree ≥ 11 at V = 11.   New (1): 6 cuts, degree ≥ 6, V = 13.
- Not proof-checked: B2 at V = 7, 8 and "8 cuts, degree ≥ 7, V = 10" (all three implied by the checked controls or
  trivial), E1 at V = 9, 10 and V = 11, d = 6 "≤ 6" (1,304 s; reproduced without a proof file).

A checked proof certifies the CNF, not the encoding; the encoding is covered by the read-back controls above and by the
agreement of two independently written encoders.

## 3. Errors, ambiguities, overstatements in CLAIMS.md

Substantive
- **W1 (C2).** "With d = V − 1 this is the curve … of our cyclic systems." The cyclic system is a V-gon with long
  chords (C_i = γ(πi(V+1)/V): it runs (V+1)/2 times round the unknotted curve γ), not an algebraic curve of degree V − 1,
  and nothing in the bundle shows that it has the knot type T((V−1)/2, (V−3)/2). Mikhalkin–Orevkov's theorems are about
  real algebraic knots of genus 0; they say nothing about polygons. What is true: the linking numbers agree, the section
  numbers agree (C1), and — my check, `knot.py` — the Alexander polynomial of the polygon agrees with that of the torus
  knot at t = −1, 2, 3 for V = 5, 7, 9, 11, 13 (two projections each). That is evidence for the knot type, not a proof.
  Attribution is otherwise exact: 1708.03971 Theorem 1 gives the knot type T_proj(d, d−2); 1710.00013 Theorem 1,
  condition (iii^a), is the "d or d − 2 real points" statement. For even d the lift T(d, d−2) has two components
  z^{d/2} = ±w^{(d−2)/2}, exchanged by the antipodal map because d/2 − (d−2)/2 = 1 is odd, each a T(d/2, (d−2)/2),
  linking number (d/2)·((d−2)/2). The statement needs "even d" and "real points"; both are there or implied.
- **W2 (C3, proof).** "deg(C^alt) counts facets where the sign pattern of the coordinates of u is (+,−,+,−) or (+,−,−,+)"
  is right only for even i. The coordinates of u in the alternated basis are ((−1)^i x_i, (−1)^{i+1} x_{i+1}, (−1)^j x_j,
  (−1)^{j+1} x_{j+1}), so for odd i the pattern at u is the opposite one. Correct statement: the facets counted by
  deg(C^alt) at u and at −u are together those with pattern ±(+,−,+,−) (j − i even) or ±(+,−,−,+) (j − i odd). The four
  sets are still pairwise disjoint and the proof goes through. (For the closing edge the alternation holds because V is
  even — worth one word.) The bound is ⌊V(V−3)/4⌋, and it is weak: it is implied by the known maxima for V ≤ 12
  (2·max = 6, 12, 20 against 10, 17, 27), and the largest sum I saw was D(V) + 1.
- **W3 (D3).** S1 and S2 have degree 15. What follows is: no bound on Σ a_j that is uniform in the degree, and no bound
  at degree 15, can give (T2-adj) at V = 14. At the other degrees a degree-dependent bound on the sum is not excluded
  by anything in the bundle.
- **W4 (E2).** "C1, C2" suggests two examples. They are two realisations of one chirotope.
- **W5 (B, scope).** "Conjecture O is false" undersells it: see §4.1. Conversely, three of the B2 lines carry no
  information about cuts: degree ≥ 4 at V = 7, 8 and degree ≥ 7 at V = 10 are UNSAT without any cut condition (known
  maxima 3, 3, 6), and at V = 7 "at most 6 cuts" is no condition at all.

Small
- §0, "Known maxima … (published, `n4-neighbourly/`)": that folder proves the cyclic maxima for V = 9, 11, 13 (Theorem D)
  and covers V ≤ 10; the value 10 at V = 12 is in `n4-two-removal/README.md` §3 ("deg ≥ D(V)+1 unsatisfiable, V = 7..13").
- §0 cites Pach–Pollack–Welzl; no claim A–E uses it (it appears only in `records/`).
- §0, cost for negative degree: at degree 0 the rule does not say which of C and its mirror image is meant (their costs
  are opposite). Harmless for every claim here (at V = 9, 10, degree 0, all pairs are cheap for both), but the phrase
  "number of cheap pairs of a map of degree 0" needs the convention s = +1.
- B2: "degree d UNSAT" means "M_4(v) ≥ d at every vertex is UNSAT", which excludes |degree| ≥ d only via the mirror
  image; say so. "(degree 1 SAT)" at 4 cuts is in the logs only for V = 7..10 (I ran V = 7..12: SAT). No real map with
  4 cuts and degree 1 is given; (cos t, sin t, cos 2t, sin 2t) sampled at t = 2πi/V supplies one (exact integers for
  V = 11, 13: degree 1, 4 cuts, `log_fourcuts.txt`), so the maximum at 4 cuts is exactly 1 there.
- B3: `ocontrols.log` has 27 lines (26 PASS lines and the summary).
- C1: "floating point signs" — smallest |minor| is 0.014 at V = 15, so double precision is safe; I used 60 digits.
- C3: "12,000 random maps (in the session, not in the bundle)" cannot be checked; replaced by my own runs.
- D2: "the largest sum is exactly 18 … 35" — exact in the two-view relaxation only (the text says so two lines later;
  the word "exactly" should move).
- E1: "smallest number of cheap pairs in the relaxation" — it is the two-view relaxation; a tighter test (degree at
  every vertex) can give larger numbers at V = 9, 10.
- E, header: `o13*.log` belongs to section E although section B uses the pattern `o_*.log`.
- `verify_maps.py` evaluates the degree at two u only; "independent of u" is then asserted, not tested (I used ten).

## 4. New findings (exact data)

### 4.1 At most 6 cuts, degree unbounded
Let γ(t) = (cos t, sin t, cos 3t, sin 3t) and, for odd V, T_V: C_i = γ(2πi/V), i = 0..V−1 (consecutive points of γ;
the published cyclic systems use the same curve in the alternating order).
- **Cuts ≤ 6 for every V and every choice of points in cyclic order on γ:** h·γ(t) is a trigonometric polynomial of
  degree 3, so it has at most 6 zeros on the circle, and the signs at V consecutive sample points change at most 6 times.
- **|deg T_V| = (V−3)/2**, with all 4×4 minors nonzero, degree equal at three u, and cut number exactly 6: integer maps
  round(10⁹·γ(2πi/V)), V = 7, 9, …, 41 (`trigfam.py`, `log_trigfam.txt`). Not proved for general V.
- Deleting one vertex gives even V: |deg| = (V−4)/2 with 6 cuts, exact for V = 8, 10, …, 20.
- Consequence: no bound |deg| ≤ f(m) holds for maps with at most 2m cuts, m = 3 (and (cos t, sin t, cos 5t, sin 5t)
  behaves the same way for m = 5 in floating point). Reason: −γ(t) = γ(t+π), so the polygon and its antipode are
  inscribed in the same curve, and their linking number V − 3 grows with the number of edges; the number of cuts does
  not see that.
- These maps attain the SAT maxima at 6 cuts for V = 9 (3), 11 (4), 12 (4), 13 (5), 14 (5), which settles the two cases
  the authors left open ("V = 11, 12: degree 4 is SAT but only V = 10 was realised"). V = 10 is the exception (O1 has 4,
  the family 3).
- O2 has the chirotope of the mirror image of T_13 (identical under all 26 dihedral relabellings: `famcmp.py`, `log_famcmp.txt`).
- Maps in `new_maps.json` (scale 10⁶, first coordinate negated so that the degree is positive), all re-evaluated by
  `exactA.py` (`log_new_maps.txt`): T11 (degree 4), T12 (4), T13 (5), T14 (5), T15 (6), T16 (6), T17 (7), T21 (9); 6 cuts each.

### 4.2 Degree 6 with 6 cuts: smallest V is 15
- V = 13, at most 6 cuts, degree ≥ 6: **UNSAT** (60 s; new). With the authors' V = 14 (reproduced, proof checked) and
  degree ≥ 5 UNSAT for V ≤ 12: no such map for V ≤ 14.
- V = 15: SAT (622 s); the model was realised with 0 wrong signs from 12 of 12 starting points, and it is again the
  chirotope of the mirror image of T_15. Exact integer map (all minors nonzero, degree 6 at ten u, cuts 6, all pair
  costs 2):
  `[[-147797,-363090,855053,-339420],[428193,-720610,303118,-453312],[290220,-456454,-495131,-679903],[-503183,-130239,-653190,-550624],[-943405,-289268,-161768,11875],[-451171,-695151,134726,543193],[328793,-656472,-266429,624464],[411893,-6997,-815368,406781],[-181368,626552,-668723,356857],[-477295,644138,129989,583419],[78919,253520,683474,679973],[830942,143332,444276,302671],[799416,505635,-65471,-317774],[24543,763538,-9424,-645228],[-488682,381591,584871,-522976]]`
- Whether degree 7 is possible with 6 cuts at V = 15 or 16 was not tested (T_17 has it at V = 17).

### 4.3 E3: the V = 13, d = 12 candidate is not realisable
`bfp.py`: for every three-term Grassmann–Plücker relation the term whose sign is alone is larger in absolute value than
each of the other two; in logarithms these are linear inequalities. For `data/model_cheap_V13_d12_k4.json` the system is
infeasible, and a positive rational combination of 629 of the inequalities is identically zero. `verify_farkas.py`
(separate code, integers and fractions only) re-derives each of the 629 inequalities from the stored signs and checks the
combination. Controls: the chirotopes of K1 and O2 pass the test (feasible), as they must. The same test does not
exclude `model_tight_V12_d9_k5.json` (which is one sign away from C1) or the V = 15 model of §4.2 (which is realisable).

### 4.4 C1 for all odd V
For h ≠ 0 put f(t) = h·γ(t). f(t+π) = −f(t), and f has at most 6 zeros per period, so 1 or 3 zeros in [0, π) for
generic h. The sign of h·C_i is (−1)^i f(πi/V), so edge i is cut unless f changes sign between πi/V and π(i+1)/V
(the closing edge included, because (−1)^V = −1 = f(π)/f(0)). The number of uncut edges is the number of intervals
containing an odd number of zeros: 1 or 3. Hence V − 1 or V − 3 cuts.

### 4.5 More UNSAT answers with machine-checked proofs
See §2. To my knowledge these are the first checked certificates in this project.

### 4.6 Attainment of relaxation values at small V (floating-point search, then exact integers; `log_finalize.txt`)
| V | degree | quantity | relaxation value (E1 / D2) | best real map found | attained? |
|---|---|---|---|---|---|
| 8 | 3 | largest sum of costs | 18 | 18, costs (2,3,2,2,2,3,2,2) | **yes** |
| 10 | 6 | largest sum of costs | 35 | 34 (start: best published map, 66,000 moves) | open |
| 9 | 2 | fewest cheap pairs | 8 | 8, costs (2,2,1,1,2,4,2,1,1) | **yes** |
| 9 | 3 | fewest cheap pairs | 8 | 8, costs (3,1,2,2,3,2,1,2,4) | **yes** |
| 9 | 4 | fewest cheap pairs | 7 | 8 | open |
| 10 | 1, 2, 3, 4 | fewest cheap pairs | 9, 8, 8, 7 | 10, 9, 9, 9 | open |
| 10 | 5 | fewest cheap pairs | 6 | 7, costs (3,2,4,3,4,3,3,3,4,3) | open |
| 10 | 6 | fewest cheap pairs | 6 | 7 (published `maps_10.jsonl`) | open |

One minute of search per line; "open" means only that. The integer maps are in `runs/climb_cheap_V*_T*.json`.

## 5. Attempts that did not improve on the bundle
- 12 vertices, 4 cheap pairs: local search from C1 (704,000 moves), C2 (174,000), S3 (174,000): nothing below 5.
- 14 vertices, fewer than 6 cheap pairs: local search from S2 (186,000 moves) and S1: nothing below 6; S1 drifts to the
  cost vector of S2. The SAT question "V = 14, degree 15, at most 5 cheap pairs" (two views) was stopped undecided after 25 minutes.
- These searches are weak (single-vertex random moves, plateaus accepted). They say little about existence.

## 6. Prior art (searched; abstracts and the two Mikhalkin–Orevkov papers read in full)
- The number of cuts is the projective version of Kuiper's **geometric degree** of a knot conformation (greatest number
  of intersections with a plane; the same as Ozawa's supertrunk; see Adams et al., *Superbridge and bridge indices for
  knots*, arXiv:2008.06483, Definition 1.3) and the per-conformation version of Mikhalkin–Orevkov's **plane section
  number** ps (arXiv:1710.00013, §1). Conjecture O would have said that, for polygons, the self-linking coefficient in
  RP³ is bounded by the geometric degree as it is for maximally writhed algebraic knots. I found no such bound for
  topological or polygonal knots, and §4.1 shows there is none. Heuristically: γ covers a one-sided curve of RP³ twice,
  the polygon T_V runs twice along it, and the twisting of the two strands is not controlled by plane sections.
- J. Viro (Drobotukhina), arXiv:math/0405364: self-linking of a zero-homologous knot in RP³ as half the degree of the
  secant map (already cited in the public repository).
- Linking number against number of edges: only the bound lk < mn/2 already quoted in the public repository and results for
  lattice polygons (*Upper bounds on linking numbers of thick links*, J. Knot Theory Ramifications, 2002,
  doi:10.1142/S0218216502001573); nothing for a polygon and its antipode.
- Nothing found that is equivalent to (S′), to counting cheap pairs, or to removing two neighbouring vertices.
- Pach–Pollack–Welzl (Algorithmica 9 (1993) 561–571): abstract only; it is not used by any claim.
The search was a few targeted queries, not exhaustive.

## 7. What I did NOT check
- Any UNSAT answer beyond those listed in §2; in particular nothing at V ≥ 14 except "6 cuts, degree ≥ 6" at V = 14
  and the new SAT at V = 15. Known maximum at V = 13 only in the weak two-view form.
- Proof certificates for the UNSAT answers not listed under "proof-checked". The CaDiCaL runs of the authors were not
  repeated with CaDiCaL.
- The isotopy type of the cyclic polygons (only Alexander values, V ≤ 13); the general formula |deg T_V| = (V−3)/2
  (only V ≤ 41, no proof).
- The Farkas certificate was produced with floating-point linear programming and then made exact; the exact check is
  independent code, but I did not look for a shorter or human-readable final polynomial.
- `records/`, the authors' realisation scripts, `lab.py`, `order.py`, `sect.py`, `trig*.py`, `shunt.py`, `minhunt.py`,
  `ordclimb.py` were not audited (context only). The public repository was used for definitions and for K1, not re-reviewed.
- The published (T2-adj) was used as a control at V = 9, 10 only, in the two-view form.
- Pach–Pollack–Welzl and the superbridge literature were not read beyond abstracts and introductions.
