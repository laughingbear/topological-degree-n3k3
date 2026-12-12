# Referee report — batch 9 (P366–P371), 2026-12-11

Package checked: `batch9-review-2026-12-11-package.zip`, SHA-256 `e0a135b5…a7a44a` (matches the brief). I read README, CLAIMS, records 2, 3, 4 and 1 in that order. I checked every hand step line by line. For every OWN item I wrote my own exact code (`own9.py`: integer coordinates, two independent crossing tests, ι, face cycles, roles, D_Q, HiGHS LP/MILP). It imports nothing from the package, including reflib8. The authors' scripts were used only as oracles, and that code is kept in `oracle/` and `logs/oracle_*`. Everything is in `referee-batch9-2026-12-11.zip`; `sh run_all.sh` reruns it from any folder.

## Verdict at a glance

| claim | verdict | one-line reason |
|---|---|---|
| 1a Lemma S + corollary (P366) | **CONFIRMED** | Proof correct; arithmetic correct; Φ_P ≤ Z0 on 209/209 states, own numbers equal z0_all.json |
| 1b P366 data | evidence; spot-checked | Table entries recomputed from z0_all.json |
| 2a Lemma 1, Corollary M | **CONFIRMED** | Face, degree-2, path argument all correct; 4,800 face checks |
| 2b Lemma 2 (R2, C1, C2), Cor 2a | **CONFIRMED** | Each substitution and sign verified; 33,591 + 39,655 checks; each crossing hypothesis is needed |
| 2c Lemma 3 (X, Y) | **CONFIRMED** | Both cases verified; hypotheses needed |
| 2d Theorem (Conjecture C) | **CONFIRMED** | Certificate identity exact on 2,400/2,400; joint LP = 4 on all |
| 2e check368 | evidence; reproduced | random and negctl reruns identical to shipped logs |
| 3a (G), (A), (F), (B) | **CONFIRMED** (one nit) | (G) holds with a weaker hypothesis than stated |
| 3b Theorem W | **CONFIRMED** | Both branches; 2,400 + 2,128 stress configurations (200 in the "later" branch), exact identity, joint LP = 4 |
| 3c window edge dictionary | **CONFIRMED** | b3 is a tile pair; the six window pairs are exactly the pairs on a window face |
| 3d check370 | evidence; reproduced | random and neg reruns identical |
| 4a gluing lemma, t₁/t₄, window conventions | **CONFIRMED** | Table equals P368 L3 / P370 (F); 9,000 configurations, 84,968 relation-level checks |
| 4b same-kind propagation | **CONFIRMED** | A block's two X facets share D = χ(Δ_b), its two Y facets share χ(Δ_a), roles always opposite |
| 4c chirotope count / table / logic | **CONFIRMED** | 23,808 matches the literature by two counts; all 23,808 realised; 198 keys identical; logic sound |
| 4d unrestricted law false | **CONFIRMED** | One listed failure recomputed by hand from coordinates |
| 4e reduction and relay371 "guaranteed" | **CONFIRMED WITH FIXES** | Implementation equals the definition relation-by-relation; two wording fixes needed (§9) |
| 4f certificate tables | evidence; reproduced | 84 + 45 holdouts rerun; all certificates verified exactly |
| §5 P367, P369 | evidence only | Shipped summaries spot-checked against the data files |

**Mathematical errors found: none.** The list of errors and imprecisions (all minor) is in §10.

---

## 1. P368: the conflict lemma (record 2 §2; CLAIMS 2a–2d)

**Line-by-line check.**
- **E = [N]∖T is a face.** The shared 4-set Q is crossing, so [N]∖Q is a facet by the Gale dictionary, and E ⊂ [N]∖Q. P is simplicial, so every subset of a facet is a face. The record's one-line reason ("E lies in the shared facet") is right. It uses simpliciality, which is part of the setting. So (F1) applies.
- **Edge dictionary.** T∖S_ij for the four tile pairs gives t₂t₅, t₂t₃, t₀t₅, t₀t₃, as stated. These four are the only pairs with S_ij ⊂ T: blocks have b−1 ≥ a+3, so a 4-set {i−1, i, j−1, j} inside T must take {i−1, i} ⊂ Δ_a and {j−1, j} ⊂ Δ_b. My code also checks this on every block. The shared edges are t₀t₁ / t₁t₂ (X lower/upper) and t₃t₄ / t₄t₅ (Y lower/upper), with outer vertices t₀, t₂, t₃, t₅, matching Lemma G.
- **Lemma 1.**
  - (a) w lies on S and on exactly two H-edges, both in the same row (X) or column (Y). Degree 2 at w leaves room for at most one of them besides S. With three crossings, exactly one is present and the missing pair is the other.
  - (b) Three edges of the 4-cycle t₀t₃t₂t₅ form a path, and w is an end of it. Degree 2 at x and at y then forces S, H₁, H₂, H₃ to be consecutive on the cycle. The cycle has length ≥ 5, because w′ ∈ {t₁, t₄} differs from z. Correct.
- **Corollary M.** Correct in all four cases.
- **Lemma 2.** I redid each substitution:
  - Solving for g_i gives −(λ_{i−1}/λ_i)·det(g_{i−1}, g_{j−1}, g_j), hence R2.
  - Solving for g_{j−1} gives +(λ_{i−1}/λ_{j−1})·det(g_{i−1}, g_i, g_j), hence C1. The transposition is accounted for.
  - Solving for g_j gives −(λ_{i−1}/λ_j)·det(g_{i−1}, g_i, g_{j−1}), hence C2. (g_i, g_{j−1}, g_{i−1}) → (g_{i−1}, g_i, g_{j−1}) is a cyclic permutation.
  - All signs are right.
- **Corollary 2a.** The row rule needs only (i+1, j) to cross. The column rule needs both pairs to cross. In a three-crossing tile, all pairs used are crossing, so ι(H₁) = −ι(H₂) = ι(H₃).
- **Lemma 3.** Both substitutions check, including the cyclic reorderings. In the X case, ι(2s, j) = D holds whether or not (2s, j) crosses. In the Y case, C1 and C2 need the respective pair to cross.
- **Theorem.** ε_f = −c·ι(H₁) puts ι on the three H-facets, and the normalised shared coefficient is −ι(H₁). H₁ is (2s, j), (2s+1, j′), (i, 2t+1) or (i′, 2t+2) by Lemma 1, so Lemma 3 gives −D on the lower face and +D on the upper face, and S cancels. The six H-facets are distinct: the tiles are disjoint and S_ij determines (i, j). The Fact is applied to a consecutive (hence cyclically ordered) 4-subset of one face's cycle. Correct for all k.

**Own computation** (`item1_p368.py`, log `logs/item1_p368.log`). Setup:
- 2,400 random integer configurations: 1,200 X and 1,200 Y, k uniform in 4..8, random admissible (s, t).
- The 8 local labels are drawn by rejection sampling with coordinates ≤ 6 or ≤ 25; the rest of the path is random with coordinates ≤ 25. Every path is generic (exact check).

Results:
- **0 failures** in every step:

  | check | count |
  |---|---|
  | Lemma 1(a), 1(b), Corollary M | 4,800 face checks each |
  | R2, C1, C2 on every crossing pair of every path | 33,591 each |
  | row rule / column rule | 27,654 / 12,001 |
  | Lemma 3 | 2,400 + 2,400 + 1,200 + 1,200 + 1,200 (plus 376 on plain random paths) |
  | Theorem exact identity | 2,400 |

- The joint LP of the six H-facets over the two face cycles (independent of the certificate) is **4** on all 2,400.
- No sampled configuration had a full tile with a crossing shared set, as the remark in §3 predicts.

**Each hypothesis dropped in turn** (the conclusion then fails):

| dropped hypothesis | conclusion fails / tested |
|---|---|
| R2 / C1 / C2 on a non-crossing pair | 73,787 / 77,062 / 75,158 of ≈132,000 each |
| row rule with only (i, j) crossing | 12,339 / 18,859 |
| column rule with one pair crossing | 19,919 / 33,425 |
| Lemma 3 X, first statement, X not crossing | 1,067 / 1,882 |
| Lemma 3 X upper, (2s+1, j) not crossing | 137 / 183 |
| Lemma 3 Y, Y not crossing | 276 / 419 |
| Lemma 3 Y, pair not crossing | 306 / 462 |
| shared 4-set not crossing (both tiles 3) | joint LP = 6 on 120/120 (bound 4 fails) |
| "exactly three" → tiles (3, 2) | joint LP = crossing count = 5 on 300/300: no saving, and the six-facet statement has no analogue |

**Verdict 2a–2d: CONFIRMED, for all k, as stated.**

## 2. P370: the block–window lemma (record 3; CLAIMS 3a–3c)

- **Window edge dictionary (3c).** All six rows are correct. The six window pairs are exactly the pairs with S_ij ⊂ T (checked on 19,793 windows). b3 = (a+1, a+3) is a tile pair of C(s′, s′+1), not a singleton. The H-edge graph is the tile 4-cycle plus the pendants Su = t₀t₁ and Sl = t₄t₅. The shared edges are X: t₁t₂ on W(s+1) and Y: t₃t₄ on W(s). Correct.
- **(G).** Correct. **Nit:** the proof uses only that (i+1, i+3) crosses (R1 for (i, i+2) is the definition, C2 for (i+1, i+3)). So "both cross" can be weakened to "(i+1, i+3) crosses". I checked the stronger form on 19,618 instances with (i, i+2) not crossing. With only (i, i+2) crossing, it fails on 12,683 of 19,658.
- **(A).** The eight adjacent pairs are exactly as listed: t₀ gives three pairs, t₂ one, t₃ one, t₅ three. For every pair, my classifier picks the same rule as the record:
  - row: Su–b4, a4–b4, a3–b3;
  - column: b4–b3, a3–a4, a3–Sl;
  - gap-2 diagonal: Su–b3, b3–Sl.

  The hypotheses each rule needs are met because both pairs cross. 28,889 checks, 0 failures.
- **(F).** Correct.
  - X row a is P368 L3 with 2s+1 = a, and Su follows from R1 with no hypothesis.
  - Y column a+4 is P368 L3 Y, and Sl follows from C2, which needs Sl to cross. Without that it fails 4,974 times out of 8,445.
- **(B).** Correct. B(s, s+2) is the lower face of X(s, s+2) and the upper face of Y(s, s+1). n_B = −D (X) or +D (Y), the same D as in (F), so ι(e) = n_B at both endpoints of S (15,768 checks).
- **Theorem W proof.**
  - Step 2: e₁ is cycle-adjacent to S, so it touches an endpoint of S; (F) applies.
  - Step 3: (A).
  - Step 4: if e₃ is an H-facet, (A) gives ι(e₃) = ι(e₁). Otherwise the adjacent pair e_q, e_{q+1} (q ≥ 4 in effect, since q = 3 would make e₃ an H-facet) has opposite ι, so one of the two equals ι(e₁).
  - Step 5: C comes after e₂ and before the cycle returns to S, so (S, e₁, e₂, C) is cyclically ordered and the coefficients (c, −c, c, −c) are legitimate. ε_W = −c·ι(e₁) gives ι on e₁, e₂, C and −n_B on S.
  - Distinctness: the block tile and the window pairs are disjoint.
  - Correct for all k.

**Own computation** (`item2_p370.py`). 2,400 configurations meeting all hypotheses (1,200 X, 1,200 Y; k = 4..8; local coordinates ≤ 9 or ≤ 25). 0 failures in every check:

| check | count |
|---|---|
| (G) | 5,718 |
| (A) | 28,889 |
| (F) | 24,174 |
| (B) | 19,793 |
| Theorem W steps 2–5 | 2,400 each |
| exact identity | 2,400 |
| joint LP of the six H-facets over block cycle + window cycle = 4 | 2,400 |
| "later" branch in the main run | 8 |
| stress run (both singletons forced to cross): "later" branch | 200 (100 X, 100 Y) |
| stress run: further "e₃"-branch certificates | 1,928 |
| stress run: exact identity, joint LP = 4 | 2,128 |

**Observation (not an error).** Theorem W's hypothesis is sufficient, not necessary, for a local saving. Among 17,393 configurations with the block and shared-set hypotheses but not the window hypothesis, 380 still have (crossing count − joint LP) = 2. P370's "predicts δ = 2 exactly" is a statement about chain-level δ on its data set; I did not test that quantity.

**Verdict 3a–3c: CONFIRMED** (3a with the (G) nit).

## 3. P371 gluing lemma (record 4 §2; CLAIMS 4a, 4b)

- **Six-case table against P368 L3 and P370 (F).**

  | face and role | Q's edge | touching H-pairs | sign | source |
  |---|---|---|---|---|
  | block X lower | t₀t₁ | (a+1, b), (a+1, b+1) | D | P368 L3, first statement |
  | block X upper | t₁t₂ | (a, b), (a, b+1) | −D | P368 L3 X, second statement |
  | block Y lower | t₃t₄ | (a, b+1), (a+1, b+1) | D | P368 L3 Y |
  | block Y upper | t₄t₅ | (a, b), (a+1, b) | −D | P368 L3 Y |
  | window X upper | t₁t₂ | Su, a3, a4 | −D | P370 (F) |
  | window Y lower | t₃t₄ | Sl, a4, b4 | D | P370 (F) |

  For block X lower, the first statement of P368 L3 needs no crossing of the pair. In the window rows, Su needs no hypothesis; Sl, a3, a4, b4 need their pair to cross, which holds because h is a crossing H-pair.
  - The relation-level consequence holds: Q and h are neighbours in the cyclic 4-tuple, so their coefficients are opposite. This holds whether or not they are cycle-neighbours.
- **t₁ / t₄.** In a block no tile edge meets t₁ or t₄. In a window exactly Su meets t₁ and exactly Sl meets t₄. Correct.
- **Window conventions.** A window is never the lower face of an X facet, and never the upper face of a Y facet. The would-be X(s, s+1) = {2s, …, 2s+3} is the singleton facet S(s+1), and the would-be Y(s, s) is S(s). On random paths, windows occurred only as X upper (6,945) and Y lower (6,929).
- **Same-kind propagation.** A block's two X facets X(s, t) (lower, t₀t₁) and X(s−1, t) (upper, t₁t₂) both have D = χ(Δ_b). Its two Y facets both have D = χ(Δ_a). The roles are always opposite, so relation-neighbours get opposite coefficients and the law transfers. Checked on 3,306 + 3,295 blocks, roles on 6,208.

**Own computation** (`item3_gluing.py`; 1,500 random configurations for each of the six (face type, role) combinations, k = 4..8). 0 failures:

| check | count |
|---|---|
| Q's edge and touching set | 9,000 |
| gluing-table instances, every row and pair | 5,285 (≈ 360–400 each) |
| t₁/t₄ | 18,000 |
| relation-level gluing (anchored shared facet obeys the law) | 84,968 |
| same-kind transfer | 6,208 |
| mixed transfer with the product forced to the needed sign (own table) | 2,592 |

Where the own table forces the product to the *opposite* sign, the law fails in all 2,504 cases. So the table predicts the outcome in both directions, and in these relation contexts the product was always forced one way or the other.

**Verdict 4a, 4b: CONFIRMED.**

## 4. Chirotope enumeration (CLAIMS 4c), OWN

`item4_chiro.py`. Different code from the authors': every Grassmann–Plücker relation is checked in its redundant form, 720 per map (all x, all ordered 4-tuples).

- **Count: 23,808**, the same as the authors'.
- **Independent counts against the literature.**
  - Orbits under relabelling × reorientation (order 46,080): **4**, of sizes 768 + 3,840 + 7,680 + 11,520 = 23,808, with stabilisers 60, 12, 6, 4. The literature value is 4 uniform reorientation classes for r = 3, n = 6 (Finschi–Fukuda; tabulated in arXiv:2006.08922, Table 1).
  - Orbits under relabelling only: **41**, which is OEIS A172144 at n = 6.
- **Realisability.** I found an integer realisation of each of the 4 orbit representatives (listed in the log). Relabelling and negating vectors preserve realisability, so **all 23,808 are realisable**. The list is therefore exactly the set of generic real 6-configurations' chirotopes, and Goodman–Pollack is not needed even for "not forced". A saturation run of 2,000,000 random configurations hit all 23,808 and nothing outside the list.
- **Table.** 198 crossing patterns occur; D_X·D_Y is forced in 114 (57 forced +1, 57 forced −1). Compared key by key with `chirotable371.json`: identical key sets, 0 value mismatches. The authors' generator, rerun, reproduces the shipped file. Side check: every pattern's edge graph is one simple cycle, which is (F1) at the chirotope level.
- **Bit and label order.** Bit i is the i-th 4-subset of (t₀, …, t₅) in `itertools.combinations` order. Crossing is read from the Cramer signs (χ(bcd), −χ(acd), χ(abd), −χ(abc)). D_X = χ(t₃, t₄, t₅) and D_Y = χ(t₀, t₁, t₂). This agrees with the setting and with relay371's lookup (§5).
- **Logic.** "Realisable ⇒ in the list" holds because real determinants satisfy the Plücker identities, so their signs satisfy every 3-term GP relation, and genericity makes the chirotope uniform. Genericity is stated for the whole path (every 3×3 determinant of distinct g's is nonzero), so every face's 6-vector chirotope is uniform. Hence "forced over the list ⇒ forced for every generic real face". Sound.
- **Nothing beyond the face's 6 vectors matters.** All of the following are functions of the six vectors and the labels:
  - the crossing of the face's 4-subsets;
  - ι of the face's H-pairs (g_i, g_{j−1}, g_j all lie in T);
  - D_X and D_Y;
  - the cycle (its edges come from crossings inside T);
  - whether E is a face (some 4-subset of T crosses).

  The lower/upper roles are combinatorial. Cancellation across faces uses that D_Q is the same number in both faces, which holds because the shared triangle lies in both T's.
- **Controls.** Lemma 3 X-low holds on all 2,976 chirotopes with X-low crossing; the column rule holds on all 744. Both numbers equal the record's.

**Verdict 4c: CONFIRMED.**

## 5. relay371 `--guaranteed --mixed` (CLAIMS 4e, record 4 §3)

- **Code reading.**
  - (i) The relation must contain an H-facet; singletons count as H-facets.
  - (ii) `coef[Q] == ι` on every H-facet. Both signs of every relation are enumerated, so this is condition (ii).
  - (iii) A shared X/Y facet passes if one of these holds:
    - a 4-tuple neighbour is a crossing H-facet whose edge meets Q's edge (gluing);
    - a 4-tuple neighbour of the same kind and opposite role is itself gluing-anchored (same-kind);
    - a 4-tuple neighbour of the other kind is gluing-anchored and `CHT[pattern] == [need]`, with need = +1 for opposite roles and −1 for the same role (mixed).
  - The pattern uses `R.T_of(f)` (ascending t₀ … t₅) and `itertools.combinations(range(6), 4)`, the same bit and label order as `chirotable371.py`.
  - The needed sign is right. If Q₂ obeys the law, ε·coef(Q₂) = −r₂·D₂, where r = +1 on the lower face and −1 on the upper face. Then ε·coef(Q) = r₂·D₂, and the law for Q needs −r_Q·D_Q = r₂·D₂, that is, D_Q·D₂ = −r_Q·r₂.
- **Relation-by-relation comparison.** I made an oracle copy with three marked patches, `oracle/relay371_dump.py`, which writes the admitted relation set and the certificate. On every state tested, relay371's admitted set equals my own classifier's set exactly, in both modes:

  | state set | states |
  |---|---|
  | stored holdouts | 84 |
  | walk holdouts | 45 |
  | every 40th stored state | 100 |
  | every 34th walk state | 100 |
- **Wording gap in the definition.** Record 4 §3 does not say whether propagation may chain (Q anchored from Q₂, which is itself only propagation-anchored). The code allows one step only, from a gluing-anchored neighbour. Both readings are sound. On all 329 states, the transitive reading admits no extra relation. The definition should say "one step".
- **The "NO touching H-neighbour: law holds" lines** in guaranteed+mixed runs are **the mixed-propagated links, not a hole.** The tally code has no "mixed" category, so those links fall into the "NO touching" bin. On the 84 stored holdouts, the tally gives 57 + 26 = 83 such links. My classifier finds exactly 83 mixed-anchored links in the same certificates (166 over oracle + own). The law holds on every one. I recommend adding the category.
- **Reruns** (README commands): ms 84/84 at cost = LP = k² − 1; gs 27/84 at LP and 57 at k² + 1; hs 84/84. The walk holdouts (mw, gw, hw) give 45/45 each. These reproduce record 4 §§1, 3. The record's link totals also reproduce: 1,218 = 393 + 825, and the 90 non-anchored links = 12 + 78.
- **Exact verification of certificates** (`item5_relay.py`): all 84 stored-holdout oracle certificates, all 45 walk-holdout ones, and 200 broad-sample ones, each together with my own MILP's certificate on the same state. For each I checked:
  - every relation's face is a parity face and its four facets are cyclically ordered on my own cycle of that face;
  - the coefficients alternate and the weights are positive integers;
  - the identity ι·1_H = Σ w·σ·a + r holds facet by facet, with r computed exactly (10,270 facet identities on the stored holdouts alone);
  - the exact cost 2Σw + Σ|r| equals the reported cost and is ≤ k²;
  - every relation is guaranteed under my classifier;
  - the sign law holds at every shared-facet occurrence (1,657 on the stored holdouts).

  0 failures. The first 12 holdouts are itemised in `logs/item5_relay.log`.
- **Own MILP on broad samples** (every 40th stored + every 34th walk state, 200): guaranteed+mixed cost ≤ k² on 200/200.
  - **New observation:** the *unrestricted* integral optimum exceeds the parity LP by 1 on 7 of these 200 states, all at V = 17, where the LP value is an integer (for example LP 47, best integral certificate 48). So P′ is pointwise strictly stronger than "LP ≤ k²". Part of the authors' "= LP on 983/992 and 1,068/1,134" shortfall is likely integrality, not the guaranteed restriction.
  - **No state in the data reaches parity LP = k².** The maximum over all 7,368 stored and walk states is k² − 1. So neither P′ nor P‴ has yet been tested at a tight state.

**Verdict on the implementation: matches the definition** (with the one-step wording fix).

## 6. P366 Lemma S (CLAIMS 1a), OWN

- **Proof.**
  - The parity tiling partitions all pairs (my code checks this on every state).
  - A block tile contributes ≤ c_f because |η| ≤ 1.
  - If c_f = 4, the four H-facets are the whole block cycle in quadrilateral order and alternate in ι (L4), so the block's own relation bounds the sum by 2.
  - Restricting an admissible η to the window cycles is feasible for W_d: W_d keeps the singletons as common variables and leaves every other non-H facet free.
  - The sum splits into independent maxima.
  - Correct.
- **Arithmetic.** 2·#blocks + (3k − 2) = (k−1)(k−2) + 3k − 2 = k². Σcap − 2·#blocks = #B3 − #B1 − 2·#B0 = E, and W_d − (3k−2) = −D. So Z0 − k² = E − D.
- **Own recomputation** on 209 stored states (every 19th of z0_all.json; V = 11/13/15/17 → 85/55/48/21):
  - Φ_P ≤ Z0 on 209/209 (Z0 − Φ_P = 0 on 193, 1 on 2, 2 on 14);
  - Z0 − k² = E − D on all;
  - my Φ_P, W_d and Z0 equal the authors' par, Wd and Z0 on all 209;
  - block local LP = cap(c_f) on 1,380/1,380 blocks (this last one is evidence).
- The record 1 table is recomputed from z0_all.json: Z0 ≤ k² on 1600 / 1037 / 912 / 264, Z0 = parity LP on 1592 / 1024 / 863 / 199, E ≤ D on 3,813. All match the record.
- **Nit** (record 1 §1, last sentence). "Lemma S is the Lagrangian bound with all prices 0 … and nothing else" is slightly loose. Z0 uses cap(c_f), which is an *upper bound* on each block's local LP. The two coincide only empirically (the data claim of §2). The lemma itself is unaffected.

**Verdict 1a: CONFIRMED.**

## 7. The unrestricted law is false (CLAIMS 4d)

`item7_lawfail.py` recomputes the first listed failure, `V=13 face (1,6) rel [[1,2,6,7],[0,1,6,7],[0,1,5,7],[0,1,2,5]] Q=[0,1,2,5]`, on stored state 2059 of `bw369_stored.json`. The coordinates and every determinant are printed in `logs/item7_lawfail.log`.

1. **The face.** T(1,6) = B(1,3) has the 5-cycle with edges 05, 25, 26, 67, 07.
2. **The relation.** (S(2,7), S(1,7), {0,1,5,7}, Y(1,2)) is cyclically ordered on that cycle, with coefficients (+, −, +, −).
3. **The H-facets.** ι(2,7) = −sgn det(g₂, g₆, g₇) = −sgn(0.4884) = −1. ι(1,7) = −sgn(−0.3966) = +1. So ε = −1.
4. **The shared facet.** Q = Y(1,2) has owners W(1) = (1,4), which is the lower face (smaller b), and (1,6). So face (1,6) is the upper face. D_Q = sgn det(g₀, g₁, g₂) = sgn(−0.2364) = −1.
5. **The law fails.** The law requires ε·coef(Q) = +D_Q = −1. The actual value is (−1)(−1) = +1.
6. **Why the gluing lemma does not apply.** Q's edge is 67. Its relation-neighbour S(2,7) has edge 05, which does not touch 67; its other neighbour, {0,1,5,7}, is a private facet.

All signs are confirmed exactly. My own tally on every 40th stored state:
- anchored occurrences: 1,342, law holds on all;
- non-anchored occurrences: the law fails 394 times (356 with a non-touching H-neighbour, 38 with no H-neighbour).

These numbers equal the authors' lawall371 run on the same README command.

**Verdict 4d: CONFIRMED.**

## 8. Evidence spot-checks (1b, 2e, 3d, 4f, §5)

**Reproduced exactly:**

| script | run | result |
|---|---|---|
| check368 | `random 300 1 6`, `negctl 300 7 6` | identical to `out/random_300_seed1_R6_device.log`, `out/negctl_300_seed7_R6.log` |
| check370 | `--random 600 9 2`, `--neg` | identical to the shipped logs |
| chiro6_371.py | — | identical log |
| chirotable371.py | — | identical JSON |
| relay371 | hs, gs, ms, hw, gw, mw | the record's numbers |

**Recomputed from the shipped data files:**
- **P369 holdouts.** There are 45 + 84 = 129, all with conf = k² + 1 and parity LP = k² − 1.
- **Record 4 §3 summaries.** gm_stored is 992/992 ≤ k² with 983 at the LP value; gm_walks is 1,134/1,134 with 1,068 at the LP value; every certificate has weight 1.
- **P367 summary.** It is internally consistent with the records: E − D reaches +5 at V = 15, and joint LP is 4 or 6.

**Provenance gap.** The README command `lawall371.py … --every 40 --max 100` does **not** regenerate the shipped `lawall371_stored_sample.log`: it gives 100 states, while the log has 150 states and different counts. The record's numbers (1,612 + 256 holding, 362 + 6 failing) do match the two shipped logs, and the README run gives the same qualitative picture: 1,342 anchored occurrences, never failing. Please give the exact command behind the shipped logs.

**Evidence only (not proofs):**
- 1b (P366 §2 tables);
- 2e and 3d (self-checks, and P370's hypothesis-vs-δ table and its 9 exceptions);
- 4f (every certificate table: holdouts and broad samples);
- P367 and P369 in full;
- the block-local-LP = cap(c_f) claim;
- "the joint LP equals 4 (6 without a crossing shared set, never 5)".

## 9. The reduction P‴ ⇒ P′ ⇒ P (CLAIMS 4e, record 4 §4)

- **Correctness.**
  - **P‴ ⇒ P is correct**, directly by weak duality. A guaranteed packing is a dual certificate with nonnegative weights, and its cost 2Σy + Σ|r| bounds Σι·η for every admissible η.
  - **P‴ ⇒ P′ needs a definitional fix.** P′ (CLAIMS §0) asks for a *weight-1* certificate. Record 4 §3 defines guaranteed packings through a MILP with integer weights y ≥ 0; that all weights came out 1 is only an observation. Either define a guaranteed packing with weights in {0, 1}, or let P′ allow integer weights. Neither change affects P‴ ⇒ P.
- **Is P‴ plausible?** It is supported on about 2,500 states: the 129 holdouts, 992 + 1,134 broad samples, and my 200. Two cautions:
  1. No tested state is tight (max LP = k² − 1).
  2. Integral certificates can exceed the LP by 1 (7/200 here, even with no restriction).

  At a tight state, P′ and P‴ would therefore have no slack, so P‴ could fail where P holds. Before building on P‴, the authors should search adversarially for states with LP = k² (or with an integrality gap at LP = k² − 1) and test P′ and P‴ there.
- **Obstruction of the suggested kind? None.** A configuration with no guaranteed relation through some over-full block cannot exist. Proof:
  - In a 3-crossing block the three crossing H-edges are consecutive (H₁, H₂, H₃) by degree 2. This is P368 Lemma 1's argument without the shared-facet hypothesis.
  - H₁ ∪ H₃ covers all four outer vertices t₀, t₂, t₃, t₅.
  - Every shared edge contains an outer vertex, so for every non-H facet F on the cycle, F touches H₁ or H₃, which are F's neighbours in the 4-tuple (H₁, H₂, H₃, F).
  - The orientation gives ι on the H's by alternation.

  So **(H₁, H₂, H₃, F) is guaranteed for every non-H facet F** (`item9_obstruction.py`: 14,077 relations on 6,666 blocks; law holds on all 4,473 shared F). The real limits lie elsewhere:
  - (a) 2,623 of these 6,666 blocks (39%) have *no* shared facet on their cycle. Their excess cannot be exported by any relation, guaranteed or not, so a proof must find the compensating deficit elsewhere.
  - (b) The partner face needs a guaranteed relation through F with an anchor of its own; the mixed rule was what closed the 57 stored holdouts.
  - (c) Integrality.
- **Are one-face facts plus counting enough?** The local rules settle the *signs*. Every guaranteed relation's coefficients, and hence cancellation across faces, are determined by 6-vector data, and the gluing/mixed rules make cancellation automatic. P‴ is therefore a covering problem whose input is per-face data on the tile grid. But the *existence* of a cheap covering depends on which joint assignments of per-face data occur, and neighbouring faces share 3–5 labels. P366's own findings point the same way:
  - the compensation comes from the window row as one global pool;
  - no row- or column-local discharging works at V ≥ 15.

  Both indicate that a proof needs multi-face constraints: at least consistency on overlaps, and probably global sign-change structure. "One-face facts plus counting" will not suffice unless the counting itself carries such a global constraint. **A sharp test:** run P (or P‴) on *abstract* uniform rank-3 chirotopes on N labels, which can be generated by mutation walks for N = 10–14. If the bound fails for some non-realisable chirotope, any proof must use realisability beyond the oriented-matroid axioms.

**Verdict 4e: CONFIRMED WITH FIXES.** The fixes are the weight-1 wording and the one-step propagation wording. The implementation matches the definition.

## 10. Errors and imprecisions (with locations)

None of these invalidates a proof.

1. **Record 3 §2 (G)** (also CLAIMS 3a). The hypothesis "(i, i+2) crosses" is unnecessary; only (i+1, i+3) crossing is used. *Nit; the statement can be strengthened.*
2. **Record 4 §3 (iii)** (CLAIMS 4e). "Anchored … by same-kind propagation, or by mixed propagation" does not say that the source must be gluing-anchored (one step). The code does exactly one step. *Wording fix.*
3. **Record 4 §4 / CLAIMS 4e.** "P‴ ⇒ P′" needs guaranteed packings to have 0/1 weights, or P′ to allow integer weights. P‴ ⇒ P holds regardless. *Definitional fix.*
4. **`relay371.py`, law tally.** Mixed-propagated links are reported as "NO touching H-neighbour". This is misleading but not a hole. *Add a "mixed" category.*
5. **README** (lawall command). It does not reproduce the shipped `lawall371_stored_sample.log` / `lawall371_more.log`. *Provenance: give the exact commands.*
6. **Record 1 §1, last sentence.** Z0 uses cap(c_f), which only bounds the block local LP from above. "Is the zero-price Lagrangian value" is true only on the data. *Nit.*
7. **Not an error, but a risk for the next step.** The integrality gap exists (unrestricted integral optimum = LP + 1 on 7/200 sampled states), and no tested state is tight. The evidence for P′ and P‴ has never been checked with zero slack.

## What is now PROVED, and what the authors can build on

Hand proofs, checked here line by line and by independent exact computation, all from the setting of CLAIMS §0: the Gale dictionary with simpliciality and (F1), the 4-term Fact, L4, the parity tiling and Lemma G.

- **Lemma S** and its corollary: Φ_P − k² ≤ E − D on every generic path.
- **P368 in full, for all k:** Lemma 1, Corollary M, Lemma 2 (R2, C1, C2), Corollary 2a, Lemma 3 (X and Y), and Conjecture C (two adjacent three-crossing blocks with a crossing shared 4-set contribute ≤ 4).
- **P370, for all k:** the window edge dictionary; (G) (in the stronger form); (A); (F); (B); Theorem W, in both branches.
- **P371:** the gluing lemma (six-case table), the t₁/t₄ and window-role facts, and same-kind propagation.
- **Finite certification:** the mixed-propagation table (114 forced patterns). It is exhaustive over all uniform rank-3 chirotopes on 6 labels, and all of them are realisable (verified here). The inference to every generic real face is valid and needs no stretchability theorem.
- **The reduction P‴ ⇒ P** (weak duality).
- **Negative result:** the unrestricted sign law is false.

**Safe to build on:** all of the above, with the two wording fixes in §9.

**Not proved:**
- P‴, P′, Conjecture P and R1* for V ≥ 11;
- any chain-level (window-row) version of Theorem W;
- every certificate table.

Before investing in a proof of P‴, the authors should test it adversarially at tight states and check the integrality gap there.

## Reproduction

Unpack `referee-batch9-2026-12-11.zip` anywhere and run `sh run_all.sh` (python3, numpy, scipy ≥ 1.9; about 25 minutes on 2 cores). Seeds are fixed. Each log's FAIL lines are summed at the end and must be 0. `PKG=<package root> sh run_all.sh` also reruns some of the authors' scripts as oracles. `README.txt` in the zip lists every file.

## Suggested next steps for the authors

1. Make the two wording fixes in §9: weight-1 in the definition of a guaranteed packing, and one-step propagation in (iii). Add the "mixed" category to relay371's tally, and record the exact lawall commands.
2. Before building on P‴, run an adversarial search aimed at tight states (parity LP = k²). If none can be found, aim at states with an integrality gap at LP = k² − 1. Test P′ and P‴ there; this is where the current evidence has no slack.
3. Run the abstract-chirotope test of §9 (P or P‴ on non-realisable uniform rank-3 chirotopes, N = 10–14). It tells you whether a proof of P‴ can stay purely oriented-matroid or must use realisability.
4. Only then attempt the global packing argument. The local layer it would sit on (P368, P370, the gluing lemma, the propagation rules and the chirotope table) is now checked and safe to use.
