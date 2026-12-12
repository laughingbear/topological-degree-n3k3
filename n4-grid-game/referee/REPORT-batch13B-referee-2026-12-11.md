# Referee report, batch 13 (P387, P388, P389), 2026-12-11

Package checked: `batch13-review-2026-12-11-pkg.zip`, SHA256 `4fc83d999febd7b182d67e08eba6e80bdc5602cb3fae4ba5b139383f421c3ca8`. All MANIFEST hashes verify.
Own code and logs: `referee-batch13-2026-12-11.zip` (see section 9). Everything marked OWN uses my library `ownlib.py`. It imports no project code: it has its own sign-vector and crossing code, its own block types, ports, isolation, runs and e_R (the last from the reviewed batch-10 tables, read as data), and its own max-flow (Dinic). The authors' scripts were used only as oracles, and only where this report says so.

## 0. Bottom line

1. **The matching lemma the authors plan to prove is false, and so is P388's main claim beyond the census.** Two real configurations show it, one with short coordinates and exact rational signs:
   - At N = 16 (k = 7, inside the census range), five isolated B3 fill the last grid column. Within radius 2 they reach a single window run of capacity 2 and nothing else. With radius 2 and the 2 free units, one unit stays unpaid. P389's "all R + all B1" rule needs 3 free units, and the CLAIMS lemma leaves 3 unmatched. (L_iso) holds there with slack 14.
   - At k = 10 and k = 11, **radius 3** fails as well; radius 4 is needed.

   So no fixed-radius version can hold. All failures were confirmed with the authors' own `ncg388.analyse` and `offs389.paid` on exact signs (section 3).
2. **The census numbers themselves reproduce exactly.** This covers the 2c table, the 2d counts, f_min, both greedy sets, the 9-class set (31/32), "all R + all B1" (32/32), random #30 and the d-distribution. Both my own code and a rerun of every shipped command line give them. The claims fail as *statements about all paths*, not as computations.
3. **Two definitional facts the records miss, and they shape everything:**
   - Every one of the 32,923 census isolated B3 lies in **row s = 1 or column t = k**. 32,787 of them carry an *unshared boundary port*, so they are not "hexagram pairs".
   - Blocks with c = 4 exist (12,722 in the census). CLAIMS §0 says c ≤ 3.

   The "diagonal below-left" reading of P389 (3f) is just the boundary geometry.
4. **P387: confirmed, and in fact much stronger than claimed.** Real states with *identical* lower/diagonal feature vectors have different b, so b is not even a *nonlinear* function of those counts. The test is near-vacuous for the same reason: on most real states the lower-region patterns are all zero. P387 also did not test the identity-type argument that matters, writing the slack as a *nonnegative* combination of single-pair counts with upper pairs allowed. I ran that LP; it is infeasible on the real data (floating-point LP, so evidence only). "Drop identity-type arguments" is therefore not established by P387.
5. **P388 2b: confirmed, but partly vacuous.** The Euler identity is the definition of the cycle rank. The forest property holds on all 302 tight states, but also on 3,069 non-tight ones.

## 1. Item 1 (OWN): the grid payment

### 1.1 Definitions as I implemented them (`ownlib.py` docstring) and the agreement with face385
- **Crossing.** I read crossing straight from the sign vector: a<b<c<d crosses iff v[bcd] = −v[acd] = v[abd] = −v[abc].
- **Block (s,t).** c counts the crossing sets among S_{2s−1,2t}, S_{2s−1,2t+1}, S_{2s,2t}, S_{2s,2t+1}.
- **Ports.**
  - Xlo = {2s,2t−1,2t,2t+1} and Xup = {2s−2,2t−1,2t,2t+1}.
  - Ylo = {2s−2,2s−1,2s,2t+1} and Yup = {2s−2,2s−1,2s,2t−1}.
  - A port is present iff its set crosses. It is shared iff present and the neighbouring face exists. Xlo and Yup are always shared; Xup is unshared at s = 1 and Ylo is unshared at t = k.
  - Isolated B3 means c = 3 and no shared port.
- **Runs.** The cut at s comes from "Su on W(s−1) and Sl on W(s)". Both name the same 4-set {2s−2,2s−1,2s,2s+1}, so **the cut is at s iff that set does not cross** (asym = 0 always, as face385 also finds).
- **e_R.** e_R = (minimum over the internal singleton bits of Σ_{s∈R} [W(s) table cost, unpriced] + σ_l + σ_u) − |R|. This is my reading of face385's docstring and code; I found nothing in it that disagrees with CLAIMS.
- **Agreement** (`x1_crosscheck.log`; all 14,696 census + 16 kill + 2,000 random states): 0 mismatches in c, ports present, ports shared, isolation, runs, e_R and U0 against face385, and 0 against the census `U0` field. Lemma 1 (U0 = n₃ − n₁ − 2n₀ + Σe_R − 1) holds on every state.
- **Why Lemma 1 holds.** It is equivalent to "unpriced block cost = c − 2". That is true in the table for c ≤ 3, while c = 4 costs 0. The identity survives because a B4 counts like a B2.
- **Boundary facts:**

| isolated B3 position | census | kill | random |
|---|---|---|---|
| row s = 1, t < k | 15,539 | 48 | 13 |
| column t = k, s > 1 | 15,390 | 0 | 11 |
| corner (1, k) | 1,994 | 0 | 6 |
| interior (s ≥ 2, t ≤ k−1) | **0** | 0 | 3 |
| of these, with no port at all ("hexagram") | 136 | 0 | – |

### 1.2 Recomputed numbers (`x1_payment.log`)

| claim | authors | own | verdict |
|---|---|---|---|
| (L_iso) ⇔ unpaid_∞ = 0 | claimed | true on 16,712/16,712, and unpaid_∞(no free) = max(0, b + Σe_R) on all | correct but **trivial**: with all edges present, max-flow = min(total demand, total supply) |
| 2c census D = 0/1/2/3+ | 9,612 / 11,291 / 14,696 / 14,696 | same | ✓ |
| 2c U0 > 0 | 323 / 827 / 2,362 / 2,362 | same | ✓ |
| 2c tight | 0 / 302 / 302 / 302 | same | ✓ |
| 2c kill | 0 / 16 / 16 / 16 | same | ✓ |
| 2d real restriction by k | 0/618/1,511/4,654 of 1,559/1,402/3,701/4,661 | same, all paid | ✓ |
| 2d radius-2 cost, no free units | 0/0/2/3 | same | ✓ |
| f_min | 10,707 / 330 / 302 | same (with run demands); 10,707 / 326 / 302 without | ✓ |
| 3a demands | "32,975 isolated B3 on 11,323 census + 16 kill" | 32,971 isolated B3 + 4 run-demand units; 11,319 census states have an isolated B3, and 4 more have only a run demand | **error** (small) |
| 3a shares | "R classes each 15–35 %" | 9 R classes in 15.2–35.4 %; R(+2,−2), which is in S*, serves 0.12 % | **imprecise** |
| 3b greedy, 2 free | R(0,−2), R(+2,0), R(+1,0); 4,251 use both | same (own greedy) | ✓ |
| 3c fair greedy | the 9 classes; 11,339/11,339; random 31/32 | same set, same counts (own greedy, with and without run demands) | ✓ |
| 3d d-distribution | 11,147 / 11,697 / 10,033 / 44 / 2; kill 16 ×3 | same | ✓ |
| 3e random #30 | k = 7, one isolated B3, no run within 2; B0 classes and B1(+1,0), B1(+2,−1) | same. It is random draw 1,952, the 31st random state with a demand; the B3 sits at (1,7) | ✓ |
| 3e "all R + all B1" at f_min | census, kill, random all | 11,339/11,339 and 32/32 | ✓ on the data (but see section 3) |

**Remarks on 1.2:**
- **The D = 0 column carries no information.** No sink ever sits at a B3's own position, so "paid at D = 0" just means "at most 2 demand units".
- **"Real restriction" is a weak measure.** It only says that *some* demand–sink pair lies farther than 2 apart. The meaningful measure is the cost of the limit, which is 5 census states. In census grids (k ≤ 7) a radius-2 box covers most of the block triangle, so the census cannot test locality. Section 3 shows this directly.

### 1.3 Run demands (CLAIMS 3, "P389 omits run demands")
- **CLAIMS is wrong about the code.** `offs389.typed` *does* include runs with e_R > 0 as demands (e_R unit copies at the run's first window), exactly as prereg P389 says. CLAIMS §3 and its "please check" note contradict the code.
- **Which P389 numbers change if the run demands are removed** (own, `x1_payment.log` "without"):
  - f_min = 1 drops from 330 to 326;
  - states with a demand drop from 11,339 to 11,335;
  - demand units drop from 32,975 to 32,971.

  Nothing else changes: same greedy sets, same 31/32, same 32/32.
- **The four census runs with e_R = +1** sit in four states (k = 7: n₂ = 15; k = 6: n₂ = 10, three states). Each has n₃^iso = 0, n₀ = n₁ = 0 and slack 1. The run demand is unpaid at every radius and costs 1 free unit. Placing it at any window of the run instead of the first changes nothing.
- **This matters for the lemma** (section 8): it ignores these demands, and then it no longer implies (L_iso).

## 2. Item 1, what is proved vs evidence
- **Proved (trivially):** unpaid_∞ = max(0, b + Σe_R − 2), so "unpaid_∞ = 0 ⇔ (L_iso)".
- **Proved (exact computation on finite data):** every census and kill number in 1.2.
- **Not proved, and false in general:** "every isolated B3 is paid within radius 2 (+2 free)" (section 3).

## 3. Item 2 (OWN): breaking the radius-2 matching lemma

**Method** (`x2_search.py`):
- simulated annealing on real coordinates, N = 12–24, with moves as in walk378 (perturb, negate, swap);
- the objective maximises unpaid_2 with no free units (u2), together with the CLAIMS-lemma count (B3 → R/B1 only, radius 2; ul);
- every state with u2 ≥ 3 or ul ≥ 3 was re-signed exactly with rational arithmetic and stored;
- every reported case was then **re-verified with the authors' code** (`x2_verify.py`: `rlib10.Chi.from_coords` exact signs → `ncg388.analyse` → `pay`, and `offs389.typed`/`paid`).

**Results:**

| k (N) | search | largest u2 / ul found | authors' unpaid_2 with 2 free | radius needed | (L_iso) slack |
|---|---|---|---|---|---|
| 7 (16) | 600 s | 3 / 3 | **1** | 3 | 13–14 |
| 8 (18) | 600 s | 3 / 5 | **1** | 3 | 13 |
| 9 (20) | 60 s | 5 / 6 | **3** | 3 | 27–35 |
| 10 (22), radius-3 objective | 900 s | u3 = 4 | unpaid_3 = **2** | 4 | 13 |
| 11 (24), radius-3 objective | 900 s | u3 = 5 | unpaid_3 = **3** | 4 | 21 |
| 5–6 (12, 14) | 600 s (1.86 M steps) | u2 ≤ 1 (k = 5), ≤ 2 (k = 6) | 0: no failure found | – | – |

Note (k = 5–6 row): no failure was found there, consistent with the census (k ≤ 6 all paid). k = 7 is the smallest size at which I found one.

### 3.1 A clean counterexample at k = 7 (`counterexamples/x2_clean_k7.json`, `logs/x2_clean_k7.log`)

N = 16. The coordinates below are exact decimals; all 560 signs were computed exactly.
```
g0 =(-0.030, 0.081, 0.253)  g1 =( 0.197,-0.163,-0.543)  g2 =( 0.188, 0.323, 0.211)  g3 =( 0.016,-0.096,-0.213)
g4 =( 0.083, 0.215, 0.444)  g5 =( 0.844, 0.144,-1.000)  g6 =( 0.325, 0.180, 0.526)  g7 =( 0.405, 0.071,-0.160)
g8 =(-0.031, 0.248, 0.029)  g9 =( 0.250, 0.026,-0.196)  g10=(-0.070,-0.071, 0.158)  g11=(-0.492,-0.141,-0.345)
g12=( 0.511,-0.279, 0.454)  g13=( 0.002, 0.105,-0.113)  g14=(-0.015,-0.357, 0.385)  g15=(-0.150,-0.104,-0.056)
```
- **Blocks:**
  - (1,3), (1,4), (2,4) are B0;
  - (1,5), (1,6), (2,5), (2,6), (3,5), (3,6), (4,6) are B2;
  - **(1,7), (2,7), (3,7), (4,7), (5,7) are isolated B3**, each with only an unshared Ylo port.
- **Runs:** {1}, {2}, {3} with e_R = −3 each, and {4,5,6} with e_R = −2.
- **Totals:** n₃^iso = 5, n₀ = 3, Σe_R = −11, U0 = −13, slack of (L_iso) = 14.
- **Within radius 2:**
  - (1,7) has no sink at all; its nearest sinks lie at distance 3;
  - (2,7) … (5,7) reach only the run {4,5,6}, whose capacity is 2.
- **Unpaid with 2 free units at D = 1, 2, 3, ∞:** 1, 1, 0, 0. The authors' `ncg388` gives `{'0':3,'1':1,'2':1,'3':0,'4':0,'99':0}`.
- **P389:** `offs389.paid` needs 3 free units with all 75 classes and 3 with "all R + all B1". **The CLAIMS lemma leaves 3 unmatched.**

### 3.2 Consequences
- **No fixed radius works.** In the stored cases, the radius needed is 3 at k = 7–9 and 4 at k = 10–11. The failing B3 always fill the far end of row 1 or column k, the corner region the diagonal windows cannot reach once d = t − s > 5.
- **The census missed this at k = 7.** It has only 2 isolated B3 with d = 6 and none of the "full last column" type with a short nearby run. So the census is not representative of the worst cases for locality.
- **These counterexamples are far from tight** (slack 13–35). They refute the *lemma*, not (L_iso). In none of my searches did (L_iso) fail.

### 3.3 Candidate replacements, also attacked (`x6_cross.py`, `x7_search_rule.py`)

| rule | all data (census, kill, random) | my counterexamples | adversarial search |
|---|---|---|---|
| projR: each isolated B3 at (s,t) paid only by the run containing W(s) (same row) or W(t−1) (same column); no B1/B0 | pays everything (+2 free) | pays | **broken in 90 s** (k = 6, needs 4 free units) |
| cross: sinks of any type in the same grid row or column, any distance (+2 free) | pays everything, fairly | pays all 629 distinct stored search states (k = 7–11), fairly; radius 2 fails on 442 of them (`x6b_cross_on_fails.log`) | survived 1.15 M steps at k = 7–10 (600 s): never worse than unbounded |
| cross + radius 2 | same | same | survived 2.18 M steps at k = 6–8 (900 s): never worse than unbounded |

## 4. Item 3 (OWN): P387's rewriting test

### 4.1 (a) Soundness of the method
- **The residual criterion is sound under two conditions.** Suppose G_B = BᵀB is invertible mod p and y = Bx* over Q. Then Bᵀy = G_B x*, so x* has denominators prime to p and reduces to x_p = G_B⁻¹Bᵀy mod p. Hence yᵀy − yᵀBx_p ≡ yᵀ(y − Bx*) = 0, and a nonzero residual proves y ∉ span_Q(B). The conditions:
  1. G_B invertible mod p. The code checks this (`assert piv[:r] == range(r)`).
  2. **B is a basis of span_Q of the non-upper columns.** The code does **not** check this. B is taken from the pivots of the mod-p RREF of A_nᵀA_n, and rank_p(A_nᵀA_n) ≤ rank_Q(A_n) can be strict, since a Gram form can be degenerate mod p. If B misses a direction, "y ∉ span(B)" does not imply "y ∉ span(A_n)". The nullity check in step (1) certifies rank_Q of the *full* A, not of A_n.
- **Integer overflow is not an issue.** Products stay below 2⁶², and the residual is computed with Python integers.
- **The GF(2) part is correct:** an XOR basis of the non-upper columns as row bitmasks, testing whether y mod 2 lies in their span.
- **Verdict on the method:** sound in practice, with a gap that is closed by the certificates below.

### 4.2 (b) Own recomputation (`x3_p387.py`)
- **Features** were extracted with my own code: the 15-bit pattern [T − e crosses] by region, kind and boundary flags; crossing bits on the diagonal; with `--rich`, the 4-sign patterns and transition totals from my own cone test.
- **Certificates** are vectors z with zᵀA_nonU = 0 and zᵀy ≠ 0, verified in exact integer arithmetic. This needs no basis selection and no Gram matrix.
- **Real-only version** (6,625 + 2,000 rows; 1,752 features, matching the authors' count):
  - for all six targets (b, U0, n₃^iso, Σc, Σ(c−2), b + Σe_R) there is a **2-row certificate**: two real states with identical non-upper feature vectors and different target values, with an odd difference, so the result holds over Q and GF(2);
  - examples: census rows 3,568/3,569 (k = 7), and Gaussian random draws #125 and #169 (k = 7, b = −29 vs −30).
- **realA + rich version** (11,625 rows; 1,823 features, matching the authors' count): all six targets are not in the span, over Q and GF(2). The certificates use 2–72 rows, all verified. Identical-feature pairs with different b still exist (410 pairs).
- **Real (6,625) + rich** (the authors' 'real only, rich' version; 1,798 features, matching): all six targets are not in the span, over Q and GF(2), with verified certificates on 2–27 rows (`logs/x3_p387_real_rich.log`).
- **So b is not a function at all of the non-game single-pair counts**, linear or not. That is stronger than P387 claims, and it also shows how little those features carry: on Gaussian real states almost every lower-region pattern is all-zero (in the first 300 random states the all-zero lower pattern occurs 1,618 times, while no other lower pattern occurs more than 50 times).

### 4.3 (c) CLAIMS 1d, full real index (`realidx387.py --with-realA`, the authors' `null387b.py`)
- **Real:** 11,625 rows, 1,777 features, nullity **58** (was 60). All six targets give "NO / NOT rewritable".
- **Real + rich:** 1,823 features, nullity **64** (was 66). Same six "NO" results.
- **Nothing changes in 1c.**

### 4.4 What P387 does not show (an important limit)
- **The test forbids every upper feature**, but b *is* a weighted sum of upper-block counts. An identity-type proof would instead write the slack 2 − b − Σe_R as a **nonnegative** combination of local counts (upper included), modulo valid relations, i.e. a discharging certificate.
- **I ran that LP** (`x3b_cone.py`, realA rows):
  - slack = Σ w_f·count_f + α + βk with w ≥ 0 is **infeasible**; the least total |residual| is 4, on 3 rows;
  - the signed version (any weights) is also infeasible, because e_R is a run quantity and not a single-pair one.

  This is a floating-point LP (HiGHS), so it is evidence, not proof. The near-fit uses 1,048 positive weights and is overfitting, not a lead.
- **The conclusion "drop identity-type arguments" is not supported by P387.** At most it supports "no single-pair-count identity, signed or nonnegative, on these data". Identities over multi-pair or run features remain untested.

## 5. Item 4 (OWN): the non-crossing graph (`x4_ncg.py`)
- **Agreement:** block crossing counts from the graph match my own c (0 mismatches).
- **Euler identity: holds, but it is a tautology.** With E_B = 4B − Σc and μ = E − V + comps, the right-hand side equals Σc − 2B by definition. It should not be reported as a property of the data.
- **The full graph is connected** on 14,696/14,696 census and 16/16 kill states ✓. The game graph is connected on only 1,560 and the blocks graph on 846.
- **Forest property:** μ_B = 0 on all 302 slack-0 states ✓. But μ_B = 0 on 3,371 census states, so it is necessary-looking, not characteristic.
- **Mixed groups:** full 47/79, game 111/167, blocks 115/154 ✓.
- **c − μ ranges** match: full −51..−23 (k = 4) to −171..−77 (k = 7); blocks +2..+7 (k = 4) to −30..+7 (k = 7), with +10 at k = 6.

## 6. Item 5: spot checks (evidence)
- **Every shipped command line reproduces its shipped log exactly**, apart from timings, on an independent machine. That is 13 logs: pat387, pat387r, 4 × null387b, liso388, ncg388, sum388, dist388, offs389, offs389b and fail389. `realidx387.py` rebuilds the shipped index byte for byte.
- **P387 nullities** 110 / 58 / 60 / 66 reproduce (rerun logs).
- **"43 of 110"** reproduces, but it overstates. Only 102 random rows are "evaluable" (all their patterns seen in the census; k = 5: 63, 6: 25, 7: 14). Of the 43 relations that "hold", **34 have no nonzero term on any evaluable row**, so they hold vacuously. Only 9 relations are actually exercised and hold. Prereg addendum 1 says "0/110 could be evaluated fairly", which is also inexact: 102 rows can be evaluated.
- **(L_iso) on the random states** holds on 2,000/2,000 with minimum slack 11 (two states at 11) ✓.
- **Kill deduplication:** 17 entries and 16 distinct vectors (one vector twice). Every driver (pat387, ncg388, dist388, offs389, offs389b, fail389) deduplicates by `tuple(vec)` in file order, so it is the same set everywhere ✓. The kill states are abstract (`g` = null), not real.
- **Random generator:** my regeneration, `offs389.randoms()` and the inline loop in `pat387.py` give identical sign vectors on all 2,000 states (N = 12/14/16: 704/654/642). Float signs equal exact rational signs on all 2,000 ✓.
- **Not checkable from the package:** that the census sets stored, bwwalks, tight and walks really come from coordinates. No coordinates are shipped. Also, the census set name `tight` (607 states) is not the same as "tight = slack 0" (302 states), which is easy to confuse.

## 7. Item 6: process (prereg11-P387-P389.txt)

**P387**
- **Labelling:** addenda 1–3 are labelled post-hoc and written before the runs they describe ✓. The `null387.py` cancellation is disclosed ✓.
- **Deviation not acknowledged:** prereg step (3) says "if not [rewritable], report the least number of upper features that must stay (greedy) and which". The RESULT says "(3) not applicable". It was applicable, and it was not done.
- **Misattributed predictions:** the record says the prereg gave "the first three" targets (b, n₃^iso, Σc) 40/20/10 %. The prereg gave Σc 40 %, b 20 % and n₃^iso 10 %.
- **"Predictions MET in the 'no' direction"** is loose: the predictions were probabilities of "yes".

**P388**
- **Predictions:** (0), (1) and (2) are honestly scored ✓, including the failed c − μ and slack-function predictions.
- **Post-hoc addendum** (17:28): labelled before dist388 ran ✓.
- **Failed prediction not reported:** the addendum predicted "D = 2 a real restriction on **most** k = 6, 7 states". At k = 6 it is 1,511 of 3,701 (41 %), so that part failed. The RESULT reports only k = 7.

**P389**
- **Predictions:** honestly scored, including the two FAILED ones ✓. The prereg'd "same-row or same-column B1 class" prediction failed under the prereg'd run (2). It is scored MET only under the post-hoc fair run (2'). Both are stated ✓.
- **Process caveat:** rule (c), "all R + all B1", was chosen *after* looking at the failing held-out random state. Its "random 32/32" is therefore no longer a held-out test, but the record presents it alongside the census as if it were.
- **CLAIMS vs prereg/code on run demands:** CLAIMS §3 says run demands are not in P389's model; the prereg and the code include them (section 1.3).

**Packaging**
- The `census_real_idx` driver was written after the fact and disclosed ✓.
- The README's "~25 min" is about right: on 2 cores, 13 min in total.

## 8. Item 7: verdicts

| claim | verdict | reason |
|---|---|---|
| 1a features agree with face385 | CONFIRMED | own features; my b, n₃^iso agree with face385 |
| 1b nullities 110/58/60/66 | CONFIRMED (evidence) | reproduced; realA gives 58/64 |
| 1c no rewriting (Q, GF(2)), four versions | **CONFIRMED WITH FIXES** | true, and stronger (not even a function); the method has an unchecked basis condition (4.1), closed by my exact certificates |
| 1d realA conservative | CONFIRMED | nullities 58 and 64; nothing else changes |
| P387 conclusion "a proof cannot be a counting identity …; drop identity-type arguments" | **REFUTED as stated / overstated** | only identities *without upper features* were tested; the nonnegative-discharging LP is the relevant test (4.4) |
| 2a (L_iso) on random | CONFIRMED (weak evidence) | min slack 11 |
| 2b counts agree, Euler, connected, forest, mixed groups | CONFIRMED WITH FIXES | Euler is a tautology; the forest property is not specific to tight states |
| 2c table and "(L_iso) ⇔ unpaid_∞ = 0" | CONFIRMED (computation); the equivalence is trivial | – |
| 2c/2d "every isolated B3 can be paid within radius 2", as a statement about paths | **REFUTED** | real counterexamples at k = 7, 8, 9; radius 3 fails at k = 10, 11 |
| 2d strength by k and the 0/0/2/3 costs | CONFIRMED (computation) | – |
| 3a frequencies | CONFIRMED WITH FIXES | 32,971 B3 + 4 run units; R(+2,−2) is at 0.1 % |
| 3b, 3c, 3d, 3e (data) | CONFIRMED (computation) | own greedy reproduces both sets |
| 3e "all R + all B1 pays every tested state" as a rule | **REFUTED beyond the data** | section 3.1: needs 3 free units at k = 7 |
| 3f reading | CONFIRMED WITH FIXES | the shape comes from all isolated B3 lying in row 1 or column k |
| CLAIMS §0 "c ∈ {0..3}" | ERROR | B4 exists (cost 0) |
| CLAIMS §3 "run demands not part of P389's model" | ERROR | the code includes them; it changes only 330 → 326 and 11,339 → 11,335 |

### Errors, with locations
1. CLAIMS §0: "c ∈ {0,..,3}", "types B0..B3". B4 occurs (12,722 census blocks).
2. CLAIMS §0, records 2-P388 §0/§3 and 3-P389: "isolated B3 = hexagram pair". 32,787 of 32,923 census isolated B3 have an unshared boundary port, and all lie in row 1 or column k.
3. CLAIMS §3 and 3-P389 "Data": "Run demands are not part of P389's model" (false), and "32,975 isolated B3 on 11,323 census" (it is 32,971 isolated B3 on 11,319 states, plus 4 run units).
4. CLAIMS 3a and 3-P389 Result 1: "run classes each serve 15–35 %". R(+2,−2) serves 0.12 %.
5. CLAIMS 2c/2d, 2-P388 §0 ("(L_iso) looks like a local geometric statement at radius 2") and 3-P389 bottom line: false beyond the census (section 3).
6. CLAIMS "What the authors will build on": "capacity e_R". It must be −e_R for runs with e_R < 0, per run (shared by its windows), not per window. Run demands (e_R > 0) are missing (section 8.1).
7. 1-P387 §2: the prediction percentages are misattributed.
8. 1-P387 §0/§1: "43 hold on every random state where they can be evaluated". 34 of the 43 are vacuous.
9. prereg11 P387 RESULT: "(3) not applicable". The prereg required the greedy count in this case.
10. prereg11 P388 RESULT: the failed k = 6 part of the addendum prediction is not reported.
11. null387b.py: the non-upper column basis is not certified (4.1). This is harmless here.
12. 2-P388 §2: the Euler identity is presented as a finding. It is a definition.

### What is PROVED and what is evidence
- **Proved:**
  - (L_iso) ⇔ unbounded-distance payment (trivial);
  - Lemma 1 ⇔ "unpriced block cost = c − 2, with B4 = 0", which is a table fact;
  - for every target and every version of 1c, y is not in the span (my exact certificates; the authors' residuals given the unchecked basis condition);
  - the radius-2 lemma and P388's radius-2 claim are **false** for real paths (exact counterexamples);
  - radius 3 is also insufficient (k = 10, 11).
- **Evidence only:**
  - (L_iso) itself (all data, plus all my adversarial walks, which never broke it);
  - the census and kill numbers as statements about paths;
  - the cone LP;
  - "cross" as a replacement rule.

### 8.1 Is the matching lemma a faithful and sensible target? **No.**
1. **It is false** (section 3.1), and so is every fixed-radius version (section 3.2).
2. **Even if true, it would not imply (L_iso).** It ignores runs with e_R > 0. Its conclusion gives n₃^iso ≤ n₁ + Σ_{e<0}|e_R| + 2, while (L_iso) also needs the −Σ_{e>0}e_R term. On the 4 census states with e_R = +1 (n₀ = 0) the lemma's conclusion is strictly weaker than (L_iso).
3. **It contains a sign and placement slip:** "capacity e_R at its windows". The quantity must be −e_R, and per run.
4. **It drops B0.** That is harmless, but there is no reason to.

**Suggested target:**
- (a) Prove (L_iso) as a *global* transport statement. Unbounded distance is equivalent, so locality is a choice of proof method, not part of the statement.
- (b) If a local pairing lemma is wanted, measure locality in the **triangles**, not in grid distance. The B3 at (s,t) shares its row triangle Δ_s with the faces of row s, and its column triangle with the faces of column t. The rule "pay from sinks (B1, B0, run shortfall; run demands included) in the same grid row or the same grid column, any distance, plus 2 free units":
  - passes every census, kill, random and counterexample state, and is fair everywhere;
  - pays all 629 distinct states my radius-2/3 searches produced, fairly;
  - survived about 3.3 M adversarial steps at k = 6–10 without ever needing more free units than unbounded payment.

  It is still only evidence and needs a longer adversarial run before anyone tries to prove it.
- (c) First explain the **boundary phenomenon**. Why do isolated B3 essentially never occur in the interior (0 in the census, 3/33 in random states)? Since all failures fill the far end of row 1 or column k, any proof has to handle the row-1/column-k "corner" explicitly.

## 9. The zip
`referee-batch13-2026-12-11.zip` unpacks to `referee-batch13/`:
- **Code:** `ownlib.py` (library), and `x1_*` … `x7_*` (one script per item, usage in each docstring).
- **Data:** `tables/` (the reviewed batch-10 tables, read as data) and `data/` (census, kill file, both real indices).
- **Results:** `counterexamples/` (search outputs and verified cases, including the clean k = 7 case) and `logs/` (every log quoted here).
- **`run_all.sh`:**
  - `sh run_all.sh` reruns all OWN items from any folder;
  - `sh run_all.sh /path/to/batch13-review-2026-12-11` also reruns the oracle comparisons. It imports the authors' code from that package's `run/`, so `setup.sh` must have been run there first.
- **Reproducibility:** the walks stop on wall-clock time, so a rerun finds different walks. The stored counterexamples are re-verified exactly by `x2_check_stored.py`.
