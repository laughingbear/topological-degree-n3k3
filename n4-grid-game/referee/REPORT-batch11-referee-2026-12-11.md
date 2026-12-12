# Referee report — batch 11 (P378, P379, P380, P381a), 2026-12-11

Referee: Claude (Opus 5.5), cold review in a fresh session. Package `batch11-review-2026-12-11-pkg.zip`, SHA256
`b9ea347a9e285a78543f0313996b97df4476ab76a9f8df1d613a604e54cd6da8`.
My code and logs are in `referee-batch11-2026-12-11.zip`. It runs from the unpacked folder anywhere with `sh run_all.sh`, in
about 15 minutes on 2 cores (Python 3.13, numpy 2.5, scipy 1.18). I wrote my own code for every item marked OWN. That
includes a separate chirotope → face → table-key builder that uses exact rational signs for coordinate states, my own exact
game (an MILP), and my own window chain, paths, maximum face-disjoint sets and free product. The authors' scripts and the
batch-10 library are used only as oracles, and they are shipped unchanged in `oracle/`.

---

## 0. Summary

**Nothing in batch 11 is refuted at the level of the main conclusions.** Every counted claim I could recompute reproduces,
most of them exactly. There are no counterexamples:
- no state has U0 > 2ν\*;
- no maximum set has a joint cost > 0;
- no walk state has game > 0.

Several statements are, however, **wrong as worded or not invariant**. Three of them matter for the hand proof:

1. **(B) as written is false.** The authors state "F(∅) − F(P) ≥ #window ends" for a maximum face-disjoint set. On
   **9 states with U0 > 0, no maximum set satisfies it**, and on 48 states some maximum set fails it. Every failure comes
   from two paths whose priced windows are adjacent: they share a singleton. A separated version holds on all the data.
   That version requires the priced windows of different paths to be at least 2 apart (ν_sep, §4.4).
2. **"(A) holds by definition" (record 4 §4) is true only for paths with exactly one window end and no window relays.**
   W–W paths (643 local paths in U0 > 0 states) and paths through window relays are not covered by the chain definition
   of a single end.
3. **"No lemma over window keys alone" (CLAIMS 4b) is overstated.** The free-product counts are right; I reproduce them
   exactly. But on the data, the chain change of every local-E window is decided by the **keys of W(s−2..s+2) alone**,
   with no μ0 needed, for all 21,524 windows. Radius 1 decides 21,327 of them, including all 2,092 bad ones. What the free
   product shows is narrower: (i) the window's own key, or a radius-1 cluster lemma with free outer bits, is not enough;
   (ii) a radius-2 key lemma cannot be proved over free key combinations either (276 interior combinations stay undecided,
   and radius 3 does not help). Realisability has to enter the proof.

Two P378 statements are **refuted as worded**:
- "Gap 1 occurs only at V = 17, at states with LP ≪ k²". In the authors' own census there are 17 gap-1 states at
  **V = 15** (16 of them walk states). There are also 10 gap-1 states with **game 0**, i.e. LP = k² − 1.
- "I ≤ −(window-row excess) at the optimum", and the sign pattern of 1e, hold at the authors' MILP labelling. They are not
  true at every optimal labelling: at mine, I ≤ −W fails on 120 states.

Neither affects Conjecture P or the game ≤ 0 route.

| claim | verdict |
|---|---|
| 1a no game > 0 in 1,129,830 moves | CONFIRMED WITH FIXES (game > 0 is tested only on accepted moves; exact for A walks, ~1.6 k B-walk moves untested) |
| 1b gap ≤ 1 | CONFIRMED; "gap 1 only at V = 17 / only where LP ≪ k²" **REFUTED** |
| 1c evaluator | CONFIRMED by a stronger check (float signs = exact signs on all 6,625 coordinate states); the 300/300 file is not shipped |
| 1d census | CONFIRMED (all numbers reproduced exactly) |
| 1e signs at the optimum | CONFIRMED WITH FIXES (true at the authors' labelling, not at every optimal labelling) |
| 1f I ≤ −W, tight on 483 | CONFIRMED WITH FIXES (same labelling dependence: fails on 120 states at another optimal labelling); row/column-local failures 5,141 / 5,345 confirmed |
| 1g label-free | CONFIRMED WITH FIXES (I ≤ −W_free on 14,696/14,696, min slack 1; I ≤ −W0 fails on 435 of all states, 218 of every 2nd, always by 1; their 215 / 7,349 is not reproducible: code not shipped) |
| 2a rule table | CONFIRMED (U0, U1, min exact; LS1/LSP reproduced 150/150 by rerun) |
| 2b LSP-stuck diagnosis | NOT CHECKED (sample of 60, driver not shipped) |
| 2c LSPM on 1,385 stuck states | CONFIRMED on a sample of 100 (≤ 0 on 100, = optimum on 99); scoring is with μ re-optimised |
| 2d pure augmentation | CONFIRMED (own implementation: 1/2/3 paths on 2,268/44/50, savings 2,456 × 2 and 50 × 3, length ≤ 4; end-type and length histograms depend on tie-breaking) |
| 3a exact local facts | CONFIRMED WITH FIXES (3 wording errors, §2) |
| 3b U0 ≤ 2ν\*, joint ≤ 0, additive on 2,351 | CONFIRMED; joint ≤ 0 holds for **every** maximum set; "additive on 2,351" depends on which maximum set is chosen (2,353 for mine; every maximum set additive on 2,314; none on 9) |
| 3c type-only fails | CONFIRMED (U0 ≤ 2ν_comb on 2,361); "joint ≤ 0 on 2,241" depends on the chosen set (2,023 for mine); the "B2 corner" attribution is a sample frequency, not a table fact |
| 3d local partner paths | CONFIRMED on U0 > 0 states (ν_loc = ν\*, all savings ≥ 2); superseded for the end-window definition, as the authors say |
| 4a reduction | CONFIRMED (hand, §1), with two precisions |
| 4b free product | CONFIRMED (counts exact); interpretation **narrowed** (point 3 above) |
| 4c data | CONFIRMED exactly (−1 on 19,432, +1 on 2,092, all in U0 ≤ 0; 4,788/4,788 in U0 > 0); segment-test count 2,290 is 2,289 (chain-end bug) |
| 4d radius 2 | CONFIRMED, and stronger: it holds for **every** optimal μ0; the radius-1 count 21,327 depends on which optimal μ0 is used (21,524 for some choice) |

---

## 1. Item 1 (hand): the P381a reduction

**Notation.** The cost at labels (τ, μ) is

cost(τ, μ) = Σ_B b_B(τ|ports B) + Σ_s w_s(τ|ports W(s), σ_l(s), σ_u(s)),

with σ_l(1) = 1, σ_l(s) = μ_s (s ≥ 2), σ_u(s) = 1 − μ_{s+1} (s ≤ k − 2), σ_u(k − 1) = 1. Write F(P) = min_μ Σ_s w_s(P_s, σ(μ)), and
U0 = Σ_B b_B(∅) + F(∅). This matches the authors' definition: τ = 0 everywhere, with the best μ.

**(i) Blocks do not see μ.** True by definition: the block key is (c, ports, priced), with no σ.

**(ii) μ_s touches only W(s−1) and W(s).** True for 2 ≤ s ≤ k − 1. It enters as σ_u(s − 1) = 1 − μ_s and σ_l(s) = μ_s.

**(iii) Restricting an optimal μ0 to a segment is optimal for that segment given its outer bits.** True by the standard
exchange argument: the windows that do not touch the inner bits are constant.

**(iv) The saving identity.** Let 𝒫 be a face-disjoint set of paths and Λ the set of its facets. Each shared facet has
exactly two owners, and a path visits each face once. So a block's priced set is:
- ∅ if the block is off 𝒫;
- its one path port if it is an end;
- its two path ports if it is a relay.

No third facet of Λ can belong to a face of 𝒫. Hence

saving(𝒫) = U0 − [Σ_B b_B(Λ) + F(P(Λ))] = Σ_B [b_B(∅) − b_B(Λ)] + F(∅) − F(P).

Under the **local definition** (block ends are B3, block relays have table change exactly 0), the block term equals
#(B3 ends). This needs the table fact "B3, one priced port: −1", which holds 12/12 (§2). So

**saving(𝒫) = #(B3 ends) + F(∅) − F(P)** ✔.

I also checked this numerically on all 2,669 chosen maximum local sets (2,669/2,669).

Two precisions:
- The identity needs face-disjointness, B3 block ends, and block relays with change 0. "Blocks do not see μ" is not
  enough on its own, and (iii) is not used at all. In record 4 §1 the "hence" after (iii) is a non-sequitur, though
  harmless. For the paths behind ν\* (any path saving ≥ 2) the block term is general, not #(B3 ends).
- **Chain ends and boundary ports.** Boundary ports never carry τ, so they never enter Λ or P. The fixed σ at s = 1 and
  s = k − 1 is inside F, so the identity is exact there. The local end/relay tests (best σ over all four values) ignore
  the fixing at chain ends. I checked that this changes nothing: the E/R option sets at W(1) and W(k−1) are identical with
  σ free and with σ restricted (item 3, variant (c)). The authors' 3-window segment test (`p381a_window_lemma.seg_test`)
  does leave the outer σ of a neighbour W(1) or W(k−1) free. That is a minor bug: it reports 2,290 failures instead of
  the correct 2,289.

**Is the open part of (A)+(B) exactly "F(∅) − F(P) ≥ #window ends"?**

**Yes**, for paths under the local definition. Since #B3 ends + #window ends = 2|𝒫|, "saving ≥ 2|𝒫|" is equivalent to
F(∅) − F(P) ≥ #window ends, with P including the ports of window relays.

But the statement is **false** in the forms the records use:
- With P380's local end-window test it fails on single windows. The full-chain change is +1 on 2,092 windows, and on 90
  relay windows the two-port change is +2. All of these are in U0 ≤ 0 states.
- For a **maximum** face-disjoint set it fails on U0 > 0 states, even though every end window there passes the chain test:
  - 9 states (U0 = 1, ν = 2, unique maximum set, joint −1 instead of −3) have no additive maximum set;
  - 48 states have at least one non-additive maximum set.

What is actually needed is existential: **for every state with U0 > 0 there is a face-disjoint set 𝒫 of partner paths
with #B3 ends(𝒫) + F(∅) − F(P(𝒫)) ≥ U0.** §9 gives a form of (A)–(C) that holds on all the data.

---

## 2. Item 2 (OWN): the exact local facts (record 3 §1)

I recomputed these from the reviewed table jsons with my own parser (`logs/item2_tables.log`). Both tables are complete:
- block table: 46 base keys, 165 entries;
- window table: 124 base keys, 956 entries, covering every priced subset and every σ.

"Change" means table(priced) − table(unpriced). For windows, "best σ" means min_σ(priced) − min_σ(unpriced).

| record-3 row | own result | verdict |
|---|---|---|
| B3 one port −1 (12/12) | 12/12 | ✔ |
| B3 X and Y 0 (4/4) | 4/4 (B3 has no XX/YY two-port keys) | ✔ |
| B2 one port +1 | 20/20 | ✔ |
| B2 XX or YY 0 | 4/4 | ✔ |
| B2 X–Y 0 (4) or +2 (4) | 4 / 4 | ✔ |
| B0, B1 "+1 per port" | B0 22/22. **B1 fails on 4 of 44 priced subsets**: three priced ports give **+1, not +3** | ✘ wording (irrelevant to paths: a path prices ≤ 2 ports of a face) |
| W2/1 one port −1 at best σ (14/14), +1 at the wrong σ | 14/14; the fixed-σ changes are {−1, +1} | ✔ |
| W3/0 one port −1 | 6/6 | ✔ |
| W1/1 two ports 0 or +2 | fixed-σ changes {0, 2}; best-σ change 0 (8/8) | ✔ (meaning "at fixed σ") |
| W2/2 two ports −1, 0 or +2 | fixed-σ changes {−1, 0, 2}; best-σ change −1 (2/2) | ✔ (meaning "at fixed σ") |

Further corrections:
- **Record 3 §0** says pricing (Xup, Ylo), (Xup, Yup) or (Xlo, Ylo) on a B2 "costs +2", and (Xlo, Xup) "costs 0". Neither
  is a table fact. In the table, **every** X–Y pair has one B2 key with change 0 and one with +2. (Xlo, Xup) is an XX
  pair, which is always 0. The record's numbers are frequencies in a 400-state sample (summary380).
- The window types whose one-port best-σ change is −1 ("over-full" in the local sense) are exactly **W1/2, W2/1, W2/2,
  W3/0**. W3/1 has a fixed-σ change of −1 but a best-σ change of +1. W3/1 never occurs with a shared port in the data.
- **Structural fact (useful for the hand proof).** Every window entry has the form W = W′(σ) − σ_l − σ_u, where W′
  depends on σ_l only if Sl crosses, and on σ_u only if Su crosses (956/956). Along the chain,
  Σ_s (σ_l + σ_u) = k is constant. So F(P) = min_μ Σ_s W′_s − k. The only coupling between windows is the competition for
  crossing singletons. A single window's "best σ" is biased towards (1, 1) by the −σ_l − σ_u term, which is cancelled only
  over the whole chain. This is why a single-window ("best-σ") end test cannot be a lemma.
- B4 has a single key with no ports and value 0, so "B4 = 0" holds identically.

---

## 3. Item 3 (OWN): the free-product window check (CLAIMS 4b)

**Rebuild.** I rebuilt the following from the table (`code/item3_freeproduct.py`, `logs/item3_freeproduct.log`):
- the options E, R, U for every base key;
- the chain-start / chain-end variants (σ fixed to 1, Xup / Ylo not priceable);
- the neighbour profiles;
- the shared-singleton consistency (Su of W(s) crosses iff Sl of W(s+1) crosses).

**Counts: CONFIRMED exactly.** Their unit is "distinct option classes × **min-normalised** profiles". The profiles enter
only up to an additive constant, which leaves 1 or 2 profiles per side. In that unit I get:
- [E] 13/33 (interior 9)
- [R] 3/10
- [E,E] 81/125
- [E,R] 26/50
- [R,R] 11/25
- [E,U,E] 504/1000
- [E,U,R] 198/450
- [R,U,R] 76/205

These are the authors' numbers. Per base key with raw profiles the failure rates are similar ([E] 376/1180, interior 348).

Two notes on these counts:
- Their totals include the "one-window chain" and "two-window chain" placements (k = 2, 3), which cannot occur at
  N ≥ 10. Without them, [E,E] is 77/112 and [E,U,E] is 484/891.
- Variant (c), where E and R are decided with σ restricted at chain ends, gives identical option sets and counts.

**Is the free product the right superset?** Yes, for the cluster lemma as the authors state it:
- every base key is realisable (all rank-3 oriented matroids on 6 elements are);
- the neighbours of a maximal cluster are unpriced;
- profiles over all keys and both outer bits contain every real neighbour;
- the outer bits range over all values, which includes μ0's;
- the only constraint imposed is the shared singleton.

It overcounts heavily. Of 8,080 consistent consecutive key pairs, only 3,227 (40 %) appeared in 60,000 sampled real
10-vector configurations.

The interpretation needs two caveats:
- (a) The cluster lemma is only a **sufficient** condition for F(∅) − F(P) ≥ e, so its failure does not by itself refute
  the chain statement. (For the local E definition the chain statement is in fact false on real data, by 4c.)
- (b) "No finite lemma over window keys alone" is too strong (point 3 of §0, and below).

**Realisability of the failing configurations.** The 46 failing interior [E] classes (E key × port × normalised left and
right profiles) are **genuinely realisable**:
- 25/46 occur in real 10-vector configurations: 20,000 i.i.d. Gaussian, 20,000 alternating-sign circle configurations
  with noise, and 20,000 windows of 10 consecutive vectors from stored paths with small perturbations;
- 9 of them already occur with plain Gaussians;
- in the census data, 2,289 local-E windows fail the 3-window test for an admissible outer choice;
- 2,092 of those fail in the full chain (+1).

**Radius determinacy (new, OWN).** For a local-E window W(s), the chain change is decided by the keys of W(s−r..s+r)
alone if (min over inner bits with P) − (min without) is the same for every value of the outer bits. In that case nothing
outside the segment can change it. Results:
- **Data:** radius 1 decides 21,327 of 21,524 windows; radius 2 decides **all 21,524**. The decided value always equals
  the true chain change: −1 on 19,432 and **+1 on all 2,092 bad windows**. The bad windows are bad for a reason visible
  in their 3-window key context. No μ0 is needed: the 5-window key context determines the answer on every observed window
  (690 distinct contexts, none mixed).
- **Free product:** 276 interior combinations (left function × E option × right function) stay undecided at radius 2, and
  radius 3 leaves the same 276. Overall at radius 2: 534 decided +1, 348 decided −1.

So a radius-2 key lemma cannot be proved from key combinatorics alone. It would need realisability constraints between
consecutive windows, which share four labels and therefore four triple signs.

---

## 4. Item 4 (OWN): recomputation on the census states

I ran every computation on **all** 14,696 states (phase A), and the path computations on **all 2,362** states with U0 > 0
plus a random 1,000 with U0 ≤ 0 (phase B). The item asked for 300 + 300. Coordinate states use exact rational signs.
Outputs are `logs/item4/item4_analysis.log` and `item4_extra.log`, with the per-state jsons beside them.

### 4.1 U0 and the game
- U0 > 0 on 2,362 states and U0 ≤ 0 on 12,334 ✔. My U0 equals the shipped greedy379 U0 on 14,696/14,696.
- My exact game (own MILP) equals the census game (the referee DP via census378) on 14,696/14,696.
- Game ≤ 0 on all of them.

### 4.2 ν\*, ν_loc, ν_comb, joint application (2,362 states with U0 > 0)

| | U0 ≤ 2ν | joint ≤ 0 (chosen set) | joint ≤ 0 over **all** maximum sets | additive (chosen) | every maximum set additive |
|---|---|---|---|---|---|
| ν\* (≤ 5 facets, saving ≥ 2) | **2,362** | 2,362 | **2,362** | 2,353 | 2,314 |
| ν_loc (local def., ≤ 4 facets) | **2,362** | 2,362 | **2,362** | 2,353 | 2,314 |
| ν_loc with window relays "change exactly 0" | 2,362 | 2,362 | — | 2,353 | — |
| ν_comb (type-only) | 2,361 | 2,023 | — | 731 | — |

Details:
- All maximum sets were enumerated (at most 9 per state).
- ν\* equals the authors' nu_s on 2,362/2,362, and so do npaths, nsave2 and ν_comb.
- ν_loc = ν\* on 2,362/2,362.
- The (U0, ν_loc) table equals record 3 §2 exactly.
- Savings of local paths: 2 on 4,904 and 3 on 50 ✔.
- The authors' "joint ≤ 0 on 2,241" for ν_comb and "additive on 2,351" depend on which maximum set the MILP returns.
- **No state has U0 > 2ν\*, and no maximum set has joint > 0. Claim 3b is not refuted.**

**Non-additivity.** There are 48 states with a non-additive maximum set, and 9 with no additive maximum set (all
U0 = 1, ν = 2). Every non-additive pair of paths has priced windows at distance 1, i.e. they share a singleton
(W2/1 ends or a window relay). Pairwise test on every face-disjoint pair of local paths in the sample:

| priced windows of the two paths | pairs | additive |
|---|---|---|
| at distance 1 | 163 | 0 (always sub-additive) |
| at distance 2 | 507 | 507 |
| at distance 3 | 196 | 196 |
| no window on one side | 2,323 | 2,323 |

**ν_sep** is the maximum number of face-disjoint local paths whose priced windows are pairwise at least 2 apart. On
2,362/2,362 states U0 ≤ 2ν_sep holds and the chosen set is exactly additive. ν_sep = ν_loc on 2,353 states.

### 4.3 Window-chain changes (all 14,696 states)

**Local-E windows** (21,524). Their full-chain change is −1 on 19,432 and +1 on 2,092 ✔.
- All 2,092 bad ones are in U0 ≤ 0 states. Their partner is a B3 in 1,953 cases and a B2 in 139 ✔.
- In U0 > 0 states, 4,788/4,788 give −1 ✔.
- The end windows of every local path in U0 > 0 states give −1 (3,516/3,516). In the U0 ≤ 0 sample, 160 give +1 and 58
  give −1.

**One-port chain changes** are always ±1, never 0. Every window with change −1 is local-E: there is no "chain-over-full"
window outside the local definition. So in U0 > 0 states the chain definition and the local definition select the same
end windows, and ν_chain = ν_loc there.

**Two-port relay windows** (4,378): −1 on 131, 0 on 4,157, +2 on 90 ✔. The +2 cases occur only in U0 ≤ 0 states.

**Per local path** (U0 > 0 states), as (#window ends, F(∅) − F(path windows)):
- (0, 0) 743
- (0, 1) 50
- (1, 1) 3,518
- (2, 2) 643

So the single-path statement holds for every local path in U0 > 0 states.

**Radius re-optimisation around μ0.** Radius 2 reproduces the chain change for **every** optimal μ0 (21,524/21,524).
Radius 1 does so for every optimal μ0 on 21,327, and for some optimal μ0 on 21,524. The optimal μ0 is unique on no state:
there are 2–32 optima. The 3-window segment test (free outer bits) fails on 2,289 windows; the authors' code gives 2,290
because of the chain-end bug in §1.

---

## 5. Item 5 (evidence): P378

**Walk reruns** (60 s each, the shipped mode, seed, starts and N): absA N = 14 s12, absB N = 16 s21, realA N = 14 s14,
realB N = 16 s23.
- 28,856 / 14,208 / 25,395 / 14,097 valid moves respectively;
- best game 0 in all four; best gap 1 in the two B walks;
- no kills, no gap ≥ 2.

**Move set.** `gp_ok_triple` tests every 3-term Grassmann–Plücker relation that contains the flipped triple, with each
element of the triple as pivot. Starting from a chirotope, this is exactly the condition for the result to be a uniform
chirotope. Transpositions (χ′(a,b,c) = χ(πa, πb, πc), with the parity sign) and reorientations (negate every triple
through e) are correct.

Own checks on 100 sampled states from each of the 12 shipped and 4 rerun walk files (1,600 states):
- full GP check: 0 violations;
- real walks: stored signs equal the exact signs of the stored coordinates (800/800);
- own exact game equals the stored game (1,600/1,600).

**Bookkeeping.**
- On all 16 files, `best` equals the maximum of `hist_game` / `hist_gap`, and the hist sums equal `accepted`.
- The 12 shipped files total 1,129,830 steps ✔.
- **Caveat (1a, 1b).** walk378 tests game > 0 and records the gap **only on accepted moves**. In A walks this loses
  nothing: a move to game ≥ 1 always has score ≥ the current score, so it is always accepted. In B walks about 1,600
  rejected moves were never tested. The gap is computed only in B walks.

**Evaluator (1c).** The 300/300 comparison file (`item3_all.json`) is not in the package. Instead I checked the
underlying fact on all 6,625 coordinate states of the census:
- the float sign vector equals the exact rational sign vector on 6,625/6,625;
- the smallest normalised |det| is 4.2·10⁻⁷, against the 10⁻⁹ margin;
- own game equals census game on 14,696/14,696.

**Census (1d–1g)**, own exact optimum and labelling, all 14,696 states:
- I_hex ≤ 1 (136 states) ✔
- I_bdry_X, I_bdry_Y ≤ ⌊k/2⌋ ✔
- ⌊(k−1)/2⌋ fails on 586 / 167 ✔
- corner blocks on 108 states ✔
- each no-shared-port B3 = +1 ✔
- my I_hex / I_bdry equal the census on all ✔
- **1e/1f at the authors' labelling** (read from their census rows): every sign claim and I ≤ −W hold on 14,696, slack 0
  on 483 ✔.
- **At my (equally optimal) labelling**, I ≤ −W fails on **120** states (by 1), the window row is ≥ 0 on 4 states, and one
  B1 face is +1. So 1e/1f are "there is an optimal labelling with …" statements, not properties of the optimum.
- Label-free: I ≤ −W_free holds on all 14,696 (min slack 1). I ≤ −W0 fails on 435 of all states and on 218 of every 2nd,
  always by 1. Z0 (= U0) > 0 on 1,198 of every 2nd. The authors' 215 / 1,193 / 7,349 come from code that is not shipped.

**Gap (1b).** Recomputed with the referee's parity LP (oracle) and my exact game. The gap is ≤ 1 everywhere ✔. But **gap 1
occurs at V = 15 on 17 census states** (16 from the walk realA N = 14, 1 stored), and **at game 0 on 10 states**, where
LP = k² − 1. All 24 of these were rechecked: `logs/item5_gap.log`. So the P378 RESULT line ("gap 1 only at V = 17 and
only at states with LP far below k² (game −3..−26); never at V ≤ 15") and CLAIMS 1b are wrong as stated. The
conclusion "the game is a tight proxy" still holds: on these states the game says 0 where the truth is −1.

---

## 6. Item 6 (evidence): P379

- **2a.** Own U0 and U1 on all states: U0 ≤ 0 on 12,334, U1 ≤ 0 on 11,829, min ≤ 0 on 13,743 ✔; both equal the shipped
  rows 14,696/14,696. Rerunning the shipped `run_state` on 150 random states reproduces opt, U0, U1, LS1 and LSP 150/150.
  LSP-stuck states: 1,385 ✔.
- **2c.** The shipped `lspm()` on 100 random LSP-stuck states gives ≤ 0 on 100 and the optimum on 99. That is consistent
  with "1,384 of 1,385".
- **LSPM scores with μ re-optimised.** Code reading: `best_path_joint` scores each path by `joint_total`, which takes
  the minimum over all μ (`_wmin`). Confirmed.
- **2d.** I implemented my own pure augmentation: the best path of ≤ 8 facets, τ 0 → 1, μ re-optimised, ties broken by
  length. It reaches ≤ 0 on 2,362/2,362, with 1 / 2 / 3 paths on 2,268 / 44 / 50 and savings 2,456 × 2 and 50 × 3 —
  identical to the claim. All lengths are ≤ 4. But the length histogram (1: 2,105; 3: 153; 4: 209) and the end types
  (B3–B3 422 vs the authors' 113) depend on tie-breaking. "Ends mostly B3–W2/1" is not invariant.
- **Reproducibility.** greedy379.py's `__main__` never calls `lspm` and has no pure-augmentation driver, so 2b–2d cannot
  be reproduced from the shipped command lines. The same holds for:
  - 1g (the label-free tests are not in census378.py);
  - 3d (`p380_local_def.py` has predicates only);
  - 4b–4d (`p381a_window_lemma.py` uses `base`, `OPT`, `Lprof`, `Rprof`, which are never defined).

---

## 7. Item 7: definitions across records 2–4

**Inconsistencies found:**
1. **Partner path, record 2** (§0, §3): a path between a B3 and a W2/1 (or B3–B3), found greedily; ν = the greedy count;
   paths ≤ 4 facets, but searched up to 8. **Record 3**: three different notions with different length caps:
   - ν\*: ≤ 5 facets, any path saving ≥ 2;
   - ν_comb: ≤ 4, by types;
   - ν_loc: ≤ 4, local table tests.
   The P380 prereg says ν\* uses paths of "≤ 6 shared facets", but the run used `--maxl 5`. **Record 4**: ends defined by
   the chain condition. "Partner lemma (B3 + W2/1 + relays save 2)" in record 2 §3 is false in general (records 3 and 4).
2. **Relay.** Record 3 §0 says "table change is 0 when both path ports are priced (for a window: at some assignment)".
   The code (`relay_ok`) and record 4 use **≤ 0** at some σ, and W2/2 relays have −1.
   - Relay windows include W2/0 and W3/0 as well as W1/1 and W2/2 (record 2 lists only B2, W1/1, W2/2).
   - B3 blocks qualify as relays (X–Y change 0), while record 1 calls shared-port B3s "partners".
3. **End window, local version** (record 3): the best-σ one-port change is −1, with the best taken over all four σ even
   at W(1) and W(k−1) (harmless, §1). **Chain version** (record 4 §3): "pricing port p lowers the window-chain minimum
   by 1". On the data the change is always ±1, so "by 1" and "by at least 1" agree. Record 4 then says this is "decidable
   from W(s−2..s+2) and μ0". That is evidence only, and μ0 is never unique. On the data the keys of W(s−2..s+2) suffice
   without μ0, but over free keys they do not (§3).
4. **Record 4 §4, "(A) … holds by definition"** is true only for a path with one window end and no window relay. It is
   not true for W–W paths (643 local paths in U0 > 0 states) or for paths through relay windows. The relay windows'
   chain change can be +2 (90 windows), which record 4's correction does not address.
5. **(B)**: record 3 says "cost ≤ U0 − 2ν, or at least ≤ 0"; record 4 says "F(∅) − F(P) ≥ number of window ends" for
   several window ends. The latter is false for some maximum sets (48 states) and for every maximum set on 9 states (§4.2).
6. **U0** is used consistently (τ = 0, best μ) ✔. **nu_loc vs ν\***: they are equal on U0 > 0 states, but not on U0 ≤ 0
   states (837/1,000 in the sample), where local paths can save 0.
7. **Record 3 §1 / §0 wording errors** (§2 above): "B1 +1 per port"; B2 corner pairs stated as table facts.
8. **Record 4 §1**: the identity is presented as following from "blocks do not see μ" plus the restriction property. It
   actually needs face-disjointness, B3 ends and relay change 0, and does not use the restriction property (§1).

**Is (C) U0 ≤ 2ν well posed with the chain definition?** Yes. Fix the end windows as the ports p with
F(∅) − F({p}) = −1 (independent of μ0), block ends B3, relays as in record 3 (block change 0; window change ≤ 0 at some σ),
and ≤ 4 facets. Then ν is a well-defined integer per state, and on the data it equals ν_loc on every U0 > 0 state.

But (C) with this ν does not combine with (A) and (B) to give game ≤ 0:
- the chain definition is about one port at a time, so it says nothing about two window ends in one path, about relays,
  or about several paths;
- with maximum sets, additivity really fails.

The combination that is well posed **and** holds on all the data is (A′)+(B′)+(C′) in §9.

---

## 8. Errors and their locations

1. **CLAIMS 1b; record 1 §0 and §1; P378 RESULT line**: "gap 1 only at V = 17 / only where LP ≪ k² / never at V ≤ 15". Refuted
   by the census rows. Gap 1 occurs at V = 15 on 17 states, and at game 0 on 10 states.
2. **CLAIMS 1e/1f; record 1 §2**: "at an optimal labelling" should read "at the labelling returned by the MILP". At another
   optimal labelling, I ≤ −W fails on 120 states.
3. **CLAIMS 1a**: game > 0 is tested only on accepted moves (walk378.py, `if gv > 0` sits inside the acceptance branch).
   This is exact for A walks only.
4. **Record 3 §1**: "B0, B1 +1 per port" is false for B1 with three priced ports (+1). **Record 3 §0 / CLAIMS 3c**: the B2
   corner-pair costs are sample frequencies, not table facts. Every X–Y pair is 0 for one key and +2 for another.
5. **Record 3 §2 / CLAIMS 3b–3c**: "additive on 2,351" and "joint ≤ 0 on 2,241" depend on which maximum set is chosen.
   The robust statements: every maximum set has joint ≤ 0; 9 states have no additive maximum set.
6. **Record 4 §4 (A)**: "holds by definition" holds only for one-window-end paths without window relays.
7. **Record 4 §4 (B)**: "F(∅) − F(P) ≥ number of window ends" for several ends is false on 9 states for every maximum
   set. Adjacent priced windows compete for the shared singleton.
8. **CLAIMS 4b; record 4 §0 and §2**: "no lemma over window keys alone" is overstated. On the data the keys of
   W(s−2..s+2) decide the chain change exactly. The correct statement is "not over a window's own key, and not provable
   over free key combinations at any radius ≤ 3".
9. **Record 4 §3**: "decidable from W(s−2..s+2) and μ0" is evidence only. μ0 is not needed on the data, and the radius-1
   count 21,327 depends on the choice of optimal μ0.
10. **p381a_window_lemma.py `seg_test`**: the outer σ of a neighbour W(1) / W(k−1) is left free, giving 2,290 instead of
    2,289. The script is not runnable (`base`, `OPT`, `Lprof`, `Rprof` are undefined).
11. **Prereg P380 vs run**: ν\* uses "≤ 6 shared facets" in the prereg and `--maxl 5` in the run.
12. **Not reproducible from the shipped command lines**: 1c (comparison file missing), 1g, 2b–2d, 3d, 4b–4d. All of these
    except 1c's file and 2b I reproduced independently.

---

## 9. What is proved, what is evidence, and what to build on

**PROVED (now reviewed):**
- **Table facts** (3a) with the corrections in §2. This includes the structural fact W = W′(σ) − σ_l − σ_u, with
  Σ(σ_l + σ_u) = k along the chain.
- **The saving identity** (4a, §1): for a face-disjoint set of paths with B3 block ends and block relays of change 0,
  saving = #(B3 ends) + F(∅) − F(P). Blocks do not see μ, the restriction property of μ0 holds, and the cluster argument
  is a valid **sufficient** condition.
- **The free-product counts** (4b) as finite facts: the radius-1 cluster lemma with free outer bits fails for every shape.
  The failing configurations are realisable.

**EVIDENCE ONLY** (strong, no counterexample):
- game ≤ 0 on 14,696 states plus ~1.13 M walk moves;
- gap ≤ 1;
- U0 ≤ 2ν\* = 2ν_loc;
- joint ≤ 0 for every maximum set;
- every local-E window in a U0 > 0 state is chain-over-full;
- chain changes are decided by radius-2 key contexts;
- separated sets are additive.

**Safe to build on for the hand proof:**
- the identity, the table facts, and the chain-sum fact;
- the reduction of the open part to window-chain statements.

**Not safe to build on:**
- (B) for maximum sets;
- the local end-window test;
- "(A) by definition" beyond single-window-end paths;
- "decidable from radius 2 and μ0" as a lemma;
- "gap 1 only at V = 17";
- "I ≤ −W at the optimum" as a property of every optimal labelling.

**Recommended statement of the target** (game ≤ 0 ⟸ U0 ≤ 0 or the following). A *partner path* has ≤ 4 shared facets;
its ends are B3 blocks or chain-over-full window ports (F(∅) − F({p}) = −1); its relays are blocks with change 0 or
windows with change ≤ 0 at some σ.
- **(A′)** each partner path P satisfies F(∅) − F(P) ≥ #window ends(P). On the data this holds for all 4,954 local paths
  in U0 > 0 states. It needs a proof for W–W paths and window relays.
- **(B′)** if the priced windows of different paths are pairwise at least 2 apart, the window parts add. On the data:
  703/703 pairs, and all chosen ν_sep sets.
- **(C′)** U0 ≤ 2ν_sep. On the data: 2,362/2,362.

The hand proof of (A′) and (B′) must use the singleton competition between neighbouring windows (§2 structural fact).
Any finite part over window keys must also bring in realisability constraints between consecutive windows: free keys do
not suffice even at radius 3.

---

## Files (`referee-batch11-2026-12-11.zip`, SHA256 `9e4c486cf22119dff3008e2feca1b9593e2a747241b6bd6de7dfc3498eba86b5`)
- `code/`: r11lib.py, item2_tables.py, item3_freeproduct.py, item4_states.py, item4_analyse.py, item4_extra.py,
  item5_walks.sh, item5_check.py, item5_gap.py, item5_census_json.py, item6_p379.py.
- `oracle/`: the shipped scripts and code/ref10, unchanged.
- `inputs/`: tables, data, census lists, shipped rows and walks.
- `logs/`: item2_tables.log; item3_freeproduct.log/json; item4/item4_analysis.log, item4_extra.log, phase jsons;
  item5_check.log, item5_gap.log, item5_census_json.log, walks/rw_*.json; item6_p379.log; environment.txt.
- `run_all.sh` reruns everything into a new folder.
