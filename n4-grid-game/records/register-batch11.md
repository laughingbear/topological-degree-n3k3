# Batch-11 cold review — outcome and corrections register (P378–P381a) (2026-12-11, 14:25 PT by the clock tool, Opus 5.5)

Referee report: `claude/results/topdeg-batch11-coldreview-REPORT-2026-12-11.md` (math-lab `REPORT-batch11-referee-2026-12-11.md`, SHA256 61b84d18…ac02). Referee code: `math-lab/referee-batch11-2026-12-11.zip` (SHA256 9e4c486c…86b5, as the report states), unpacked in `math-lab/referee-batch11/`; `sh run_all.sh` takes about 15 minutes on 2 cores. Package reviewed: `math-lab/batch11-review-2026-12-11-pkg.zip` (SHA256 b9ea347a…6da8). **This register wins over the P378–P381a records where they differ.**

## 1. Verdicts
| claim | verdict |
|---|---|
| 1a no game > 0 in 1,129,830 moves | CONFIRMED WITH FIXES: game > 0 is tested only on accepted moves. That is exact for the A walks; about 1,600 rejected B-walk moves were never tested |
| 1b gap ≤ 1 | CONFIRMED. "Gap 1 only at V = 17 / only where LP ≪ k²" **REFUTED** (E1) |
| 1c evaluator | CONFIRMED by a stronger check: float signs = exact signs on all 6,625 coordinate states |
| 1d census | CONFIRMED, all numbers exact |
| 1e signs at the optimum; 1f I ≤ −W | CONFIRMED WITH FIXES: true at the MILP's labelling, not at every optimal labelling (E2) |
| 1g label-free | CONFIRMED WITH FIXES: I ≤ −W_free on 14,696/14,696; I ≤ −W₀ fails on 435 (all states) / 218 (every 2nd), not 215 |
| 2a rule table | CONFIRMED |
| 2b LSP-stuck diagnosis | NOT CHECKED (no driver shipped) |
| 2c LSPM | CONFIRMED on a sample of 100 |
| 2d pure augmentation | CONFIRMED (own implementation). The end-type and length histograms depend on tie-breaking |
| 3a table facts | CONFIRMED WITH FIXES (E4) |
| 3b U0 ≤ 2ν\*, joint ≤ 0 | CONFIRMED. Joint ≤ 0 holds for **every** maximum set; "additive on 2,351" depends on the set chosen |
| 3c type-only fails | CONFIRMED; the counts depend on the set chosen |
| 3d local partner paths | CONFIRMED on U0 > 0 states (ν_loc = ν\*); superseded for the end-window definition |
| 4a saving identity | **CONFIRMED — PROVED** (hand), with two precisions (E6) |
| 4b free product | CONFIRMED (counts exact); interpretation **narrowed** (E5) |
| 4c data | CONFIRMED exactly (segment count 2,289, not 2,290) |
| 4d radius 2 | CONFIRMED and stronger: it holds for every optimal μ₀, and on the data the keys of W(s−2..s+2) alone decide it |

**No counterexample anywhere:**
- no state with U0 > 2ν\*;
- no maximum set with joint cost > 0;
- no walk state with game > 0.

**Now PROVED (reviewed):**
- the corrected table facts;
- the **structural fact**: every window entry is W = W′(σ) − σ_l − σ_u, where W′ depends on σ_l only if Sl crosses and on σ_u only if Su crosses (956/956), and Σ_s(σ_l + σ_u) = k along the chain;
- the **saving identity**: for a face-disjoint set of paths with B3 block ends and block relays of change 0, saving = #(B3 ends) + F(∅) − F(P);
- the free-product counts as finite facts.

## 2. Corrections (apply when reading the records)
1. **E1.** Gap 1 also occurs at **V = 15** (17 census states, 16 of them from walk realA N = 14) and at **game 0** (10 states, LP = k² − 1). It is still ≤ 1 everywhere. This affects record 1 §0–§1, CLAIMS 1b and the P378 RESULT line.
2. **E2.** "At an optimal labelling" (record 1 §2, CLAIMS 1e/1f) must read "at the labelling the MILP returned". At another optimal labelling, I ≤ −W fails on 120 states, the window row is ≥ 0 on 4 and one B1 is +1. These are "there is an optimal labelling with …" statements.
3. **E3 — (A) and (B) as stated.**
   - "(A) holds by definition" (record 4 §4) covers only paths with one window end and no window relay. W–W paths (643) and window relays (two-port chain change up to +2) are not covered.
   - "(B) F(∅) − F(P) ≥ #window ends" for a maximum set is **false** on 9 states (no maximum set is additive), and some maximum set fails on 48.
   - Every failure: two paths whose priced windows are adjacent (they share a singleton). Distance 1: 163/163 pairs sub-additive. Distance ≥ 2: 703/703 additive.
4. **E4 (table wording, record 3).**
   - "B0, B1 +1 per port": B1 with three priced ports gives +1, not +3. Irrelevant to paths.
   - The B2 corner-pair costs are sample frequencies, not table facts. In the table every X–Y pair is 0 for one key and +2 for another.
   - Locally over-full window types are exactly W1/2, W2/1, W2/2, W3/0.
   - Relay windows also include W2/0 and W3/0. The relay test in the code is "≤ 0 at some σ", not "= 0".
   - B3 blocks also qualify as relays (X–Y change 0).
5. **E5 (record 4 §0, §2, CLAIMS 4b).** "No lemma over window keys alone" is overstated. On the data the keys of W(s−2..s+2) decide the chain change exactly (690 contexts, none mixed). The correct statement: the window's own key, or a radius-1 lemma with free outer bits, is not enough, and **over free key combinations no radius-≤3 key lemma exists** (276 interior combinations stay undecided). The failing configurations are genuinely realisable (25/46 seen in real 10-vector samples). Realisability between consecutive windows (4 shared labels) must enter any finite proof.
6. **E6 (record 4 §1).** The saving identity needs face-disjointness, B3 block ends and block relays of change 0. It does not use the restriction property of μ₀; the "hence" there is a non-sequitur, though harmless. Also: "decidable from W(s−2..s+2) and μ₀" is evidence only, μ₀ is never unique (2–32 optima), and the radius-1 count 21,327 depends on which μ₀ is used.
7. **E7.** The P380 prereg says ν\* uses ≤ 6 facets; the run used `--maxl 5`.
8. **E8 (reproducibility).** Not reproducible from the shipped command lines:
   - 1c (comparison file not shipped);
   - 1g (label-free code not in census378.py);
   - 2b–2d (`greedy379.py` main never calls `lspm` and has no augmentation driver);
   - 3d (`p380_local_def.py` has predicates only);
   - 4b–4d (`p381a_window_lemma.py` uses `base`, `OPT`, `Lprof`, `Rprof`, which are never defined, and `seg_test` leaves the outer σ of a neighbouring W(1)/W(k−1) free).

   The referee reproduced everything except 1c's file and 2b independently. **Rule from now on:** every claim's numbers come from a script with a driver and a logged command line.

## 3. Safe to build on / not safe
**Safe:**
- the saving identity, the table facts and the structural fact (W = W′ − σ_l − σ_u, Σ(σ_l + σ_u) = k);
- the reduction of the open part to window-chain statements;
- the free-product counts.

**Not safe:**
- (B) for maximum sets;
- the local end-window test;
- "(A) by definition" beyond single-window-end paths;
- "radius 2 plus μ₀" as a lemma;
- "gap 1 only at V = 17";
- "I ≤ −W at the optimum" as a property of every optimal labelling.

## 4. The target, as the referee recommends (holds on all data)
game ≤ 0 ⟸ U0 ≤ 0, or the following three statements hold.

A **partner path**:
- has ≤ 4 shared facets;
- has ends that are B3 blocks or chain-over-full window ports (F(∅) − F({p}) = −1);
- has relays that are blocks with change 0, or windows with change ≤ 0 at some σ.

The statements:
- **(A′)** Every partner path P has F(∅) − F(P) ≥ #window ends(P). On data: all 4,954 local paths in U0 > 0 states. A proof is needed for W–W paths and window relays.
- **(B′)** If the priced windows of different paths are pairwise ≥ 2 apart, the window parts add. On data: 703/703 pairs, and all chosen ν_sep sets.
- **(C′)** U0 ≤ 2·ν_sep, where ν_sep is the maximum number of face-disjoint partner paths whose priced windows are pairwise ≥ 2 apart. On data: 2,362/2,362; ν_sep = ν_loc on 2,353.

The hand proof of (A′)/(B′) must use the singleton competition between neighbouring windows (the structural fact). Any finite part over window keys must bring in realisability between consecutive windows.

## 5. Next steps
1. **(Fable, after the reset) P381:** prove (A′), (B′), (C′), starting from the structural fact. (B′) and the single-end case of (A′) look closest to finite. (C′) is the global part.
2. **(Opus, optional, small) P382:** a realisability table for consecutive window pairs, i.e. which pairs of window keys (plus the shared-singleton status) occur in real 8-vector configurations. The referee found that only 40% of free pairs occur. Then retest the radius-1/radius-2 key lemmas on realisable pairs only. If a radius-2 lemma holds over realisable contexts, (A′) becomes a finite check. Every number must come from a script with a driver (E8).
