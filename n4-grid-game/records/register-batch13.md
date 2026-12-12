# Batch 13 cold review — outcome register (P385–P389, plus P390 and one check; 2026-12-11, 19:15 PT, Opus 5.5)

This register wins over the P385–P389 records; each record now carries a correction header pointing here.

- **Part A (P385, P386):** reviewed cold by a separate Opus 5.5 session on its own 14,917 states (k = 5–7, mostly 6). It had no access to math-lab, so census numbers are "consistent, not rerun". Report: `claude/results/topdeg-batch13-coldreview-REPORT-2026-12-12.md`.
- **Part B (P387–P389):** reviewed cold from the package `batch13-review-2026-12-11-pkg.zip` (4fc83d99…3ca8). The referee used own code and reran every shipped command line. Report: `claude/results/topdeg-batch13-coldreview-REPORT-B-2026-12-11.md`; also `math-lab/REPORT-batch13-referee-2026-12-11.md` (0501d06d…3502). Code: `math-lab/referee-batch13-2026-12-11.zip` (69e057e9…e5a3), unpacked in `math-lab/referee-batch13/`.

## 1. Safe to build on (PROVED)
- **P385 faces-and-runs form:** game = U0 + the best total over face-disjoint connected structures. game_m is the same with structures of ≤ m facets.
- **P386 Lemma 1:** U0 = n₃ − n₁ − 2n₀ + Σ_R e_R − 1. It holds because the unpriced block cost is c − 2 for c ≤ 3, and a B4 costs 0, like a B2.
- **P386 Lemma 2:** (C″) U0 ≤ 2ν₄ implies game ≤ 0.
- **P386 Lemma 3 (parity):** U0 ≡ Σ_H ι + k (mod 2). The step "no alternating 6-cycle at τ = 0" is now proved: a face cycle carries at most 3 tile facets plus 2 singletons. There is also a second proof from table facts alone.
- **Parity rule:** a structure's change is even unless it prices all four ports of a B2 or both ports of an exception window. This rests on the block-table read-off, which is confirmed on all rows seen.
- **(L_iso) ⇔ U0 ≤ n₃^ni + 1**, where n₃^ni counts the B3 blocks with a shared port.
- **(L_iso) ⇔ "unpaid at unbounded distance = 0".** This is trivial: max-flow = min(demand, supply).
- **Narrow no-go:** face types, shared facets and the tables alone cannot prove (C″). Changing a port-free B2 into a B3 at a tight state gives game 1.
- **P387 §2, stronger than claimed:** b and the other five targets are not even *functions* of the non-game single-pair counts. Exact 2-row certificates show this. With the full real index (+3,000 realA states) the nullities are 58 / 64, and nothing else changes.

## 2. Refuted or overstated
- **R1 (most important) — the radius-2 matching lemma is FALSE for real paths, and no fixed radius works.**
  - Real counterexamples exist at k = 7, 8, 9 for radius 2, and at k = 10, 11 for radius 3.
  - The clean k = 7 case (N = 16, decimal coordinates) has five isolated B3 filling column 7; within radius 2 they reach one run of capacity 2. It needs 3 free units.
  - **Rebuilt with exact signs and our own drivers: reproduced** (`math-lab/p390/check_ce391.py`, log `p390/out/check_ce391.log`).
  - (L_iso) holds there with slack 14. So the counterexamples refute the *lemma*, not (L_iso).
  - The census missed this because at k ≤ 7 a radius-2 box covers most of the grid.
- **R2.** The matching lemma would not imply (L_iso) even if true: it drops run demands (e_R > 0). Its "capacity e_R" should read −e_R, per run.
- **R3. (L_iso) is not "the first half" of a proof.** The second step P386 states (n₃^ni + 1 ≤ 2ν₄) fails on ≥ 952 census states and on 11,637 of the part-A referee's states. **The target stays (C″).**
- **R4.** P386's "no law inside the face graph at all" is overstated; only the narrow no-go above is proved.
- **R5.** P387's conclusion "drop identity-type arguments" is overstated.
  - Only identities *without* upper features were tested.
  - A nonnegative discharging certificate (upper counts allowed) is the relevant test. The referee's floating-point LP for it is infeasible on real data, which is evidence only.
  - Identities over multi-pair or run features remain untested.

## 3. Corrections (wording and bookkeeping)
- **E1 (third time).** Isolated B3 are **boundary blocks, not hexagram pairs**.
  - Census (P390, matching the referee): row 1 15,539 (47 %), column k 15,390 (47 %), corner B(1,k) 1,994 (6 %), interior **0**.
  - Only 136 have no port at all, and those sit on the boundary too. Random states: 3 interior of 33.
  - The part-A referee saw "row 1" because its states were mostly k = 6. On the census both ends of the path carry the mass, and column k dominates at k = 7.
- B4 blocks exist (12,722 in the census). CLAIMS §0's "c ≤ 3" was wrong.
- P389: 32,975 = 32,971 isolated B3 + 4 run-demand units, on 11,319 + 4 states.
  - R(+2,−2) serves 0.12 % of demands, not 15–35 %.
  - Rule (c) was chosen after seeing random #30, so its 32/32 is not a held-out test.
  - CLAIMS said P389 omits run demands; the code includes them. Removing them changes only 330 → 326 and 11,339 → 11,335.
- P388:
  - the Euler identity is a definition, not a finding;
  - the forest property also holds on 3,069 non-tight states;
  - the D = 0 column carries no information;
  - the addendum's failed k = 6 prediction (41 %, not "most") was not reported.
- P387:
  - the prereg's probabilities were Σc 40 %, b 20 %, n₃^iso 10 % (misattributed in the record);
  - 34 of the "43 of 110" relations hold vacuously;
  - prereg step (3) was skipped, not "not applicable";
  - `null387b.py` does not certify its column basis (harmless; the referee's certificates close it).
- P385:
  - "≤ 5 facets" holds only within the ≤ 6-facet search on 9 states;
  - "164 of 165 entries" has no defined unit;
  - "the two columns agree" is an observation;
  - the walk states were not stored.

## 4. Evidence only (unchanged status)
- (L_iso) on all data and on all adversarial walks of both referees; it never failed.
- (C″) and game ≤ 0 on the census (k ≤ 7), the kill family and both referees' states (k ≤ 7). At the time of this register no adversarial test of (C″) or game ≤ 0 at k ≥ 8 existed; P391b and P392 (unreviewed) came after.
- **The "cross" rule (part-B referee):** pay each isolated B3 from sinks in the same grid row or column, at any distance, run demands included, plus 2 free units.
  - It passes all data and all 629 stored search states (k = 7–11).
  - It survived about 3.3 M adversarial steps at k = 6–10 without needing more free units than unbounded payment.
  - Still evidence only. A simpler "same row or column run only" rule broke in 90 s.

## 5. Where this leaves the proof
- **Target:** (C″), i.e. game ≤ 0, through Proposition R.
- **Needed input:** a realisability fact. Face data plus tables provably cannot suffice.
- **Where the data put the extra mass:** boundary B3 blocks at both ends of the path, in row 1 and column k.
- **What is now known not to work:**
  - partner-path and fixed-radius decompositions;
  - single-pair-count identities without upper features;
  - "(L_iso) + a small second step".
- **(L_iso) and the cross rule** are useful side laws; either could be the realisability input. Neither is a proof plan by itself.
