# Batch-10 cold review — outcome and corrections register (P375–P377) (2026-12-11, 12:35 PT by the clock tool, Opus 5.5)

Referee report: `claude/results/topdeg-batch10-coldreview-REPORT-2026-12-11.md` (math-lab `REPORT-batch10-referee-2026-12-11.md`, SHA256 0006aba6…db91). Referee code: `math-lab/referee-batch10-2026-12-11.zip` (SHA256 b1534072…ab7a), unpacked in `math-lab/referee-batch10/`; `sh run_all.sh` takes about 3–4 minutes. Package reviewed: `math-lab/batch10-review-2026-12-11-package.zip` (SHA256 f25a2b8e…cd57). **This register wins over the P375–P377 records where they differ.**

## 1. Verdicts
| claim | verdict |
|---|---|
| P375 Lagrangian split | CONFIRMED (validity needs only cancelling weights; the sign law is not needed) |
| P375 block table | CONFIRMED by the referee's own exact computation over all 23,808 chirotopes; 165 keys, all single-valued, identical to `table375.log` |
| P377 Lemma I, I′ | CONFIRMED exactly (exact vertex enumeration of the one-cycle polytopes); values are integers; the 2 exceptions as stated; not needed by Proposition R |
| P377 window table | CONFIRMED by own exact computation: 956 keys, single-valued, identical to `table377w.log`, coverage complete |
| **P377 Proposition R** | **CONFIRMED — PROVED** (line by line; Lemma G re-verified as set combinatorics for k ≤ 12; 17,392 random label vectors give split LP = k² + table cost exactly; no violation of game ≥ LP − k² on 8,696 states) |
| Game evidence (2d) | CONFIRMED WITH FIXES: game ≤ 0 on all 8,696 states (referee's own game and LP); matches the authors' values on 2,290 states |
| Window locality (2e) | CONFIRMED as evidence (714/714); not used by Proposition R |
| Geometric dictionary (2f) | CONFIRMED for B3 with **no port at all** (= hexagram pair; parity identity c ≡ #ports + [chord–chord] mod 2 proved by hand and exhaustively); the record's use of "isolated" CORRECTED (E1) |
| Mutation table (2g) | CONFIRMED as evidence (389/389 and 111/111 with the referee's own game) |
| P376 | NOT CHECKED in substance (evidence, superseded by the window table) |

**Now PROVED (reviewed), under the batch 4–9 setting:**
- Lemma I and I′.
- Both local tables.
- **Proposition R: Φ_P ≤ k² + (grid game value) for every generic path, and for every uniform rank-3 chirotope on N labels. Hence game value ≤ 0 for every path ⇒ Conjecture P ⇒ R1\* ⇒ the constant 1/8.**
- The parity identity.
- A B3 with no port on its cycle is exactly a hexagram pair.

## 2. Corrections (apply when reading the records)
1. **E1 (substantive) — two kinds of "isolated" B3.** The game penalises every B3 with no **shared** port. That class is I = I_hex + I_bdry:
   - **I_hex:** a B3 with no port at all, which is exactly a hexagram pair.
   - **I_bdry:** a B3 whose ports are all partnerless. These are row-1 blocks whose only port is Xup (g₀ inside the antipodal column triangle −Δ′_{2t}), and column-k blocks whose only port is Ylo (−g_{2k+1} inside Δ_{2s−1}).

   On the tight states I_hex = 9 and I_bdry = 2,167; on every 4th stored state, 11 and 1,497. **A law about hexagram pairs alone cannot pay for the binding blocks.** Record 3 §0, §6.2–6.3 and §8, and the `iso3` counters in `game377.py` and `price375.py`, all mean the no-shared-port class.
2. **E2 — the reduction is one-way.** Game ≤ 0 ⇒ P, not conversely. On 37 stored states the game sits 1 above LP − k² (all with LP = k² − 2 and game = −1). "A proof of P = a proof that the game is winnable" (record 3 §6.1) should read: **game ≤ 0 is sufficient for P.**
3. **E3.** "Maximum game value 0 on every set" is wrong: stored max −1; device walks −5 to −29. This is the log's running-max artifact (it started at 0). **Fixed** in `math-lab/p377/game377.py` (line 140; SHA256 3fe8ca78…4990).
4. **E4.** "val01 = LP on all but 4 known states" holds only for P375's 1,018-state sample. On the full stored file the game exceeds LP − k² on 37 states. **game = 0 ⟺ LP = k² holds on all 8,696 states.**
5. **E5.** The number of checked states is 1,245 = 496 + 200 + 203 + 346, not 1,152.
6. **E6.** "600 patterns" (P375) are distinct (cycle, ι, D) patterns; the block table has 165 keys (201 log rows, because port order follows the cycle direction). Dropping D from the key causes no conflicts: it is truly D-free.
7. **E7.** Lemma I's LP optima are integers, not just multiples of ½: every one-cycle polytope with m ≤ 6 is integral.
8. **E8 (latent).** In `mutate377.py`, "B2(ports) → B3 same ports" counts partnerless ports as ports. The logged 320/320 is unaffected.

## 3. Safe to build on / not safe
- **Safe:** Proposition R and both tables as the reduction; the game as a finite target; the row-by-row dynamic-programming (transfer-matrix) structure of the game (the referee solved it exactly that way).
- **Not safe:** treating the game as equivalent to P; identifying the binding blocks with hexagram pairs; the numbers corrected in E3–E5.

## 4. Next steps (referee's order)
1. **(Opus, small) Falsification walk on the game.** Mutation or annealing walks on chirotopes, maximising (a) the game value and (b) game − (LP − k²). Any chirotope with game > 0 kills the route (P could still hold). A gap above 1 shows how loose the game is. Do this before spending more hand time.
2. **Census with I = I_hex + I_bdry**, testing candidate inequalities on each part separately. The boundary part involves only the end vectors g₀ and −g_{N−1}, so it may have a direct counting argument.
3. Only then law (L) by hand, stated as an exact inequality whose sum gives game ≤ 0.
