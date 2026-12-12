# Batch-12 cold review — outcome and corrections register (P382–P384) (2026-12-11, 15:56 PT by the clock tool, Opus 5.5)

Referee report: `claude/results/topdeg-batch12-coldreview-REPORT-2026-12-11.md` (math-lab `REPORT-batch12-referee-2026-12-11.md`, SHA256 1a08b951…b78f). Referee code: `math-lab/referee-batch12-2026-12-11.zip` (SHA256 49600690…4aa6, matches the report's §9), unpacked in `math-lab/referee-batch12/`. All 85 files pass the zip's own SHA256SUMS. `sh run_all.sh` takes about 8 minutes on one core (python3 with numpy, scipy, python-sat; a C compiler). Package reviewed: `math-lab/batch12-review-2026-12-11-pkg.zip` (SHA256 9579a4fe…1e54). **This register wins over the P382–P384 records where they differ.**

## 1. Verdicts
| claim | verdict |
|---|---|
| 1a pair table 6,662 / 1,418 | **CONFIRMED, stronger.** An exhaustive C enumeration with no SAT solver agrees key by key. "Cannot occur" is now a 6-label statement: all 35,426,304 compatible 6-label pairs amalgamate to 8 labels. All 6,662 "can occur" pairs were realised by real vectors, so Goodman–Pollack is only a cross-check |
| 1b witnesses, data, random checks | CONFIRMED (own random sample: 2,162 pairs, none outside the table) |
| 1c undecided counts | CONFIRMED by rerun of the shipped driver; not recomputed with own code. They are counts in the relaxation with hard outer bits, not a geometric statement |
| 1d 200/200 joint SAT, 170 realised | CONFIRMED; 22 more realised (192/200) |
| 1e same 5-window context gives −1 and +1 | CONFIRMED WITH FIXES: own extensions 45/60 (package seed: 34/60). Holds at radius 2 for real paths. The answer **is** an exact function of the window's run (E2) |
| 2a automaton conventions and closure | CONFIRMED; a differently built own automaton gives identical outcome sets |
| 2b one port ±1; two ports −1, 0, +2 | **CONFIRMED — PROVED by hand** (§2 below). The pair table is not needed |
| 2c (B′) false | CONFIRMED WITH FIXES: "34 classes" = 17 classes × 2 distance bins; every non-additive case has both windows in **one run**; across runs additivity is a theorem (E4). 29/34 now realised |
| 3a definition; route ≤ 0 on 2,362 | CONFIRMED (own implementation agrees) |
| 3b 16 kills, 9 realised, game −1, LP 35 | CONFIRMED, exact (two game solvers; LP with a rational dual certificate). The 16 are **one family** from one walk (E7) |
| 3c B1 three-port +1, tree optimal, net −2 | CONFIRMED WITH FIXES: W(3) is a window **relay** (change 0), not a tree end; the quoted per-window costs depend on a μ tie (E5) |
| 3d existence form false; game ≤ 0 not refuted | **CONFIRMED, stronger:** on all 16 kill states **no face-disjoint family of paths or cycles of any length or type** reaches ≤ 0; every labelling with cost ≤ 0 uses a B1 with three priced ports |
| P384 walk bookkeeping | CONFIRMED (sums). Walks are time-limited, so move counts are not exactly reproducible |

**Nothing is refuted and no number is wrong.** No state with game > 0 anywhere.

## 2. New results the referee proved (reviewed; safe to build on)
Write W′(x,y) = W(x,y) + x + y with x = σ_l, y = σ_u. Four table facts, checked over all 239 (key, priced set) entries of the reviewed window table:
- **(T0)** W′ depends on x only if Sl is on the cycle, on y only if Su is (the reviewed structural fact).
- **(T1)** W′ ≡ c + [Sl]·x + [Su]·y (mod 2), except the two-port entries of the keys `a3,b4|Sl,Su|Xup,Ylo` and `a4,b3|Sl,Su|Xup,Ylo`.
- **(T2)** one priced port: Δ = W′(priced) − W′(∅) is ±1 in every entry (96/96).
- **(T3)** two priced ports: Δ ∈ {0, 2} entrywise (19/19), except those same two keys, where Δ = ((2,0),(0,−1)).

Consequences, all proved:
1. **Run lemma.** Cut the window row at every singleton that is not on both neighbouring cycles. The row minimum is F(P) = −k + Σ_runs M_run(P), a sum of **independent run minima**. Pricings in different runs add exactly; the chain change of a port depends only on the keys of its own run (and whether the run touches a chain end).
2. **Run parity.** Inside a run every μ gives the same parity of cost. Pricing one port flips it.
3. **2b (single-window lemma).** One port: change exactly −1 or +1. Two ports on one window: 0 or +2, or −1, 0, +2 for the two exception keys.
4. Bounded radius cannot decide anything even in the relaxation: key `a3,a4,b4|Sl,Su|` can repeat and carries information through any radius.

## 3. Corrections (apply when reading the records)
1. **E1 (P382 §0).** "Real sampling sees about a third … which is why the referee's sample gave 3,227" is a non sequitur: the batch-11 referee's 3,227 came from a larger, different sample. Every sampled count is just a lower bound on the exact 6,662.
2. **E2 (P382 §0, "No finite local rule …"; CLAIMS 1e).** Proved for real paths only at radius 2, and for every radius only in the pair-table relaxation. The answer is an exact function of the window's **run**. Do not read this as "run-level or transfer-matrix arguments are hopeless".
3. **E3 (P382 §4).** "The hand route stands as the batch-11 register §4 states it" is stale; P383 and P384 replace it.
4. **E4 (P383 §0–§1, CLAIMS 2c, prereg).** "34 non-additive classes" = 17 distinct (|A|, |B|, d1, d2, d12) classes, each in both distance bins. Missing positive statement: all non-additivity is inside one run; across runs additivity is exact. So (B′) is false within a run and **true** across runs.
5. **E5 (P384 §0, §2, CLAIMS 3c, prereg).** The tree is a spider centred at B1(3,5) (+1), with legs to B3(2,5) and B3(3,6) and a third leg through the window relay W(3) (each port alone +1, both 0) to B3(2,4). Accounting: −3 (B3 ends) + 0 (window row) + 1 (junction) = −2. The quoted W1/1 / W2/1 / μ₃ changes hold for one of 16 tied U0-optimal μ vectors only.
6. **E6 (P384 §0).** "Failed in three independent ways" is overstated: P382 refutes bounded-radius end tests, P383 refutes (B′) within a run, and only P384 refutes the existence form. The true and stronger statement is the 3d verdict above.
7. **E7 (CLAIMS 3b).** The 16 kill states are neighbours from one walk with one optimal shape: one family.
8. **E8 (P382 prereg RESULT (2)).** The 16 % reduction and the batch-11 referee's 276 are in different units; the "FAILED" verdict stands.
9. **E9 (reproducibility).** The P384 walks are time-limited (480 s), so their counts depend on machine speed; the `.cmd` files use the kernel's interpreter path.

## 4. Safe to build on / do not conclude
**Safe:** the pair table (both sides); 2b; the run lemma and run parity (with the two exception keys); the B1 row (1 port +1, 2 ports +2, 3 ports +1) and the B2 four-port row (three priced +1, four priced +1), i.e. *sub-additive junction faces*; game = LP − k² (tight) on the kill family.

**Evidence only:** route ≤ 0 on the census; the walks (game not computed on non-kill states); game ≤ 0 in general is **open**.

**Do not conclude:**
- from 1e that run-level arguments are hopeless (the row is exactly a sum of independent 2-state min-plus products, one per run);
- from 2c that the window row is non-additive in general (it is additive across runs);
- from 3b–3d that decomposition arguments are dead. What is dead is the **face-disjoint path** decomposition. Trees, or a potential that charges junction faces (B1 with three ports, B2 with three or four) at their table value, are untouched.

## 5. The picture after batch 12
The game has a clean "faces and costs" form: the faces are the blocks and the window **runs**, each with an exact cost function of its priced ports, and faces cost independently. Game ≤ 0 asks for a set of priced shared facets whose total face cost is ≤ 0 whenever U0 > 0. Paths that never share a face are not enough (P384); a working argument must let repair structures meet at junction faces, which the tables make sub-additive.
