# REPORT — cold review of Theorem L (k far adjacent pairs cost at least k units), n = 4, 2026-12-03

Referee: Claude (Fable 5.2), independent session. Input: `review-L-2026-12-03.zip`. I did not see how the claims were produced.
Everything below was re-derived or re-run here; my code, logs and proof files are in `review-L-referee-code-logs-2026-12-03.zip`
(`code/`, `logs/`, `cert/`, plus `notebook.ipynb` and `log.md`, the automatic record of every cell I ran, including the inline cells).

Tools: Python 3.13.18, python-sat 1.9.dev25 with its bundled CaDiCaL 1.5.3 (`Cadical153`), Glucose 4.1 (`Glucose4`), MiniSat 2.2 (`Minisat22`);
drat-trim, GitHub marijnheule/drat-trim commit 2e3b2dc (2024-11-25), compiled with gcc 13.3.0 -O2. Machine: 2 cores.

## Verdict in one paragraph

**No error found. Theorem L is established as a computer-assisted theorem, conditional on Lemma A1-OM.** The hand reduction (L2, L3, L4) is
correct; I closed its gaps by proof and by a mechanical check. The one computer step (L1, "CROSS <= 40") is confirmed by my own encoder with three
solvers, the author's DRUP proof passes drat-trim, and the CNF says what L1 says. It is not a hand proof: L1 has no human-readable proof.
For k = 2 the statement is **not new** (Theorem C5 gives the same bound 2V - 14 under weaker gap conditions); the new content is k >= 3.
Two things came out stronger than claimed: gaps >= 6 suffice for the r = 3 argument, and the gaps >= 4 version (L5) now has a verified proof file too.

## Item by item

| # | Item | Status | What I ran |
|---|---|---|---|
| 1 | Own encoder from CLAIMS section 0 | **CONFIRMED** | `code/lenc.py`; `logs/item1_validation.log` |
| 2a | L1: CROSS >= 41 UNSAT on the ten-point constraint sets | **CONFIRMED** | `logs/item2_L1_core.log` |
| 2b | DRUP proof against the CNF | **CONFIRMED** (drat-trim: VERIFIED, backward and forward) | `logs/item2_cert.log` |
| 2c | The CNF says what L1 says | **CONFIRMED** | `logs/item2_cert.log` |
| 2d | 44 without GP; SAT without (R); SAT without GP | **CONFIRMED** | `logs/item2_L1_core.log`, `logs/item2_item5_windows.log` |
| 2e | Relabelling claim (other positions, cycle lengths, wrap-around edge, adjacent windows) | **CONFIRMED** (proof + 320 placements) | `logs/item2_relabelling.log` |
| 3 | L2, L3 | **CONFIRMED** (hand proof for L3; exhaustive enumeration for both) | `logs/item3_L2_L3_enumeration.log` |
| 4a | L4 reduction, line by line | **CONFIRMED** | section "L4" below; `logs/item4_reduction_syntactic.log` |
| 4b | Theorem on full models, two pairs | **CONFIRMED** | `logs/item4_full_models.log`, `logs/item45_direct.log` |
| 4c | Theorem on full models, three and four pairs | **CONFIRMED in split form**; the single-instance run: **COULD NOT CHECK** (no answer in 16 + 8 min) | `logs/item4_k3_parts.log` |
| 4d | Real configurations, three pairs at V = 27: no value above 54 | **CONFIRMED, but a weak test** (largest absolute value of S found: 16) | `logs/item4_real_configs.log` |
| 5 | L5: count for gaps >= 4; smallest gap | **CONFIRMED** (count right; r = 2 lemma now with proof file). Smallest gap by this method: 4 | `logs/item2_item5_windows.log`, `logs/item5_r2_cert_and_reduction.log`, `logs/item45_direct.log` |
| 6 | L7 cheap rows (no GP 20 / 21; arcs 18 / 19) | **CONFIRMED** | `logs/item6_L7.log` |
| 7 | Is Theorem L proved? | **Computer-assisted, conditional on A1-OM.** Not new for k = 2 | this report |

### 1. Own encoder — CONFIRMED
`code/lenc.py` (written from section 0 only): sign function on sorted 4-sets, alternating extension, (R), GP (240 clauses per six-set), twists,
facet tuple (i, i+1, j, j+1) with i < j and the wrap edge written (V-1, 0), slot values, plus a plain evaluator that uses no clauses.
- Real configurations (points of R^3 lifted by a last coordinate 1; Gaussian, moment curve, shuffled moment curve; V = 8..12, |U| = 2, 3, 4,
  all h! orderings): 180 cases, **0 with unequal ordering sums**; (R) and GP hold on every 5-/6-set. Random sign functions fail the same test
  in 26 of 50 cases, so the test can fail.
- (R)/GP clause blocks against the evaluator: 25,200 comparisons, 0 mismatches.
- Slot literals of my encoder and of `rad.py`'s `fan(u, N, 1)` (through its clauses) against my evaluator: 7,200 slot values at V = 9 and
  15,360 at V = 12, wrap-around facets and twists of size 0, 1, 2, 4 included: **0 mismatches for both**. `rad.py`'s fan is section 0's fan.

### 2. L1 — CONFIRMED
- The family in `cross_mus_seed3.json` is 7 five-sets and 17 six-sets inside {19, 20, 0, 1, 2, 8, 9, 10, 11, 12} = y-2 .. x+1, z-1 .. w+2, as claimed.
- My encoder, variables on the 16 window points only, 112 terms (4 fans x 4 states x 7 slots): **CROSS >= 41 UNSAT** with CaDiCaL 1.5.3,
  Glucose 4.1 and MiniSat 2.2, with two cardinality encodings (sequential counter, totalizer); **CROSS >= 40 SAT**, model re-evaluated without
  the solver (CROSS = 40, constraints hold). Without (R): SAT, model has CROSS = 44. Without GP: SAT, CROSS = 44.
- Maximum of CROSS with all 5-/6-sets of the 16 points: no constraints 44, (R) only 44, GP only 44, **(R) + GP 40** (two solvers agree at each step).
  The sign-pattern bound is 44 = 4 fans x (3 slots that contain z or w, at most 1 each, + 4 plain slots, at most 2 each).
- Proof file: `drat-trim cross_seed3.cnf cross_seed3.drup` -> **s VERIFIED** (1,570 of 2,241 lemmas in the core); with `-f` also VERIFIED.
  Re-running `fxcross.py cert` reproduces the CNF and the proof byte for byte. My own instance has its own proof, also VERIFIED
  (`cert/cross_r3_ge41_own.cnf/.drup`).
- The CNF says what L1 says: its first 14 clauses are (R) on the 7 five-sets and the next 4,080 are GP on the 17 six-sets, identical as clause
  sets to what my encoder writes. For the remaining 29,457 clauses (fan definitions + cardinality) I fixed all bracket variables to a sign
  function and asked whether the rest is satisfiable: on 400 sign functions (CROSS from -14 to 44, 17 of them >= 41) the answer was "satisfiable"
  exactly when my evaluator gives CROSS >= 41. Reading `fxcross.build`: P and not-M literals of the cross slots, bound T + nM, nM = 112: correct.
  Remark, harmless: the CNF defines all 17 slots of each fan, so 161 bracket variables occur, some outside the 16 points; they are unconstrained.
- **Relabelling.** Proof: brackets are alternating; (R) on a 5-set is invariant under every relabelling (a permutation multiplies the five
  circuit signs by one common sign); GP likewise; a facet tuple is always "edge, edge", each edge in cyclic direction, so a bijection that keeps
  the cyclic order of the 16 points changes it by an even permutation at most, and the substitution g[t] -> u+1 commutes with it. Hence slot
  values, (R) and GP are invariant under **cyclic-order-preserving** bijections. Test: the family mapped run-to-run to every placement at
  V = 16, 17, 19, 22 and 40 placements at V = 30 (320 in all; the wrap edge inside run A or run B, a pair lying on the wrap edge, adjacent
  windows at distance 0, even V): **CROSS >= 41 UNSAT and CROSS >= 40 SAT in all 320**; also with the two pairs exchanged (5 of 5).

### 3. L2 and L3 — CONFIRMED (no (R), no GP needed)
- **L3, by hand.** A slot of the fan of u has four brackets: lg on {u-1, u, j, j+1} and s_1, s_2, s_3 with one point replaced by u+1.
  Twisting at u+1 (partner of y) keeps lg and flips all three s_t; twisting at u-1 (partner of x) flips lg and the two s_t that contain u-1.
  A nonzero value needs lg = -s_1 = -s_2 = -s_3; after either twist this fails. So the value is zero in at least one partner state.
  A twist at a point outside {u-1, u, u+1, j, j+1} touches none of the four brackets. Enumeration: every slot of every fan at V = 13 and
  V = 21, both partner positions, all 16 sign vectors: 15,168 cases, never nonzero in both states.
- **L2.** The six own slots are exactly the two end triples of Theorem C1 (weak point 3: yes). Exhaustive over all sign vectors of the
  brackets involved: each triple has 2-state sum <= 2 (9 brackets, 512 vectors), all six own slots <= 4 (17 brackets, 131,072 vectors);
  the same at five other positions, including the pair on the wrap edge. So the average over the two partner states is <= 2 for **every**
  sign function, which is more than "CHECKED for two pairs".
- Slots whose edge contains z or w: at most one of the four states is nonzero (4-state maximum 1); plain slots: 4-state maximum 2.

### 4. L4 (the theorem) — CONFIRMED
Line by line:
1. S equals every ordering sum (A1-OM, given), hence the average over the k! 2^k pair-block orderings. Fine.
2. For u in P the twist set is (partner or not) united with the pairs listed before P. The restricted state (partner in/out, Q before/after P)
   is uniform on four values: the internal order of P and the relative order of P and Q are independent fair coins. Sums over different Q
   need only linearity. Fine.
3. Slot counts, both fans: 3 own, 7 cross per other pair, V - 7k outside. Fine (the fan of y has own slots y+2, y+3, y-3; the fan of x has
   y+3, y-3, y-2).
4. Outside slots are plain: every edge that contains a point of a pair Q lies inside Win(Q). An edge that straddles a window boundary
   contains no pair point. So L3 applies: average <= 1/2 each, total <= k(V - 7k).
5. Own slots: their five points lie in Win(P), no other pair there; L2 gives <= 2 per pair.
6. Cross slots towards Q: their five points lie in Win(P) and Win(Q), so no third pair is seen; average for {P, Q} is CROSS/4 <= 10.
7. Arithmetic: k(V - 7k) + 2k + 10 k(k-1)/2 = kV - 2k^2 - 3k, and f_b(2k) = kV - 2k^2 - 2k. Correct. Lower bound by chi -> -chi. Correct.

Mechanical check of steps 2-6 (`logs/item4_reduction_syntactic.log`): on 73 placements (k = 1..5, V = 9..45, all gaps >= 6, random rotations)
every fan has exactly 3 + 7(k-1) + (V - 7k) slots of the three kinds, own and outside slots contain no point of another pair, and the four
bracket literals of each slot are **syntactically identical** across all states that the argument says do not matter.

Full models (no Lemma A1-OM used; the inequality is about the sum over the states, for every sign function with only the relabelled
7 five-sets + 17 six-sets per pair of pairs):
- **Two pairs**, V = 19, 21 (two positions), 22, 25, and the adjacent-window cases V = 16, 17: "state sum >= 4(2V - 14) + 1" **UNSAT**,
  "= 4(2V - 14)" **SAT** with all eight pair-block ordering sums re-evaluated; two cardinality encodings x two solvers agree. With the family
  dropped: SAT at +1. So the reduction is exact: these few constraints give 2V - 14 and not less.
- Direct form at V = 19: (R) on every 5-set + GP on the 17 six-sets, all 8 pair-block orderings >= 25 = 2V - 13: **UNSAT** (two solvers);
  >= 24: SAT. "UNSAT at 2V - 13 with all GP" follows, since all GP is a superset of these constraints. I did not run the all-GP instance itself.
- **Three pairs** V = 27, V = 29 and **four pairs** V = 36, split into parts that partition all (slot, state) terms: each cross part
  <= 2^(k-2) * 40 (UNSAT one above, SAT at the value), each pair part <= 2^(k-1) * (4 + 2(V - 7k)); the part maxima add up to
  2^k * 54, 2^k * 60, 2^k * 100, the Theorem L bounds. At V = 27 "state sum = 8 * 54 = 432" is SAT in one instance (all 48 ordering sums
  equal 54 in the model). "State sum >= 433" in one instance: **no answer** after 16 min (four runs) and 8 min (one run); COULD NOT CHECK in
  that form.
- Real configurations (weak): 8,000 samples and 64,000 hill-climbing steps at V = 27, three pairs: largest |S| = 16, bound 54. All 48
  pair-block orderings agree. This cannot detect an error of a few units; it only shows no contradiction.
- Weak point 5: no conflict with exact values on record (V = 21, two pairs: bound 28, the author's recorded maximum 27, not recomputed; V = 13: see item 5).

### 5. L5 and small gaps — count CONFIRMED; smallest gap for the method is 4
- r = 2 windows (12 points, 5 cross slots per fan), all (R) and GP inside: maximum CROSS = **24**; no GP 28; no constraints 28
  (V = 17 (0,1,7,8), V = 19 (0,1,8,9), and adjacent windows V = 17 (0,1,6,7)). New here: a proof file for "CROSS >= 25 UNSAT"
  (`cert/cross_r2_ge25.cnf/.drup`, Glucose 4.1), **drat-trim: VERIFIED**.
- The author's count is right: per pair the 2(V - 5k + 1) non-cross slots contain the two end triples (2-state sum <= 4) and plain slots
  (<= 1 each), so <= V - 5k per pair after averaging; cross <= 6 per pair of pairs; total kV - 2k^2 - 3k. Mechanical check on 60 placements with
  gaps >= 4: classification and state dependence as required, and no end-triple slot is a cross slot. **So Theorem L for all gaps >= 4 has the
  same status as L4** (computer-assisted, conditional on A1-OM), with my proof file in place of the author's solver-only run.
- Smaller slot sets lose the unit: with only the ten points (4 cross slots per fan) the maximum is 18 against a pattern bound 20 (deficit 2,
  half a unit of S), in all four ten-point shapes; r = 1 (8 points): 12 = pattern bound, no deficit. The constraints of L1 live on ten points,
  but the slots that pay the unit include the plain slots next to them.
- Free gap 3: windows of radius 2 overlap the neighbour's end triple, so the disjoint count is not available. A joint local maximum for two
  pairs (end triples + r = 2 cross slots, 13 points, all (R) + GP) is 32 = exactly what the bound needs; so two pairs keep the unit at gap 3
  (as Theorem C5 says). For three or more pairs with gaps 3 this is **not** a proof: one triple would be used twice. L7 (V = 15, gaps 3, 3, 3)
  gives 18 = f - 3 there, so the bound holds in that one case.
- Free gap 2: the joint local maximum is 28 against the needed 24; free gap 1: 24 against 16. The local method cannot give the bound there.
  The bound itself is not refuted: V = 13, two pairs, (R) + GP on every 5-/6-set, all 8 pair-block orderings: largest K is 11 at gap 3,
  **12 = 2V - 14 at gap 2**, 11 at gap 1 (`logs/item45_direct.log`).

### 6. L7 — CONFIRMED (cheap rows)
V = 15, U = (0,1,5,6,10,11), 48 pair-block orderings, (R) on every 5-set: no GP: >= 20 SAT (sums 20, 21 in the model), >= 21 UNSAT
(CaDiCaL and Glucose); GP on the 1,365 six-sets inside the three 11-point arcs (my list equals `fam_V15_arc11.json`): >= 18 SAT, >= 19 UNSAT.
Not re-run: "miss1: 17 UNSAT" (1,368 s in the author's log) and "all GP, one ordering: 16 SAT".

## 7. Is Theorem L proved?

**Computer-assisted, conditional on Lemma A1-OM.** Precisely:
- Proved by hand (and re-checked here): L3; the relabelling invariance; the reduction L4.
- Proved by finite exhaustive enumeration: L2 (131,072 sign vectors).
- Computer only: L1 (one unsatisfiable CNF; proof file verified with drat-trim; CNF checked against the statement). No hand proof exists.
- Taken as given: Lemma A1-OM. I did not review it. Bounded sanity check only: at V = 8, 9 (one pair) and V = 9 (two pairs) no uniform
  chirotope with (R) has two different pair-block ordering sums (316 runs, 0 satisfiable; without GP 112 are satisfiable). V = 10 did not finish.
  For real vertex maps A1-OM is not needed.

Gaps in the hand argument as written in CLAIMS, all closable (closed above):
1. "Order-preserving relabelling" is the wrong word. When a run contains the edge (V-1, 0) the label order is not preserved; what is
   preserved, and what the proof needs, is the cyclic order. The invariance then follows from alternation as in item 2.
2. L4 never says why outside slots are plain, nor why an edge straddling a window boundary is harmless (step 4 above).
3. L4 uses that own slots do not see other pairs; L2 states it only as a hypothesis on the window.
4. L2 is quoted from Theorem C1; the identification "six own slots = the two end triples" is asserted, not shown (it is true).
5. L1 is certified at one labelling (V = 21, (0,1,9,10)); the general statement rests on gap 1.
6. The uniformity of the restricted state is asserted without the one-line reason (two independent fair coins).

Wording that overstates or misleads:
- "PROVED-SKETCH + L1" for Theorem L should read "computer-assisted (L1 has no hand proof), conditional on A1-OM".
- "k pairs cost at least k units" is relative to f_b(2k). For k = 2 it is **not new**: Theorem C5 already gives |S| <= 2V - 14 for free gaps
  >= 3 with one >= 4, a wider range than gaps >= 7. For k = 1 it is the one-pair bound V - 5 that the end triples give. New: k >= 3.
- The bound is not claimed sharp and is not sharp for k = 2 from V = 13 on (record: f - 3; my V = 13 run at gap 3 gives 11 = f - 3).
  The SAT models at exactly the bound in item 4 satisfy only the local constraints; they are not chirotopes.
- "All gaps >= 7" is more than the argument needs: it works for gaps >= 6 (adjacent windows; solver-tested at V = 16, 17, mechanical check also at V = 24 with three pairs), and with r = 2 for
  gaps >= 4.
- `prereg2.txt` (P12) says r = 2 "needs gaps >= 5"; gaps >= 4 suffice (adjacent windows tested), as the CLAIMS text says.
- L1 "2,240 lemmas": drat-trim counts 2,241 (the empty clause). Immaterial.
- L1's "independent runs at V = 25, V = 22": I did not re-run those two; the relabelling test covers them.

## What I did not do
- No review of Lemma A1-OM. No hand proof of L1.
- The single-instance k = 3 UNSAT run (no answer); the all-GP instance at V = 19 or 21; the expensive L7 rows; the author's notebook cell 17
  (L6) was not re-run (my own check: 9 real configurations at V = 27, all 48 pair-block ordering sums equal).
- Joint local test at free gaps 5 and 6 (stopped for time; covered by the disjoint count).
- Real configurations near the bound: none found, so the sampling says little.
