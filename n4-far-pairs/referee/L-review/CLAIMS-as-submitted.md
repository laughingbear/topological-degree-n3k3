# CLAIMS for cold review — Theorem L: k far adjacent pairs cost at least k units (2026-12-03, written by the Fable session)

Nothing here is reviewed. Status marks used by the author: PROVED-SKETCH (hand argument, written out below, never checked by
anyone else), CHECKED (computer only), NOT DONE. Please treat every line as possibly wrong.

## 0. Objects (everything the claims use)

- V ≥ 5 points 0, …, V−1 on a cycle (indices mod V). A **sign function** χ assigns ±1 to every 4-subset; for an ordered
  4-tuple T, χ(T) = sign of the permutation sorting T (by label) times χ(sorted T). (`rad.py`: `psign`, `Enc.lit`.)
- **(R)** on a 5-set Q = (q₀ < … < q₄): the five signs (−1)^i χ(Q ∖ q_i) are not all equal.
- **GP** on a 6-set: for every pair s of its points and the remaining a < b < c < d, the three numbers
  χ(s,a,b)χ(s,c,d), −χ(s,a,c)χ(s,b,d), χ(s,a,d)χ(s,b,c) are not all equal. (`Enc.gp`; 15 pairs × 16 clauses per six-set.)
- **Uniform chirotope with (R)**: a sign function with GP on every 6-set and (R) on every 5-set.
- **Twist.** For a set N of points, χ^N(T) = χ(T)·(−1)^{|T ∩ N|}.
- **Facets** of C(V,4): ordered tuples (i, i+1, j, j+1), i < j as in `fr.facets`.
- **Fan of u (side +1) in χ^N** (`Enc.fan(u, N, 1)`): slots j = u+2, …, u−3 (V − 4 slots; slot j is "the edge (j, j+1)").
  Let g be the facet tuple on {u−1, u, j, j+1}; lg = χ^N(g); for each of the three positions t of g with g[t] ≠ u let
  s_t = χ^N(g with g[t] replaced by u+1). The slot has **value +1** if lg = + and s_t = − for all three t, **value −1** if
  lg = − and s_t = + for all three t, and 0 otherwise. w_u(χ^N) = sum of the slot values.
- **Ordering sum.** For an ordering (u₁, …, u_h) of a set U: Σ_i w_{u_i}(χ^{{u₁,…,u_{i−1}}}).
- **Lemma A1-OM (taken as given; addendum-11 bundle, cold-reviewed 12-03):** for a uniform chirotope all ordering sums of U
  are equal; the common value is S_χ(U). For a real vertex map it is −deg of the twisted map.
- b = (V−3)/2 for odd V; law f_b(h) = hb − h(h−1)/2.
- **Pairs.** P_i = {y_i, x_i = y_i + 1}, i = 1..k, pairwise disjoint; gap = number of free points between consecutive pairs.
  U = ∪P_i, h = 2k. A **pair-block ordering** lists the pairs in some order and each pair in one of its two internal orders
  (k!·2^k orderings).
- **Windows (r = 3).** Win(P) = {y−3, …, x+3} (8 consecutive points). Slot j of the fan of u ∈ P is **own** if j, j+1 ∈ Win(P),
  **cross (towards Q)** if j, j+1 ∈ Win(Q) for another pair Q, **outside** otherwise.

## 1. Claims

**L1 (cross lemma; CHECKED, proof file).** Take 16 points = two disjoint runs of 8 consecutive points (run A around the pair
{y, x}, run B around {z, w}, each pair in positions 4, 5 of its run), with the fan and facet conventions of §0 inherited from
a cycle on which the runs are disjoint. Let CROSS = sum, over the four fans (y, x, z, w) and the four states
N ∈ {∅, {partner}, other pair, {partner} ∪ other pair}, of the values of the cross slots (7 per fan). For every sign
function on the 16 points that satisfies (R) on the 7 five-sets and GP on the 17 six-sets listed in
`fable_logs/cross_mus_seed3.json` (all inside the ten points y−2, y−1, y, x, x+1, z−1, z, w, w+1, w+2): **CROSS ≤ 40.**
Sign functions without these constraints reach 44.
Evidence: instance built by `fable_code/fxcross.py` with labels V = 21, (y,x,z,w) = (0,1,9,10): `fable_cert/cross_seed3.cnf`
(8,289 variables, 33,551 clauses, "CROSS ≥ 41"), Glucose 4 DRUP proof `cross_seed3.drup` (2,240 lemmas), checked by the
unit-propagation checker inside fxcross.py (`fable_logs/cross_cert.log`). Without (R): SAT; without GP: SAT (`cross_mus.log`).
Independent runs with all (R)/GP inside the 16 points (`fxlocal3.py`, WE = 0, WC = 1; `fable_logs/local2_weighted.log`):
maximum 40 at V = 21 (0,1,9,10), V = 25 (0,1,11,12), V = 22 (0,1,9,10); 44 with no GP.

**L2 (own slots; PROVED-SKETCH, CHECKED for two pairs).** For a pair P whose window contains no point of another pair, the
average over the two partner states a ∈ {out, in} of the own-slot values of both fans is at most 2 (six own slots, each at
most 1/2, minus the two end triples of Theorem C1: slots y+2, y+3 of y and y+3 of x cannot all cover in their state, nor
slots y−3 of y and y−3, y−2 of x). Evidence: maximum 16/4 with and without GP (`local2_weighted.log`, WE = 1, WC = 0).

**L3 (plain slots; PROVED-SKETCH).** A slot of the fan of u ∈ P whose edge contains no point of another pair has value 0 in at
least one of the two partner states, and its value does not depend on the other pairs' states. Hence its average over
pair-block orderings is at most 1/2. (Theorem C1, "plain slots", record `topdeg-twopairs-C5-fable-2026-12-03.md` §2.)

**L4 (Theorem L; reduction PROVED-SKETCH + L1).** Odd V, all gaps ≥ 7, χ a uniform chirotope with (R). Then
|S_χ(U)| ≤ k(V − 7k) + 2k + 10·C(k,2) = kV − 2k² − 3k = f_b(2k) − k.
Sketch: S = average of the pair-block ordering sums (A1-OM). In that average the state of the fan of u ∈ P restricted to
(partner in/out, Q before/after P) is uniform on four values for every Q ≠ P. Outside slots: L3, V − 7k per fan, total
≤ k(V − 7k). Own slots: L2, ≤ 2 per pair. Cross slots towards Q involve only points of Win(P) ∪ Win(Q), so their values
depend on that restricted state only, and their average for the pair {P, Q} is CROSS/4 ≤ 10 (L1, after an order-preserving
relabelling of the 16 points; (R), GP and slot values are claimed invariant under it, as in the proof of Theorem C5).
Lower bound: χ ↦ −χ.

**L5 (CHECKED, solver only, no proof file): smaller windows.** With windows y−2 … x+2 (five cross slots per fan) the cross
maximum is 24 with (R) + GP inside the 12 points and 28 without GP (`fable_logs/local_r2.log`: V = 17 (0,1,7,8), V = 19 (0,1,8,9)).
Author's reading: Theorem L holds for all gaps ≥ 4 (count: k(V−5) − 5k(k−1) + 6·C(k,2) = f_b(2k) − k). NOT proved.

**L6 (CHECKED): decomposition on examples.** For random real configurations (V = 27, three pairs) outside + own + cross
parts add up to the ordering sum, all 48 pair-block orderings agree (run log `log.md`, notebook cell 17; the script of that
cell is in `notebook.ipynb`).

**L7 (CHECKED): V = 15, U = (0,1,5,6,10,11) (gaps 3; outside the theorem).** Demand "all 48 pair-block orderings ≥ K", (R)
everywhere (`fable_logs/dec.jsonl`, `fxdecide.py`): no GP: 20 SAT, 21 UNSAT; GP inside the three 11-point arcs
(`fam_V15_arc11.json`): 18 SAT, 19 UNSAT; GP on six-sets missing a whole pair: 17 UNSAT; all GP, one ordering: 16 SAT.

## 2. Known weak points (please attack these first)

1. The relabelling step in L4: is the slot value really invariant when 16 points are moved to another cycle length and
   position (facet tuple order, the wrap-around edge (V−1, 0), `psign` by label)? L1 was run at three label sets only.
2. L4's state argument: is the restricted state uniform, and do cross slots towards Q really not see third pairs? Are
   outside slots that straddle a window boundary plain? Is the count of slots (3 own, 7 cross, V − 7k outside) right for both fans?
3. L2 is quoted from Theorem C1's end argument but the windows here are different objects; check that the six own slots
   are exactly the six slots of the two end triples.
4. L1's CNF: does `fxcross.build` encode "CROSS ≥ 41" (cardinality over P and ¬M literals, bound T + nM)? Does the DRUP proof
   pass drat-trim?
5. Does Theorem L contradict any exact value on record (it must not exceed truth: e.g. two pairs V = 21: bound 28, exact
   maximum 27)?
6. The session that produced this lost its context once; the hand steps were reconstructed. Assume gaps.
