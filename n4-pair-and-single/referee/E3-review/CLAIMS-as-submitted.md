# Rule E's upper bound is a theorem for all odd V: the branch w_t ≤ b − 1 is closed (Theorem E3) (2026-12-03, ~15:45 PT, Fable 5.2)

Status: new, **not cold-reviewed**. Proof = short hand arguments + one finite exact computation (19,408 small SAT maxima and integer
max-plus products, 14 seconds), re-checked by an independent script of the same session (referee encoder `rev.py`, Glucose, z3 on a sample,
other instances, own max-plus; 36 seconds). No DRAT certificates.
Pre-registration: `logs/prereg4.txt` (P65–P79). Code and logs: `ruleE-branch-fable-2026-12-03.zip`.
Builds on `topdeg-ruleE-transfer-fable-2026-12-03.md` (Theorem E2) and its cold review (`topdeg-E2-coldreview-REPORT-2026-12-03.md`,
`topdeg-E2-coldreview-outcome-2026-12-03.md`).

## 0. In plain words
- Theorem E2 said: if t's fan is full (w_t = b), the pair's two fans fall one short. The open branch was: what if t's fan is not full?
- This record closes that branch, for **every** odd V. The total S = w_0 + w_1 + w_t is at most law − 2 when both arcs are even and ≥ 4,
  and at most law − 1 when both arcs are odd and ≥ 3. No assumption on any fan is needed.
- How: count all three fans together, edge by edge, and drop Lemma T altogether. The total then splits into three pieces
  (the edges around the fixed points, arc 1, arc 2). Each piece has its own maximum, for every length. The three maxima add up to one too many.
  The theorem is that the three pieces cannot all be at their maximum at once.
- That last step is a case split found by computer: 23 cases for even arcs, 2 for odd arcs. Each case is a small table that repeats
  itself with "+3 per two extra points", so one finite check covers every length.
- Theorem E2 is now a special case (d = 0) and is re-proved by a different computation.
- What it does **not** prove: anything for arcs of length 2 (t = 4, V − 3) or t = 3, V − 2; attainment by real chirotopes. The step
  to "max S(U)" uses Lemma A1-OM, which was not re-reviewed here.

## 1. Theorem
Setting as in the E2 record: odd V, b = (V − 3)/2, U = (0, 1, t), ordering (0, 1, t), fan side +1, slots and twists as in `refenc.py`
(fan 0 untwisted, fan 1 twisted by {0}, fan t twisted by {0, 1}). F7 = {V−1, 0, 1, 2, t−1, t, t+1}. law = 3b − 3.
The **transfer family**: (R) on five-sets meeting U and three-term GP relations whose pair meets U, restricted to those inside
F7 ∪ {j, j+1} for some j.

**Theorem E3 (even arcs).** Let V ≥ 11 be odd and t even with 6 ≤ t ≤ V − 5 (both arcs t − 2 and V − t − 1 even and ≥ 4). Every sign
function χ on the 4-subsets of Z_V that satisfies the transfer family has
  w_0 + w_1^{0} + w_t^{0,1} ≤ 3b − 5 = law − 2.

**Theorem E3′ (odd arcs).** Let V ≥ 9 be odd and t odd with 5 ≤ t ≤ V − 4 (both arcs odd and ≥ 3). Under the same hypothesis
  w_0 + w_1^{0} + w_t^{0,1} ≤ 3b − 4 = law − 1.

**Equivalent form.** If w_t = b − d (d ≥ 0), then w_0 + w_1 ≤ 2b − 5 + d (even arcs) and ≤ 2b − 4 + d (odd arcs).
d = 0 is Theorem E2 and Theorem E1′. (Lemma T holds for every sign function, so w_t ≥ b means w_t = b and d ≥ 0 always.)

**Corollary (level: uniform chirotope + (R)), in the ordering (0, 1, t), fan side +1.** A uniform chirotope satisfies every three-term GP
relation, and (R) is assumed on every five-set, so it satisfies the transfer family. Hence S ≤ law − 2 (even arcs ≥ 4) and
S ≤ law − 1 (odd arcs ≥ 3) in this ordering, at every odd V. Both placements of t are covered: t and V + 1 − t lie in the same range.

**Where Lemma A1-OM is used.** Not inside the theorem. It is the separate step from this one ordering to max S(U). It needs GP on every
six-set, so that step is at chirotope level, not at transfer-family level. With it: max S(U) ≤ law − 2 over uniform chirotopes with (R),
for a pair + single with both arcs even and ≥ 4, at every odd V. A1-OM itself (computer-assisted, reviewed 12-02) was not re-reviewed here.

Not claimed: arcs of length 2 (t = 4, V − 3; data says 3b − 4 there) and t = 3, V − 2; attainment (lower bound) by chirotopes.

## 2. What is proved how
| Piece | Kind |
|---|---|
| Slot rule (E2 record §3, confirmed in the cold review) | hand; not used in the code of this record except through the encoders |
| S = FIX + ARC1 + ARC2 (every slot of the three fans sits on exactly one edge) | hand (§3); asserted in code for every instance used |
| Given the fixed brackets, each arc is a chain; the chain is homogeneous | hand (§3) |
| Abstraction is an upper bound (soundness) | hand (§4) |
| Tables do not depend on V, t, j, nor on the parity of t | hand (§4: order type) + asserted on 8 other instances, and on 2 more in the independent check |
| Lemma F: FIX ≤ 2 | computer: SAT on the 7-point model |
| Lemma U: ARC ≤ tgt(n) for every n ≥ 1, both arcs | computer: SAT maxima on 8- and 9-point models + exact integer max-plus identity |
| Lemmas C (the 23 + 2 cases): under the case's cube the arc is one short, every length | computer: same |
| Cover: FIX = 2 forces the cube of at least one case | computer: one UNSAT call per parity on the 7-point model |
| Assembly | hand (§6) |
| Exact maxima on the full instance, V = 9–27; second encoder + CP-SAT, V = 11–21; sampled models | observed (consistency only) |

## 3. The three pieces (hand)
Free points: arc 1 = {3, …, t−2} (n = t − 4 points), arc 2 = {t+2, …, V−2} (m = V − t − 3 points); n + m = 2b − 4.
Slots by edge (j, j+1): fan 0 has j = 2 … V−3, fan 1 has j = 3 … V−2, fan t has every j except t−2, t−1, t, t+1.
- **FIX**: edges (t−1, t), (t, t+1) (pair, four slots) and (V−1, 0), (0, 1), (1, 2) (fan t, three slots). Seven slots, all inside F7.
- **ARC1**: edge (2, 3) (fans 0 and t), the n − 1 interior edges (all three fans), edge (t−2, t−1) (pair).
- **ARC2**: edge (t+1, t+2) (pair), the m − 1 interior edges (all three fans), edge (V−2, V−1) (fans 1 and t).

Count: 7 + (3n + 1) + (3m + 1) = 3(n + m) + 9 = 3(V − 4). So S = FIX + ARC1 + ARC2.
Every slot on an edge (j, j+1) reads only brackets inside F7 ∪ {j, j+1}, and so do the kept relations.

**Difference from E2.** E2 kept t's fan as a *constraint* (Lemma T's step conditions) and summed only the pair. Here t's slots are part of
the *weight* and no fan is constrained. Two consequences: (i) nothing has to be said about where t's fan loses, so idea (a) of the task
(defect markers) is not needed; (ii) there are no D-steps and A-steps any more: every interior edge of an arc has the same model, so the
chain has one step table W, used for even and odd t alike.

Write tgt(n) = 3n/2 for even n and (3n + 1)/2 for odd n. With w_t = b, E2's bounds read FIX ≤ 2, ARC1 ≤ tgt(n), ARC2 ≤ tgt(m).
The first finding of this session (P67) is that these three bounds hold with no assumption on t.

## 4. Step models and soundness (hand)
- **Step model** of an interior edge (j, j+1): the 9 points F7 ∪ {j, j+1}; every kept relation inside these points; the full definitions
  (equivalences) of the three slots on this edge. Nothing else.
- **End models** (8 points: F7 and the first or last free point of the arc) for the two end edges of an arc, with the slots that sit on
  that edge. **Fixed model** (7 points) with the seven FIX slots.
- A **state** of a free point j: a few signs χ(sorted{a, b, c, j}), a, b, c ∈ F7. A **cube**: a choice of signs for a few fixed brackets.
- W[q, q′] := the maximum of the edge's slot total over all solutions of the step model with state q at j and q′ at j+1, under the cube
  (−∞ if none). L[q], R[q] likewise for the end edges.

**Soundness.** Let χ satisfy the transfer family and the cube. Its restriction to the points of any of these models solves the model:
the relations are members of the transfer family, the slot definitions are definitions, and the cube and the states are read off χ.
So each edge's total is at most its table entry at the states read off χ, and
  ARC ≤ max over state sequences of L[q_1] + Σ W[q_i, q_{i+1}] + R[q_n] = L ⊗ W^(n−1) ⊗ R (max-plus).
This holds for any choice of state bits. No completeness is needed. In particular there is no condition of any fan, of this edge or of a
neighbouring edge, in any model. (E2's bug was a neighbouring edge's condition. That kind of constraint no longer exists.)

**Independence of V, t, j and of the parity of t.** A model is determined by (i) the order of its labels: 0 < 1 < 2 < j < j+1 < t−1 < t < t+1 < V−1
on arc 1 and 0 < 1 < 2 < t−1 < t < t+1 < j < j+1 < V−1 on arc 2; (ii) which fans have a slot on the edge (§3: the same for every interior
edge, and for each of the four end edges, whenever 5 ≤ t ≤ V − 4); (iii) the slot tuples, written in the names V−1, 0, 1, 2, t−1, t, t+1, j, j+1.
Relations, twists and tuple signs read only the order and the names. The scripts assert equality of all tables on
(V, t) = (25, 12), (21, 9), (11, 6) (all cases) and (19, 8), (27, 16), (23, 11), (25, 15), (13, 6) (Lemma U and the fixed model), at shifted
steps; the certificate is computed at (21, 10). The independent check recomputes everything at (27, 14) and at (23, 11).

## 5. The finite lemmas (computer)
| Lemma | Statement (transfer family only; no assumption on any fan) | State bits at j | Period check |
|---|---|---|---|
| F | FIX ≤ 2 | none (7-point model) | none |
| U | ARC1 ≤ tgt(n) and ARC2 ≤ tgt(m), every n, m ≥ 1 | χ(V−1,0,1,j), χ(0,1,2,j), χ(t−1,t,t+1,j) (8 states) | k0 = 0, both parities, both arcs |
| C-even (23 cases) | under the case's cube: ARC(arc of the case) ≤ tgt(n) − 1, every even n ≥ 2 | the three above, plus 0, 2 or 3 more (8, 32 or 64 states) | k0 = 0 in 18 cases, k0 = 1 in 5 |
| C-odd (2 cases) | under the case's cube: ARC ≤ tgt(n) − 1, every odd n ≥ 1 | the three above | k0 = 0 |
| Cover | FIX ≥ 2 ⇒ the cube of at least one even case holds, and of at least one odd case | none (7-point model) | none |

The three state bits of Lemma U are the three row signs R′_0(j), R′_1(j), R′_t(j) up to fixed signs.

**All lengths from one identity.** Let v_k be the max-plus row vector L ⊗ W^(n−1) for n = n0 + 2k (n0 = 2 for even, 1 for odd lengths).
The script finds k0 with v_{k0+1} ≤ 3 + v_{k0} in every component (integers; a −∞ entry on the left always passes, a finite entry on the
left needs a finite entry on the right). Max-plus multiplication is monotone and commutes with adding a constant, so the inequality
holds for all k ≥ k0, hence bound(n + 2) ≤ bound(n) + 3 from n = n0 + 2k0 on; tgt(n + 2) = tgt(n) + 3. The bounds up to n0 + 2k0 are
computed directly: Lemma U: 3 at n = 2, 2 at n = 1; even cases: 2 at n = 2 (and 5 at n = 4 where k0 = 1); odd cases: 1 at n = 1.
The −∞ rule never decides anything here: in the five cases with k0 = 1 the test at k = 0 fails on finite entries (2 or 4 components).

**Lemma F, stronger form (information).** FIX = 2 has exactly five slot patterns: t's slots on (V−1,0), (1,2) both +1 and the pair's four
slots 0 (the E2 situation); or one pair slot +1 (fan 0 on (t−1,t) or (t,t+1), with t's slot on (1,2); or fan 1 on (t−1,t) or (t,t+1), with
t's slot on (V−1,0)) and everything else 0. This list is in the certificate; the proof uses only FIX ≤ 2 and the cover.

**The odd cases are readable.** O1: χ(2,t−1,t,t+1) = + ⇒ ARC1 ≤ tgt(n) − 1. O2: χ(V−1,t−1,t,t+1) = + ⇒ ARC2 ≤ tgt(m) − 1.
FIX = 2 forces one of the two. These two brackets are t's row at the two ends of its three fixed steps: it is the parity clash of t's row.

**How the cases were found (not part of the proof).** `code/search_cover.py`: take a fixed configuration with FIX = 2 that no case covers
yet; in a "copy" formulation of the abstract chain (one copy of all variables per edge, neighbours tied on the chosen state bits, fixed
brackets constrained only where assumed) shrink it to a deletion-minimal cube under which an arc cannot reach tgt(n), at each of
n = 2, 4, 6, 8, 10 separately; add state bits when neither arc works. Seed 3 gave the 23 + 2 cases used here (seeds 0–5 gave 22–27 even cases).
The case list has no claimed meaning. It is one of many valid splits.

## 6. Assembly (hand)
S = FIX + ARC1 + ARC2, and FIX ≤ 2 (F), ARC1 ≤ tgt(n), ARC2 ≤ tgt(m) (U).
- If FIX ≤ 1: S ≤ 1 + tgt(n) + tgt(m).
- If FIX = 2: by the cover, the cube of some case of the right parity holds; its lemma gives that arc ≤ tgt − 1; so S ≤ 2 + tgt(n) + tgt(m) − 1.
Either way S ≤ tgt(n) + tgt(m) + 1.
Even arcs (n, m even ≥ 2): 3(n + m)/2 + 1 = 3(b − 2) + 1 = 3b − 5. ∎
Odd arcs (n, m odd ≥ 1): 3(n + m)/2 + 2 = 3b − 4. ∎
(n and m have the same parity because n + m = 2b − 4.)

## 7. The cases
Sign of a fixed bracket = χ of the sorted 4-set. "Extra bits" = state bits beyond the three row bits.
| Case | Arc | Cube | Extra state bits | k0 |
|---|---|---|---|---|
| E1 | 2 | +(V−1,0,1,2) +(V−1,0,1,t) +(V−1,0,1,t+1) +(V−1,0,t−1,t) +(V−1,0,t,t+1) −(V−1,1,t−1,t) +(V−1,1,t,t+1) −(0,1,2,t+1) +(0,1,t−1,t) +(1,t−1,t,t+1) | (0,t,t+1,j), (V−1,t−1,t,j) | 0 |
| E2 | 2 | −(V−1,0,1,2) +(V−1,0,1,t+1) +(V−1,0,t,t+1) −(V−1,1,t−1,t) +(V−1,t−1,t,t+1) −(0,1,2,t+1) −(0,1,t−1,t+1) −(0,t−1,t,t+1) −(1,2,t−1,t) +(1,t−1,t,t+1) | (0,t,t+1,j), (V−1,t−1,t,j) | 0 |
| E3 | 2 | −(V−1,0,1,2) +(V−1,0,t−1,t) +(V−1,0,t,t+1) −(V−1,1,t−1,t) +(V−1,t−1,t,t+1) −(0,1,2,t+1) −(0,1,t,t+1) −(0,t−1,t,t+1) +(1,t−1,t,t+1) | (0,t,t+1,j), (V−1,t−1,t,j) | 0 |
| E4 | 2 | +(V−1,0,1,t+1) +(0,1,2,t+1) | — | 0 |
| E5 | 2 | +(V−1,0,1,2) +(V−1,0,1,t) +(V−1,0,t−1,t) +(V−1,0,t,t+1) +(V−1,1,2,t+1) −(V−1,1,t,t+1) +(V−1,t−1,t,t+1) +(0,1,t−1,t) −(0,1,t,t+1) | (V−1,t−1,t,j), (0,t,t+1,j) | 0 |
| E6 | 1 | +(V−1,0,1,2) +(V−1,0,1,t−1) +(V−1,0,1,t+1) +(V−1,0,t−1,t+1) −(V−1,1,2,t+1) −(0,1,2,t+1) | — | 0 |
| E7 | 1 | −(V−1,0,1,t−1) −(0,1,2,t−1) | — | 0 |
| E8 | 1 | +(V−1,0,1,2) +(V−1,0,1,t−1) −(V−1,0,2,t−1) | — | 0 |
| E9 | 1 | +(V−1,0,1,2) +(V−1,0,1,t−1) +(V−1,0,t−1,t) −(0,1,2,t) +(0,2,t−1,t) +(0,2,t,t+1) −(0,t−1,t,t+1) −(1,2,t−1,t) +(2,t−1,t,t+1) | (2,t,t+1,j), (0,t−1,t,j) | 1 |
| E10 | 1 | +(V−1,0,1,t−1) +(V−1,0,t−1,t) +(V−1,1,2,t−1) +(V−1,t−1,t,t+1) −(0,1,2,t−1) +(0,1,t−1,t) +(0,1,t,t+1) −(1,2,t−1,t) +(1,t−1,t,t+1) +(2,t−1,t,t+1) | (0,t−1,t,j), (2,t,t+1,j) | 1 |
| E11 | 1 | −(V−1,0,1,2) −(V−1,1,2,t−1) −(0,1,2,t−1) | — | 0 |
| E12 | 2 | −(V−1,0,1,2) +(V−1,0,2,t+1) +(0,1,2,t+1) | — | 0 |
| E13 | 2 | −(V−1,0,1,2) +(V−1,0,t,t+1) −(V−1,1,t−1,t) −(V−1,1,t,t+1) +(V−1,t−1,t,t+1) +(0,1,2,t+1) +(0,1,t,t+1) −(1,2,t,t+1) +(1,t−1,t,t+1) | (0,t,t+1,j), (V−1,t−1,t,j) | 0 |
| E14 | 2 | −(V−1,0,1,t+1) +(V−1,0,t,t+1) −(V−1,1,2,t) −(V−1,1,2,t+1) −(V−1,1,t−1,t) +(V−1,t−1,t,t+1) +(0,1,2,t+1) +(0,1,t,t+1) −(1,2,t,t+1) +(1,t−1,t,t+1) | (V−1,t−1,t,j), (0,t,t+1,j) | 0 |
| E15 | 2 | +(V−1,0,1,2) +(V−1,1,2,t+1) +(0,1,2,t+1) | — | 0 |
| E16 | 2 | +(V−1,0,1,2) −(V−1,0,1,t−1) −(V−1,0,1,t+1) +(V−1,0,2,t−1) −(V−1,1,2,t+1) −(V−1,1,t−1,t+1) −(1,2,t−1,t+1) | — | 0 |
| E17 | 1 | +(V−1,0,1,2) +(V−1,0,t−1,t) +(0,1,2,t) −(0,1,t−1,t) +(0,1,t−1,t+1) +(0,2,t−1,t) −(1,2,t−1,t) −(1,2,t,t+1) +(2,t−1,t,t+1) | (0,t−1,t,j), (2,t,t+1,j) | 0 |
| E18 | 1 | +(V−1,0,1,2) −(V−1,0,1,t) −(V−1,0,2,t) +(V−1,0,t,t+1) +(0,1,2,t) −(0,1,t−1,t) +(0,1,t,t+1) +(0,2,t−1,t) +(2,t−1,t,t+1) | (0,t−1,t,j), (2,t,t+1,j) | 1 |
| E19 | 2 | +(V−1,0,1,2) −(V−1,0,1,t−1) +(V−1,0,2,t−1) −(V−1,1,2,t−1) +(0,1,2,t+1) −(1,2,t−1,t+1) | — | 0 |
| E20 | 2 | +(V−1,0,1,2) −(V−1,0,1,t) +(V−1,0,t,t+1) −(V−1,2,t−1,t) +(V−1,t−1,t,t+1) +(0,1,2,t) +(0,1,2,t+1) +(0,1,t,t+1) −(0,t−1,t,t+1) −(1,2,t,t+1) | (0,t,t+1,j), (V−1,t−1,t,j) | 0 |
| E21 | 1 | +(V−1,0,1,2) −(V−1,0,2,t−1) −(V−1,0,2,t) +(V−1,0,t,t+1) −(0,2,t−1,t) +(0,2,t,t+1) −(1,2,t−1,t) −(1,2,t,t+1) +(2,t−1,t,t+1) | (2,t−1,t,j), (2,t,t+1,j) | 0 |
| E22 | 1 | −(V−1,0,1,2) −(V−1,0,1,t−1) +(V−1,0,t−1,t) +(V−1,0,t−1,t+1) −(V−1,1,t,t+1) −(0,1,t−1,t) −(0,2,t−1,t) +(0,2,t−1,t+1) −(1,2,t−1,t) −(1,2,t,t+1) +(2,t−1,t,t+1) | (2,t,t+1,j), (2,t−1,t,j) | 1 |
| E23 | 1 | −(V−1,0,1,2) −(V−1,0,1,t−1) −(V−1,0,1,t) +(V−1,0,t−1,t) +(V−1,0,t,t+1) +(0,1,2,t−1) −(0,1,t−1,t) +(0,1,t,t+1) −(1,2,t−1,t) +(2,t−1,t,t+1) | (2,t−1,t,j), (2,t,t+1,j), (0,t−1,t,j) | 1 |
| O1 | 1 | +(2,t−1,t,t+1) | — | 0 |
| O2 | 2 | +(V−1,t−1,t,t+1) | — | 0 |

Four even cases are close to E2's lemmas: E7 (arc 1) has χ(0,1,2,t−1) = − as E2's L1 has, and E4, E12, E15 (arc 2) have χ(0,1,2,t+1) = +
as E2's L2 has; but here nothing is assumed about t's fan.

## 8. Checks
| Check | Result | Log |
|---|---|---|
| P65: E2's `prove_ruleE.py` and `check_ruleE.py` re-run in this environment | pass; certificate identical | (bundle scripts, unchanged) |
| P73: `prove_branch.py` | all assertions pass, 14 s | prove_branch.log, certificate_branch.json |
| P74: `check_branch.py`: every table recomputed twice, at (27, 14) and (23, 11), with `rev.py` + Glucose and exact-pattern maxima; own max-plus (floating −∞); k0 and bounds; Lemma F and both covers by enumeration of lower-bound vectors on 4 instances; z3 on 300 sampled entries | all equal; pass, 36 s | check_branch.log |
| P77: chain bounds computed directly for n up to 60 | = tgt(n) for Lemma U; ≤ tgt(n) − 1 in every case | check_branch.log |
| P66/P78: exact maximum of S on the full transfer instance, no assumption on any fan (`tchain` + CaDiCaL, totalizers), V = 9–27, every claimed t | 3b − 5 in all 45 even cases, 3b − 4 in all 55 odd cases | p66_direct_max.jsonl |
| P75: the same with `rev.py` + CP-SAT (objective, OPTIMAL), V = 11–21; optimum re-evaluated with `refenc`'s evaluator | 3b − 5 in all 21 even cases, 3b − 4 in all 27 odd cases | p75_direct_cpsat.jsonl |
| P76: sampled models of the full instance (V = 13–19, 10 instances) against all tables and the cover | 0 violations in 409 models, 6,988 step checks | p76_sampled_models.jsonl |
| `search_cover.py` re-run with seed 3 | reproduces cover.json | search_cover.log |

So the bounds of E3 and E3′ are attained **in the transfer relaxation** at every tested V. This says nothing about attainment by chirotopes.

## 9. Observed only (not part of the theorem)
- Pieces: max FIX = 2, max ARC1 = tgt(n), max ARC2 = tgt(m) exactly, at every t with n, m ≥ 1, V = 9–27 (p66_direct_max.jsonl).
- The pair alone, t unconstrained: max (w_0 + w_1) = 2b − 2 (V = 9–27).
- Trade-off at fixed d = b − w_t (V = 11–19, 15 even cases): max pair − 2b = −5, −4, −3, −3, −2, −2 for d = 0 … 5. So the bound 2b − 5 + d is
  attained at d = 0, 1, 2 and not at d = 3 or d ≥ 5 (the pair never exceeds 2b − 2). Odd arcs (20 cases, V = 11–19): −4, −4, −4, −3, −3, −2: the bound
  2b − 4 + d is attained only at d = 0.
- In the CP-SAT optima of the even cases, d = b − w_t was 1 in 20, 2 in 1 of 21 instances. The new branch is where the solver usually lands.
- t = 4 and t = V − 3 (arcs of length 2): max S = 3b − 4 (V = 9–27).

## 10. What failed on the way (all logged in prereg4.txt)
1. My first totalizer used the output literals as lower bounds; they encode only upper bounds. The first exploration table was nonsense
   (max S = 3b) and is void. Fixed before any result was used.
2. Minimal cubes of the *exact* problem (fixed brackets tied across all edges) are not enough for cube-only tables: three of nine such
   cubes had no chain proof with any state bits. Fixed by searching cubes directly in the abstract chain.
3. First abstract search put several lengths n in one solver, so UNSAT only meant "some n fails". The table test rejected 12 of 27 cubes
   at n = 2 or 4. Fixed: one solver per length.
None of these touched the proof scripts: in each case the tables and the period check (the actual proof step) rejected the bad input.
P62's obstacle (11–14 fixed bits for one global abstraction) is real: an exploratory three-copy core search over fixed brackets again
returned 11–13 of them. The case
split avoids it because each case fixes at most 11 brackets as a cube and never enumerates their 2^11 values.

## 11. Predictions (prereg4.txt)
P65, P66, P67 (both halves), P68, P73, P74, P75, P76, P77, P78, P79 confirmed. P70 and P71 confirmed (proof completed; the odd counterpart came
from the same tables). P69 refuted as stated (one unit per defect holds only up to d = 2). The cube search itself was exploratory, without
registered predictions; this is stated in the log.

## 12. Cold-review corrections to E2, applied here
1. Consistency ranges are stated separately (§8): exact maxima V = 9–27 (own encoder), V = 11–21 (CP-SAT). For E2 itself: decision form at
   V = 11–25 (P46, P47, P64); exact maxima at V = 9, 11–17, 23 (P50, P63); referee's CP-SAT at V = 11–17.
2. E2's Lemma F reads: fix ≤ 0, and fix = 0 forces a ≤ b′ ≤ c with − < +; max fix is 0 on the four monotone triples and −1 on the other
   four. (This record does not use it; its Lemma F is FIX ≤ 2.)
3. Lemma T needs no relation; w_t ≥ b means w_t = b (§1).
4. The corollary says "in the ordering (0, 1, t), fan side +1"; the step to S(U) is the separate A1-OM step and needs GP on every six-set (§1).
5. E2's Lemma F also holds for odd t. Here every table is independent of the parity of t (§4).
6. Where the −∞ rule bites: in E2, at L1, k = 0. Here: nowhere (§5).
7. Status of E2: re-checked by an independent script and by an independent referee implementation (z3); DRAT still open. Status of this
   record: independent script by the same author in the same session; no referee yet; DRAT open.

## 13. Reproduce
```
python3 -I code/prove_branch.py logs/cover.json logs/certificate_branch.json   # 14 s; needs python-sat; "THEOREM E3 COMPUTATION: ALL ASSERTIONS PASSED"
python3 -I code/check_branch.py code logs/certificate_branch.json              # 36 s; needs python-sat, z3-solver; "INDEPENDENT CHECK: ALL PASSED"
python3 -I code/search_cover.py logs/cover.json 3                              # 10 s; not part of the proof; regenerates the case list
python3 -I code/direct_max.py logs/p66_direct_max.jsonl 27 19                  # 30 s
python3 -I code/direct_cpsat.py code logs/p75_direct_cpsat.jsonl 21            # 3 min; needs ortools
python3 -I code/sample_check.py logs/certificate_branch.json logs/p76_sampled_models.jsonl
```
Files: `code/chain3.py` (models, tables, max-plus), `code/prove_branch.py`, `code/check_branch.py`, `code/search_cover.py`, `code/tri.py`
(full instance, totalizer maxima), `code/direct_max.py`, `code/direct_cpsat.py`, `code/sample_check.py`; `code/tchain.py`, `code/refenc.py`,
`code/rev.py` unchanged from the bundle. `logs/certificate_branch.json` (cases, all tables and vectors), `logs/cover.json`, `logs/prereg4.txt`,
the P-logs, `logs/session-cells.ipynb` (every cell run, with output).
Versions: Python 3.13.18, python-sat 1.9.dev25 (CaDiCaL 1.9.5, Glucose 4), z3 5.4.2, OR-tools 9.15.6755.

## 14. For the cold review
Points most worth attacking:
1. §4 soundness: that `chain3.Model` contains nothing but kept relations and slot definitions, and that the cube is imposed in all three
   models (L, W, R) of a case.
2. §3: the slot sets of the four end edges, in particular at the shortest arcs (n or m = 1, 2) and at t = V − 4, V − 5.
3. That one step table per arc is right (no D/A typing is hidden anywhere once Lemma T is gone).
4. The cover check: "FIX ≥ 2" as a cardinality constraint over the 7 slots, and the blocking clauses built from the cubes.
5. The period check with step 3 per two points, and that the direct bounds are checked up to n0 + 2k0.
6. Whether the theorem's hypotheses match what the project means by "uniform chirotope + (R)" in ordering (0, 1, t), and the A1-OM step.
Naming: "Theorem E3" does not clash with L, C1, C5, Q⁺, G, B, P, A, T, E2, E1′ as listed in the E2 outcome; check before use.
