# Rule E's second unit is a theorem for all odd V (transfer relaxation + max-plus chain) (2026-12-03, afternoon PT, Fable 5.2)

Status: new, **not cold-reviewed**. Proof = short hand arguments + one finite exact computation (about 4,400 small SAT maxima and integer
max-plus products, 4 seconds), re-checked by an independent script with the referee encoder and a second solver. No DRAT certificates yet.
Pre-registration: `logs/prereg3.txt` (P48–P62). Code and logs: `ruleE-transfer-fable-2026-12-03.zip`.
Builds on `topdeg-ruleE-transfer-2026-12-03.md` (P46, P47), `topdeg-lemmaT-handproof-2026-12-03.md`, `topdeg-link-reduction-2026-12-03.md`.

## 0. In plain words
- The earlier records showed (by solver, V ≤ 19) that when t's fan is full, the pair's two fans fall one short if both arcs are even.
- This record proves that for **every** odd V, not only the tested ones.
- How: walking along an arc, only five signs per point matter. That turns each arc into a small table that is multiplied by itself as the arc
  grows. After at most one round the table repeats itself with "+2 per two extra points", exactly, so one finite check covers every length.
- What it does **not** prove: the case where t's fan is *not* full (w_t ≤ b − 1). That branch is needed for the complete upper bound
  "max S = law − 2". It is solver data only (§9).

## 1. Theorem
Setting as in the records: odd V, b = (V − 3)/2, U = (0, 1, t), ordering (0, 1, t), fan side +1, slots and twists as in `refenc.py`.
F7 = {V−1, 0, 1, 2, t−1, t, t+1}. The **transfer family** of relations: (R) on five-sets meeting U and three-term GP relations whose pair
meets U, restricted to those inside F7 ∪ {j, j+1} for some j.

**Theorem E2 (even arcs).** Let V ≥ 11 be odd and t even with 6 ≤ t ≤ V − 5 (both arcs t − 2 and V − t − 1 even and ≥ 4). Let χ be any sign
function on the 4-subsets of Z_V satisfying the transfer family. If w_t^{0,1} ≥ b, then w_0 + w_1^{0} ≤ 2b − 5.

**Theorem E1′ (odd arcs, by-product).** Let V ≥ 9 be odd and t odd with 5 ≤ t ≤ V − 4 (arcs odd and ≥ 3). Under the same hypotheses,
w_t^{0,1} ≥ b implies w_0 + w_1^{0} ≤ 2b − 4.

**Corollary (level: uniform chirotope + (R)).** Every uniform chirotope with (R) satisfies the transfer family (it is a subfamily of the
link family). So for even arcs ≥ 4, "w_t = b and w_0 + w_1 ≥ 2b − 4" is impossible, at every odd V: this is rule E's second unit as stated
in the task. Both placements of t are covered (t and its mirror image V + 1 − t are separate cases of the theorem).

Not claimed: arcs of length 2 (t = 4, V − 3) and t = 3, V − 2; anything when w_t ≤ b − 1; attainment (lower bound).

**Where Lemma A1-OM is used.** Not inside the theorem. The theorem is about the one ordering (0, 1, t). A1-OM is what lets the true maximum
of S(U) be computed in that one ordering, so it is needed only when the theorem is quoted as a statement about max S.

## 2. What is proved how
| Piece | Kind |
|---|---|
| Slot rule; Lemma T (bound and equality) for any fan | hand (§3); slot rule also checked exhaustively against `refenc.ev_slot` (768 slot × sign-pattern cases) |
| w_t ≥ b ⇔ per-step conditions | hand (§3); solver agreement of the two encodings at V = 11–17 (P49) |
| Decomposition pair = fixed + arc 1 + arc 2; chain structure | hand (§4) |
| Abstraction is an upper bound | hand (§5) |
| Step tables do not depend on V, t, j | hand (§5: order type) + asserted on 5 + 3 other instances and again in the independent check |
| Lemma F (fixed slots), Lemmas U, L1, L2 for the base lengths | computer: SAT maxima on 7-, 8-, 9-point models (CaDiCaL; re-done with refenc + Glucose) |
| Lemmas U, L1, L2 for all lengths | computer: exact integer max-plus identity (§6), re-implemented in the checker |
| Assembly | hand (§7) |
| Direct SAT agreement at V = 9–23 | observed (consistency only) |

## 3. Slot rule and Lemma T (hand)
For a fan u with twist N, write all tuples ordered as shown, labels mod V, signs in χ^N:
g_j = (u−1, u, j, j+1), h_j = (u+1, u, j, j+1), R′(i) = (u−1, u, u+1, i).

**Slot rule.** Slot j of fan u is +1 iff g_j > 0, h_j < 0, R′(j) > 0, R′(j+1) < 0; it is −1 iff all four are reversed; otherwise 0.
*Proof.* The encoder's facet tuple lists the two edges (u−1, u), (j, j+1) in label order; swapping two adjacent pairs is an even
permutation, so its sign is that of g_j. Substituting u+1 for u−1 gives h_j. Substituting u+1 for j gives (u−1, u, u+1, j+1) = R′(j+1).
Substituting u+1 for j+1 gives (u−1, u, j, u+1) = −R′(j). The encoder asks g > 0 and all three substituted brackets < 0. ∎
The same ordered tuple R′(i) appears in slots i − 1 and i, so R′ is one well-defined row.

**Lemma T.** The slots of fan u are j = u+2, …, u−3 (2b − 1 steps) and R′ has the 2b entries i = u+2, …, u−2.
(a) A +1 slot at step j needs R′(j) = +, R′(j+1) = −. Two +1 slots cannot sit on adjacent steps (the shared entry would be − and +).
Among 2b − 1 steps in a row, at most b are pairwise non-adjacent, with equality only for steps 1, 3, …, 2b − 1 (counting from 1). So
w_u ≤ #(+1 slots) ≤ b.
(b) w_u ≥ b iff: every odd-numbered step carries a +1 slot (which forces R′ = +, −, +, −, …, − and the signs of g, h there), and no slot
is −1. On the even-numbered steps R′ goes − → +, so the slot is 0 or −1, and "not −1" means: not (g_j < 0 and h_j > 0). ∎

With u = t: step j has index k = (j − t − 2) mod V; even k = **D-step** (slot +1 forced), odd k = **A-step** (R′(j) = −, R′(j+1) = +, slot ≠ −1).
For even arcs the D/A pattern is: (V−1, 0) D, (0, 1) A, (1, 2) D, (2, 3) A, then D, A, …, D along arc 1; D, A, …, D along the interior of
arc 2, and (V−2, V−1) A. This re-derives §3–§4 of the Lemma T record. One difference from that record: the equality case is stated
directly in χ^N with ordered tuples, so no seam bookkeeping is needed.

## 4. The chain (hand)
Free points: arc 1 = {3, …, t−2} (n = t − 4 points), arc 2 = {t+2, …, V−2} (m = V − t − 3 points); n + m = 2b − 4.
The pair's slots (fan 0: j = 2..V−3; fan 1: j = 3..V−2) split by edge:
- **fixed**: edges (t−1, t), (t, t+1): four slots; total `fix`;
- **arc 1**: edge (2, 3) (fan 0 only), the n − 1 interior edges (both fans), edge (t−2, t−1) (both); total `arc1`;
- **arc 2**: edge (t+1, t+2) (both), the m − 1 interior edges (both), edge (V−2, V−1) (fan 1 only); total `arc2`.
w_0 + w_1 = fix + arc1 + arc2 (the partition is asserted in the P54 run, 5 instances).
Every slot on an edge (j, j+1) reads only brackets inside F7 ∪ {j, j+1}; so do the kept relations.

## 5. Step models and the abstraction (hand)
- **Step model** for an interior edge (j, j+1): the 9 points F7 ∪ {j, j+1}, all kept relations inside them, Lemma T's conditions for t's
  three slots inside F7, the row signs R′_t(j), R′_t(j+1), and t's step condition for this edge only.
- **End models** (8 points, one free point p and the fixed neighbour edge) and the **fixed model** (7 points): the same.
- A **state** of a free point j is the vector of a few chosen signs χ(sorted{a, b, c, j}), a, b, c ∈ F7. A **parameter** is a choice of a few
  fixed signs.
- W_D[q, q′], W_A[q, q′] := the maximum of slot_0 + slot_1 on the edge over all solutions of the step model with states q at j, q′ at j+1
  (−∞ if none); L[q], R[q] likewise for the end edges.

**Soundness.** Restrict a solution χ of the transfer family with w_t ≥ b to F7 ∪ {j, j+1}: it solves the step model (Lemma T gives the
t-conditions). So the weight of every edge is at most its table entry at the states read off χ, and
arc total ≤ max over state sequences of L[q_1] + Σ W[q_i, q_{i+1}] + R[q_n] = the max-plus product L ⊗ W_D ⊗ W_A ⊗ … ⊗ R.
This holds for any choice of state bits; more bits only sharpen it. No completeness is needed.

**Independence of V, t, j.** A step model is determined by (i) the order of its labels, which is always 0 < 1 < 2 < j < j+1 < t−1 < t < t+1 < V−1
on arc 1 and 0 < 1 < 2 < t−1 < t < t+1 < j < j+1 < V−1 on arc 2, since relations and tuple signs use only the order; (ii) the slot tuples, which
are written in the names y−1, y, x, x+1, t−1, t, t+1, j, j+1; (iii) the step type D or A. The scripts assert equality of all tables across
(V, t) = (21,10), (25,12), (25,8), (19,8), (27,16) and shifted steps (even), (21,9), (25,11), (19,9), (27,15) (odd).

**A bug this caught.** The first version of the step model also carried t's condition of the *neighbouring* boundary edge (2, 3). The
independence assertion failed, the model was fixed (own edge only), and the bit search and all tables were redone. Logged in prereg3.txt.

## 6. The finite lemmas (computer)
Let a = χ(0,1,2,t−1), b′ = χ(0,1,2,t), c = χ(0,1,2,t+1) (sorted signs; three entries of fan 1's row).

| Lemma | Statement (under the transfer family and w_t ≥ b; even arcs) | State bits at j | Size | Period check |
|---|---|---|---|---|
| F | fix ≤ 0; and fix = 0 forces a ≤ b′ ≤ c, i.e. (a ⇒ b′), (a ⇒ c), (b′ ⇒ c) | none (7-point model) | 4 UNSAT calls | none |
| U1, U2 | arc1 ≤ n, arc2 ≤ m, every even n, m ≥ 2 | χ(V−1,0,1,j), χ(0,1,2,j) | 4 states | k0 = 0 |
| L1 | a = b′ = − ⇒ arc1 ≤ n − 1, every even n ≥ 2 | those two + χ(0,1,t−1,j), χ(V−1,t−1,t,j), χ(1,t,t+1,j) | 32 states, 2,112 entries | k0 = 1 |
| L2 | b′ = c = + ⇒ arc2 ≤ m − 1, every even m ≥ 2 | those two + χ(0,1,t,j), χ(0,t−1,t,j), χ(0,t,t+1,j) | 32 states, 2,112 entries | k0 = 1 |

**All lengths from one identity.** Let v_k be the max-plus row vector after the steps of the chain with n = 2 + 2k free points
(v_0 = L ⊗ W_D, v_{k+1} = v_k ⊗ W_A ⊗ W_D). The script finds k0 with v_{k0+1} ≤ 2 + v_{k0} in every component (integers; a −∞ entry on the left always passes, a finite
entry on the left needs a finite entry on the right). Max-plus multiplication is monotone, so v_{k+1} ≤ 2 + v_k for all
k ≥ k0, hence bound(n + 2) ≤ bound(n) + 2 from n = 2 + 2k0 on. The bounds at n ≤ 2 + 2k0 are computed directly:
L1 and L2: 1 at n = 2, 3 at n = 4; U1, U2: 2 at n = 2. This is the "pumping" step, and it needs no enumeration of fixed configurations.

For odd arcs (Theorem E1′): fix ≤ 0 and the two-bit chains give arc ≤ n for every odd n ≥ 1 (k0 = 0, bound 1 at n = 1).

How the bit sets were found (not part of the proof): each step model gets its own copy of all variables; neighbouring copies are tied on
selected bits; a deletion-minimal UNSAT core over the ties, jointly for n = 2, 4, 6, 8, gave the five bits (`code/copies.py`).

## 7. Assembly (hand)
Even arcs, w_t ≥ b. By F, U1, U2: fix ≤ 0, arc1 ≤ n, arc2 ≤ m.
- If fix ≤ −1: total ≤ n + m − 1.
- If fix = 0: by F, (a, b′, c) ∈ {−−−, −−+, −++, +++}. In the first two a = b′ = −, so L1 gives arc1 ≤ n − 1. In the last two b′ = c = +,
  so L2 gives arc2 ≤ m − 1. Either way total ≤ n + m − 1.
n + m − 1 = 2b − 5. ∎  (Odd arcs: total ≤ 0 + n + m = 2b − 4. ∎)

So the unit is a three-way clash: "arc 1 full", "arc 2 full", "fixed slots not negative" are pairwise compatible (P55: any two can
hold, no fixed bracket is forced by any of them), and the clash runs through three entries of fan 1's row at t − 1, t, t + 1.
This matches the earlier finding that no forced-sign contradiction exists (P34–P36).

## 8. Boundary pieces, explicitly
- Near x: edge (2, 3) carries fan 0's slot and an A-step of t; it is the vector L of arc 1.
- Near t: edges (t−2, t−1) and (t+1, t+2) carry both pair slots and no slot of t; they are R of arc 1 and L of arc 2. Edges (t−1, t), (t, t+1)
  are Lemma F.
- Near y: edge (V−2, V−1) carries fan 1's slot and an A-step of t; it is R of arc 2. Edges (V−1, 0), (0, 1), (1, 2) carry only t's slots
  (D, A, D); they enter every model as constraints on the fixed brackets.
- Shortest case, arcs = 4 (n or m = 2): the chain is L ⊗ W_D ⊗ R, bound 1 (resp. 2), computed directly.

## 9. Checks, and what stays open
| Check | Result | Log |
|---|---|---|
| P48: bundle's `fxtransfer.py` at V = 11, 13, 15 | 15/15 as logged | p48_p50.jsonl |
| P49: own encoder, per-step conditions vs cardinality demand, V = 11–17, t ≥ 4 | same decisions (18/18) | p48_p50.jsonl |
| P50: exact transfer maximum of the pair given w_t = b | 2b − 5 (even arcs ≥ 4), 2b − 4 (odd, and arcs of length 2) | p48_p50.jsonl |
| P56: F, U, L1, L2 by direct SAT on the whole transfer instance, V = 11–21, both placements | 21/21 | p56_lemmas.jsonl |
| P59: independent recomputation of every table (refenc.py, Glucose, totalizer, other instance, own max-plus) | all equal, same k0 | check_ruleE.log |
| P60: sampled models of the whole instance vs tables, step by step | 0 violations in 25,753 step checks | p60_models.jsonl |
| Extra: V = 9 (t = 5), V = 23 (t = 6, 11, 12, 18): exact maximum vs theorem | equal in all 5 | p63_extra.jsonl |

**Open (only observed).**
1. **The branch w_t ≤ b − 1.** For the full upper bound S ≤ law − 2 one also needs: w_t = b − d ⇒ pair ≤ 2b − 5 + d. Solver data (P61): the
   transfer relaxation with no assumption on w_t has max S = law − 2 (even; V = 11–17, 6 cases) and law − 1 (odd; 2 cases). So this too is a
   chain statement. But the same search asks for 11–14 fixed bits and 8–15 position bits (P62, 7 instances), too many to tabulate naively.
   A split into lemmas like F/L1/L2 is the obvious next attempt.
2. Attainment of law − 2 for all V (lower bound): data at V ≤ 21, unchanged.
3. Arcs of length 2: not claimed; data says 2b − 4 there.

## 10. Predictions (prereg3.txt)
P48, P49, P50, P51, P56, P58 (after the bug fix), P59, P60 confirmed. P57: two row signs alone fail (as the 15 % line said); five bits work.
P52 confirmed in substance (three fixed bits, used two at a time, instead of one global parameter). P53 confirmed (odd arcs: exactly 2b − 4).
P62 refuted for this session (full sum without w_t = b needs too many bits).

## 11. Reproduce
```
python3 -I code/prove_ruleE.py logs/certificate.json     # 4 s; needs python-sat; prints "ALL ASSERTIONS PASSED"
python3 -I code/check_ruleE.py code logs/certificate.json # 4 s; independent; prints "INDEPENDENT CHECK: ALL PASSED"
```
Files: `code/tchain.py` (own encoder), `code/abschain.py` (models, tables, max-plus), `code/prove_ruleE.py`, `code/check_ruleE.py`,
`code/copies.py` (bit search), `code/refenc.py` and `code/fxtransfer.py` (unchanged from the bundle);
`logs/certificate.json` (all tables and vectors), `logs/prereg3.txt`, the P-logs, and `logs/session-cells.ipynb` (every cell run, with output).

## 12. For the cold review
Points most worth attacking: (1) §5 soundness, in particular that a step model contains nothing that is false for some interior edge
(the bug of this session was exactly here); (2) the D/A bookkeeping at the six boundary edges; (3) the −∞ handling in the period check;
(4) that the theorem's hypotheses match what the project means by "uniform chirotope + (R)" in ordering (0, 1, t).
