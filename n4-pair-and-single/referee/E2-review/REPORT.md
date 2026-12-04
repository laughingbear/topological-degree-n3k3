# Cold review of Theorem E2 and Theorem E1′ (rule E's second unit, all odd V): REPORT (2026-12-03, ~15:15 PT, Fable 5.2, fresh chat)

Reviewed: `topdeg-ruleE-transfer-fable-2026-12-03.md` from `review-E2-2026-12-03.zip`
(sha256 988b4000179702ed648584b618b709b642e56c89d74ab0756525529ee73d950a, verified).
Referee bundle: `E2-coldreview-referee-2026-12-03.zip` (own encoder `rev.py`, pre-registration, logs, tables, notebook of every cell).

## 0. Verdict in plain words
- **No error found.** Every claim C1–C9 is confirmed.
- The hand parts (slot rule, Lemma T, the split of the pair's slots, soundness of the step models, the final arithmetic) were re-derived by hand.
- The computer part was rebuilt from scratch: my own encoder, a different solver (z3), my own max-plus code. All 4,360 table entries, the six
  period checks and Lemma F came out identical to the author's certificate.
- A direct optimisation of the whole problem (CP-SAT, no chain, no Lemma T) at V = 11–17 gives exactly the theorem's numbers.
- What this does **not** cover is listed in §4. The main item: the solver answers have no machine-checkable proof files (DRAT). They now
  rest on agreement between CaDiCaL and Glucose (author) and z3 (referee), plus a solver-free check of Lemma F.

## 1. Verdict per claim
| Claim | Verdict | How |
|---|---|---|
| C1 slot rule | **CONFIRMED** | hand + own code |
| C2 Lemma T | **CONFIRMED** | hand + own code (z3) |
| C3 decomposition | **CONFIRMED** | hand + own code |
| C4 soundness of the abstraction | **CONFIRMED** | hand (every constraint listed below) |
| C5 independence of (V, t, j) | **CONFIRMED** | hand + own code on 27 other instances |
| C6 Lemmas F, U1, U2, L1, L2 | **CONFIRMED** | own encoder + z3 + own max-plus; Lemma F also by plain-Python DPLL |
| C7 assembly | **CONFIRMED** | hand |
| C8 corollary and use of A1-OM | **CONFIRMED** as worded; Lemma A1-OM itself not re-reviewed | hand |
| C9 Theorem E1′ | **CONFIRMED** | same route |

### C1 Slot rule
- By hand: `refenc.slot_tuples` returns (i, i+1, j, j+1) with the smaller edge start first. If the two pairs come out swapped, that is an
  even permutation, so g always has the sign of the ordered tuple (u−1, u, j, j+1). This also holds at the wrap (edges (V−1, 0)): the pair
  stays in the order (u−1, u) or (j, j+1). The three substitutions give h_j, R′(j+1) and −R′(j). The encoder wants g > 0 and all three
  substituted brackets < 0, which is the stated rule. The twist is applied per tuple, so "all signs in χ^N" is right.
- By code (Q1): my formula against `refenc.ev_slot` on random sign functions with random twists, every fan u and every slot at V = 9, 11:
  36,600 slot evaluations (4,689 non-zero), 0 mismatches. My facet tuples equal `refenc.slot_tuples` for every (V, u, j).

### C2 Lemma T
- Counts: slots j = u+2 … u−3 are V − 4 = 2b − 1 steps; row entries i = u+2 … u−2 are V − 3 = 2b. Correct.
- (a): two +1 slots on adjacent steps would need the shared row entry to be − and +. The only b pairwise non-adjacent steps among 2b − 1
  in a row are steps 1, 3, …, 2b − 1. So w_u ≤ #(+1) ≤ b. Correct. (b) follows: w_u ≥ b iff b slots are +1 and none is −1.
  Lemma T uses no relation at all: it holds for every sign function.
- Indexing for u = t: k = (j − t − 2) mod V, k even = D. For even t (V odd): (V−1, 0) k = V−t−3 even, D; (0, 1) A; (1, 2) D; (2, 3) A;
  arc 1 interior j = 3 … t−3 runs D, A, …, D (j = t−3 has k = V−5 = 2b−2); edge (t−2, t−1) is not a slot of t; arc 2 interior
  j = t+2 … V−3 runs D (k = 0), …, D (k = V−t−5); (V−2, V−1) A. All six boundary edges as stated in §3 and §8.
- Both placements: the argument uses only "t even, 6 ≤ t ≤ V − 5". t and V + 1 − t are both in that range, so no symmetry is needed.
- For odd t: (V−1, 0) A, (0, 1) D, (1, 2) A, (2, 3) D; arc 1 interior A, D, …, A, D; arc 2 interior D, A, …, D, A; (V−2, V−1) D.
  My code asserts first/last step types of each arc against the chain's first/last factor.
- By code (Q2): with no relations, z3 finds [w_t ≥ b] XOR [step conditions] UNSAT and w_t ≥ b + 1 UNSAT, for V = 9, 11, 13 and every
  t = 3 … V − 2 (21 cases; w_t ≥ b itself is SAT in each).

### C3 Decomposition
- Fan 0 has slots j = 2 … V−3, fan 1 has j = 3 … V−2. Edge (2, 3): fan 0 only. Edges j = 3 … t−3: both (n − 1 edges). (t−2, t−1): both.
  (t−1, t), (t, t+1): both (the four fixed slots). (t+1, t+2): both. j = t+2 … V−3: both (m − 1 edges). (V−2, V−1): fan 1 only.
- Count per fan: 1 + (t−5) + 1 + 2 + 1 + (V−t−4) = V − 4, for fan 0 and for fan 1. Nothing is counted twice or missed.
- n + m = (t − 4) + (V − t − 3) = V − 7 = 2b − 4.
- By code: in each of the 27 optimal solutions of Q7, evaluated with `refenc.ev_slot`, fix + arc1 + arc2 = w_0 + w_1 (asserted).

### C4 Soundness (the point flagged as most likely to fail)
Every constraint in a model built by `abschain.Local`, and why a solution χ of the transfer family with w_t ≥ b satisfies it after
restriction to the model's points:
1. Kept relations inside F7, and inside F7 ∪ {free points}. These are members of the transfer family by definition.
2. `T_step` at j = V−1, 0, 1 (t's three slots inside F7): row signs at V−1, 0, 1, 2, slot = +1 on D, slot ≠ −1 on A, type from the parity
   of (j − t − 2) mod V. True by Lemma T(b); the type is computed from the actual (V, t), not assumed.
3. `T_row` at each free point: R′_t(p) = + iff (p − t − 2) mod V is even. True by Lemma T(b) (the whole row alternates).
4. `T_step` at the model's **own** edge only, and only if that edge is a slot of t. True by Lemma T(b). The end models at (t−2, t−1) and
   (t+1, t+2) correctly carry no step condition (not slots of t).
5. Slot definitions (full equivalences). Definitional.
6. Assumptions: state bits at the free points and the fixed parameters. These are case distinctions read off χ, not constraints.

There is nothing else in `Local`; in particular no condition of a neighbouring edge (the earlier bug is gone). Each step table is
computed at an edge of the stated type, and by C5 it is the table of every interior edge of that type on that arc. The chain bound
(max over state sequences) is then valid for any choice of state bits. The parameter assumptions of L1 (a = b′ = −) and L2 (b′ = c = +)
are imposed in every model of the respective chain (L, D, A, R), which is what the assembly needs. Infeasible states get −∞, which is sound.

### C5 Independence of (V, t, j)
- By hand: a model is determined by the relative order of its labels, the names of 0, 1, t (for "meets U" and the twists {0}, {0, 1}),
  the slot tuples written in names, and the D/A type. (R), GP and tuple signs read only the order; the state bits are sorted signs.
  The order type is constant along an arc, including at the points next to F7 and at the shortest arcs. An order-preserving relabelling
  therefore maps models to models.
- By code (Q3, Q4): my tables at (23, 12) and (23, 11), at step positions different from the author's, equal the certificate entry by
  entry. They are equal again at 14 even arc instances from (11, 6) (n = m = 2) to (31, 22), 8 odd ones from (9, 5) (n = m = 1) to
  (29, 21), and 5 fixed models. No mismatch.

### C6 Finite lemmas
All recomputed with `rev.py` (slots built from the facet definition, not from the slot rule) and z3; compared with `logs/certificate.json`.
| Item | Referee result | Equals certificate |
|---|---|---|
| L1 tables (32 states; L, R, D, A) | computed at (23, 12), steps j = 5, 6 | yes, all entries |
| L2 tables (32 states) | computed at (23, 12), steps j = 17, 18 | yes, all entries |
| U1, U2 tables (4 states) | same instance | yes |
| odd U1, U2 tables | computed at (23, 11) | yes |
| Lemma F | max fix = 0; per (a, b′, c): 0 on −−−, −−+, −++, +++ and −1 on the other four | yes (stronger form) |
| L1 period | k0 = 1; bounds 1 (n = 2), 3 (n = 4) | yes, incl. v_k0 and v_k0+1 |
| L2 period | k0 = 1; bounds 1, 3 | yes |
| U1, U2 period | k0 = 0; bound 2 (n = 2) | yes |
| odd U1, U2 period | k0 = 0; bound 1 (n = 1) | yes |

- −∞ handling: my max-plus uses floating −∞ (−∞ ≤ anything; finite ≤ −∞ is false), no sentinel. At L1, k = 0, the test fails because
  8 components go from −∞ to finite. So the −∞ rule is exactly what makes k0 = 1 rather than 0 there; the author's test
  (`wi <= NEG//2 or (vi > NEG//2 and wi <= vi + 2)`) handles it correctly. At L2, k = 0 fails on finite entries.
- Monotonicity step: v_{k+1} ≤ 2 + v_k implies v_{k+2} ≤ 2 + v_{k+1} because ⊗ is monotone and commutes with adding a constant; this
  holds with −∞ entries. Checked numerically as well: the inequality holds at every k from k0 to 11, and the direct bounds for 30 lengths
  per chain (n up to 60) equal n − 1 (L1, L2) and n (U).
- Lemma F without a solver library (plain-Python DPLL over the 81 slot-value patterns × 8 parameter triples, instances (11, 6) and
  (9, 5)): the same eight maxima.
- The author's `prove_ruleE.py`, re-run from a clean copy (comparison only): passes and reproduces the shipped certificate exactly.

### C7 Assembly
fix is an integer ≤ 0. If fix ≤ −1: total ≤ n + m − 1. If fix = 0: Lemma F leaves (a, b′, c) ∈ {−−−, −−+, −++, +++}; the first two
have a = b′ = − (L1: arc1 ≤ n − 1), the last two b′ = c = + (L2: arc2 ≤ m − 1). n + m − 1 = 2b − 5. Correct. n and m are even and ≥ 2
exactly when t is even with 6 ≤ t ≤ V − 5, which is the range of L1, L2, U1, U2.

### C8 Corollary, hypotheses, A1-OM
- A uniform chirotope satisfies every three-term GP relation, and (R) is assumed on every five-set, so it satisfies the transfer family.
  The GP clauses in `refenc`/`tchain` are the standard three-term sign condition (my encoder writes it independently as P1 − P2 + P3 = 0
  and produces identical tables).
- The theorem uses exactly: the transfer family, w_t^{0,1} ≥ b, ordering (0, 1, t), fan side +1. Nothing else enters.
- A1-OM is not used inside the theorem; it is needed only to pass from this one ordering to S(U). That description is correct.
  I did not re-review A1-OM (reviewed 12-02). Note that A1-OM needs GP on every six-set, so the step to S(U) is at chirotope level, not at
  transfer-family level.

### C9 Theorem E1′
Same route: fix ≤ 0 (Lemma F holds for odd t too), two-bit chains with the odd step pattern (arc 1: A, D, …; arc 2: D, A, …), k0 = 0,
bound 1 at n = 1 (my tables at (9, 5), (23, 11) and six more instances). Total ≤ n + m = 2b − 4 for odd t, 5 ≤ t ≤ V − 4. Confirmed.

## 2. Direct check of the statement (Q7, consistency only)
CP-SAT with an objective on my own full transfer instance, with w_t ≥ b as a linear constraint (no Lemma T, no chain). All 27 runs OPTIMAL;
each optimum was re-evaluated with `refenc`'s evaluator.
| Case | Instances | Maximum of w_0 + w_1 |
|---|---|---|
| E2 (even t, 6 … V − 5) | V = 11: t = 6; V = 13: 6, 8; V = 15: 6, 8, 10; V = 17: 6, 8, 10, 12 | 2b − 5 in all 10 |
| E1′ (odd t, 5 … V − 4) | V = 11: 5, 7; V = 13: 5, 7, 9; V = 15: 5, 7, 9, 11 | 2b − 4 in all 9 |
| not claimed (t = 4, V − 3) | V = 11, 13, 15, 17 | 2b − 4 in all 8 |

So both bounds are attained **in the transfer relaxation** at these V. This says nothing about attainment by real chirotopes.
In every optimum: fix ≤ 0, arc1 ≤ n, arc2 ≤ m, and when fix = 0 the triple (a, b′, c) is monotone and the arc named by L1 or L2 is short.

## 3. Statement I can confirm
**Theorem E2.** For every odd V ≥ 11 and every even t with 6 ≤ t ≤ V − 5: if a sign function χ on the 4-subsets of Z_V satisfies the
transfer family and w_t^{0,1} ≥ b, then w_0 + w_1^{0} ≤ 2b − 5 (ordering (0, 1, t), fan side +1, conventions of `refenc.py`).
**Theorem E1′.** For every odd V ≥ 9 and every odd t with 5 ≤ t ≤ V − 4, the same hypotheses give w_0 + w_1^{0} ≤ 2b − 4.
- Level: sign functions with the transfer family; hence every uniform chirotope with (R).
- Computer-assisted: Lemmas F, U1, U2, L1, L2 (SAT maxima on 7-, 8- and 9-point models, then exact integer max-plus). Everything else is
  by hand. Not formalised; no DRAT/LRAT certificates.

## 4. Limits of this review
- No proof certificates for the UNSAT/optimality answers; the tables rest on three solvers agreeing through two independent encoders
  (four code bases for the encoding: `tchain`, `refenc`, `fxtransfer`, `rev`).
- `check_ruleE.py` and `copies.py` were neither read nor run (the second is not part of the proof).
- Lemma A1-OM, the link reduction and the meaning of "law" were not re-reviewed.
- Not covered by the theorem (as the record says): the branch w_t ≤ b − 1, arcs of length 2, t = 3 and V − 2, attainment.

## 5. Wording and scope corrections (none affects the result)
1. §2, last table row: "Direct SAT agreement at V = 9–23". The logs give the decision form at V = 11–25 (P46, P47, P64) and exact maxima
   at V = 9, 11–17, 23 (P50, P63). State the two ranges separately.
2. §6, Lemma F: say that "(a ⇒ b′)" reads + as true, or simply write "a ≤ b′ ≤ c with − < +". The stronger form is worth stating:
   max fix is 0 on the four monotone triples and −1 on the other four.
3. §3: add that Lemma T needs no relation (true for every sign function), and that w_t ≥ b therefore means w_t = b.
4. §1, Corollary: add "in the ordering (0, 1, t), fan side +1" to the sentence "is impossible, at every odd V"; the passage to S(U) is the
   separate A1-OM step and needs all GP.
5. §6: note that Lemma F also holds for odd t (it is used in E1′ as "fix ≤ 0").
6. §6: the remark "a −∞ entry on the left always passes" could add where it bites: L1 at k = 0 (8 components).
7. Status line: "re-checked by an independent script" should now read "and by an independent referee implementation (z3)". DRAT is still open.

## 6. Pre-registration outcome
Q1–Q7 in `prereg.txt` were written before any referee computation. All seven came out as expected (Q7 with equality).

## 7. Files in the referee bundle
`rev.py` (encoder), `prereg.txt`, `log_Q1_Q2.txt`, `log_Q3_Q6_tables.txt`, `log_Q4_Q5_Q6.txt`, `log_Q6_dpll.txt`, `log_Q7_direct.jsonl`,
`log_author_rerun.txt`, `referee_tables.json`, `referee-cells.ipynb` (every cell with its output), this report.
Solvers: z3 5.4.2.0, OR-tools CP-SAT 9.15.6755; author's re-run with python-sat 1.9.dev25 (CaDiCaL 1.9.5). Python 3.13.
