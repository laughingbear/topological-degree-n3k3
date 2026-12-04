# Cold review of Theorem E3 / E3′ (rule E's upper bound, branch w_t ≤ b − 1) — REPORT (2026-12-03, ~16:10 PT, Fable 5.2, fresh chat)

Reviewed: `review-E3-2026-12-03.zip` (sha256 42ddc9a5…c3f1), claim record `author/topdeg-ruleE-branch-fable-2026-12-03.md`.
Referee code and logs: `E3-coldreview-referee-2026-12-03.zip` (scripts `e3ref.py`, `r1`–`r6`; one log per script).

## Verdict

**CONFIRMED. No error found in Theorem E3, Theorem E3′, or any lemma behind them.**

- Every hand step was checked by hand, and every computed table, cover and period check was rebuilt with my own encoder and a solver
  nobody had used (MiniSat 2.2), at three instances nobody had used. All 19,408 table entries are equal.
- Each lemma was also tested directly on the full instance, with no tables and no chain, at every claimed t for V = 9–31 (144 instances).
  All hold.
- Two things are outside this verdict: Lemma A1-OM (needed only for the step from this one ordering to max S(U)) was **not
  re-reviewed**, and there are still no machine-checkable proof certificates (DRAT). Neither is an error in the record; both are
  stated there.
- There are wording corrections (below), one of which is a real naming clash inside the record.

In plain words: the proof says the total splits into three pieces, each piece has a ceiling, and the three ceilings cannot all be
reached at once. I rebuilt each ceiling and the "not all at once" step from scratch and got the same answers everywhere.

## Verdict per claim

| # | Claim | Verdict | How checked |
|---|---|---|---|
| C1 | S = FIX + ARC1 + ARC2; slot sets of all edges; count 3(V − 4); exact cover (§3) | CONFIRMED | By hand from the slot ranges (needs exactly 5 ≤ t ≤ V − 4). R2 asserts the partition of edges and of slots on 168 instances |
| C2 | Soundness of the abstraction (§4): only kept relations, full slot definitions, cube in L, W and R | CONFIRMED | By hand; R3 audits the author's models clause by clause |
| C3 | Tables independent of V, t, j and of the parity of t | CONFIRMED | By hand; R3 shows the complete clause sets are literally identical after renaming, on 20 instances up to V = 1001 |
| C4 | Lemma F: FIX ≤ 2, with exactly five slot patterns at FIX = 2 | CONFIRMED | R1 (12 instances), R2, R4 |
| C5 | Lemma U: ARC ≤ tgt(n), every n ≥ 1, both arcs | CONFIRMED | R1, R2, R4. Bound equals tgt(n) exactly for n = 1..400 |
| C6 | Lemmas C: the 23 even and 2 odd cases, one short for every length | CONFIRMED | R1 (all tables, all k0, all bounds), R2 (1,674 direct tests), R4 |
| C7 | Cover: FIX ≥ 2 forces the cube of some even case and of some odd case | CONFIRMED | R1 by exact slot patterns, no cardinality encoding; R2 on the full instance, 144 of 144 |
| C8 | Period check (+3 per two points), −∞ handling, direct bounds up to n0 + 2·k0 | CONFIRMED | By hand; own implementation in R1; inequality re-asserted at every step to n = 400 |
| C9 | `maxweight()` returns the exact maximum | CONFIRMED | By hand; R1 uses exact patterns instead of lower bounds and agrees on every entry |
| C10 | Assembly and arithmetic (§6): S ≤ tgt(n) + tgt(m) + 1 = 3b − 5 (even), 3b − 4 (odd) | CONFIRMED | By hand |
| C11 | Range: V ≥ 11, even 6 ≤ t ≤ V − 5; V ≥ 9, odd 5 ≤ t ≤ V − 4; boundary instances | CONFIRMED | By hand; R2 and R4 at (9, 5), (11, 5), (11, 6), (11, 7) and every t = V − 4, V − 5 up to V = 31 |
| C12 | Equivalent form; d = 0 gives Theorem E2 and E1′ | CONFIRMED | By hand |
| C13 | Corollary: uniform chirotope + (R), ordering (0, 1, t), fan side +1 | CONFIRMED | By hand; R4 control on real configurations |
| C14 | Step to max S(U) via Lemma A1-OM | Correct as stated, **conditional on A1-OM (not re-reviewed)** | Logic checked by hand; level (GP on every six-set) is stated correctly |
| C15 | Consistency data of §8 and §9 | CONFIRMED | Tallies recomputed from the shipped logs (R5); own direct runs extend the range to V = 31 |
| C16 | Naming | **Clash** (wording, not mathematics) | See W1 |

No claim is rated ERROR or GAP.

## The attack points, one by one

**1. Soundness of the abstraction.** Nothing outside the transfer family is used, and no slot is half-defined.
- `chain3.Model` adds `relations(F7)` and `relations(F7 ∪ free)`, with free = one point or two consecutive points. Both sets lie
  inside F7 ∪ {j, j+1}, so every clause is a member of the transfer family.
- R3 checks this mechanically: in every model kind, every relation clause is a clause of the full transfer instance, and the
  remaining clauses are exactly the full two-sided slot definitions. I rebuilt the expected slot clauses from the facet definition
  (facet tuple plus three substitutions), so the author's g/h/r0/r1 slot rule is confirmed too, for every fan and every edge used.
- The cube is passed to L, R and W (`arc_tables`). The state bits are brackets read off χ, so the chain is an upper bound for any
  choice of bits. No fan condition appears anywhere.

**2. End edges, short arcs, count.** Confirmed by hand.
- Edge (2, 3) carries fans 0 and t; (t−2, t−1) carries fans 0 and 1; (t+1, t+2) carries fans 0 and 1; (V−2, V−1) carries fans 1 and t.
  Each of these needs t ≥ 5 or t ≤ V − 4, which is the theorem's range.
- The five FIX edges, the n + 1 edges of arc 1 and the m + 1 edges of arc 2 are all V edges, each once.
- n = 1: the chain is L·R with the same free point in both 8-point models. That is a valid upper bound, and W is not used.

**3. Independence of V, t, j, parity.** Confirmed, and more strongly than by comparing tables.
- By hand: literals use only numeric order (permutation sign), the twist sets {0} and {0, 1} are names, "meets U" is names, and the
  mod-V arithmetic in the slot tuples only produces the names V−1, 0, 1, 2, t−1, t, t+1, j, j+1.
- R3(c): after renaming labels to names, the complete clause set of each of the seven model kinds is the same set at all 20
  instances, including (9, 5), (11, 5), (11, 7), (15, 11), (41, 5), (41, 37), (101, 51), (999, 400), (1001, 997), (1001, 5). Identical
  clause sets give identical tables for every cube and every choice of bits.

**4. Cover check.** Confirmed.
- `FIX ≥ 2` as "at least 9 of the 14 literals p, ¬m" is correct, because p and m are full equivalences.
- The blocking clauses negate each cube. The fixed model is a valid relaxation: any χ with the transfer family restricts to it.
- A possible variable clash (cardinality variables against bracket variables created later) cannot happen: all 35 fixed brackets
  already exist, since every 4-subset of F7 lies in a 5-set meeting U.
- R1 repeats the cover without any cardinality encoding. Controls: without the FIX demand the "no cube" formula is satisfiable, and
  it is satisfiable at FIX = 1. 13 of the 23 even cases and both odd cases are individually needed (the same 13 as in Opus's P83).

**5. Period check.** Confirmed. If v_{k0+1} ≤ v_{k0} + 3 in every component, then multiplying both sides by W² keeps the inequality,
so it holds for all later k. The bound is checked before the test at every k ≤ k0. tgt(n + 2) = tgt(n) + 3.

**6. `maxweight()`.** Confirmed. A satisfiable lower-bound vector of sum w gives max ≥ w; the loop runs downward and reaches the true
maximum's own value vector at the latest, so the first hit is the maximum.

**7. Corollary and A1-OM.** The corollary's hypotheses match the project's "uniform chirotope + (R)": (R) on the base χ, twists on
the fans, GP on every six-set. The A1-OM step is stated at the right level. I did not re-review A1-OM.

**8. Boundary instances.** Confirmed. At (11, 6) both arcs have n = 2 and the chain is L ⊗ W ⊗ R. At (9, 5) both have n = 1. R3
shows the models at these instances are the canonical ones; R2 and R4 confirm every lemma there directly.

**9. Naming.** See W1.

## What I ran

| Run | What it does | Result |
|---|---|---|
| R1 `r1_tables.py` | Own encoder, MiniSat 2.2, exact-pattern maxima. All tables at (29, 16), (17, 9), (41, 22); Lemma F and both covers at 12 instances; own max-plus | 19,408 entries equal at each of the 3 instances; k0 = 0 in 18 even cases and 1 in 5; all bounds equal; 16 s |
| R2 `r2_direct.py` | Each lemma on the **full** transfer instance: CaDiCaL 1.5.3, totalizers, every SAT model re-evaluated without a solver | V = 9–31, 168 instances (144 claimed: 66 even, 78 odd). max S equals the bound in all 144; FIX = 2 and ARC = tgt in all; 1,674 of 1,674 case lemmas hold and are tight; cover 144 of 144. 4,164 SAT and 3,090 UNSAT calls |
| R3 `r3_audit.py` | Clause-level audit of the author's models; order type | Pass on 20 instances (subset audit on the 15 with V ≤ 41) |
| R4 `r4_cpsat.py` | CP-SAT with a linear objective, V = 9–13 | 9 instances, 81 case optima, all OPTIMAL and equal to R2 |
| R5 `r5_text.py` | Record text against the machine files | §7 table: 25 rows, 0 mismatches against cover.json and the certificate; §8 and §9 tallies reproduce |
| R6 `r6_controls.py` | Controls | See below |
| Re-runs | `prove_branch.py`, `check_branch.py`, `search_cover.py` seeds 0–5 | Both pass; certificate identical except `seconds`; seed 3 reproduces cover.json; even cases by seed 27, 27, 24, 23, 22, 22 |

Controls (R6, R4):
- The period check rejects "ARC ≤ tgt − 1" for the unconditional tables (4 of 4).
- Without its cube, every case's chain bound at its smallest n is tgt(n), not tgt(n) − 1 (25 of 25).
- A certificate with one W entry lowered by 1 is detected.
- 40 random real affine configurations satisfy all 933,920 transfer-family clauses of my encoder (convention check).
- 60 random real vector configurations give the same sum in all six orderings. This only checks my reading of the ordering
  convention; it is not a check of Lemma A1-OM.

The unclaimed boundary t = 4 and t = V − 3 gives max S = 3b − 4 in all 24 instances (V = 9–31), so the range is sharp in the
relaxation, as §9 says.

## Wording corrections

**W1. Naming (real clash).**
- §7 names the cases E1–E23. "E2" and "E3" are then both a case and a theorem in the same record, and "E1" sits next to
  Theorem E1′. Rename the cases (for example K1–K23 and O1, O2).
- "Theorem E" already exists: the bipyramid bound with equality (11-29, cold-reviewed, unpublished). The record's naming line in
  §14 lists L, C1, C5, Q⁺, G, B, P, A, T, E2, E1′ and misses it.
- Theorem Q⁺'s proof uses bracket identities labelled (E1) and (E2).
- "Lemma U" is also the name of the hand-proved lemma in the cross-lemma record, and "Statement (U)" exists. "Lemma F" sits next to
  "Conjecture F". "Lemmas C" sits next to Theorem C, C1, C5. "Lemma T" sits next to addendum 5's Theorem T.
- Suggestion: rename the whole family before any write-up, as the Opus outcome note already says.

**W2. −∞ in §5.** "The −∞ rule never decides anything here" is slightly too strong. In case E1 one component, and in case E18 two
components, are −∞ on both sides of the test (states that are infeasible under the cube). No component goes from −∞ to finite, and
the five failures at k = 0 are on finite entries (2, 2, 2, 2 and 4 components), as stated. Suggested wording: "no component goes
from −∞ to a finite value; E1 and E18 have components that are −∞ throughout".

**W3. Title and §0.** "Rule E's upper bound is a theorem for all odd V" holds as stated for the one ordering (0, 1, t) in the
transfer relaxation. For max S(U) over chirotopes it depends on Lemma A1-OM. §1 says this correctly; the title should carry the
same qualifier.

**W4. §8, P74.** "Independent" should stay qualified as "same author, same session", as §12 item 7 already does. After this review:
"re-checked by an independent referee implementation (own encoder, MiniSat; direct tests on the full instance, V = 9–31)".

## Additions worth making (not corrections)

**A1. Lemmas F and U need no relation at all.** With GP removed, with (R) removed, and with both removed, max FIX is still 2 and
the unconditional chain still passes the period check with k0 = 0 for both parities and both arcs, with bound tgt(n) (R6, item 3).
So F and U hold for every sign function, like Lemma T. The relations enter only through the cover and the case lemmas. This is
computed, not proved by hand; it suggests a short hand proof of F and U exists.

**A2. The theorem bounds |S|.** χ ↦ −χ maps the transfer family to itself and turns every slot value into its negative (R6, item 5:
0 mismatches in 408 slots; the relation clause set is invariant). So −S ≤ 3b − 5 as well, and Theorems E3, E3′ hold for |S|.
Conjecture OM is stated for |S|, so this is the form to quote.

**A3. Tightness of every case.** On the full instance each of the 1,674 case tests reaches exactly tgt − 1 under its cube, and each
cube is compatible with FIX ≥ 2. No case is vacuous at any tested V.

## Not covered by this review

- Lemma A1-OM, the link reduction, and "law".
- Attainment by chirotopes; arcs of length 2; t = 3 and V − 2.
- Proof certificates. The result rests on agreeing solvers and encoders: CaDiCaL 1.9.5, Glucose 4 and z3 (author), MiniSat 2.2,
  CaDiCaL 1.5.3 and CP-SAT (referee); encoders `tchain`, `rev`, `refenc` and my `e3ref`.
- I made no pre-registered predictions for this review.

## Reproduce (from the referee zip)

```
python3 -I r1_tables.py   . <bundle>/author/logs/certificate_branch.json logs/r1_tables.json          # 16 s
python3 -I r2_direct.py   . <bundle>/author/logs/certificate_branch.json logs/r2.jsonl 9 11 13 ... 31   # about 8 min in total
python3 -I r3_audit.py    . <bundle>/author/code                                                        # 30 s
python3 -I r4_cpsat.py    . <bundle>/author/logs/certificate_branch.json logs/r4_cpsat.jsonl 9 11 13    # 70 s
python3 -I r5_text.py     <record.md> <cover.json> <certificate_branch.json> <author logs> <opus-checks>
python3 -I r6_controls.py . <bundle>/author/logs/certificate_branch.json                                # 6 s
```
Versions: Python 3.13.18, python-sat 1.9.dev25, z3 5.4.2, OR-tools 9.15.6755.
