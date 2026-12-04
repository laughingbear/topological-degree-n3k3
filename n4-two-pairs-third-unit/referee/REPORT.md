# REPORT — cold review of "Theorem TP3" (two far adjacent pairs cost three units; all odd V ≥ 13)

Referee: Claude (Fable 5.2), fresh chat, 2026-12-03 17:46–18:35 PT. No part in producing the work.
Reviewed: `topdeg-twopairs-third-unit-fable-2026-12-03.md` and the package `twopairs-third-unit-fable-2026-12-03.zip` (SHA256SUMS: all files match).
Scripts and logs behind every number below: `TP3-coldreview-scripts-logs-2026-12-03.zip` (my pre-registration: `logs/prereg-referee.txt`, written before my first solver run).

## Verdict
**No error found. Every item I could check passes.** The finite computation behind TP3 was recomputed in full (not a sample) with an
encoder written from the definitions, and it agrees with the certificates in every one of 4,137,281 table entries. The direct solver
search for a counterexample found none. Three small wording points in the write-up are listed in §"Discrepancies"; none touches the proof.
What stays open is what the record itself says is open (item 9).

| # | Item | Verdict |
|---|---|---|
| 1 | Section 2 by hand: slot sets, count 4(V−4), S = FIX + ARC1 + ARC2 | **PASS** |
| 2 | chain4.py, cs4.py, prove4.py read line by line | **PASS** (one robustness remark) |
| 3 | Own encoder; Lemma F, Lemma U, case tables | **PASS** — all 459 cases, 0 of 4,137,281 entries differ |
| 4 | Cover check from the cubes only | **PASS** |
| 5 | Max-plus period identity and direct bounds, every case | **PASS** |
| 6 | The four length classes | **PASS** |
| 7 | Exact maxima on the full transfer instance, no chain | **PASS** — V = 13, 15, 17, 19 every z: law − 3; V = 11: law − 2 |
| 8 | Attack on the statement | **no counterexample** (39 instances, V = 13–25) |
| 9 | What the theorem does not give; overstatement | see below; three minor wording points |

## Item 1 — section 2 by hand: PASS
From the fan definition (slots j = u+2 … u−3): fan 0 has j = 2 … V−3; fan 1 has j = 3 … V−2; fan z has every j except z−2 … z+1;
fan z+1 every j except z−1 … z+2. Hence, for 5 ≤ z ≤ V−5:
- edges V−1, 0, 1: fans z, z+1 only; edges z−1, z, z+1: fans 0, 1 only → FIX = 12 slots.
- edge 2: fans 0, z, z+1 (fan 1 starts at 3; 2 < z−2 needs z ≥ 5). Edge z−2: fans 0, 1, z+1 (z−2 ≥ 3 needs z ≥ 5). Interior edges 3 … z−3: all four. ARC1 = 6 + 4(n−1) = 4n + 2.
- edge z+2: fans 0, 1, z (z+2 ≤ V−3 needs z ≤ V−5). Edge V−2: fans 1, z, z+1. Interior z+3 … V−3: all four. ARC2 = 4m + 2.
- 12 + 4n + 2 + 4m + 2 = 4(n + m) + 16 = 4(V − 4) with n + m = V − 8. Every edge of the cycle is in exactly one piece.
- Extremes: n = 1 (z = 5): arc 1 is the two end edges 2 and 3, fans {0,5,6} and {0,1,6}; no interior edge; F8 = {V−1,0,1,2,4,5,6,7} still has 8 points.
  m = 1 (z = V−5): edges V−3 and V−2, fans {0,1,z} and {1,z,z+1}. n or m = 2, 3: one or two interior edges, nothing special.
- Each slot on edge j reads only u−1, u, u+1, j, j+1, all inside F8 ∪ {j, j+1}.
- 2(n + m) + 1 = 2(2b − 5) + 1 = 4b − 9 = law − 3: the assembly arithmetic is right.
Script check (`logs/r1_r2_r3.log`): the same statements asserted for every odd V = 11 … 31 and every 5 ≤ z ≤ V−5: 132 instances, 0 bad.
I also checked that the package's slot convention (tp.py: g, h, r0, r1) is the CLAIMS §0 definition: the facet tuple is always an even
permutation of (u−1, u, j, j+1), and the one substituted tuple written in another order, r0, carries the compensating sign.

## Item 2 — code reading: PASS
- `chain4.Model`: clauses = `relations(F8)`, `relations(F8 ∪ free)` (both are members of T8), the full two-way slot definitions of the
  edge's slots, and a totalizer. The totalizer only adds helper variables; it restricts nothing unless an "at least" assumption is passed.
  No condition of any fan, of this edge or a neighbour. **Yes: only kept relations and slot definitions.**
- Cube: `arc_tables` passes it to both `end_vector` calls and to `step_table`; `step_table` uses it in the feasibility probes too. **Imposed in L, W and R.**
- "At least w": totalizer over the negated literals [¬p, m]; #true = ns − total; total ≥ w ⇔ #true ≤ ns − w = `k`; assumption ¬rhs[k]. **Correct.**
  `maxweight` scans w downward, so it returns the exact maximum; −10^6 exactly when the assumptions are unsatisfiable.
- `prove4.cover_solvers`: S2 = fixed model with FIX ≥ 2 and, per case, "selector → cube fails": UNSAT under all selectors ⇔ every FIX ≥ 2
  configuration satisfies a cube. S3 = FIX ≥ 3, clause (n1 ∨ n2), k = 2 cases as before, a k = 1 case of arc a gets "selector ∧ n_a → cube fails":
  UNSAT ⇔ every FIX ≥ 3 configuration satisfies a k = 2 cube, or a cube of arc 1 and a cube of arc 2. **This is the statement of §3.**
  Variable numbers of selectors and n1, n2 do not collide with the model's. `minimise` is followed by a fresh check (line 47).
- `prove4.all_from`: starts at v = L ⊗ W^(s−1) with s = the class start of the case's arc, tests the bound at every n = s + 2k up to k0
  before accepting the period inequality. Matches §3.
- `cs4.py` is search only; a wrong case from it cannot pass `prove4`. Read, not re-run.
- Robustness remark (not an error): the totalizer is built with `top_id = E.nv`, so a bracket variable created later would silently
  share a number with a helper variable. I checked it cannot happen: every 4-subset of the model's points already has a variable
  (210, 126, 70 = all of them; `logs/r2b_package_varcount.log`). An `assert` there would make this safe against future edits.

## Item 3 — own encoder: PASS
`scripts/ref2.py`, written from CLAIMS §0 only. It shares nothing with the package: every clause is generated from a truth table of a
solver-free evaluator (no literal-sign algebra), "at least" is my own sequential counter on the positive literals, solver Glucose 4
(direct runs: CaDiCaL 1.5.3). Tables computed at (V, z) = (23, 10), second step of the arc (package: (21, 10), first step).
- Controls first (must be able to fail): E3 setting, (13; 0,1,6) → 10 and (13; 0,1,5) → 11; (R) only at (13; 0,1,5,6) → 14. All as on record.
- Lemma F: max FIX = 3 at (23,10), (13,5), (13,8), (15,10).
- Lemma U: both tables equal `p88_lemmaFU.json` entry by entry (2 × 288 entries). From my tables: bound = 2n exactly for n = 1 … 40, period inequality at k0 = 0, both parities.
- Case tables: first the 51 cases I chose (all k0 = 2, 0-bit cases, k = 2 cases, 8- and 9-bit cases, random rest; `logs/r4_sample.json`), then,
  since time allowed, **all the other 408 as well**. Result: 459 cases, 4,137,281 entries (L, W, R), of which 592,528 are −∞; **0 differ** from `prove4_*.json`.
  The entry count equals the record's 573,536 + 717,526 + 346,059 + 2,500,160.
- Negative control: with one cube sign flipped, my tables differ from the certificate in 8 of 8 cases tried (`logs/r4c_control.json`).
- z3, third formulation (Bools, Xor/If, integer sums, no CNF of mine), instance (25, 13), third step: 838 sampled entries over the 51 cases, 838 equal.
- Record's counts (cases kept, by (arc, k), bits, k0, cube sizes 2–19) recomputed from the JSON: all as in the §3 table.

## Item 4 — cover from the cubes only: PASS
`scripts/r5_cover.py`, my fixed model (MiniSat 2.2), built differently from the package (two separate level-3 queries, one per arc, no n1/n2):
for each class, "FIX ≥ 2 and no cube holds" UNSAT; "FIX ≥ 3, no k = 2 cube, no cube of arc a" UNSAT for a = 1 and a = 2.
Run on three instances, (23,10), (13,5), (13,8): same answers. Sanity: FIX ≥ 2 and FIX ≥ 3 alone are SAT, FIX ≥ 4 UNSAT.
Control: dropping any single case makes a query SAT, for all 459 cases — so the claim "every kept case is needed" is confirmed.
Extra: "FIX ≥ 3 and no k = 2 cube" is SAT in every class, so the "one case on each arc" branch is really used.

## Item 5 — max-plus: PASS
`scripts/r6_maxplus.py` (numpy, floating −∞, my own products) on the certificate tables, which item 3 shows equal mine. All 459 cases:
bounds at n = s … s + 2k0 are ≤ 2n − k and equal to the recorded ones (459/459); the period inequality first holds at the recorded k0 (459/459);
direct bounds for every n ≤ 60 of the right parity ≤ 2n − k (0 failures). Every case is tight somewhere (slack 0), and the control
"2n − k − 1" fails in all 459. The argument itself (monotone, commutes with adding a constant, finite-needs-finite) is sound.

## Item 6 — length classes: PASS
(2,3) ∪ (4,1) = all (even n ≥ 2, odd m ≥ 1) except (2,1); (1,4) ∪ (3,2) = all (odd n, even m ≥ 2) except (1,2). Both exceptions are V = 11.
Enumerated for n, m < 58: uncovered = {(1,2), (2,1)}, nothing else. Each case is verified from s = its class's start for its own arc
(`all_from(T, st[a], k)`), and the assembly only uses a class for (n, m) inside it.

## Item 7 — direct maxima, no chain: PASS
`scripts/r8_direct.py`: whole cycle, all of T8, all four fans; SAT at the value, UNSAT one above. Every SAT model was re-scored by the
solver-free evaluator and tested against every T8 relation.
| V | z tested | max S − law |
|---|---|---|
| 11 | 5, 6 | −2 (both) |
| 13 | 5 … 8 (all) | −3 (all 4) |
| 15 | 5 … 10 (all) | −3 (all 6) |
| 17 | 5 … 12 (all) | −3 (all 8) |
| 19 | 5 … 14 (all) | −3 (all 10) |
| 21 | 5, 6, 10, 11, 15, 16 | −3 |
| 23 | 5, 6, 18 | −3 |
| 25 | 5, 20 | −3 |
All agree with `p86_transfer.jsonl`, `p87_pieces.jsonl`, `p87b_direct_rest.jsonl` where they overlap. (`logs/r8_direct.jsonl`, 41 rows.)

## Item 8 — attack: no counterexample
- S ≥ law − 2 is UNSAT in all 39 instances with V ≥ 13 above, including the thinnest gaps (z = 5, z = V − 5) up to V = 25. At V = 11 the same script says SAT, so it can find one.
- The case lemmas at their thresholds, without the chain (`scripts/r10_cases_direct.py`): on real cycle instances with all T8 relations, for all 459 cases at
  n = start and start + 2: cube ⇒ exact arc maximum ≤ 2n − k in 918 of 918 checks (equality in 805). This covers n = 1, where one free point serves both ends.
- Control below the thresholds (n = start − 2, which is V = 11): 131 of 295 case lemmas fail there. So the thresholds are needed, and the test can fail.
I found no way to break the statement.

## Item 9 — what TP3 does not give, and wording
Not given (the record says each of these, correctly):
- **Attainment.** law − 3 is reached by sign functions of the relaxation T8, not shown for chirotopes. The theorem is an upper bound only.
- **All orderings.** TP3 is for the one ordering (0, 1, z, z+1), fan side +1. The step to max S(U) is Lemma A1-OM, at chirotope level; it was not re-reviewed in the record and not by me.
- **Gaps of 2** (z = 4, V − 4), V = 11, three or more pairs: nothing.
- **DRAT / proof certificates:** none. The evidence is two independent implementations agreeing (the author's and mine), three solvers plus z3.
- I did not re-run `cs4.py` (search), `indep4.py`, or the notebook cells P87–P95; I replaced them by my own runs.

## Discrepancies (all minor, none affects the proof)
1. §5, row P86/P87: "z = 5 … (V+3)/2 (25 rows)". The logs have z = 5 … **(V+1)/2**, which is 25 rows; (V+3)/2 would be 30. The six rows of `p87b` are then exactly the rest at V = 13, 15, 17. Totals (31) are right.
2. `p95_direct_cases.json` holds only the totals (1,377 checks, 1,184 tight); the per-case rows exist only as notebook output. My `r10_cases_direct.json` has per-case rows (two lengths instead of three, so 918 and 805 are not comparable one to one).
3. Wording in §0: "V = 11 is a true exception" is shown for the relaxation T8 only; and the first bullet ("two adjacent pairs far apart cost three units") is, at the level proved here, a statement about one ordering under T8. §1 states this correctly; §0 is slightly stronger than §1.

## Reproduce
```
python3 scripts/r4_tables.py <package dir> logs/r4_sample.json out.jsonl 0 1     # 51 cases, ~10 min; r4_rest.json for the other 408 (~40 min CPU)
python3 scripts/r4b_z3.py <package dir> logs/r4_sample.json out.json 12          # ~1.5 min
python3 scripts/r5_cover.py <package dir> out.json 23 10                         # seconds
python3 scripts/r6_maxplus.py <package dir> out.json                             # seconds
python3 scripts/r8_direct.py out.jsonl 11 13 15 17 19                            # ~10 min
python3 scripts/r10_cases_direct.py <package dir> out.json                       # ~3.5 min
```
Versions: Python 3.13.18, python-sat 1.9.dev25 (Glucose 4, MiniSat 2.2, CaDiCaL 1.5.3), z3 5.4.2, numpy. Machine: 2 cores.
