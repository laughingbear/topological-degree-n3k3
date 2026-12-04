# Cold review of Theorem G2 (two adjacent pairs, gap 2, U = (0,1,4,5)) — REPORT

Reviewer: Claude Fable 5.2, 2026-12-04, cold (only the zip `twopairs-gap2-2026-12-04.zip` and the review prompt were read; no project record
of this proof was opened). Scripts and logs: `G2-coldreview-2026-12-04.zip` (`scripts/`, `logs/`).

## Verdict

**Theorem G2 as stated for the transfer family T8 (S ≤ 4b − 8 for every odd V ≥ 11) is CONFIRMED as a computer-assisted proof. No error found.**
Every finite ingredient was reproduced with the package's code on new labels and a third solver, and again with an encoder written from
scratch (no import from the package), with two unrelated back ends (MiniSat 2.2 + my own counter; z3 pseudo-boolean). The hand parts
(slot split, chain induction, assembly) were checked by reading and by machine assertions.

Not confirmed, because the package does not contain the material: the Corollary's last step (Lemma A1-OM, S_χ(U), the χ ↦ −χ symmetry),
the identity "S of the theorem = sum of the `tp.py` slots", the value law = f_b(4) = 4b − 6, and the exact OM maxima quoted from the
"additivity data". These are GAPs of scope, not errors (finding 12). No DRAT certificates exist (finding 13).

In plain words: the three computer lemmas are right, the 22 cases really do cover everything, the chain argument that carries the result
from small sizes to every size is sound, and the final arithmetic is right. What I could not judge is the bridge from this "transfer"
statement to the oriented-matroid statement, because that bridge lives in earlier theorems that were not in the zip.

## Findings

| # | Item | Status | Evidence |
|---|---|---|---|
| 1 | Diff `chain4.py` vs `chain4_original_TP3.py` | CONFIRMED | Only four changes: header; `FIX_EDGES` (z = 4 → edges V−1,0,1,2,3,4,5); `assert 4 <= z`; the `fixmin` hypothesis (`Model.base`, threaded through `step_table`, `end_vector`, `arc_tables`); `all_lengths(n0=...)`. Nothing else differs. |
| 2 | FIX ≥ fixmin enters every solve | CONFIRMED | `maxweight` prepends `self.base` to every assumption list (feasibility solve and every threshold solve); `step_table` puts `M.base` in `ca`, so the two feasibility filters `fl`, `fr` have it too; `end_vector` omits it from `ca` but only ever calls `maxweight`. No other `S.solve` on a model with `fixmin`. The totalizer threshold is right: with 14 FIX slots, 28 negated literals, FIX ≥ 3 ⇔ at most 11 true ⇔ `-rhs[11]` (k = 28 − (3 + 14)). |
| 3 | Sound to add | CONFIRMED | All 14 FIX slots read only brackets inside F8 (machine-asserted in `r1`, V = 11…19); every local model contains F8 and all kept relations inside F8, so the restriction of a global χ with FIX ≥ 3 satisfies the hypothesis in every local model. Table-level proof: my encoder rebuilds all tables with the hypothesis and gets identical entries (finding 7). |
| 4 | `all_lengths(n0=3)` | CONFIRMED | v₀ = L·W² (3 points: end edge 6, two interior edges, end edge V−2 = 3 + 4·2 + 3 = 14 = 4m + 2 slots at m = 3). Each k: bound checked directly, then v·W² ≤ v + 4 componentwise (finite left needs finite right); by monotonicity of max-plus this propagates, and tgt(n+2) = tgt(n) + 4. Parity assert present. My own max-plus implementation gives the same k0 = 0 and the same bounds for U and all 22 cases, and the explicit bounds for n = 5…17 stay at 2n − 1 (`r2_tables.json`). |
| 5 | §2 slot bookkeeping | CONFIRMED | Own code, asserted at V = 11, 13, 15, 17, 19: 4(V−4) slots; FIX = 14 on edges V−1,0,1 (fans 4,5), 2 (fans 0,5), 3,4,5 (fans 0,1); ARC = 4m + 2: edge 6 fans 0,1,4; edges 7…V−3 all four fans; edge V−2 fans 1,4,5; every slot on edge j reads only F8 ∪ {j, j+1}. Agrees with `edge_slots`. |
| 6 | Lemmas F, U; re-runs | CONFIRMED | `lemmas.py` V = 21 re-run: output identical to the shipped log (F = 3, U holds k0 = 0, C without cover fails, both controls fail). `verify.py` re-run at **V = 29 labels with MiniSat 2.2**: F = 3, U holds, 22/22 cases k0 = 0, covered, 88 direct checks, 0 violations, 3 attained — same as the V = 25 Glucose log. `gap2.py` V = 11…25 re-run: identical to `p110_gap2.jsonl`. Own encoder: FIX max 3 (z3: ≥ 4 unsat), ARC max 2m at V = 11…19. |
| 7 | Independent encoder, case tables | CONFIRMED (all 22, not 3) | `r2_tables.py`: L, W, R of every case (cube + FIX ≥ 3, the case's own 4/5/7 bits) rebuilt at **other labels (V = 17, step j = 10)** with my encoder and MiniSat; **entry-by-entry equal** to `chain4.arc_tables` (V = 21, CaDiCaL) for U, for "C without cube", and for all 22 cases (incl. the two 7-bit cases, 128 × 128 tables). Chain from n = 3: all 22 hold with short 1, k0 = 0; the stronger short 2 fails in all 22 (control). |
| 8 | Independent encoder, direct statement | CONFIRMED | "cube + FIX ≥ 3 ⇒ ARC ≤ 2m − 1" on full T8 instances: own encoder + MiniSat, all 22 cases at m = 3, 5, 7, 9, 11 (V = 11…19): 0 violations; own encoder + z3 (pseudo-boolean, no counter), all 22 cases at m = 3, 5, 7: all feasible, all unsat. Every SAT answer was re-evaluated in plain Python (all relations + slot values recomputed from the model). |
| 9 | Cover | CONFIRMED | Own 8-point model (70 brackets, relations of T8 inside F8), FIX ≥ 3, 22 cubes blocked: UNSAT with MiniSat and with z3; dropping any one case makes it SAT (each needed). Enumeration of 400,000 distinct φ with FIX ≥ 3 (cap reached, not exhaustive): each contains a cube by a plain-Python test (1–6 cubes each). |
| 10 | Assembly and sharpness | CONFIRMED | S = FIX + ARC (slot partition, finding 5). FIX ≤ 2: S ≤ 2 + 2m. FIX = 3: cover ⇒ a cube holds ⇒ ARC ≤ 2m − 1 ⇒ S ≤ 2 + 2m. 2 + 2(V − 8) = 2V − 14 = 4b − 8. The bound equals the exact transfer maximum at V = 11…25 (package, re-run) and V = 11…19 (own encoder, witness models evaluated in Python), so it is not above any known value and is sharp there. |
| 11 | Attainment control (§5 weak point) | CONFIRMED, weak point explained | (a) On real instances the case bound 2m − 1 **cannot** be attained for V ≥ 13: exact max ARC given cube + FIX ≥ 3 is 2m − 2 for cases 0–5, 10–13, 15, 17 and lower for the rest (down to 2m − 6 at V = 19); only V = 11, cases 0, 10, 11 attain. So 3/88 is the true count, not a defect of the check; the chain has one unit of slack at m ≥ 5. (b) Sharper control done at table level: every finite table entry of U, C-without-cube and the 22 cases (43,768 entries) is attained by a model re-evaluated in Python, and entry + 1 is unsat in two solver families. (c) Soundness fuzz of the chain itself: 70 random (cube, bits, hypothesis level None/2/3) triples, chain bound at n = 3, 5, 7 vs exact max on real instances from my encoder: 210 comparisons, **0 with chain below exact**, 63 with equality (so the test can tell). |
| 12 | Corollary, A1-OM, meaning of S, law, OM data | GAP (scope) | Checked: T8 ⊂ {all three-term GP relations} ∪ {(R)} — `add_GP` forbids exactly the sign patterns violating χχ − χχ + χχ for an alternating χ, so "uniform chirotope + (R) satisfies T8" holds. Not checkable from the zip: that the theorem's S (w_0 + w_1^{0} + …) is the `tp.py` slot sum, Lemma A1-OM, the χ ↦ −χ step, f_b(4) = 4b − 6, and "exact OM maximum law − 2 at V = 13–21". These are inherited from Theorems 13.1/14.1; state that dependence explicitly in the record. |
| 13 | No proof certificates | GAP (stated by the author) | All "≤" facts rest on UNSAT answers. They now agree across CaDiCaL 1.9.5, Glucose 4, MiniSat 2.2 and z3 and across two encoders, which makes a solver/encoder bug very unlikely, but it is not a certificate. The instances are tiny (8–10 points); DRAT for Lemma F, the cover and the 22 × 3 tables is feasible. |
| 14 | "every sign assignment on the 70 fixed 4-sets" | WORDING | The cover is over φ that satisfy the T8 relations inside F8, not over all 2^70 assignments: without those relations the 22 cubes do **not** cover FIX ≥ 3 (`covered_without_F8_relations: false`). The record's "(8-point model)" says this implicitly; say it outright. Sound either way, since χ satisfies those relations. |
| 15 | Stale `m` in logs | WORDING | `gap2.py` line 38 writes `m = V − 9`; `p110_gap2.jsonl` therefore shows m = 2 at V = 11 while nARC = 14 = 4·3 + 2. The record uses m = V − 8 correctly; fix the log field or note it. |
| 16 | Dead code / fragility in `Model.__init__` | WORDING | Lines 36 and 38 are repeated at 45–46 (harmless). `self.tot`'s `top_id` is not written back to `E.nv` (already so in the TP3 original): any bracket variable created after construction would collide with totalizer variables. It cannot happen here (every 4-set of F8 ∪ free lies in a 5-set meeting U, so all variables exist before the totalizers), and finding 7 would have exposed it; an assert would make it safe. |
| 17 | Cover provenance | WORDING | `cover2.py` re-blocks the 37 resumed cases without re-checking them; that is fine only because `verify.py` re-checks all 22 kept cases. Say so in §5. The search itself was not re-run (not needed: the cover is checked as a certificate). |

## What was run (logs in the zip)

- `rerun_lemmas_V21.*`, `rerun_verify_V29_minisat22.*`, `rerun_gap2.*` — the package's own scripts, unchanged.
- `r1_own_direct*.json` — own encoder (`ref.py`): bookkeeping asserts, exact maxima and profile, direct statement, V = 11…19.
- `r2_tables.*` — own tables vs `chain4` tables, own max-plus chain, entry attainment.
- `r3_cover_fuzz_z3.*` — own cover check, z3 back end, chain soundness fuzz.

## Suggested edits to the record

1. Status line: "cold-reviewed 2026-12-04 (transfer statement confirmed; corollary depends on 13.1/14.1 material not re-reviewed)".
2. §3 row C: "every φ on F8 satisfying T8 inside F8 with FIX ≥ 3".
3. §5 weak point: replace by "for V ≥ 13 the real arc loses at least two under FIX ≥ 3, so 2m − 1 is attained only at V = 11; table-level
   attainment and a chain-vs-exact fuzz were done in the cold review".
4. Fix `m` in `gap2.py`/the jsonl; add the `E.nv` assert.
