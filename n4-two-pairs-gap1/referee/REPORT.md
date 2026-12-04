# Cold review of "Theorem G1" (two adjacent pairs, gap 1, U = (0,1,3,4)) — referee report

2026-12-04, Fable 5.2, cold (no earlier contact with this proof; project records not consulted).
Reviewed: `twopairs-gap1-2026-12-04.zip` (`p115/topdeg-twopairs-gap1-2026-12-04.md`, `p115/code/`, `p115/logs/`).
Referee scripts and logs: `G1-coldreview-referee-2026-12-04.zip` (`scripts/`, `logs/`, `rerun/`).

## Verdict

**Theorem G1, as stated for the transfer family T7, is CONFIRMED. No error found.**
Every computer step was reproduced, then re-derived with an encoder, chain and cover check written from the statement alone and run
on solvers the proof did not use. A direct attack on the claim found nothing at V = 11 … 51.

Two gaps remain, both already declared by the note: no proof certificates (DRAT) for the UNSAT answers, and the bridge from T7 to
chirotopes (Corollary) is inherited and was not reviewed. Six wording points are listed at the end.

| # | Item | Result |
|---|---|---|
| 1 | `chaingen.py` against `chain4_addendum15.py` | CONFIRMED |
| 2 | Slot bookkeeping (§2) | CONFIRMED |
| 3 | Re-run of `lemmaU2m.py`, `merge7b.py` (both levels), `direct7b.py` | CONFIRMED, identical to the shipped logs |
| 4 | Own encoder: all 152 cases by an own chain; direct statement at m = 4, 6, 8 | CONFIRMED |
| 5 | Both covers re-derived, once without any solver | CONFIRMED |
| 6 | Assembly (§4) and comparison with exact values | CONFIRMED |
| 7 | Direct attack, S ≥ law − 1 | UNSAT at every V tried (11 … 51) |
| 8 | No DRAT / certificates | GAP (declared) |
| 9 | Bridge to chirotopes; definitions taken from `tp.py` | GAP of scope (declared) |
| 10–15 | Wording and small code points | WORDING |

## Findings

**1. CONFIRMED — `chaingen.py` is a faithful generalisation of the reviewed chain.** Read line by line against
`chain4_addendum15.py`; then tested (`scripts/t2_chaingen_xcheck.py`, `logs/t2_chaingen_xcheck.json`).
- Block/arc detection: for every odd V = 11 … 59, block = [V−1, 0, …, 5], arc = 6 … V−2, fix edges = V−1, 0, …, 4, arc edges = 5 … V−2;
  the slots on fix edges are the ten of §2; slots per arc edge are 3, 4, …, 4, 3; fix + arc slots = `tp.Enc.terms()` exactly.
- End models: F7 + {6} with edge 5, F7 + {V−2} with edge V−2. Step model: F7 + {j, j+1} with edge j. Relations: all kept relations
  inside the model's point set, which is a subset of T7, so every table entry is an upper bound for a real χ.
- FIX ≥ fixmin in every solve: `maxweight` prepends `self.base`; the feasibility filters `fl`/`fr` use `ca = M.base + cube`; the
  cover check solves under `M.base`. (The W entries pass the cube without `base`, but `maxweight` adds it.) Tested: under `base` no
  model with FIX < fixmin exists in step and both end models; "no FIX slot is +1" is satisfiable without `base`, UNSAT with it, and
  `maxweight` returns NEG for it. The totalizer index k = ns − fixmin is right (count of true negated literals = ns − FIX).
- Period check: `all_lengths` gives the same result as chain4's on the same tables; the argument (v_{k+1} ≤ v_k + inc on the support
  implies the same for all later k by monotonicity of the max-plus product) is correct, including the −∞ entries. Brute-force
  products for n = 4 … 60 stay ≤ 2n.
- Variable ids: bracket, slot, FIX-totalizer and weight-totalizer variables are pairwise disjoint in all model shapes; cube and state
  literals are bracket variables; the `_frozen` assert guards later creation.
- Label independence, which the proof uses silently (tables built once at V = 21 or 25, step edge j = 7): my tables at
  (V, j) = (11,7), (11,8), (13,6), (21,7), (25,7), (31,20), (41,38) are identical to those at (23,10).
- Differences from chain4, none harmful: default step edge `arc[1]` instead of the first arc point; chain4's assert that the two
  free points are consecutive is missing (the only caller passes (j, j+1)).

**2. CONFIRMED — slot bookkeeping.** Checked from the definitions for V = 11 … 39 (`t1_validate.py`): FIX = 10 slots
(fan 0 on 2,3,4; fan 1 on 3,4; fan 3 on V−1,0; fan 4 on V−1,0,1), ARC = 3 + 4(m−1) + 3 = 4m + 2, total 4(V−4); every FIX slot reads
only brackets of F7; a slot on edge j reads only F7 ∪ {j, j+1}; 2m = 4b − 8 = law − 2.

**3. CONFIRMED — re-runs.** `lemmaU2m.py`, `merge7b.py` (levels 1 and 2, V = 25 labels, Glucose 4) and `direct7b.py` give output
identical to `p119_lemmaU2m.json`, `p120_level*_V25_glucose.json`, `p120_direct.json` apart from run time (`rerun/`).

**4. CONFIRMED — independent encoder.** `scripts/ref.py` shares no code with `tp.py`/`chaingen.py`: different bracket handling, GP
through product variables, an own sequential counter on positive literals instead of pysat's totalizer, CryptoMiniSat and MiniSat 2.2
instead of CaDiCaL and Glucose, and a pure-Python evaluator of the definitions.
- Validation: 800 complete assignments at V = 11, 13 (solver models with 0–3 flipped brackets; 191 satisfying): the CNF is satisfiable
  exactly when the evaluator accepts, and slot variables take the evaluator's values. Exact maxima of S, FIX, ARC and the profile at
  V = 11, 13, 15 equal `p115_gap1.jsonl`.
- Lemma F: FIX ≤ 2. Lemma U: chain bound exactly 2n for n = 4 … 24, k0 = 0; the control 2m − 1 fails; "FIX ≥ 1" and "FIX ≥ 2" with
  no cube also fail, so the covers are needed.
- **All 152 cases** (not only five per level) pass my chain at V = 23 labels, step edge 10, CryptoMiniSat: 20/20 and 132/132, k0 = 0.
  Five cases per level, including the largest (9 and 8 state bits), pass again with MiniSat at V = 31, step edge 20.
- My tables equal chaingen's entry by entry for the row-bit chain (no hypothesis, FIX ≥ 1, FIX ≥ 2) and for 12 sampled cases per level.
- Direct statement on real T7 instances, m = 4, 6, 8 (V = 11, 13, 15), CryptoMiniSat and MiniSat: 456 checks each, every cube
  feasible, **0 violations**. Also directly: FIX ≥ 3 UNSAT, ARC ≥ 2m + 1 UNSAT, FIX ≥ 1 ∧ ARC ≥ 2m UNSAT, FIX ≥ 2 ∧ ARC ≥ 2m − 1 UNSAT.

**5. CONFIRMED — the two covers, once with no solver at all.** `scripts/t4_cover.py` enumerates by depth-first search every sign
function φ on the 35 four-subsets of F7 satisfying the T7 relations inside F7 (21 (R) relations, 90 GP relations): **2,636,064** of them.
FIX evaluated from the definition:

| FIX | −2 | −1 | 0 | 1 | 2 |
|---|---|---|---|---|---|
| number of φ | 4,948 | 306,704 | 2,012,760 | 306,704 | 4,948 |

- FIX ≤ 2 for every φ: Lemma F now holds without a SAT solver.
- All 311,652 φ with FIX ≥ 1 contain a level-1 cube; all 4,948 with FIX = 2 contain a level-2 cube. 0 uncovered.
- Same by SAT (own encoder, both solvers): covered at both levels, and every case is needed.

**6. CONFIRMED — assembly.** S = FIX + ARC (the edge sets partition the slots). FIX ≤ 0 gives S ≤ 2m; FIX = 1 gives 1 + 2m − 1;
FIX = 2 gives 2 + 2m − 2; FIX ≥ 3 does not occur. m = V − 7 is even and ≥ 4 exactly for odd V ≥ 11, which is the range the chain
covers (n0 = 4, steps of two). Exact transfer maximum with my encoder (witness checked by the evaluator): 8, 11, 14, 17, 20 at
V = 11 … 19 = law − (b − 2), as the note says. The bound law − 2 is never below it and equals it at V = 11.

**7. Attack — nothing found.** "S ≥ law − 1" on the full T7 instance is UNSAT at V = 11, 13, …, 31, 35, 41, 51 (CryptoMiniSat) and at
V = 11 … 25 (MiniSat), each in under 8 seconds (`logs/t6_attack_*.jsonl`). For information: at V = 9 (outside the theorem) the
transfer maximum is 5 > 4b − 8 = 4, so the hypothesis V ≥ 11 is necessary and starting the chain at m = 4 is essential, not a convenience.

**8. GAP (declared) — no certificates.** Every UNSAT answer is trusted from a solver. What this review changes: four solvers now agree
(CaDiCaL, Glucose, CryptoMiniSat, MiniSat), on two encodings; Lemma F and both covers no longer depend on any solver. The chain
tables (upper bounds on step weights and infeasible states) still do. Since the direct instances are easy (finding 7), DRAT for
"S ≥ law − 1" at fixed V would be cheap as supporting evidence; certificates for the 152 × 3 small table models would close the gap.

**9. GAP of scope (declared).** The theorem is about sign functions satisfying T7. I took the slot and relation conventions from the
header of `tp.py` and §1 as the definition; whether they match the paper's S, and Lemma A1-OM and the Corollary, were not reviewed.
The sentence in §0 about every two adjacent pairs at odd V ≥ 13 depends on Theorems 14.1 and 15.1, which are not in the bundle.

**10. WORDING — attainment (§5).** "Bound attained in 7" is true, but all 7 are at V = 11 (3 at level 1, 4 at level 2); at V = 13 and 15
no case attains its bound. Say so: the direct check is a violation test, and a sharpness control only at m = 4.

**11. WORDING — pre-registration.** P120 has only a RESULT line, no prediction written before the run; P119's prediction was written
after a smoke test (it says so). The review prompt describes `prereg6.txt` as predictions before each run.

**12. WORDING — file names.** §7 item 1 says `chain4.py` "of addendum 15"; the `chaingen.py` header says "chain4.py (addendum 14)";
the file shipped is `chain4_addendum15.py`.

**13. WORDING — `direct7b.py`.** Its header promises "the full statement S ≤ law − 2 directly at V = 11..19"; the script does not do
this, and the `per_level` field of its output stays empty. (My `t6_attack.py` does the direct statement.)

**14. WORDING — typo.** Status line: "an 7-point lemma" → "a 7-point lemma".

**15. WORDING — review prompt, step 5.** "The bound is not above known exact values" is the wrong way round: an upper bound must not
be below the exact maximum. Checked in that sense (finding 6).

## What was run

| Script | Purpose | Log |
|---|---|---|
| `ref.py` | independent encoder, evaluator, solver wrappers | — |
| `t1_validate.py` | bookkeeping; CNF against evaluator; exact maxima V = 11, 13, 15 | `t1_validate.*` |
| `t2_chaingen_xcheck.py` | white-box tests of `chaingen.py`; table comparison | `t2_chaingen_xcheck.json` |
| `t3_chain.py` | own chain: lemmas, all cases, label independence | `t3_*` |
| `t4_cover.py` | covers: solver-free enumeration, then SAT | `t4_cover.*` |
| `t5_direct.py` | direct statement, m = 4, 6, 8, two solvers | `t5_direct_*` |
| `t6_attack.py` | S ≥ law − 1; exact maxima V = 9 … 19 | `t6_*` |
| (authors' scripts) | re-runs | `rerun/` |

Not done: `gap1.py` and `cover7b.py` were not re-run (the first is reproduced by my exact maxima, the second is the search and not
part of the proof); table comparison entry by entry covers 24 of the 152 cases (all 152 agree on the resulting bounds).
