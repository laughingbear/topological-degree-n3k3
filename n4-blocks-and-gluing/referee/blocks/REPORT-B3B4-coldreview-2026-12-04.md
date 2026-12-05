# Cold review — Theorems B3 and B4 (blocks of 3 and 4 lose exactly b − 1), n = 4

Referee: Claude (Fable 5.2), fresh chat, 2026-12-04. Bundle: `blocks-B3B4-coldreview-2026-12-04.zip`.
I did not write this work. Everything below was run in this session; scripts and logs are in `referee-B3B4-2026-12-04.zip`.

## Verdicts

| Theorem | Verdict | Short reason |
|---|---|---|
| **B3** — U = (0,1,2): S ≤ V − 5 = law − (b − 1), every odd V ≥ 9 | **CONFIRMED** | No error found in statement, scheme or code. Every proof ingredient reproduced with an independent encoder and a different solver. Direct attack: no counterexample at any odd V from 9 to 37. |
| **B4** — U = (0,1,2,3): S ≤ (3m − 1)/2 = 3b − 5 = law − (b − 1), m = V − 6, every odd V ≥ 11 | **CONFIRMED** | Same. Direct attack: no counterexample at any odd V from 11 to 45. |

No fatal error and no fixable error in the mathematics. Five wording-level corrections to the record (§5). The record's sharpness claim can be strengthened (§4.3).

Scope: the theorems as stated for sign functions satisfying the transfer family T. Not reviewed: the A1-OM bridge and the corollaries for chirotopes (declared out of scope), §4 of the record (mechanism), the slack-2 version of B4 (I only read its log), the 5-block.

Residual trust: the proof is computer-assisted. UNSAT answers are not certified by proof logs; my assurance comes from two unrelated encoders and four solvers agreeing on every number.

## 1. What I checked by reading (no computation)

**Point 1 — FIX = f encoding in `chaingen2.py`.** Correct.
- A slot (p, m) has value p − m and p, m are never both true. Over the literals (−p, m) the true count is nFIX − FIX; over (p, −m) it is nFIX + FIX.
- FIX ≥ f is "count of negated literals ≤ nFIX − f", asserted as `-ft.rhs[k]` with k = nFIX − f. `ITotalizer` output `rhs[k]` is forced true when more than k inputs are true, so its negation binds. Right direction.
- FIX ≤ f is "count of positive literals ≤ nFIX + f", asserted as `-ft2.rhs[k2]`, k2 = nFIX + f. Also binds. This is the fix of the earlier bug, and it is right.
- Edge cases: k < 0 and k2 < 0 give an unsatisfiable assumption (correct: the level is impossible); k ≥ len and k2 ≥ len give no constraint (correct: it holds trivially). Checked at f = ±nFIX and beyond.
- The diff against `chaingen_original_P116.py` is exactly these lines plus passing `fixmax` through, and `M.base` added to the end models (harmless: `maxweight` adds it anyway).

**Point 2 — period check.** Valid, and it covers the smallest sizes.
- v_n = L ⊗ W^(n−1), bound(n) = v_n · R. If v_{n+p} ≤ v_n + c componentwise (finite left entries need finite right entries), then by monotonicity of max-plus products the same holds for every later n in that residue class, so bound(n + kp) ≤ bound(n) + kc. With target(n + p) = target(n) + c and bound(n) ≤ target(n) checked before the test, the induction closes.
- B3: N0 = 4, p = 2, c = 2, target n − f. Covers n = 4, 6, 8, …, i.e. every even m ≥ 4, i.e. **every odd V ≥ 9. V = 9 (m = 4) is the first length checked explicitly.**
- B4: N0 = 5, p = 4, c = 6, target ⌊3n/2⌋ − f, started at n0 = 5 and n0 = 7. Covers n = 5, 9, 13, … and 7, 11, 15, …, i.e. every odd m ≥ 5, i.e. **every odd V ≥ 11. V = 11 (m = 5) is the first length checked explicitly.** For odd n, ⌊3n/2⌋ = (3n − 1)/2 and ⌊3(n+4)/2⌋ = ⌊3n/2⌋ + 6. Correct.
- The loop gives up (returns False) after 40 periods without domination: that errs on the safe side.

**Point 3 — soundness of bits and of imposing cube + FIX = f everywhere.** Sound.
- The step model on F ∪ {j, j+1} contains exactly the T-relations of the real instance inside that window, so the restriction of any real solution is a solution of the step model. The chain maximises over all state sequences; the real one is among them. So any choice of bits gives an upper bound (more bits only sharpen it).
- FIX and the cube are functions of φ = χ restricted to F, and F lies in every window, so the same φ sits in every model.
- Edge bookkeeping: `fix_edges` ∪ `arc_edges` is all V edges, each once; the chain has L, n − 1 steps, R = n + 1 arc edges. FIX has 2 slots (B3) and 6 slots (B4).

**Point 5 — labels.** The windows have the same order type for every V and every arc position (arc points lie between the last and the first fixed point as integers), so one step table serves all edges and all V. Tested in §2.3.

**Point 6 — arithmetic.** V − 5 = 2b − 2, f_b(3) = 3b − 3, difference b − 1. (3m − 1)/2 with m = 2b − 3 is 3b − 5, f_b(4) = 4b − 6, difference b − 1. Also asserted in `ref_direct.py` at every V run.

## 2. Independent re-computation (my own encoder, `ref_core.py`)

My encoder shares no code with the bundle: relations are Python predicates turned into clauses by truth table, slots are encoded from the slot value function, cardinality is my own two-sided totalizer, default solver CryptoMiniSat. The predicates were first tested on real point configurations: 34,200 relation instances, 0 violated (`ref_brute.py`).

### 2.1 FIX range and cover, without any solver (points 1, 4) — `ref_brute.py`, `logs/ref_brute.json`

| | B3 | B4 |
|---|---|---|
| sign assignments on the 4-subsets of F | 32 | 32,768 |
| satisfy the T-relations inside F | 30 | 3,120 |
| FIX histogram | −1: 3, 0: 24, 1: 3 | −2: 3, −1: 488, 0: 2,138, 1: 488, 2: 3 |
| FIX range | {−1, 0, 1} ✔ | {−2, …, 2} ✔ |
| levels with zero cases (±2 for B3) | empty ✔ | none |
| φ not covered by the level's cubes (full case list) | 0 | 0 |
| φ not covered by the kept cases | 0 | 0 |
| every kept case needed | yes | yes |

Identical at two label sizes each (V = 9 and 25; V = 11 and 25).

### 2.2 Every chain, independently (points 1, 2, 3, 7) — `ref_chain.py`, `logs/ref_chain_B3_all.json`, `logs/ref_chain_B4_all.json`

For all 11 B3 cases and all 109 B4 cases (not only the 55 kept) I built my own tables L, W, R with cube and FIX = f imposed, and ran my own all-lengths check.

| | B3 | B4 |
|---|---|---|
| cases | 11 | 109 |
| my tables equal the authors' (`chaingen2.tables`, V = 25, Glucose 4), entry by entry | 11 / 11 | 109 / 109 |
| ARC ≤ target − f for every admissible length (my check) | 11 / 11 | 109 / 109 |
| explicit bound ≤ target for every admissible n ≤ 120 | all | all |
| negative control (target − 1 must fail) | fails on 11 / 11, at n = 4 | fails on 106 / 109, at n = 5 |

The three B4 cases where the control does not fire have one unit of room: the single level −2 case and level 1 cases 18 and 37. This matches the record ("every level but −2"; 53 of 55 kept).

### 2.3 Label independence (point 5)

My tables at V = 41 labels equal those at V = 25 on all 11 B3 cases and on the 107 B4 cases with at most 5 bits (the two 6-bit cases were not repeated).

### 2.4 Chain against exact real maxima (point 3) — `ref_sound.py`

For every case, exact maximum of ARC on the real transfer instance under cube + FIX = f, against the chain bound at that length:
- B3, V = 9, 11, 13, 15, 17: 55 checks, real = chain in all 55.
- B4, V = 11, 13, 15: 327 checks, real ≤ chain ≤ target in all; real = chain in 279.

## 3. Re-run of the authors' verification — `logs/rerun_verify_*.json`

- B4: `verifyB.py` output is identical to the bundled `verify_B4_c0.json` (all fields except the timing).
- B3: `verifyB.py` reproduces FIX range, cover, all chains, control. It keeps 9 cases (1, 6, 2), not 11, and so runs 36 direct checks, 0 violations. See §5 item 1.

## 4. Direct attack on the statements (point 7) — `ref_direct.py`, `logs/ref_direct_*.jsonl`

Full real transfer instance, my encoder, no levels and no cubes. Two questions per V: is S ≥ target + 1 possible, and is S ≥ target possible. Every SAT witness was re-evaluated in pure Python against all relation predicates.

### 4.1 B3
| Solver | odd V | S ≥ V − 4 | S ≥ V − 5 |
|---|---|---|---|
| CryptoMiniSat | 9 … 37 (15 sizes) | UNSAT at all | SAT at all |
| MiniSat 2.2 | 9 … 23 | UNSAT at all | SAT at all |
| bundle's `tp.maximum` (CaDiCaL), family `transfer` | 9 … 23 | maximum = V − 5 at all | |

V = 39 was stopped after about 25 minutes without an answer (not a finding either way).

### 4.2 B4
| Solver | odd V | S ≥ 3b − 4 | S ≥ 3b − 5 |
|---|---|---|---|
| CryptoMiniSat | 11 … 45 (18 sizes) | UNSAT at all | SAT at all |
| MiniSat 2.2 | 11 … 23 | UNSAT at all | SAT at all |
| bundle's `tp.maximum` (CaDiCaL), family `transfer` | 11 … 23 | maximum = 3b − 5 at all | |

No counterexample anywhere. The prompt asked for V = 9..31; both ranges exceed it.

### 4.3 Sharpness is wider than the record claims
The bound is attained on the transfer family at **every** odd V tested: B3 at V = 9 … 37 (the record says 11 … 17), B4 at V = 11 … 45 (the record says 13 … 17). In particular both theorems are sharp at their smallest V (B3: max 4 at V = 9; B4: max 7 at V = 11).

## 5. Errors and corrections

None fatal. None fixable-in-the-proof. Wording:

1. **Record §3, B3 column vs the bundled log.** `logs/verify_B3.json` was produced by the older `verify3b.py` (no minimisation): 11 cases, and it reports `each_needed: false` at levels 0 and 1. The record's "each kept case needed: yes" for B3 is therefore not supported by that log. With `verifyB.py` the kept set is 1 + 6 + 2 = 9, each needed, control fails on all 9, 36 direct checks. The theorem is unaffected (all 11 chains hold). Fix: ship the `verifyB.py` log, or say "11 found, 9 kept".
2. **Family wording.** The code's family has (R) only on 5-sets inside the windows F ∪ {j, j+1}, not on all 5-sets meeting U. That is a smaller family, so the proven statement is the stronger one; the record should say so explicitly.
3. **Sharpness evidence in the bundle.** `mechanism/fullu.jsonl` holds the fullU family at V = 13, 15, 17 only. That does imply transfer sharpness there (fullU max ≤ transfer max ≤ bound), but the B3 value 6 at V = 11 is not in the bundle. My logs now supply all of it (§4.3).
4. **Pre-registration P135** says "FIX = 4 slots" for the 4-block. It is 6 (the record's §2 is right).
5. **"Equals the exact OM values (3, 4 at V = 11, 13)"** and the corollaries: nothing in the bundle supports or contradicts them. UNVERIFIABLE here; they rest on the inherited bridge.

Cosmetic: `verifyB.py` still carries `verify3b.py`'s header and hardcodes 25 in `chk`; the record's §6 says "11 + 109 cases" where the proof uses 11 (or 9) + 55.

## 6. Suggestions (optional)

- For the release, state B3 and B4 as sharp for all tested V and cite the direct runs.
- If a certificate is wanted beyond solver agreement: the direct UNSAT instances are small (B3 at V = 21: about 1,100 variables), so DRAT proofs from CaDiCaL would be cheap for the small V; the tables are the part that covers all V.

## 7. Commands run

```
# authors' verification
U3=0,1,2   SLOPE=1/1/0 python3 -I bundle/code/verifyB.py logs/rerun_verify_B3.json    bundle/cases/res_c0_L{-1,0,1}.json
U3=0,1,2,3 SLOPE=3/2/0 python3 -I bundle/code/verifyB.py logs/rerun_verify_B4_c0.json bundle/cases/b4_c0_L{-2,-1,0,1,2}.json
# referee
python3 -I ref_brute.py  bundle logs/rerun_verify_B3.json logs/rerun_verify_B4_c0.json
python3 -I ref_chain.py  B3 bundle logs/ref_chain_B3_all.json all
python3 -I ref_chain.py  B4 bundle logs/ref_chain_B4_all.json all
python3 -I ref_sound.py  B3 bundle logs/ref_sound_B3.json 9 11 13 15 17
python3 -I ref_sound.py  B4 bundle logs/ref_sound_B4.json 11 13 15
python3 -I ref_direct.py B3 cms logs/ref_direct_B3_cms.jsonl 9 11 ... 45      # finished through 37
python3 -I ref_direct.py B4 cms logs/ref_direct_B4_cms.jsonl 11 13 ... 45
XCHECK=1 BUNDLE_CODE=bundle/code python3 -I ref_direct.py B3 minisat22 logs/ref_direct_B3_minisat_xcheck.jsonl 9 ... 23
XCHECK=1 BUNDLE_CODE=bundle/code python3 -I ref_direct.py B4 minisat22 logs/ref_direct_B4_minisat_xcheck.jsonl 11 ... 23
```
Environment: Python 3, python-sat 1.9.dev25, pycryptosat 5.18.1, 2 cores. Nothing was published, pushed or emailed.
