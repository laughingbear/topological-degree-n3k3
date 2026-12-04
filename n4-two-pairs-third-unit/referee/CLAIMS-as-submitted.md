# Two far pairs: the third unit as a statement for all odd V ≥ 13 (Theorem TP3, provisional name) (2026-12-03, 16:28–17:40 PT, Fable 5.2, new chat)

Status: **new, NOT cold-reviewed, computer-assisted, no DRAT certificates.** One author, one session. Proof = the hand assembly of E3
(unchanged in form) + one finite exact computation per length class (SAT maxima on 8-, 9- and 10-point models, integer max-plus).
Checked in the same session by: tables recomputed on other instances with a second solver; a direct test of every case lemma on real arc
instances; sampled models scored with the referee evaluator of the E3 bundle. Pre-registration: `logs/prereg5.txt` (P84–P95).
Code and logs: `math-lab/twopairs-third-unit-fable-2026-12-03.zip` (cloud copy `/home/claude/results/fable5/`).
First-test record (superseded by this one for P84–P87): `claude/results/topdeg-twopairs-transfer-2026-12-03.md`.
Method: the one of Theorem E3 (`topdeg-ruleE-branch-fable-2026-12-03.md`), with two changes: the cover has two levels, and the case
lemmas carry length thresholds.

## 0. In plain words
- Two adjacent pairs far apart cost three units, not the two that Theorem C5 proves. Until today that third unit was only solver data at
  V = 13, 15, 17.
- This record gives a proof scheme for every odd V ≥ 13, in one ordering, at the level "relations among the 8 points around the pairs
  plus one neighbouring pair of free points at a time".
- How: count the four fans edge by edge. The total splits into the edges around the fixed points (at most 3) and the two arcs (at most
  twice their number of free points each). These maxima add up to two too many. The theorem is that they cannot be reached together:
  a fixed part of 2 forces one arc one short, a fixed part of 3 forces two units of loss on the arcs.
- That last step is a computer-found case split: 459 small cases in four length classes. Each case is a small table that repeats itself
  with "+4 per two extra points", so a finite check covers every length.
- V = 11 is a true exception (law − 2 there), and the computation finds it by itself.
- Not proved: attainment; anything for gaps with fewer than 3 free vertices; the step to all eight orderings uses Lemma A1-OM as in E3.

## 1. Statement
Odd V, b = (V − 3)/2, U = (0, 1, z, z+1), ordering (0, 1, z, z+1), fan side +1, twists {}, {0}, {0,1}, {0,1,z}; slots as in `tchain.py`
(E3 bundle). law = f_b(4) = 4b − 6. F8 = {V−1, 0, 1, 2, z−1, z, z+1, z+2}.
**Transfer family T8:** (R) on five-sets meeting U and three-term GP relations whose pair meets U, restricted to those inside F8 ∪ {j, j+1}
for some j.

**Theorem TP3.** Let V ≥ 13 be odd and 5 ≤ z ≤ V − 5 (each of the two gaps between the pairs has at least 3 vertices). Every sign function
χ on the 4-subsets of Z_V that satisfies T8 has
  S := w_0 + w_1^{0} + w_z^{0,1} + w_{z+1}^{0,1,z} ≤ 4b − 9 = law − 3.

**Corollary (uniform chirotope + (R)), in the ordering (0, 1, z, z+1), fan side +1.** Same bound, since a uniform chirotope with (R)
satisfies T8. The step from this ordering to max S(U) is Lemma A1-OM (separate, chirotope level, not re-reviewed here), exactly as for E3.

Not claimed: V = 11 (the relaxation maximum there is law − 2: `p87b_direct_rest.jsonl`); z = 4 or z = V − 4 (a gap of 2 vertices);
attainment by chirotopes; anything about three pairs.

## 2. Pieces (hand; same argument as E3 §3)
Free points: arc 1 = {3, …, z−2} (n = z − 4), arc 2 = {z+3, …, V−2} (m = V − z − 4); n + m = 2b − 5, so n and m have opposite parity.
Slots by edge (j, j+1): fan 0 has j = 2 … V−3, fan 1 has j = 3 … V−2, fan z every j except z−2 … z+1, fan z+1 every j except z−1 … z+2.
- **FIX** (12 slots): edges (V−1,0), (0,1), (1,2) with fans z, z+1; edges (z−1,z), (z,z+1), (z+1,z+2) with fans 0, 1.
- **ARC1** (4n + 2 slots): edge (2,3) (fans 0, z, z+1), the n − 1 interior edges (all four fans), edge (z−2,z−1) (fans 0, 1, z+1).
- **ARC2** (4m + 2 slots): edge (z+2,z+3) (fans 0, 1, z), the m − 1 interior edges (all four), edge (V−2,V−1) (fans 1, z, z+1).
Count: 12 + 4(n + m) + 4 = 4(V − 4). So S = FIX + ARC1 + ARC2 (asserted in code on every instance used). Every slot on an edge reads only
brackets inside F8 ∪ {j, j+1}, and so do the kept relations. Given all 70 fixed brackets, the two arcs share nothing.

Step models, states, cubes, tables L, W, R, soundness of the abstraction and independence of V, z, j: word for word as E3 §4, with F8 for F7
and four fans for three (`chain4.py`). Step model = 10 points; end models = 9 points; fixed model = 8 points.

## 3. The finite lemmas (computer)
| Lemma | Statement (T8 only; no assumption on any fan) | State bits | Period check |
|---|---|---|---|
| F | FIX ≤ 3 | none (8-point model) | none |
| U | ARC1 ≤ 2n, ARC2 ≤ 2m for every n, m ≥ 1 | the four row bits (V−1,0,1,j), (0,1,2,j), (z−1,z,z+1,j), (z,z+1,z+2,j) | k0 = 0, both parities |
| C (459 cases) | under the case's cube (2–19 fixed brackets): ARC(arc of the case) ≤ 2n − k (k = 1 or 2) for every n ≥ s with n ≡ s mod 2, s = the class's start for that arc | the four row bits plus 0–5 more, or fewer (0–9 bits) | k0 = 0, 1 or 2 |
| Cover (per class) | FIX ≥ 2 ⇒ some case holds; FIX ≥ 3 ⇒ some k = 2 case holds, or a case of arc 1 and a case of arc 2 both hold | none (8-point model) | none |

Period identity: v_k = L ⊗ W^(s−1+2k); if v_{k0+1} ≤ 4 + v_{k0} componentwise (a finite left entry needs a finite right entry) then
bound(n + 2) ≤ bound(n) + 4 from n = s + 2k0 on; the bounds up to there are computed directly. (2(n+2) − k = 2n − k + 4.)

**Length classes** (start of arc 1, start of arc 2); together they are all (n, m) with n, m ≥ 1, n + m odd, except (2,1) and (1,2) (= V 11):
| Class | (n, m) covered | cases found | kept after greedy minimisation | by (arc, k) | bits | k0 | table entries |
|---|---|---|---|---|---|---|---|
| (2, 3) | n = 2, 4, …; m = 3, 5, … | 334 | 104 | (1,1) 56, (1,2) 3, (2,1) 44, (2,2) 1 | 4–9 | 0 | 573,536 |
| (4, 1) | n = 4, 6, …; m = 1, 3, … | 732 | 148 | (1,1) 101, (1,2) 13, (2,1) 33, (2,2) 1 | 0–8 | 0 (133), 1 (13), 2 (2) | 717,526 |
| (1, 4) | n = 1, 3, …; m = 4, 6, … | 543 | 97 | (1,1) 24, (1,2) 1, (2,1) 55, (2,2) 17 | 0–8 | 0 (93), 1 (4) | 346,059 |
| (3, 2) | n = 3, 5, …; m = 2, 4, … | 381 | 110 | (1,1) 60, (1,2) 4, (2,1) 43, (2,2) 3 | 4–9 | 0 (97), 1 (13) | 2,500,160 |
(`p94_stats.json`; n = 2 needs m ≥ 3, n = 1 needs m ≥ 4: both are forced by V ≥ 13.) The case lists have no claimed meaning.
After minimisation every kept case is needed (removing any one breaks the cover of its class).

**Why thresholds.** The first search asked for one cube per parity, valid for all lengths, and failed in both pairings. The two
configurations it stopped at have exact deficits (2n − max) of 1, 1, 2, 2, … on one arc and 0, 1, 1, 2, … on the other (n = 1 … 8):
only (2,1) resp. (1,2) reach law − 2, which is V = 11. Deficits of a fixed configuration grow with the length; they are not periodic.

## 4. Assembly (hand)
S = FIX + ARC1 + ARC2; FIX ≤ 3 (F); ARC1 ≤ 2n, ARC2 ≤ 2m (U). Take the class containing (n, m).
- FIX ≤ 1: S ≤ 1 + 2(n + m).
- FIX = 2: some case holds, its arc is at least one short: S ≤ 2 + 2(n + m) − 1.
- FIX = 3: a k = 2 case holds, or one case on each arc: S ≤ 3 + 2(n + m) − 2.
Every time S ≤ 2(n + m) + 1 = 2(2b − 5) + 1 = 4b − 9. ∎

## 5. Checks
| Check | Result | Log |
|---|---|---|
| P84: new encoder `tp.py` on E3's setting | E3's values (10, 13, 13; 11, 11) | p84_control_E3.jsonl |
| P85: all (R) + all GP, one ordering, V = 13, z = 5, 6 | 11 = law − 3 | p85_full.jsonl |
| P86/P87: exact maxima on the full T8 instance, V = 13–21, z = 5 … (V+3)/2 (25 rows); z above that at V = 13, 15, 17 (6 rows) | S = law − 3 in all 31; FIX 3, ARC1 2n, ARC2 2m in the 25 | p86_transfer.jsonl, p87_pieces.jsonl, p87b_direct_rest.jsonl |
| same at V = 11, z = 5, 6 | law − 2 (the exception) | p87b_direct_rest.jsonl |
| P88: Lemma F, Lemma U | 3; 2n for all n (k0 = 0) | p88_lemmaFU.json |
| P92: `prove4.py`, four classes | cover UNSAT ×2 per class; 459/459 cases pass tables + period identity | prove4_*.json, prove4_*.log |
| `indep4.py`: every table again at (27, 13), third step of the arc, Glucose 4; end vectors on the shortest instance of the arc | equal in 459/459 | indep4_*.json |
| Direct chain bounds, n up to 60, plain loop | ≤ 2n − k in every case; equality occurs | p94_stats.json |
| **P95: every case, n = s, s+2, s+4, on the real arc instance (no chain): cube ⇒ exact arc maximum ≤ 2n − k** | **1,377 checks, 0 failures; attained in 1,184** | p95_direct_cases.json |
| P95 control: on those 1,184 attaining models, edge totals (referee evaluator `refenc.ev_slot`) against the tables | 0 violations; with every entry lowered by one, a violation in all 1,184 | p95_direct_cases.json |
| P93: 404 sampled models of full instances (V = 13–19) against tables and cover | 0 violations, **but weak**: lowering the tables by one was not detected on a 6-model sample, so these models do not touch the tables; P95 replaces it | p93_sample_check.* |

## 6. What failed or was wrong on the way
1. First cover search (one cube for all lengths of a parity): FAIL, cause in §3; not a counterexample.
2. P89(a) refuted: deficits of generic fixed configurations are not periodic in n.
3. The first sampled-model check had no working negative control (P93). Fixed by P95.
4. A record of the first test gave a wrong end time (corrected from the clock).

## 7. For the cold review — points most worth attacking
1. `chain4.Model`: nothing but kept relations and slot definitions; the cube imposed in L, W and R; `maxweight` (totalizer on NEGATED
   literals, so "at least").
2. §2: slot sets of the four end edges, especially at n or m = 1, 2, 3 and at z = 5, V − 5; the count 4(V − 4).
3. The two-level cover check in `prove4.cover_solvers` (the n1/n2 construction for "a case on each arc"), and that minimisation re-checks.
4. Length thresholds: that each class's cases are verified from the class's start, and that the four classes cover every (n, m) of
   V ≥ 13. Class (2,3) excludes m = 1 and class (1,4) excludes m = 2: check that nothing else is excluded.
5. Period identity with +4 and the directly checked bounds up to s + 2k0.
6. Order-type independence when one arc is very short (the end models have 9 points; with n = 1 the same free point serves both ends).
7. Whether T8 matches the project's "uniform chirotope + (R)" in this ordering, and the A1-OM step.
8. An independent encoder (as the E3 referee's z3 one) for a sample of tables; DRAT is open.

## 8. Reproduce
```
python3 -I code/tp.py out.jsonl 13:0,1,5,6:transfer 13:0,1,5,6:full        # direct maxima
python3 -I code/cs4.py 2 3 logs/cover4_2_3.json 3                           # search (not part of the proof); also 4 1, 1 4, 3 2; ~3 min each
python3 -I code/prove4.py logs/cover4_2_3.json logs/prove4_2_3.json         # 4–15 min per class
python3 -I code/indep4.py logs/prove4_2_3.json logs/indep4_2_3.json         # 2–13 min per class
python3 -I code/sample_check4.py code logs out.json                         # weak check (see §5)
```
P87, P89, P94, P95 were run as notebook cells: `notebook.ipynb` in the bundle has every cell with its output.
Versions: python-sat 1.9.dev25 (CaDiCaL 1.9.5, Glucose 4). Canonical instance for tables: (V, z) = (21, 10).
Naming: "TP3" is provisional; check against the naming list in the start doc before any write-up.
