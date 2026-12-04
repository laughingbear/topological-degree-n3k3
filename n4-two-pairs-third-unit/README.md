# n = 4: two far adjacent pairs cost at least three units, for every odd V ≥ 13 (2026-12-03)

Fourteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3), cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M ([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md));
(R), GP, uniform chirotopes, Lemma A1-OM and Theorem C5 ([n4-gp-and-adjacency/](../n4-gp-and-adjacency/README.md)); the transfer
relaxation and its max-plus chain ([n4-pair-and-single/](../n4-pair-and-single/README.md)). New results are numbered by addendum.
Found with Claude. Everything below was checked in an independent cold review before publication (`referee/`); where the
review corrected our text, the corrected text is used. Not peer-reviewed.

**In one paragraph.** For two adjacent pairs with at least three free vertices between them on each side, Theorem C5 of the
eleventh addendum proves two units below the depth law, and exact computations at V = 15 and 17 showed a third. We prove the
third unit for every odd V ≥ 13 as an upper bound — in the ordering (0, 1, z, z+1) for every sign function satisfying the
transfer relaxation, hence for every uniform chirotope with (R) through Lemma A1-OM (Theorem 14.1 and its corollary) — by the
method of the thirteenth addendum: keep only the relations among the eight
points around the two pairs and one consecutive pair of free points at a time, count the four fans edge by edge, and split the
total into the edges around the fixed points (at most 3) and the two free arcs (at most twice their number of points each). These
maxima add up to two too many. A computer-found split into 459 small cases, in four classes by arc length, shows that a fixed part
of 2 costs one unit on the arcs and a fixed part of 3 costs two. Each case is a small table that repeats with "+4 per two extra
points", so one finite computation covers every V. At V = 11 the relaxation allows law − 2, which is also the true value
there (eleventh addendum, §6), and the computation finds this exception by itself.

## 1. Statement

Odd V, b = (V − 3)/2, U = (0, 1, z, z+1), the ordering (0, 1, z, z+1), fan side +1, twists {}, {0}, {0, 1}, {0, 1, z}; slots as in
the thirteenth addendum. law = f_b(4) = 4b − 6. F8 := {V−1, 0, 1, 2, z−1, z, z+1, z+2}.
**Transfer family T8:** (R) on the five-sets meeting U and the three-term GP relations whose pair meets U, restricted to those
inside F8 ∪ {j, j+1} for some j.

**Theorem 14.1.** Let V ≥ 13 be odd and 5 ≤ z ≤ V − 5 (at least three free vertices between the pairs on each side). Every sign
function χ on the 4-subsets of Z_V that satisfies T8 has
  |w_0 + w_1^{0} + w_z^{0,1} + w_{z+1}^{0,1,z}| ≤ 4b − 9 = law − 3.

**Corollary.** The same bound holds for uniform chirotopes with (R) in this ordering, and with Lemma A1-OM:
**max |S_χ(U)| ≤ f_b(4) − 3 over uniform chirotopes with (R), for two far adjacent pairs, at every odd V ≥ 13.** For real maps with
(R), Lemma A1-OM is not needed. This is the true value at V = 15 and 17 (eleventh addendum, §6).

Not claimed: V = 11 (the relaxation maximum there is law − 2, the true value); a gap of two free vertices; attainment for V ≥ 19.

## 2. Proof

**Pieces (by hand).** Free points: arc 1 = {3, …, z−2} (n = z − 4 points), arc 2 = {z+3, …, V−2} (m = V − z − 4 points);
n + m = 2b − 5, so n and m have opposite parity. Slots by edge (j, j+1): fan 0 has j = 2 … V−3, fan 1 has j = 3 … V−2, fan z every
j except z−2 … z+1, fan z+1 every j except z−1 … z+2.
- **FIX** (12 slots): edges (V−1, 0), (0, 1), (1, 2) with fans z, z+1; edges (z−1, z), (z, z+1), (z+1, z+2) with fans 0, 1.
- **ARC1** (4n + 2 slots): edge (2, 3) (fans 0, z, z+1), the n − 1 interior edges (all four fans), edge (z−2, z−1) (fans 0, 1, z+1).
- **ARC2** (4m + 2 slots): edge (z+2, z+3) (fans 0, 1, z), the m − 1 interior edges (all four), edge (V−2, V−1) (fans 1, z, z+1).
Count: 12 + 4(n + m) + 4 = 4(V − 4), so S = FIX + ARC1 + ARC2. Every slot on an edge reads only brackets inside F8 ∪ {j, j+1}, and
so do the kept relations; given the 70 brackets of F8, the two arcs share nothing.

Step models (10 points), end models (9 points), the fixed model (8 points), states, cubes, tables L, W, R, soundness and the
independence of V, z, j: exactly as in the thirteenth addendum, §3, with F8 for F7 and four fans for three. The period identity
now reads v_{k₀+1} ≤ 4 + v_{k₀}, matching 2(n + 2) − k = 2n − k + 4.

**The finite lemmas (computer).**
| Lemma | Statement (T8 only; no fan condition) | State bits | Period |
|---|---|---|---|
| 14.2 | FIX ≤ 3 | none (8-point model) | — |
| 14.3 | ARC1 ≤ 2n, ARC2 ≤ 2m, every n, m ≥ 1 | the four row bits (V−1,0,1,j), (0,1,2,j), (z−1,z,z+1,j), (z,z+1,z+2,j) | k₀ = 0 |
| 14.4 (459 cases) | under the case's cube (2–19 fixed brackets): that arc ≤ 2n − k (k = 1 or 2) for every n ≥ s with n ≡ s mod 2, s = the class's start for that arc | 0–9 bits | k₀ = 0, 1 or 2 |
| 14.5 (cover, per class) | FIX ≥ 2 ⇒ some case holds; FIX ≥ 3 ⇒ some case with k = 2 holds, or a case on arc 1 and a case on arc 2 both hold | none (8-point model) | — |

**Length classes.** Class (s₁, s₂) covers arc 1 from n = s₁ and arc 2 from m = s₂, with the parities of s₁, s₂. The four classes
(2, 3), (4, 1), (1, 4), (3, 2) together cover every (n, m) with n, m ≥ 1, n + m odd, except (2, 1) and (1, 2), which is V = 11.
| Class | cases found | kept (greedy minimisation; every kept case is needed) | by (arc, k) | bits | k₀ |
|---|---|---|---|---|---|
| (2, 3) | 334 | 104 | (1,1) 56, (1,2) 3, (2,1) 44, (2,2) 1 | 4–9 | 0 |
| (4, 1) | 732 | 148 | (1,1) 101, (1,2) 13, (2,1) 33, (2,2) 1 | 0–8 | 0, 1, 2 |
| (1, 4) | 543 | 97 | (1,1) 24, (1,2) 1, (2,1) 55, (2,2) 17 | 0–8 | 0, 1 |
| (3, 2) | 381 | 110 | (1,1) 60, (1,2) 4, (2,1) 43, (2,2) 3 | 4–9 | 0, 1 |
The cases are listed in [proof/CASES.md](proof/CASES.md); they were found by a counterexample-guided search (`proof/cs4.py`)
and have no claimed meaning. A first search that asked for one cube per parity, valid at every length, failed: the
configurations it stopped at reach law − 2 only at (n, m) = (2, 1) or (1, 2), i.e. V = 11, and their deficits grow with the
length. Hence the classes.

**Assembly (by hand).** In the class containing (n, m): if FIX ≤ 1, S ≤ 1 + 2(n + m); if FIX = 2, some case holds and S ≤ 2 + 2(n + m) − 1;
if FIX = 3, two units are lost on the arcs and S ≤ 3 + 2(n + m) − 2. Always S ≤ 2(n + m) + 1 = 4b − 9. The lower bound follows from
χ ↦ −χ. ∎

## 3. Checks

| Check | Result |
|---|---|
| `proof/prove4.py`, four classes: Lemmas 14.2, 14.3, the cover after minimisation, and every kept case (tables + period identity) | all pass (104 + 148 + 97 + 110 = 459 cases; 4.1 million table entries) |
| `proof/indep4.py`: every table again at (V, z) = (27, 13), third step of the arc, with a second solver (Glucose 4); end vectors on the shortest instance of the arc | equal in 459 of 459 cases |
| chain bounds computed directly, n up to 60 | ≤ 2n − k in every case; equality occurs |
| every case tested directly on real arc instances at three lengths (no chain): cube ⇒ exact arc maximum ≤ 2n − k | 1,377 checks, 0 failures; attained in 1,184 (totals in `p95_direct_cases.json`, per-case output in the session notebook) |
| on those 1,184 attaining models: edge totals (second evaluator) against the tables; and with every table entry lowered by one | 0 violations; a violation in every one of the 1,184 (the control fires) |
| exact maxima on the full T8 instance: V = 13–21, all z | law − 3 in all 31 rows; FIX 3, ARC1 2n, ARC2 2m; V = 11: law − 2 |
| an all-relations run (all (R), all GP, one ordering) at V = 13 | law − 3 |
| **independent review**: own encoder written from the definitions (truth-table clauses, own counter, Glucose 4 / CaDiCaL 1.5.3 / MiniSat 2.2, z3 on a sample); slot sets and the count by hand and for every V = 11–31; the code read line by line | **no error**: all 459 case tables recomputed, 0 of 4,137,281 entries differ; Lemmas 14.2, 14.3 equal; cover rebuilt from the cubes alone (every kept case needed; the "one case on each arc" branch is used); period identity and bounds to n = 60 recomputed; length classes cover exactly what is claimed |
| review: exact maxima on full instances, no chain | law − 3 at V = 13, 15, 17, 19 (every z) and at sampled z for V = 21, 23, 25; V = 11: law − 2 |
| review: attack | S ≥ law − 2 unsatisfiable in all 39 instances V = 13–25 (the same script finds the V = 11 example); all 459 case lemmas hold directly at the two smallest lengths of their class (918 checks), and 131 of 295 fail one step below the threshold, so the thresholds are needed |
The evidence is two independent implementations that agree in every entry, with four solvers; there are no DRAT certificates for
the table entries yet.

## 4. What remains open

- Three or more pairs; whether the same scheme gives the rule for three pairs (data in the eleventh addendum's folder).
- Hand proofs of Lemmas 14.2, 14.3; certificates; gaps of two free vertices; attainment for V ≥ 19.

## 5. Files

- `proof/` — `tp.py` (encoder of the transfer relaxation for any U), `chain4.py` (models, tables, max-plus), `cs4.py` (the case
  search; not part of the proof), `prove4.py` (the proof computation, one class per run: from `proof/`,
  `python3 -I prove4.py logs/cover4_2_3.json.gz out.json`, 4–15 min per class), `indep4.py` (second solver, other instances),
  `sample_check4.py`, `refenc.py` (second evaluator); `CASES.md`.
- `proof/logs/` — the four case searches (`cover4_*`), certificates with all tables (`prove4_*.json.gz`), the independence runs
  (`indep4_*`), the direct maxima and checks (`p84`–`p95`), the pre-registered predictions (`prereg5.txt`) and the session notebook
  with every cell that was run. The two failed first searches are kept (`cover_even_odd.*`, `cover_odd_even.*`).
- `referee/` — the claims as submitted, the report, the referee's encoder and scripts with all logs. The scripts in `proof/` differ
  from the reviewed ones only in also reading the gzipped certificates.
- Needs `python-sat`; every script in `proof/` runs with `python3 -I <script>` from any folder.
