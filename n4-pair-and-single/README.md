# n = 4: an adjacent pair and one more vertex — the second unit, for every odd V (2026-12-03)

Thirteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3), cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M ([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md));
(R), the three-term Grassmann–Plücker relations (GP), uniform chirotopes and Lemma A1-OM
([n4-gp-and-adjacency/](../n4-gp-and-adjacency/README.md)). New results are numbered by addendum.
Found with Claude. Everything below was checked in independent cold reviews before publication (`referee/`); where a review
corrected our text, the corrected text is used. Not peer-reviewed.

**In one paragraph.** Take an adjacent pair {0, 1} and one more vertex t, so h = 3 and the depth law is f_b(3) = 3b − 3. Theorem A
of the ninth addendum gives one unit for the pair. Exact computations at V = 11–21 show a clean rule: **the deficit is 2 if both
free arcs (the vertices strictly between 1 and t, and between t and 0) have even length ≥ 4, and 1 otherwise.** The second unit is
global: no window around the three vertices sees it. We prove the upper half of the rule for every odd V (Theorem 13.1). The
proof keeps only the relations among seven fixed points around U and one consecutive pair of free points at a time (the
*transfer relaxation*), counts the three fans edge by edge, and splits the total into the edges around the fixed points and the
two arcs. Each piece has its own exact maximum for every length; together they are one too many, and a computer-found split
into 25 small cases shows that they cannot all be reached at once. Each case is a small table that repeats with "+3 per two
extra points", so one finite computation covers every V.

## 1. The rule (computer data)

Odd V, U = {0, 1, t}, free arcs of lengths n₁ = t − 2 and n₂ = V − t − 1. Over uniform chirotopes with (R):
**max S_χ(U) = f_b(3) − 2 if n₁, n₂ are both even and ≥ 4; f_b(3) − 1 otherwise.**
Checked in every position t = 3 … V−2 at V = 11–21 (72 positions, 39 classes up to reflection) by an independent referee run with
its own encoder (two solvers at V ≤ 19, CaDiCaL at V = 21; every satisfying model re-evaluated in all six orderings;
`data/referee-rerun/`); our own runs give the same values (rows for V = 17, 19, 21 in `data/`). The upper half is
Theorem 13.1 below; the lower half (attainment) is data only. Sign patterns alone give only one unit; the second needs GP.

## 2. Theorem

Odd V, U = (0, 1, t), the ordering (0, 1, t), fan side +1: S = w_0 + w_1^{0} + w_t^{0,1} (fan of 0 untwisted, of 1 twisted by
{0}, of t by {0, 1}; slots as in `proof/tchain.py`). law := 3b − 3. F7 := {V−1, 0, 1, 2, t−1, t, t+1}.
**Transfer family:** (R) on the five-sets that meet U, and the three-term GP relations whose pair meets U, restricted to those
whose points lie inside F7 ∪ {j, j+1} for some j.

**Theorem 13.1.** Let χ be any sign function on the 4-subsets of Z_V that satisfies the transfer family.
(a) If V ≥ 11 and t is even with 6 ≤ t ≤ V − 5 (both arcs even and ≥ 4): |w_0 + w_1^{0} + w_t^{0,1}| ≤ 3b − 5 = law − 2.
(b) If V ≥ 9 and t is odd with 5 ≤ t ≤ V − 4 (both arcs odd and ≥ 3): |w_0 + w_1^{0} + w_t^{0,1}| ≤ 3b − 4 = law − 1.

The absolute value is free: χ ↦ −χ keeps the transfer family and negates every slot value.
**Equivalent form.** Every link degree is at most b ([n4-depth-law/](../n4-depth-law/README.md)). If w_t = b − d (d ≥ 0), then
w_0 + w_1 ≤ 2b − 5 + d in case (a) and ≤ 2b − 4 + d in case (b). The case d = 0 (t's fan full) was proved first, by a different
computation (`e2-first-proof/`, reviewed separately).

**Corollary (one ordering, transfer relaxation → chirotopes).** A uniform chirotope with (R) satisfies the transfer family, so
the bound holds for it in the ordering (0, 1, t). With Lemma A1-OM (all ordering sums of a uniform chirotope are equal;
computer-assisted, eleventh addendum): **max |S_χ(U)| ≤ f_b(3) − 2 over uniform chirotopes with (R), for an adjacent pair and a
single vertex with both free arcs even and ≥ 4, at every odd V** — the upper half of the rule. For real maps whose brackets
satisfy (R), Lemma A1-OM is not needed. Both placements of t (t and V + 1 − t) are covered.

Not claimed: arcs of length 2 (t = 4 or V − 3: the relaxation maximum there is 3b − 4, checked V = 9–31), t = 3 or V − 2, and
attainment by chirotopes.

## 3. Proof

**Pieces (by hand).** Free points: arc 1 = {3, …, t−2} (n points), arc 2 = {t+2, …, V−2} (m points), n + m = 2b − 4. Slots by
edge (j, j+1): fan 0 has j = 2 … V−3, fan 1 has j = 3 … V−2, fan t every j except t−2, t−1, t, t+1.
- **FIX**: edges (t−1, t), (t, t+1) (fans 0 and 1, four slots) and (V−1, 0), (0, 1), (1, 2) (fan t, three slots): seven slots,
  all reading brackets inside F7.
- **ARC1**: edge (2, 3) (fans 0 and t), the n − 1 interior edges (all three fans), edge (t−2, t−1) (fans 0 and 1).
- **ARC2**: edge (t+1, t+2) (fans 0 and 1), the m − 1 interior edges (all three fans), edge (V−2, V−1) (fans 1 and t).
Count: 7 + (3n + 1) + (3m + 1) = 3(V − 4), the total number of slots, so **S = FIX + ARC1 + ARC2**. Every slot on an edge
(j, j+1) reads only brackets inside F7 ∪ {j, j+1}, and so do the kept relations. No fan is constrained anywhere: all three fans
are in the weight.

**Step models and soundness (by hand).** The step model of an interior edge has the 9 points F7 ∪ {j, j+1}, every kept relation
inside them, and the full definitions of the slots on that edge; end models (8 points) and the fixed model (7 points) likewise.
A *state* of a free point j is a few signs χ(sorted{a, b, c, j}) with a, b, c ∈ F7; a *cube* is a choice of signs for a few
fixed brackets. W[q, q′] is the maximum of the edge's slot total over solutions of the step model with states q, q′ at j, j+1 under
the cube (−∞ if none); L, R likewise for the end edges. The restriction of any χ satisfying the transfer family to the points
of a model solves the model, so
  ARC ≤ max over state sequences of L[q₁] + Σ W[q_i, q_{i+1}] + R[q_n] = L ⊗ W^(n−1) ⊗ R (max-plus),
for any choice of state bits. A model is determined by the cyclic order of its labels and by which fans have a slot on the edge,
so the tables do not depend on V, t, j or the parity of t (checked: identical tables on many instances, and identical clause
sets after renaming at 20 instances up to V = 1001 in the review).

**All lengths from one identity.** With tgt(n) := 3n/2 (n even), (3n+1)/2 (n odd), and v_k := L ⊗ W^(n₀−1+2k) (n₀ = 2 or 1), if
v_{k₀+1} ≤ 3 + v_{k₀} componentwise (a finite entry on the left needs a finite entry on the right), then by monotonicity the same
holds for all k ≥ k₀, so bound(n + 2) ≤ bound(n) + 3 from n₀ + 2k₀ on, matching tgt(n + 2) = tgt(n) + 3; the bounds up to there
are computed directly. No component goes from −∞ to a finite value; cases K1 and K18 have components that are −∞ throughout.

**The finite lemmas (computer).**
| Lemma | Statement (transfer family only, no fan condition) | State bits | Period |
|---|---|---|---|
| 13.2 | FIX ≤ 2 | none (7-point model) | — |
| 13.3 | ARC1 ≤ tgt(n), ARC2 ≤ tgt(m), every n, m ≥ 1 | χ(V−1,0,1,j), χ(0,1,2,j), χ(t−1,t,t+1,j) (8 states) | k₀ = 0 |
| 13.4 (cases K1–K23, O1, O2) | under the case's cube: that arc ≤ tgt − 1, every length of the case's parity (n ≥ 2 even / n ≥ 1 odd) | the three above plus 0, 2 or 3 more | k₀ = 0 or 1 |
| 13.5 (cover) | FIX ≥ 2 ⇒ the cube of at least one even case holds, and of at least one odd case | none (7-point model) | — |
The 25 cases are listed in [proof/CASES.md](proof/CASES.md). The two odd cases read: O1: χ(2, t−1, t, t+1) = + ⇒ ARC1 ≤ tgt(n) − 1;
O2: χ(V−1, t−1, t, t+1) = + ⇒ ARC2 ≤ tgt(m) − 1 — the two ends of t's row. The even case list was found by a counterexample-guided
search (`proof/search_cover.py`) and has no claimed meaning; it is one of many valid splits.
The review found that Lemmas 13.2 and 13.3 hold with **no relation at all** (also with GP and (R) removed): the relations enter only
through the case lemmas and the cover. They are therefore pure sign-pattern statements, likely with short hand proofs.

**Assembly (by hand).** S = FIX + ARC1 + ARC2 with FIX ≤ 2, ARC1 ≤ tgt(n), ARC2 ≤ tgt(m). If FIX ≤ 1: S ≤ 1 + tgt(n) + tgt(m).
If FIX = 2: some case of the right parity holds and lowers its arc by one: S ≤ 2 + tgt(n) + tgt(m) − 1. Either way
S ≤ tgt(n) + tgt(m) + 1, which is 3b − 5 for even n, m and 3b − 4 for odd n, m. ∎

## 4. Checks

| Check | Result |
|---|---|
| `proof/prove_branch.py`: Lemmas 13.2–13.5, every table, period identities, tables equal on 8 other instances (even and odd t) | all assertions pass, 14 s; 19,408 table entries |
| `proof/check_branch.py` (same author, same session): every table recomputed at two further instances with a second encoder and Glucose; own max-plus; cover and Lemma 13.2 by enumeration; z3 on 300 entries | all equal |
| exact maximum of S on the full transfer instance (no tables), V = 9–27, every t in range | 3b − 5 (45 even cases), 3b − 4 (55 odd cases): the theorem is sharp in the relaxation |
| the same with a second encoder and CP-SAT, V = 11–21 | same values |
| **independent review** (own encoder, MiniSat 2.2, CaDiCaL 1.5.3, CP-SAT): all 19,408 table entries rebuilt at three new instances; each lemma tested directly on the full instance, V = 9–31 (144 instances, 1,674 case lemmas, all hold and are tight); clause-level audit of every model (only transfer-family clauses and full slot definitions); controls (the period check rejects a false bound, cases without their cube give tgt, a perturbed certificate is detected, 40 real configurations satisfy all 933,920 transfer clauses) | CONFIRMED, no error |

The theorem rests on agreeing solvers and encoders; **there are no DRAT certificates** for the table entries yet.

## 5. What remains open

- Hand proofs of Lemmas 13.2 and 13.3 (they need no relations); certificates for the case lemmas and the cover.
- Arcs of length 2; attainment of the rule by chirotopes for all V (data V ≤ 21).
- The same method for two far pairs and for three pairs (the third unit of two pairs is the subject of the next addendum).

## 6. Files

- `proof/` — `tchain.py` (encoder of the transfer relaxation), `chain3.py` (models, tables, max-plus), `prove_branch.py` (the proof
  computation; from `proof/`: `python3 -I prove_branch.py logs/cover.json logs/certificate_rerun.json`, 14 s, rebuilds the
  certificate), `check_branch.py` (second check; from `proof/`: `python3 -I check_branch.py . logs/certificate_branch.json`, 36 s;
  needs z3-solver), `search_cover.py` (finds the case split; not
  part of the proof), `tri.py`, `direct_max.py`, `direct_cpsat.py` (exact maxima on full instances; CP-SAT needs ortools),
  `sample_check.py`, `refenc.py`, `rev.py` (second encoders); `CASES.md`; `logs/` (certificate with all tables, cover, outputs,
  and the pre-registered predictions `prereg4.txt`).
- `e2-first-proof/` — the first proof of the case d = 0 (code, logs, certificate, independent recomputation).
- `data/` — our rows at V = 17, 19, 21 (`ps*.jsonl`) and the referee's rerun of every position at V = 11–21 with its script.
- `referee/E3-review/`, `referee/E2-review/` — the two cold reviews: claims as submitted, reports, the referees' code and logs.
- Needs `python-sat`; every script in `proof/` runs with `python3 -I <script>` from any folder.
