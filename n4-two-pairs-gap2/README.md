# n = 4: two adjacent pairs with a gap of two cost at least two units, for every odd V ≥ 11 (2026-12-04)

Fifteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (v1), and arXiv:2610.29808 (v2); cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M ([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md));
(R), GP, uniform chirotopes and Lemma A1-OM (eleventh addendum); the transfer relaxation and its max-plus chain
([n4-pair-and-single/](../n4-pair-and-single/README.md), [n4-two-pairs-third-unit/](../n4-two-pairs-third-unit/README.md)).
New results are numbered by addendum. Found with Claude. Everything below was checked in an independent cold review before
publication (`referee/`); where the review asked for changes, they are applied. Not peer-reviewed.

**In one paragraph.** The sharpened depth law (Conjecture A_a) asks that a half-space set lose one unit per adjacency. For two
adjacent pairs this is two units. The twelfth addendum proves it when both gaps between the pairs have at least four free
vertices, and the fourteenth gives three units when both have at least three. Here we close the remaining far case: **two adjacent
pairs with exactly two free vertices between them, U = {0, 1, 4, 5}, lose at least two units at every odd V ≥ 11**, in the
transfer relaxation and hence, through Lemma A1-OM, for every uniform chirotope with (R) (Theorem 15.1 and its corollary). The
eight points V−1, 0, …, 6 around the two pairs form one fixed block and the free vertices one arc. The fixed part of the slot sum
is at most 3 and the arc at most twice its number of points; together one too many. A computer-found split into 22 small cases
shows that a fixed part of 3 costs the arc one unit, and each case is a max-plus chain whose period check covers every length at
once. The bound is sharp: it is the exact maximum of the relaxation at every V = 11, …, 25. Together with the fourteenth addendum,
**every two adjacent pairs at odd V ≥ 13 whose two gaps both have at least two free vertices now cost at least two units**; among
two pairs only a gap of one free vertex is left.

## 1. Statement

Odd V ≥ 11, b = (V − 3)/2, U = (0, 1, 4, 5), the ordering (0, 1, 4, 5), fan side +1, twists {}, {0}, {0, 1}, {0, 1, 4}; slots as in
the thirteenth and fourteenth addenda. law = f_b(4) = 4b − 6. F8 := {V−1, 0, 1, 2, 3, 4, 5, 6}.
**Transfer family T8:** (R) on the five-sets meeting U and the three-term GP relations whose pair meets U, restricted to those
inside F8 ∪ {j, j+1} for some j.

**Theorem 15.1.** Let V ≥ 11 be odd. Every sign function χ on the 4-subsets of Z_V that satisfies T8 has
  |w_0 + w_1^{0} + w_4^{0,1} + w_5^{0,1,4}| ≤ 4b − 8 = law − 2.

**Corollary.** The same bound holds for uniform chirotopes with (R) in this ordering (they satisfy T8), and with Lemma A1-OM:
**max |S_χ(U)| ≤ f_b(4) − 2 over uniform chirotopes with (R), for U = {0, 1, 4, 5}, at every odd V ≥ 11.** For real maps with (R),
Lemma A1-OM is not needed. The bound equals the exact maximum over uniform chirotopes with (R) at V = 13, …, 21 (eleventh addendum's
data). The reduction from the theorem to the corollary (S = the slot sum, Lemma A1-OM, χ ↦ −χ) is that of the thirteenth and
fourteenth addenda and was not re-reviewed with this addendum.

Not claimed: attainment for every V; a gap of one free vertex (U = {0, 1, 3, 4}, where the deficit grows like b − 2).

## 2. Proof

**Pieces (by hand).** Free points: the arc {7, …, V−2}, m = V − 8 points (m odd, m ≥ 3). Fan u has the edges (j, j+1),
j = u+2, …, u−3 (mod V): fan 0: j = 2 … V−3; fan 1: 3 … V−2; fan 4: 6 … V−1, 0, 1; fan 5: 7 … V−1, 0, 1, 2.
- **FIX** (14 slots): edges V−1, 0, 1, 2, 3, 4, 5, all inside F8: fan 0 on 2, 3, 4, 5; fan 1 on 3, 4, 5; fan 4 on V−1, 0, 1;
  fan 5 on V−1, 0, 1, 2.
- **ARC** (4m + 2 slots): edge 6 (fans 0, 1, 4), the m − 1 interior edges 7 … V−3 (all four fans), edge V−2 (fans 1, 4, 5).
Count: 14 + 4m + 2 = 4(V − 4), so S = FIX + ARC. Every FIX slot reads only brackets inside F8, every slot on edge j only brackets
inside F8 ∪ {j, j+1}, and so do the kept relations.

Step models (F8 and two consecutive free points), end models (F8 and one free point), the fixed model (F8), states, cubes, tables
L, W, R, soundness and the independence of V and j: exactly as in the thirteenth and fourteenth addenda, with one addition. A case
may also assume **FIX ≥ 3** in every one of its models. This is sound because FIX reads only brackets of F8, which all models of a
chain share, so the restriction of a global χ with FIX ≥ 3 satisfies the assumption in each of them.

**The finite lemmas (computer).**
| Lemma | Statement (T8 only; no fan condition) | State bits | Period |
|---|---|---|---|
| 15.2 | FIX ≤ 3 | none (8-point model) | — |
| 15.3 | ARC ≤ 2m for every odd m ≥ 3 | the four row bits (V−1,0,1,p), (0,1,2,p), (3,4,5,p), (4,5,6,p) | k₀ = 0 |
| 15.4 (22 cases) | under the case's cube (2–7 brackets of F8) and FIX ≥ 3: ARC ≤ 2m − 1 for every odd m ≥ 3 | row bits, or row bits + 1 or 3 extra triples | k₀ = 0 |
| 15.5 (cover) | every sign function on F8 satisfying the T8 relations inside F8 with FIX ≥ 3 contains the cube of one of the 22 cases | none (8-point model) | — |
The period check starts at m = 3 (V = 11): v₀ = L·W², and if v_{k+1} ≤ v_k + 4 componentwise the bound propagates to all larger m
(2(m + 2) − 1 = 2m − 1 + 4). Without a cube, "FIX ≥ 3" alone does not give Lemma 15.4 in the chain (bound 2m at m = 3); with the row
bits alone, some cases see no loss although real instances lose two to four units, and one extra state bit fixes them. The cases are
listed in [proof/CASES.md](proof/CASES.md). They were found by a counterexample-guided search (`proof/cover.py`, then the faster
`proof/cover2.py`, which seeds each cube with the solver's UNSAT core on real instances), 39 cases, greedily minimised to 22, every
kept case needed. They have no claimed meaning.

**Assembly (by hand).** If FIX ≤ 2: S ≤ 2 + 2m (Lemmas 15.2, 15.3). If FIX = 3: some case holds (15.5), so ARC ≤ 2m − 1 (15.4) and
S ≤ 2 + 2m. Always S ≤ 2 + 2(V − 8) = 2V − 14 = 4b − 8. The lower bound follows from χ ↦ −χ. ∎

## 3. Checks

| Check | Result |
|---|---|
| exact maxima on the full T8 instance, V = 11, …, 25 (`proof/gap2.py`) | law − 2 at every V; FIX max 3, ARC max 2m; given FIX ≥ 3 the arc maximum is 2m − 1 at V = 11 and 2m − 2 for V ≥ 13 |
| `proof/lemmas.py`: Lemmas 15.2, 15.3; two controls that must fail ("FIX ≥ 2 ⇒ ARC ≤ 2m − 1", "ARC ≤ 2m − 1") | 15.2, 15.3 hold; both controls fail |
| `proof/verify.py` (1): all 22 cases, the cover, 15.2 and 15.3 again with tables built at other labels (V = 25) and a second solver (Glucose 4) | 22 of 22, cover complete, every case needed |
| `proof/verify.py` (2): every case on real T8 instances, no chain, V = 11, 13, 15, 17: cube + FIX ≥ 3 ⇒ exact ARC ≤ 2m − 1 | 88 checks, 0 violations (the bound is attained only at V = 11: for V ≥ 13 the real arc loses at least two) |
| **independent review**: the package re-run at V = 29 labels with MiniSat 2.2; an own encoder written from the definitions (MiniSat 2.2 with its own counter; z3 pseudo-boolean); the diff against the fourteenth addendum's chain code; slot sets and the count asserted for V = 11–19 | **no error**: all 22 case tables recomputed entry by entry and equal; direct statement at m = 3, …, 11 with 0 violations; cover unsatisfiable in two back ends, each case needed; every finite table entry (43,768) attained by a model and entry + 1 unsatisfiable in two solver families; chain against exact values on 70 random (cube, bits, assumption) triples, 210 comparisons, never below the exact value |
The evidence is two independent implementations that agree in every entry, with four solvers (CaDiCaL 1.9.5, Glucose 4,
MiniSat 2.2, z3); there are no DRAT certificates yet. The instances are small (8–10 points), so certificates are feasible.

## 4. What remains open

- Two adjacent pairs with a gap of one free vertex, U = {0, 1, 3, 4} (deficit b − 2 in the data: it grows with V).
- Three or more pairs: the exact deficit grows with the arc lengths (computer data to V = 21); a "cost five" rule for three far
  pairs holds in every class computed but is not proved.
- Certificates; hand proofs of Lemmas 15.2, 15.3; attainment for every V.

## 5. Files

- `proof/` — `tp.py` (encoder of the transfer relaxation for any U), `chain4.py` (the fourteenth addendum's models, tables and
  max-plus chain; changes for this shape are marked in its header: z = 4 allowed, the edge (2, 3) belongs to FIX, the optional
  assumption FIX ≥ fixmin in every model, the period check from any start), `gap2.py` (exact maxima and profiles), `lemmas.py`
  (Lemmas 15.2, 15.3 and the controls), `cover.py`, `cover2.py` (the case search; not part of the proof), `verify.py` (the proof check:
  `python3 -I verify.py logs/p112b_cover_V21.json out.json 25 glucose4`, under a minute); `CASES.md`.
- `proof/logs/` — exact maxima (`p110_gap2.jsonl`), lemmas and controls (`p111_*`), the case searches (`p112_*`, `p112b_*`; the kept
  cover is `p112b_cover_V21.json`), the checks (`p113_*`), the re-runs after the review's code fixes (`p114_*`), and the
  pre-registered predictions (`prereg6.txt`, P110–P114).
- `referee/` — the review prompt as submitted, the report, the referee's own encoder and scripts with all logs.
- Needs `python-sat`; every script in `proof/` runs with `python3 -I <script>` from any folder.
