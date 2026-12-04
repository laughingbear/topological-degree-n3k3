# n = 4: two adjacent pairs with a gap of one cost at least two units, for every odd V ≥ 11 (2026-12-04)

Sixteenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (v1), and arXiv:2610.29808 (v2); cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); (R), GP, uniform chirotopes and Lemma A1-OM (eleventh addendum);
the transfer relaxation and its max-plus chain ([n4-pair-and-single/](../n4-pair-and-single/README.md),
[n4-two-pairs-third-unit/](../n4-two-pairs-third-unit/README.md), [n4-two-pairs-gap2/](../n4-two-pairs-gap2/README.md)).
New results are numbered by addendum. Found with Claude. Everything below was checked in an independent cold review before
publication (`referee/`); where the review asked for changes, they are applied. Not peer-reviewed.

**In one paragraph.** The sharpened depth law (Conjecture A_a) asks that a half-space set lose one unit per adjacency; for two
adjacent pairs, two units. The fourteenth and fifteenth addenda prove this when both gaps between the pairs have at least two free
vertices. Here we close the last case: **two adjacent pairs with one free vertex between them, U = {0, 1, 3, 4}, lose at least two
units at every odd V ≥ 11**, in the transfer relaxation and hence, through Lemma A1-OM, for every uniform chirotope with (R)
(Theorem 16.1 and its corollary). The seven points V−1, 0, …, 5 around the pairs form one fixed block and the free vertices one arc.
The fixed part of the slot sum is at most 2 and the arc at most twice its number of points. A computer-found split into small cases
shows that a fixed part of 1 or 2 costs the arc 1 or 2 units (20 cases for the fixed part 2, 132 for 1), and each case is a max-plus
chain whose period check covers every length at once. Together with the fourteenth and fifteenth addenda, **any two adjacent pairs
at odd V ≥ 13 now cost at least two units**, as Conjecture A_a asks. For this shape the bound is far from sharp: the true loss is
b − 2 and grows with V.

## 1. Statement

Odd V ≥ 11, b = (V − 3)/2, U = (0, 1, 3, 4), the ordering (0, 1, 3, 4), fan side +1, twists {}, {0}, {0, 1}, {0, 1, 3}; slots as in
the thirteenth to fifteenth addenda. law = f_b(4) = 4b − 6. F7 := {V−1, 0, 1, 2, 3, 4, 5}.
**Transfer family T7:** (R) on the five-sets meeting U and the three-term GP relations whose pair meets U, restricted to those
inside F7 ∪ {j, j+1} for some j.

**Theorem 16.1.** Let V ≥ 11 be odd. Every sign function χ on the 4-subsets of Z_V that satisfies T7 has
  |w_0 + w_1^{0} + w_3^{0,1} + w_4^{0,1,3}| ≤ 4b − 8 = law − 2.

**Corollary.** The same bound holds for uniform chirotopes with (R) in this ordering (they satisfy T7), and with Lemma A1-OM:
**max |S_χ(U)| ≤ f_b(4) − 2 over uniform chirotopes with (R), for U = {0, 1, 3, 4}, at every odd V ≥ 11.** For real maps with (R),
Lemma A1-OM is not needed. The reduction from the theorem to the corollary (S = the slot sum, Lemma A1-OM, χ ↦ −χ) is that of the
thirteenth to fifteenth addenda and was not re-reviewed with this addendum. The sentence "any two adjacent pairs at odd V ≥ 13"
combines Theorem 16.1 with Theorems 14.1 and 15.1.

V ≥ 11 is needed: at V = 9 the transfer maximum is 5 > 4b − 8 = 4 (found by the referee).
Not claimed: sharpness for V ≥ 13. The transfer maximum is law − (b − 2) at V = 11, …, 19, which equals the exact deficit b − 2 over
uniform chirotopes with (R) at V = 13, 15, 17 (eleventh addendum's data); a proof of that growth is open (§4).

## 2. Proof

**Pieces (by hand).** Free points: the arc {6, …, V−2}, m = V − 7 points (m even, m ≥ 4). Fan u has the edges (j, j+1),
j = u+2, …, u−3 (mod V): fan 0: j = 2 … V−3; fan 1: 3 … V−2; fan 3: 5 … V−1, 0; fan 4: 6 … V−1, 0, 1.
- **FIX** (10 slots): edges V−1, 0, 1, 2, 3, 4, all inside F7: fan 0 on 2, 3, 4; fan 1 on 3, 4; fan 3 on V−1, 0; fan 4 on V−1, 0, 1.
- **ARC** (4m + 2 slots): edge 5 (fans 0, 1, 3), the m − 1 interior edges 6 … V−3 (all four fans), edge V−2 (fans 1, 3, 4).
Count: 10 + 4m + 2 = 4(V − 4), so S = FIX + ARC (asserted in the code). Every FIX slot reads only brackets inside F7, every slot on
edge j only brackets inside F7 ∪ {j, j+1}, and so do the kept relations.

Step models (F7 and two consecutive free points), end models (F7 and one free point), the fixed model (F7), states, cubes, tables
L, W, R, soundness and the independence of V and j: as in the fourteenth and fifteenth addenda, now in a generic module
(`proof/chaingen.py`) for a fixed block of any length. As in the fifteenth addendum, a case may assume **FIX ≥ L** in every one of
its models; this is sound because FIX reads only brackets of F7, which all models of a chain share. Any choice of state bits gives
an upper bound; more bits only make it tighter.

**The finite lemmas (computer).**
| Lemma | Statement (T7 only; no fan condition) | State bits | Period |
|---|---|---|---|
| 16.2 | FIX ≤ 2 | none (7-point model) | — |
| 16.3 | ARC ≤ 2m for every even m ≥ 4 | the four row bits (V−1,0,1,p), (0,1,2,p), (2,3,4,p), (3,4,5,p) | k₀ = 0 |
| 16.4 (20 cases) | under the case's cube (2–7 brackets of F7) and FIX ≥ 2: ARC ≤ 2m − 2 for every even m ≥ 4 | row bits + up to 5 extra triples | k₀ = 0 |
| 16.5 (132 cases) | under the case's cube (2–14 brackets of F7) and FIX ≥ 1: ARC ≤ 2m − 1 for every even m ≥ 4 | row bits + up to 4 extra triples | k₀ = 0 |
| 16.6 (covers) | every sign function on F7 satisfying the T7 relations inside F7 with FIX ≥ 2 (resp. ≥ 1) contains the cube of one of the 20 (resp. 132) cases | none (7-point model) | — |

The period check starts at m = 4 (V = 11): if v_{k+1} ≤ v_k + 4 componentwise, the bound propagates to all larger m
(two more points add 4 to 2m − c). The extra state bits of each case were found from the solver's UNSAT core: a joint instance
whose neighbouring step models share each candidate triple's brackets only under a selector, so the core names the triples the
bound needs (`proof/needbits.py`). The cases were found by a counterexample-guided search (`proof/cover7b.py`, the level-1 search
split over two machines), 49 and 382 cases, merged and greedily minimised to 20 and 132 (`proof/merge7b.py`); every kept case is
needed. They are listed in [proof/CASES.md](proof/CASES.md) and have no claimed meaning.

**Assembly (by hand).** S = FIX + ARC and FIX ≤ 2 (16.2). If FIX ≤ 0: S ≤ 2m (16.3). If FIX = 1: some level-1 case holds (16.6), so
ARC ≤ 2m − 1 (16.5) and S ≤ 2m. If FIX = 2: some level-2 case holds, so ARC ≤ 2m − 2 (16.4) and S ≤ 2m. Always
S ≤ 2m = 2(V − 7) = 4b − 8. The lower bound follows from χ ↦ −χ. ∎

## 3. Checks

| Check | Result |
|---|---|
| transfer maxima and profile on the full T7 instance, V = 11, …, 19 (`proof/gap1.py`) | law − (b − 2) at every V; FIX max 2; ARC max 3m/2 + 2 |
| `proof/lemmaU2m.py`: Lemmas 16.2, 16.3 with tables at V = 21 labels (CaDiCaL 1.9.5) and V = 25 labels (Glucose 4); control "ARC ≤ 2m − 1", which must fail | both hold; the control fails |
| `proof/merge7b.py`: both levels rebuilt at V = 25 labels with Glucose 4 | 20/20 and 132/132 with k₀ = 0, covers complete, every case needed |
| `proof/direct7b.py`: every case on real T7 instances, no chain, V = 11, 13, 15, 17: cube + FIX ≥ L ⇒ exact ARC ≤ 2m − L | 608 checks, 0 violations; the bound is attained in 7 checks, all at V = 11 (for V ≥ 13 the real arc loses more than the case asks) |
| **independent review**: an own encoder written from the definitions (CryptoMiniSat, MiniSat 2.2); all 152 cases through an own chain, and 10 again with MiniSat at V = 31 labels; independence of the labels at seven (V, j); Lemma 16.2 and both covers re-derived **without a SAT solver** by enumerating all 2,636,064 sign functions on F7 satisfying the relations inside F7; the statement attacked directly ("S ≥ law − 1") at V = 11, …, 51 | **no error**: every case table and cover agrees; FIX takes the values −2 … 2 on 4,948 / 306,704 / 2,012,760 / 306,704 / 4,948 sign functions, and every one with FIX ≥ 1 (resp. = 2) contains a level-1 (resp. level-2) cube; the attack is unsatisfiable at every V tried |

The evidence is two independent implementations that agree in every case, four solvers (CaDiCaL 1.9.5, Glucose 4, CryptoMiniSat,
MiniSat 2.2), and a solver-free check of the 7-point lemmas; there are no DRAT certificates yet for the chain lemmas.

## 4. What remains open

- The true deficit for this shape, b − 2 (it grows with V). In the relaxation the arc is worth only 3/2 per free point; a lemma
  "ARC ≤ 3m/2 + 2" would give a deficit ≥ b − 4 for every V. It needs a cover over fixed configurations with a richer chain state;
  a first search found about 400 cases and then hit its 10-bit limit (`proof/cover7.py`, not part of the proof).
- Three or more pairs: the exact deficit grows with the arc lengths (computer data to V = 23); a "cost five" rule for three far
  pairs holds in every class computed but is not proved.
- Certificates for the chain lemmas; attainment questions.

## 5. Files

- `proof/` — `tp.py` (encoder of the transfer relaxation for any U), `chaingen.py` (the generic models, tables and max-plus chain for a
  one-block fixed set; compare with `chain4_addendum15.py`, the chain of the fifteenth addendum), `gap1.py` (exact maxima and
  profiles), `lemmas7.py`, `lemmaU2m.py` (Lemmas 16.2, 16.3 and the control), `needbits.py` (the core-guided bit search),
  `cover7b.py`, `merge7b.py` (the case search and the merge, recheck and minimisation; `merge7b.py` is also the proof check of 16.4–16.6),
  `direct7b.py` (the direct check), `cover7.py` (the unfinished search of §4); `CASES.md`.
- `proof/logs/` — exact maxima (`p115_gap1.jsonl`), lemmas (`p116_*`, `p119_lemmaU2m.json`), the bit searches (`p117_*`), the case
  searches (`p119_*`), the merged covers (`p120_level1_merged.json`, `p120_level2_merged.json`) and their V = 25 Glucose rebuilds,
  the direct check (`p120_direct.json`, re-run identically after the review as `p121_regress_direct.json`), and the pre-registered
  predictions (`prereg6.txt`, P115–P121; P119's predictions were written after a smoke test and P120 has a result line only, as the log
  says).
- `referee/` — the review prompt as submitted, the report, the referee's own encoder and scripts with all logs, and the referee's
  re-runs of the package.
- Needs `python-sat`. Run from `proof/`:
  ```
  python3 -I gap1.py . out.jsonl 11 13 15 17 19
  python3 -I lemmaU2m.py out.json
  python3 -I merge7b.py out.json 2 25 glucose4 logs/p120_level2_merged.json
  python3 -I merge7b.py out.json 1 25 glucose4 logs/p120_level1_merged.json
  python3 -I direct7b.py out.json
  ```
