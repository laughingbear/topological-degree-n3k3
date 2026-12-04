# n = 4: many far adjacent pairs — each costs a unit (2026-12-03)

Twelfth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the topological
degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3), cyclic polytopes C(V,4). Notation as in the earlier addenda:
b = ⌊(V−3)/2⌋, f_b(h) = hb − h(h−1)/2, S(U) = deg C − deg C^(U); Lemma M ([n4-adjacent-pairs/](../n4-adjacent-pairs/README.md));
(R), the three-term Grassmann–Plücker relations (GP), uniform chirotopes, Lemma A1-OM, Conjecture OM and Theorem C1
([n4-gp-and-adjacency/](../n4-gp-and-adjacency/README.md), eleventh addendum).
Found with Claude. Everything below was checked in two independent cold reviews before publication (`referee/`); where a
review corrected our text, the corrected text is used. Not peer-reviewed.

*Naming.* From this addendum on, new results are numbered by addendum (Theorem 12.1, Lemma 12.2, …), because the letters
have started to collide across addenda.

**In one paragraph.** The eleventh addendum showed that two far adjacent pairs cost two units below the depth law (Theorem
C5). Here we show that any number k of adjacent pairs, each at least four free vertices from the next, cost at least k units:
|S(U)| ≤ f_b(2k) − k (Theorem 12.1). The proof averages over the orderings that keep each pair together and sorts the slots of
each fan into three kinds. Slots near no other pair are handled by hand (they give the one unit per pair that sign patterns
already see, via the two free ends of Theorem C1). Slots of one pair that lie next to another pair are handled by one finite
lemma (the *cross lemma*, Lemma 12.2), which needs (R) and GP together and has proof files verified by drat-trim; when the
gaps are at least 6 it holds in every single ordering, with all its hypotheses on ten points (Lemma 12.3). Sign patterns alone
give only f_b(2k) − k + C(k,2) by the same count, which is no bound at all from k = 3 on, so the Grassmann–Plücker relations do
real work here. New compared with the eleventh addendum is the case k ≥ 3.

## 1. Statement

Let V be odd and U = P_1 ∪ … ∪ P_k, P_i = {y_i, x_i = y_i + 1}, with every *gap* (number of free vertices between consecutive
pairs, cyclically) at least 4. So V ≥ 6k.

**Theorem 12.1 (computer-assisted; conditional on Lemma A1-OM).** For every uniform rank-4 chirotope χ satisfying (R),
  |S_χ(U)| ≤ kV − 2k² − 3k = f_b(2k) − k.
For every real vertex map whose brackets are all nonzero and satisfy (R) the same bound holds without Lemma A1-OM. In
particular a half-space set made of k such pairs has |deg C| ≤ f_b(2k) − k.

- k = 1 is Theorem A (an adjacent pair), k = 2 is contained in Theorem C5 (which also allows a gap of 3). **New: k ≥ 3.**
- The bound is not sharp: for two far pairs the true maximum at V = 15, 17 is f_b(4) − 3 (eleventh addendum, §6).
- The range never reaches h = b: h = 2k ≤ V/3.

## 2. Proof

**Windows and slots.** Put Win(P) = {y − 2, …, x + 2} (six consecutive points). Since every gap is ≥ 4, the windows of different
pairs are disjoint. In the fan of u ∈ P (Lemma M, side +1) slot j is the edge (j, j+1), j = u+2, …, u−3; its value depends only
on the brackets of the five points u−1, u, u+1, j, j+1. Call slot j a **cross slot towards Q** if j, j+1 ∈ Win(Q) for a pair
Q ≠ P (five per fan and Q), and **plain** otherwise (V − 4 − 5(k−1) per fan).

(a) *Plain slots see no other pair.* Every edge that contains a point of a pair Q lies inside Win(Q); so the edge of a plain slot
contains no point of another pair, and u ± 1 are not in another pair (gaps ≥ 4). Hence a plain slot's value depends on the
twist only through the partner of u.

(b) *Cross slots see only P and Q.* Their five points lie in Win(P) ∪ Win(Q), which contains no point of a third pair. So
their value depends only on (partner twisted or not, Q twisted or not).

**Step 1 (averaging).** By Lemma A1-OM (for a real map: because all ordering sums are equal to deg C − deg C^(U)) S_χ(U)
equals each Lemma M ordering sum, hence their average over the k!·2^k orderings that keep each pair together (any internal
order). For u ∈ P the twist in u's term is (partner, if listed before u) ∪ (the pairs listed before P). Over these orderings the
internal order of P and the relative order of P and Q are independent fair coins, so the state (partner in or out, Q in or out)
is uniform on four values for each Q ≠ P, and the partner state is uniform on two values.

**Step 2 (plain slots; by hand).** Take one pair P and sum the values of its 2(V − 5k + 1) plain slots (both fans) over the two
partner states.
- A plain slot is nonzero in at most one of the two states. (Its four brackets are lg on {u−1, u, j, j+1} and s_1, s_2, s_3 with
  one point replaced by u + 1; a nonzero value needs lg = −s_1 = −s_2 = −s_3. Twisting the partner u + 1 flips all three s_t and
  not lg; twisting the partner u − 1 flips lg and the two s_t that contain u − 1. Either way the condition fails in the other
  state.) So each plain slot contributes at most 1.
- The six slots y+2, y+3 (fan of y), y+3 (fan of x) and y−3 (fan of y), y−3, y−2 (fan of x) are plain (with gaps ≥ 4 their
  edges contain no point of another pair and do not lie in another window), and they are the two *end triples* of Theorem C1 /
  Theorem Q⁺: the three slots of a triple cannot all be nonzero (identities (E1), (E2) of the eleventh addendum, §4). So each
  triple contributes at most 2. (Also checked by exhaustive enumeration over all sign vectors of the brackets involved: 512 for
  a triple, 131,072 for the six slots, at six positions including a pair on the edge (V−1, 0).)
Sum over the two states ≤ (2V − 10k − 4) + 4 = 2V − 10k; average ≤ V − 5k per pair.

**Step 3 (cross slots).** For two pairs P, Q let CROSS(P, Q) be the sum, over the four fans of y_P, x_P, y_Q, x_Q and the four
states N ∈ {∅, {partner}, other pair, {partner} ∪ other pair}, of the values of the cross slots of that fan towards the other
pair (5 per fan, 80 terms). By Step 1 and (b) the cross slots between P and Q contribute CROSS(P, Q)/4 to the average.

**Lemma 12.2 (cross lemma).** Let A, B be two disjoint runs of six consecutive points on a cycle, A = {y−2, …, x+2},
B = {z−2, …, w+2}. For every sign function on the 4-subsets of the twelve points A ∪ B satisfying (R) on every 5-subset and GP
on every 6-subset, CROSS ≤ 24. (Without (R) and GP the maximum is 28.)
The value of CROSS depends only on the brackets inside A ∪ B, and the slot values, (R) and GP are invariant under every bijection
that preserves the cyclic order (brackets are alternating; a facet tuple "edge, edge" is changed by an even permutation at most;
the five circuit signs of a 5-set, and the three GP terms of a 6-set, change by one common sign). So the lemma is one finite
statement on twelve labelled points. Proof: computer, §3.

**Step 4 (adding up).** S_χ(U) ≤ k(V − 5k) + 6·C(k, 2) = kV − 2k² − 3k = f_b(2k) − k (using f_b(2k) = kV − 2k² − 2k at odd V).
The lower bound follows by applying this to −χ. ∎

**Second proof for gaps ≥ 6, with a per-ordering cross lemma.** Use windows of eight points {y−3, …, x+3} (seven cross slots per
fan; the six end-triple slots are then the slots inside the own window; V − 7k outside slots per fan). Steps 1, 2 are unchanged
(per pair: outside ≤ V − 7k, own window ≤ 2). For the cross slots no averaging is needed:

**Lemma 12.3 (per-ordering cross lemma).** Let A = {y−3, …, x+3} and B = {z−3, …, w+3} be disjoint runs of eight points, and fix
one of the 8 orderings of y, x, z, w that keep each pair together. In this ordering each of the four fans has one twist state
(∅, partner, other pair, partner + other pair, in the order the vertices are listed); count the 7 slots of each fan whose edge
lies in the other run (28 terms). If the sign function satisfies (R) on every 5-subset and GP on every 6-subset of the ten points
T10 = {y−2, y−1, y, x, x+1, z−1, z, w, w+1, w+2}, the 28 terms sum to at most 10. (Sign functions without these relations reach
12; with them, 10 is attained.)

In a pair-block ordering of all k pairs, the cross slots between P and Q are evaluated in the states that the restriction of the
ordering to P ∪ Q gives, so every single ordering sum has cross part ≤ 10·C(k,2). With Steps 1, 2:
S ≤ k(V − 7k) + 2k + 10·C(k,2) = f_b(2k) − k. (Averaged over the 8 orderings Lemma 12.3 gives CROSS ≤ 40 for eight-point
windows.) The windows only decide which 28 slots are counted; the relations used live on the ten points T10. Label invariance:
as above.

**Lemma 12.4 (one unit, one relation).** With a = y−1, e = w+1, b = y−2: if the GP relation on {a, y, x, z, w, e} with the pair
(y, w) holds, then slot (w, e) of the fan of y (untwisted) plus slots (b, a), (a, y), (y, x) of the fan of w twisted by {y, x, z}
is at most 2 (sign functions: 3).
*Proof.* Neighbouring slots of one fan in one state cannot both be +1, so a sum of 3 forces the first, second and fourth slots to
+1 and the third to 0; this fixes [a,y,w,e] = [y,x,w,e] = +, [a,y,w,x] = [z,w,a,e] = [z,w,y,x] = [z,w,y,e] = −, and the third
slot being 0 forces [z,w,a,y] = +. Then the three terms [y,w,x,z][y,w,e,a], −[y,w,x,e][y,w,z,a], [y,w,x,a][y,w,z,e] are all +,
so the relation fails. ∎
Each unit of the cross lemma is paid by some relation, but the units do not come from separate small lemmas: in one ordering
the smallest sets of slots that lose a unit have three or four slots, while the whole statement needs about a hundred
relations (deletion-minimal cores). Lemma 12.4 is the cleanest single unit.

**Where the method stops.** Gap 3: for two pairs the joint local maximum is exactly what the bound needs (that case is Theorem
C5), but for k ≥ 3 an end triple would be counted twice; no proof. Gaps 2 and 1: the local maxima exceed what is needed (28 vs
24, 24 vs 16), so the method cannot give the bound there, although the bound itself is not contradicted (V = 13, two pairs:
maxima 11, 12, 11 at gaps 3, 2, 1 against 2V − 14 = 12).

## 3. The computer part

| Statement | Instance | Solvers | Proof file |
|---|---|---|---|
| Lemma 12.2: CROSS ≥ 25 is unsatisfiable | 12 points, all (R) and GP | CaDiCaL 1.5.3, Glucose 4.1 (referee's encoder) | `referee/L-review/cert/cross_r2_ge25.cnf`, `.drup` (Glucose 4.1): drat-trim VERIFIED |
| same, value 24 attained | | two independent encoders agree on the maximum 24 at V = 17 (0,1,7,8), V = 19 (0,1,8,9) and adjacent windows V = 17 (0,1,6,7) | — |
| **Lemma 12.3: sum ≥ 11 is unsatisfiable, for each of the 8 orderings** | 6,704 variables, 52,392 clauses each | Glucose 4 (proofs), CaDiCaL 1.9.5, MiniSat 2.2, Lingeling (referee) | `referee/HP3-review/proofs/ten_ord_<ordering>.cnf`, `.drup` (196–304 lemmas): all 8 drat-trim VERIFIED; "≥ 10" SAT with evaluated sum 10 |
| eight-point cross lemma averaged: CROSS ≥ 41 unsatisfiable (implied by the row above) | 16 points, (R) on 7 five-sets, GP on 17 six-sets | Glucose 4 | `cross/cert/cross_seed3.cnf`, `.drup` (own RUP checker) and `referee/L-review/cert/cross_r3_ge41_own.*`: drat-trim VERIFIED |

Encoder checks: the eight-point CNF was compared with the statement clause by clause (first review); the second referee's encoder
was validated on 40 real configurations (1,588 link-degree terms, 428 ordering sums, 0 mismatches) and its slot form on 12,000
random cases. Placement invariance: proved (above) and checked on 320 placements (averaged lemma) and 224 placements (Lemma
12.3, V = 17–25). Further checks in the first review: the reduction mechanically on 73 placements (k = 1..5, gaps ≥ 6) and 60
placements (gaps ≥ 4); the theorem on full models with only the local constraints for two pairs (V = 16–25) and, split into
parts, for three and four pairs; real configurations at V = 27 (largest |S| 16 against the bound 54: no contradiction, but a
weak test).

## 4. What remains open

- A hand proof of the cross lemma (any version); Lemma 12.4 is the only hand-proved piece.
- Gap 3 with three or more pairs; gaps 2 and 1 (the local method fails there).
- The further units. Computed maxima lie well below the bound: f_b(4) − 3 for two far pairs (V = 15, 17). These units come from
  relations that are not local to the pairs.
- Lemma A1-OM is used as proved in the eleventh addendum (computer-assisted).

## 5. Files

- `cross/` — `rad.py` (encoder, cold-reviewed in the eighth addendum), `fr.py` (real configurations), `fxcross.py` (the
  eight-point cross lemma: `mus <seed>` finds a deletion-minimal relation family, `cert <family.json> <out>` writes the CNF and a
  DRUP proof and checks it by unit propagation), `fxlocal.py`, `fxlocal2.py`, `fxlocal3.py` (window maxima), `fxeval.py`;
  logs in `cross/logs/`, the averaged lemma's CNF and proof in `cross/cert/`.
- `referee/L-review/` — the first cold review: claims as submitted, report, the referee's encoder `code/lenc.py` and scripts,
  logs, and three certificates (Lemma 12.2 in `cert/cross_r2_ge25.*`).
- `referee/HP3-review/` — the second cold review: claims as submitted, report, the referee's encoder `code/refenc.py`,
  `code/a8b_tenpoint.py` (Lemma 12.3), the 16 proof pairs in `proofs/`, drat-trim outputs in `logs/`.
- `verify/rup_check.py` — a small solver-free DRUP checker (unit propagation only; `python3 -I verify/rup_check.py f.cnf p.drup`).
  All 19 proof files of this addendum pass it (`verify/rup_check.log`), independently of the referees' drat-trim runs; a truncated
  proof is rejected.
- Large CNF files are gzipped (`gunzip -k file.cnf.gz` before checking a proof; the checker also reads `.gz` directly).
- Every script in `cross/` runs with `python3 -I <script>` from any folder (needs `python-sat`; `fr.py` needs `numpy`); the
  referees' scripts are shipped as they were run.
