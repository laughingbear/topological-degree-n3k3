# n = 4: R1\* at V = 15 (k = 6) through oriented-matroid liftings, the slack hypothesis C_max at the lifting level for N ≤ 13, and the S-rule is false for real heights (2026-12-14)

> **Status: published 2026-12-14. Not peer-reviewed.** Every statement below is taken from the outcome register of cold-review batch 25
> (`records/register-batch25.md`; the referee's report, code and logs are in `referee/`), which wins over the frozen records.
> Remarks 35.6 and 35.7 report computations that have not been reviewed and are labelled as such. `python3 -I verify35.py` reruns the exact
> checks that need no SAT solver (§8).

Thirty-fifth addendum. **Conjecture R1\*** (for odd V = 2k + 3, x_v ≤ k² at every vertex of every vertex map on C(V,4); Corollary
28.10(c) shows that R1\* at every odd V gives the constant 1/8 on C(V,4)) was proved for k ≤ 5: at V = 7 and 9 in the twenty-ninth
addendum ([n4-gale-dual/](../n4-gale-dual/README.md)) and at V = 11 and 13 in the thirty-third (Theorem 33.10,
[n4-R1star-k4-k5/](../n4-R1star-k4-k5/README.md)). Here:

- **R1\* is proved at V = 15 (k = 6)**, computer-assisted (Theorem 35.1): Φ_true ≤ 36 for every generic planar path of 14 vectors. The
  proof does not use the linear program (E_LP). It bounds the maximum over oriented-matroid liftings, which contains every pattern of
  real heights (Lemma 35.5), by one SAT question over all chirotopes on 14 labels.
- **Φ_true ≤ 30 for every generic planar path of 13 vectors** (Theorem 35.2).
- **The slack hypothesis C_max holds at the lifting level, and hence for real heights, for every N ≤ 13** (Theorem 35.3). The
  thirty-fourth addendum ([n4-gadgets-and-saturation/](../n4-gadgets-and-saturation/README.md), §6) showed that it is false for the LP
  value Φ_LP.
- **The S-rule is false for real heights** (Proposition 35.4). Three exact integer witnesses are given, at N = 10 and 11.

Every UNSAT answer used by Theorems 35.1–35.3 was obtained in two independently written SAT encodings. For 9 ≤ N ≤ 13, and for the
query of Theorem 35.1, every query also has a DRAT proof verified by drat-trim in at least one encoding. At N = 7 and 8 there is no proof
file (§4).

As the twenty-ninth and thirty-third addenda note, deg ≤ D(V) is already known for V ≤ 15, so Theorem 35.1 gives no new degree value.
R1\* is the stronger vertex-by-vertex statement. By Lemma 28.7 (x_v + w_v = 2·deg) it says 2·deg ≤ k² + min_v w_v. No novelty is
claimed beyond the statements themselves. Found with Claude.

## 1. Setting

Thirty-fifth addendum. The setting is that of the twenty-ninth, thirty-second and thirty-third addenda (open-path form, Theorems 29.1
and 29.2).

- **Paths.** γ = (g_0, …, g_n) is a generic planar path: N = n + 1 vectors in ℝ³ (n arcs), every three linearly independent. Its
  chirotope is χ(a, b, c) = sign det(g_a, g_b, g_c) for a < b < c. For R1\* at k, N = 2k + 2 and n = 2k + 1.
- **Crossing pairs.** For 1 ≤ i and i + 2 ≤ j ≤ n put S = {i − 1, i, j − 1, j} = {a < b < c < d}. The pair (i, j) **crosses** when its
  Cramer vector λ = (det(g_b, g_c, g_d), −det(g_a, g_c, g_d), det(g_a, g_b, g_d), −det(g_a, g_b, g_c)) has all four entries of one
  sign σ (Theorem 29.2(b)). This depends only on χ restricted to S. The planar sign of the pair is ι_ij = −σ = −sign det(g_i, g_{j−1}, g_j).
- **Φ_true.** For heights h ∈ ℝ^N and a crossing pair put α = σλ > 0 and η_ij(h) = sign(α_a h_a + α_b h_b + α_c h_c + α_d h_d). Then
  X(h) = Σ over crossing pairs of ι_ij · η_ij(h), and Φ_true(γ) is the maximum of X(h) over generic h. **R1\* at k** is the statement
  Φ_true(γ) ≤ k² for every generic planar path with N = 2k + 2 (Theorem 29.2(d)).
- **Ends.** The **left band** is the set of crossing pairs with i ≤ 2 (those whose 4-set meets {0, 1}). The **right band** is the set of
  crossing pairs with j ≥ n − 1 (those whose 4-set meets {n − 1, n}). The left band has at most 2n − 5 pairs. ℓ_true,e(γ) is the maximum
  over generic h of the sum of ι·η over the band at the end e ∈ {L, R}.
- **B(n) and τ.** B(n) = Σ_{j=3..n} ⌈(j − 2)/2⌉ (as in the thirty-third addendum, §1). It is the sum of the row bounds of Theorem 29.2(c),
  and B(2k + 1) = k². In particular B(12) = 30 and B(13) = 36. Put τ = τ(n) = B(n) + n − 2.
- **Liftings.** A lifting of a uniform rank-3 chirotope χ on {0, …, n} is a uniform rank-4 chirotope X on {0, …, n} ∪ {∞} with
  X(a, b, c, ∞) = χ(a, b, c). Its **lifting sum** is the sum of X(i − 1, i, j − 1, j) over the crossing pairs of χ.
  - Φ_OM(χ) is the maximum of the lifting sum over all liftings of χ.
  - ℓ_OM,L(χ) and ℓ_OM,R(χ) are the maxima of the same sum restricted to the left band and to the right band.
  - The three maxima are taken separately: they may be attained by different liftings.
- **C_max** (thirty-fourth addendum, §6) for a quantity Φ with band values ℓ_L, ℓ_R: Φ ≤ B(n), and Φ + ℓ_e ≤ τ at each end e. The
  thirty-fourth addendum shows that it is false for Φ = Φ_LP (§6 there) and records no counterexample for real heights (§6a there).

*Names.* Φ_OM here is the maximum over one-point liftings, the "lifting level" of the thirty-fourth addendum §6a. The thirty-third
addendum (§4) wrote Φ_OM for the maximum over patterns that obey the 5-set rule. Every lifting obeys that rule, so that quantity is at
least the one used here, and the bounds below are not bounds on it. ℓ_e in the thirty-fourth addendum is the LP value of a band;
ℓ_OM,e and ℓ_true,e are its lifting and real-height counterparts. Q in the thirty-third and thirty-fourth addenda is the polytope of
(E_LP); it is not used here.

## 2. From liftings to real heights

**Lemma 35.5.** For every generic planar path γ, Φ_true(γ) ≤ Φ_OM(χ_γ), and ℓ_true,e(γ) ≤ ℓ_OM,e(χ_γ) at each end e.

*Proof.*
1. **Heights give liftings.** Let h be generic. A small perturbation of h changes no η_ij, so we may also assume that no 4 × 4 minor
   below vanishes. Put P_x = (g_x, h_x) ∈ ℝ⁴ and ∞ = (0, 0, 0, 1), and let X(S) = sign det(P_S) for each 4-subset S of
   {0, …, n} ∪ {∞}, sorted with ∞ last. X is the chirotope of a vector configuration with all maximal minors nonzero, so it is a uniform
   rank-4 chirotope. Expanding along the last row gives det(P_a, P_b, P_c, ∞) = det(g_a, g_b, g_c), so X is a lifting of χ_γ.
2. **The terms agree pair by pair.** For a crossing pair with S = {a < b < c < d}, expanding det(P_a, P_b, P_c, P_d) along the height
   column gives −Σ_x λ_x h_x = −σ · (α · h_S), as in the proof of Theorem 29.2(b). Hence X(S) = −σ · η_ij = ι_ij · η_ij.
3. So X(h) is the lifting sum of the lifting from step 1, which is at most Φ_OM(χ_γ). Summing over one band instead gives the band
   statement. ∎

The argument uses no LP model, only real determinants. It was re-derived by the batch-25 referee (report §3), who also checked
numerically that this convention gives a lifting of χ on every realisation of its stage R.

Every lifting obeys the 5-set rule, so Φ_OM ≤ Φ_edge ≤ Φ_LP (Theorem 33.8(b), Lemma 33.2). The lifting level therefore lies between
real heights and the LP. This chain is a reading of the thirty-third addendum; it was not part of the batch-25 review, and nothing below
uses it.

## 3. The SAT questions

The chirotope is left free. A single CNF asks for **any** uniform rank-3 chirotope χ on N labels with χ(0, 1, 2) = +, together with one
or two liftings of it.

- **QB(N):** does some χ have a lifting whose lifting sum is at least B(n) + 1?
- **QL(N, a)**, for a = n − 1, …, 2n − 5: does some χ have one lifting whose left-band sum is at least a, and a second, possibly
  different, lifting whose lifting sum is at least τ + 1 − a?

The normalisation χ(0, 1, 2) = + loses nothing. Reorienting ∞ (negating X on the 4-sets that contain ∞) maps every lifting of χ to a
lifting of −χ. The crossing pairs and the terms X(i − 1, i, j − 1, j) do not change.

The 3-term Grassmann–Plücker relations characterise uniform chirotopes (a classical fact). So, on its χ and lifting variables, each CNF
describes exactly the pairs (χ, liftings); it is not a superset. The theorems below use only the necessity of the relations.

- **QB(N) UNSAT** ⇔ Φ_OM ≤ B(n) for every χ on N labels.
- **QB(N) and QL(N, a) UNSAT for every a** ⇔ Φ_OM ≤ B(n) and Φ_OM + ℓ_OM,L ≤ τ for every χ on N labels. If ℓ_OM,L ≤ n − 2, the second
  inequality follows from the first. The left band has at most 2n − 5 pairs, so a ≤ 2n − 5 covers every value. The right end follows by
  mirroring the path. So these queries together are C_max at the lifting level on N labels.

### Encodings
- **E-A, `p442lib.Joint` / `cmaxsat.py`** (Fable 5.2, record P442). One variable per triple and per 4-set of each lifting. Every rank-4
  3-term GP relation is encoded with shared product variables; those through ∞ are the rank-3 relations of χ. There are crossing
  selectors (the crossing rule of the batch-23 referee's `own_om`), and implied crossing-count clauses. For a lifting and a pair,
  P = cross ∧ + and Q = ¬cross ∨ +, so the term is P + Q − 1. "Sum ≥ k over m pairs" is encoded as "at least k + m of the 2m literals"
  (totalizer).
- **E-B, `xcheck442.py`** (Fable 5.2, P442). A second encoding written separately. It uses the truth-table GP clauses of record P438's
  `om438` (one copy per lifting, tied on the ∞-sets), new selectors and a sequential counter, and has no implied clauses. It emits glucose4
  DRAT proofs.
- **E-C, `refenc.py`** (the batch-25 referee). It imports none of `p442lib`, `xcheck442`, `om438` or `own_om`. It uses shared χ variables
  for the ∞-sets, truth-table GP clauses, its own crossing selector and its own half-totalizers.

Validation (batch 25, A1 and A3; `referee/…/logs/validate.log`, `logs/xc_rebuild_1.log`):
- With χ(0, 1, 2) = +, E-C has 192 chirotopes at N = 5 and 11,904 at N = 6, equal to a brute force over all sign maps.
- E-C's lifting counts equal a brute force (m = 5: 10; m = 6: 148, 148, 144, 144).
- E-C's crossing selectors equal `own_om`'s on 200 random chirotopes.
- E-C's maxima equal the RC2 maxima of `p439lib` on 96 of 96 cases (N = 7, 8, 9) and a brute force over all liftings on 15 of 15
  (N = 6).
- E-B's QB and QL CNFs with χ fixed by unit clauses are SAT exactly when the exact maxima reach the threshold: 120 of 120 queries at
  N = 8, 9.
- **Positive controls.** With the thresholds lowered by one, the queries are SAT exactly at the known tight cases, and every model passes
  a direct GP and value check. E-C: all queries at N = 7–11, and QB at N = 12. E-A: all queries at N = 8–11, and QB at N = 12, 13, 14.

## 4. Results

| statement | N | encoding, solver, time | proof check |
|---|---|---|---|
| **Theorem 35.1: QB(14), B = 36** | 14 | E-A cadical153 UNSAT 371 s (P442). E-C cadical153 UNSAT 1,696.8 s and kissat404 UNSAT 991.2 s (referee). E-B glucose4 UNSAT 917 s (P442), and 1,050.5 s in the referee's regeneration | E-B proof: 7,597,931 lines, **drat-trim s VERIFIED** in P442, and again by the referee on the regenerated proof (824,993,820 bytes). E-B CNF: sha256 f268ba4b161d3cbdd1e63bba076e83d2fcfdd078a58ed4605f3ade1b5615a7ec, 36,306,237 bytes, rebuilt byte for byte by the referee. E-C has no proof file: its proof run was stopped by the container's memory limit |
| **Theorem 35.2: QB(13), B = 30** | 13 | E-A 101.2 s, E-B glucose4 212.8 s (P442); E-C 206.7 s (referee); all UNSAT | E-B proof: 2,573,858 lines, drat-trim s VERIFIED (P442). E-B CNF sha256 a7b89882…f8ff12c8, rebuilt by the referee |
| **Theorem 35.3: C_max, 7 ≤ N ≤ 13** | 7–13 | every QB and QL query UNSAT in E-A and in E-C. E-C at N = 13: QB 206.7 s; QL a = 11: 1,547.8 s; a = 12: 380.3 s; a = 13: 46.1 s; the rest < 3 s | N = 9–12: every query has an E-B proof, s VERIFIED (P442). N = 13: QB and QL a = 13–19 in E-B (P442); QL a = 11 and 12 in E-C (referee; 6,570,144 and 3,025,433 lines; s VERIFIED). N = 7, 8: no proof file |

**Theorem 35.1 (R1\* at k = 6, V = 15).** For every generic planar path of 14 vectors, Φ_true ≤ 36 = k². Equivalently (Theorem 29.2(d)),
R1\* holds at V = 15.

**Theorem 35.2.** For every generic planar path of 13 vectors, Φ_true ≤ 30 = B(12).

*Proof of Theorems 35.1 and 35.2.*
1. QB(14) is UNSAT, so Φ_OM ≤ 36 for every uniform rank-3 chirotope on 14 labels.
2. Lemma 35.5 then gives Φ_true ≤ 36 for every generic planar path of 14 vectors. This is R1\* at k = 6.
3. Theorem 35.2 is the same argument with QB(13) and B(12) = 30. No degree statement is drawn from it here. ∎

**Theorem 35.3 (C_max at the lifting level, N ≤ 13).** For every uniform rank-3 chirotope χ on N ≤ 13 labels, Φ_OM ≤ B(n) and
Φ_OM + ℓ_OM,e ≤ τ at each end e. Hence, for every generic planar path with N ≤ 13, Φ_true ≤ B(n) and Φ_true + ℓ_true,e ≤ τ.

*Proof.* For 7 ≤ N ≤ 13 all QB and QL queries are UNSAT (§3 and the table). For N ≤ 6 the lifting-level statement is the thirty-fourth
addendum §6a, which covers N ≤ 8. The real form follows from Lemma 35.5: Φ_true + ℓ_true,e ≤ Φ_OM + ℓ_OM,e, because each real maximum is taken over a subset of the
liftings, separately. ∎

In particular, the statement of the thirty-fourth addendum §6a that C_max has no known counterexample for real heights at N = 9 no longer
rests on an unreviewed LP-level count: C_max holds for real heights at every N ≤ 13.

**Remark 35.6 (N = 14; UNREVIEWED, not part of any theorem).** In encoding E-A, every C_max(14) QL query was also UNSAT in record P443:
a = 12 in 912 s, a = 13 in 1,858 s, and a = 14–21 in 489 s of wall-clock time (eight parallel jobs). If these runs are confirmed, they
and QB(14) would give C_max at the lifting level at N = 14. They have one encoding and no proof file, and they have not been reviewed.
Record P443 also produced E-B proofs of N = 13 QL a = 11 and 12 (4,007,965 and 6,282,056 lines, drat-trim s VERIFIED in its logs). These
were not rechecked by the referee, and Theorem 35.3 does not need them.

## 5. The S-rule is false for real heights

For heights h and a label l ≤ n − 1, let D2_l(h) = X_γ(h) − X_{γ∖{l, l+1}}(h), where γ ∖ {l, l + 1} is the path without g_l and g_{l+1},
with the same heights on the remaining labels (as in Lemma 33.4). Put A = D2_0 and Z = D2_{n−1}. The **S-rule** is the statement
A(h) + Z(h) ≤ 2(n − 2) for every generic planar path and every generic h. It was a candidate rule for choosing the deleted pair in an
induction: it would give min(A, Z) ≤ n − 2. The thirty-third addendum (§6) showed that the S-rule (and R-end) is false for edge-rule
patterns at N = 9 and 10, while on the realisations tested there every violating pattern was non-realisable by heights. Proposition
35.4 shows that the S-rule is false for real heights.

**Proposition 35.4.** The S-rule is false for real heights. Three witnesses are given in the table. Each has integer vectors G and integer
heights h; the full data are in `data/S_rule_real_counterexamples.json`. A mask is the hexadecimal number whose bit C(c, 3) + C(b, 2) + a
is set exactly when χ(a, b, c) = − (a < b < c).

| N | chirotope (mask) | U | A | Z | A + Z | 2(n − 2) |
|---|---|---|---|---|---|---|
| 10 | 0x5695aa9735a154ac595a9d4aca66ca | 17 | 8 | 7 | 15 | 14 |
| 10 | 0x56a5aab535a554ac594a9d5acaaec7 | 17 | 8 | 8 | 16 | 14 |
| 11 | 0x9292ad68b536d52974aca56a552a7a560b5394ad5 | 18 | 9 | 8 | 17 | 16 |

Each witness was checked with exact integer determinants three times: by the batch-25 referee (`referee/…/code/verify_witness.py`), by
Opus 5.5 with separately written exact code, and by the write-up review's own script, which is `verify35.py`. The referee's script and
`verify35.py` both find that every 3 × 3 and 4 × 4 minor is nonzero, that the vectors have the stated chirotope, and the values of U, A and
Z in the table.

**Scope.** These chirotopes come from searches over chirotopes for S-rule violations at the lifting level (internal records P440 and
P441). Of the 281 distinct chirotopes found there, 242 have an exact real witness of this kind. The other 39 have no real witness on any of
the 10 realisations tried for each. They are undecided: neither confirmed nor refuted.

**Correction to earlier internal records.** Records P440 and P441 (not published) had called all of these hits "lifting-level only". That
verdict came from a bug in their real-height checker `p439real.real_check`. An exact "realisable" answer was discarded whenever the
float LP's rounded point failed, and at the coordinate sizes used (|G| ≈ 10⁴) it failed on every genuine height pattern tested (60 of
60). Both records now carry correction headers. This does not affect any statement of the earlier addenda (§9).

**Remark 35.7 (UNREVIEWED; record P445, not part of any theorem).** With the corrected checker (`code/p445/p445real.py`: an exact
"realisable" answer is kept, and every height pattern it returns is verified in exact arithmetic):
- **(SUB) is false for real heights.** The thirty-fourth addendum (§6) showed that (SUB), "every sub-table objective ≤ B(n)", fails for
  Φ_LP at N = 8 (chirotope `0xab4b9968caccca`, nine sub-tables T′, four with value 10 > B(7) = 9 at the LP and lifting levels). Each of
  the four is attained by real heights on 200 of 200 integer realisations tried; on one realisation per sub-table the sum of ι·η over T′
  is 10, rechecked with separate exact 4 × 4 determinant code (`data/SUB_real_witnesses.json`; `verify35.py` check 4). An earlier
  internal count of "0 of 200" used the float LP alone (the bug of §5).
- **The 39 undecided S-rule chirotopes** (§5, Scope): on 30 new integer realisations each, 15 of the 39 now have exact real witnesses
  (A + Z = 16 on nine, 15 on six), so 257 of the 281 are confirmed. On the other 24, the unique lifting pattern above the budget is
  refuted by an exact Gordan certificate on each of the 30 realisations tried; they remain undecided for the chirotope.

## 6. What is not claimed

R1\* at V ≥ 17 (k ≥ 7); Φ_OM ≤ B(n) at N ≥ 15; C_max at any N ≥ 14 (Remark 35.6 is unreviewed); (E_LP) or C_max for Φ_LP at
N ≥ 13; any bound on the 5-set-rule maximum of the thirty-third addendum; any new degree value; anything about the 39 undecided S-rule
chirotopes; a proof of the C_max induction step.

## 7. Open

- Φ_OM ≤ B(n) at N = 15 and 16. N = 16 would give R1\* at k = 7. In record P442, QB(15) gave no verdict after about 45 CPU-minutes.
- C_max for all N. The induction step through Lemma 34.3 transfers to the lifting level, but its core case stays open. Record P442 found
  that one local lemma of the kind tried there cannot close it: already at N = 9 the missing unit comes from two different places.

## 8. Files

- `records/register-batch25.md`: the outcome register of batch 25. **It wins over the records.**
- `referee/`: the batch-25 referee's report (`REPORT-batch25-referee-2026-12-14.md`) and `referee-batch25-2026-12-14.zip` (encoding
  E-C `refenc.py`, `refquery.py`, `xc_rebuild.py`, `refstageR.py`, `verify_witness.py`, all logs, `out/S_rule_real_counterexamples.json`).
- `code/p442/`: `p442lib.py`, `cmaxsat.py`, `xcheck442.py` (and the T1/T2 scripts of record P442) with `jobs442.cmd`, `logs/`, `out/` and
  `inputs/`, plus the modules they import: `p439lib.py`, `own_om.py` (E-A) and `om438.py` (E-B). Run from that folder with
  `PYTHONPATH=.`, e.g. `PYTHONPATH=. python3 cmaxsat.py 12 3600 out.jsonl` or `PYTHONPATH=. python3 xcheck442.py 14 QB 0 OUTDIR
  drat=PATH_TO_DRAT_TRIM solvers=glucose4`. Needs python-sat.
- `code/p443/`: P443's run scripts, logs and outputs (unreviewed; Remark 35.6).
- `code/p445/`: the corrected real-height checker `p445real.py`, the driver `p445run.py` and its log and outputs (unreviewed; Remark
  35.7). `p445real.py` imports `crv` from the old `p439real.py` (shipped here with a warning header: its `real_check` has the bug of §5;
  do not use it) and `realisable` from the batch-17 referee's `realise17.py`.
- `records/`: the batch-25 register and the records P440, P441 (with their correction headers) and P442.
- `data/S_rule_real_counterexamples.json`: the three witnesses of Proposition 35.4. `data/SUB_real_witnesses.json`: Remark 35.7.
- `data/cnf-sha256.txt`: the sha256 of every CNF quoted in §4:
  - E-B QB, N = 12: f8641f842c692c69819d07c3e02d9836890cc303c99749dc6a1918b05c96af4f
  - E-B QB, N = 13: a7b89882cf60c929cfc57f2bb70f95ffae9a5647d03630fec1fa3f42f8ff12c8
  - E-B QB, N = 14: f268ba4b161d3cbdd1e63bba076e83d2fcfdd078a58ed4605f3ade1b5615a7ec
  - E-C QB, N = 13: ff4c78a1ed90250c51747a96ebf53ac1155b69df9c6ffa370c1c1512f4c81b0b
  - E-C QB, N = 14: e51e342a62f9e89d17e3278dd77056cc779286e381a1b13cf721d2fc71b58326
  - E-C QL, N = 13, a = 11: 193f70330c88e6d9d22d5735530b067e5f444c95278ec3452c247f1b60e13405
  - E-C QL, N = 13, a = 12: 573246d2738fd7eda1a15486dd19edf0d8b1af79fcbeba47b493d1edadbcf272
- `verify35.py`: Python 3 only, seconds. It checks: (1) the three witnesses from the definitions, by exact integer arithmetic (chirotope =
  mask, A, Z, every minor nonzero); (2) B(n) = Σ⌈(j − 2)/2⌉ = Σ⌊(j − 1)/2⌋ = ⌊(n − 1)²/4⌋ for small n, with B(12) = 30 and B(13) = 36;
  (3) the sign identity of Lemma 35.5 step 2, X(S) = ι·η, on the witnesses and 300 random integer paths and heights; (4) the (SUB)
  witnesses of Remark 35.7. Log in `verify35.log`.

**Reproducing the SAT results.** The DRAT proofs (up to about 0.8 GB each) are not shipped. Each CNF is rebuilt deterministically
(E-B: `python3 xcheck442.py N KIND A OUTDIR drat=PATH solvers=glucose4`; E-C: `refquery.py`). Its sha256 is compared with
`data/cnf-sha256.txt`, and the proof is regenerated and checked. (The referee's `refquery.py`, inside the zip, has the path
`/home/claude/ref/code` hard-coded; change it to the folder where the zip's `code/` is unpacked.) In the referee's run of QB(14) in E-B (a 2-core, 7 GB container),
glucose4 took 1,050.5 s and drat-trim 857.7 s. pysat keeps the proof in memory: the referee's proof run on its own N = 14 CNF was killed
at 5.2 GB. Solvers: python-sat 1.9.dev27 (cadical153, glucose4, minisat22), kissat404 (referee), drat-trim commit 2e3b2dc.

## 9. How this was done

- **Who did what.**
  - Encodings E-A and E-B and the first runs: Claude (Fable 5.2), record P442. E-A uses `p439lib` and the batch-23 referee's `own_om`;
    E-B uses the GP clauses of record P438's `om438`.
  - The batch-25 referee, a fresh Claude (Opus 5.5) window, did the following: encoding E-C and its runs; the rebuild of E-B's CNFs and
    the regenerated and re-verified N = 14 proof; the N = 13 QL proofs in E-C; the diagnosis of the checker bug; and the exact S-rule
    witnesses.
  - The P440 and P441 searches (which found the S-rule hits), the remaining runs of P443, and this write-up: Claude (Opus 5.5).
  - All reviewers are Claude models. The batch-25 referee is the same model family as the author of the P440/P441 records it corrected,
    and as the author of this write-up. Its independence is of code and encoding, not of authorship.
- **The checker bug.** The S-rule was first reported as surviving at the real level, because of the bug described in §5. The bug was in
  code written by Claude (Opus 5.5), and the batch-25 referee found it. C_max, R-end and (V2) are untouched by it: none of them had a
  lifting-level hit that needed the real-height check.
- **Earlier addenda.** No statement of the thirty-second, thirty-third or thirty-fourth addenda uses `p439real.real_check`. Their records
  (P390–P436, and batch 23 for §6a of the thirty-fourth) come before record P439, where that checker was written. The bug can only turn a
  real "yes" into a "no". The negative real-height verdicts in those addenda rest on exact Gordan certificates (Theorem 32.4; the (E_H) and
  (V1) items of §6 of the thirty-third addendum), on Grassmann–Plücker refutations at the lifting level (§6a of the thirty-fourth), or,
  for the R-end/S-rule item of §6 of the thirty-third addendum, on records P412–P427. That item concerns the realisations tested there,
  and Proposition 35.4 does not contradict it.
- **Not checked by the batch-25 referee:** the reading for the degree (Lemmas 28.7 and 28.8, Corollary 28.10). These were proved in the
  twenty-eighth addendum and cold-reviewed before it was published (its `referee/batch2`–`batch4`).

Checked by an independent cold review in a fresh session run by Laughing Bear (batch 25, 2026-12-14). Not peer-reviewed. Responsibility for
errors is ours.
