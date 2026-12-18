# Batch 53 cold review: two-polygon bound (B), SAT encoding P526, P523 numerics, AI round R5b

Referee: independent cold review, 2026-12-17. All of the referee's checks use the referee's own code, which is kept in `/home/claude/batch53/work`. The inputs were not modified.

## Summary table

| Item | Subject | Verdict |
|---|---|---|
| A | SAT encoder `twopoly_sat.py` / `dump.py` | **CONFIRMED** (two documentation fixes: E2, E3) |
| B | UNSAT (5,5) K=7, (5,6) K=8, (6,6) K=10 | **CONFIRMED**. CNFs are byte-identical to the regenerated ones. (5,5) and (5,6) were re-solved and their proofs re-checked by the referee's own RUP checker. The (6,6) DRAT log says `s VERIFIED`. |
| B | UNSAT (5,7) K=9 | **CONFIRMED (solver only), uncertified** (E1): the CNF matches, and the referee's independent CaDiCaL re-solve gives UNSAT in 860 s, but there is no DRAT/RUP proof |
| C | Abstract maxima (4,4)=3, (4,5)=4, (4,6)=5 | **CONFIRMED** (models decoded and checked; UNSAT at max+1 with two solvers) |
| D | Real configurations (twopoly.jsonl) | **CONFIRMED** (exact, general position, 8 u each). Interpretation fix: E4 |
| E | Construction D, writhe V=9,11 | **CONFIRMED** (E5 is a minor scope fix). DNN interpretation is sound only with the caveats in E8 |
| F | AI reply R5b: P1, P2, P4, P5 | **CONFIRMED** (proofs checked; P1, P2, P4, P5 also checked numerically and exactly) |
| F | P3 | **CONFIRMED WITH FIXES** (E7: the "2-chain" equivalence is stated too loosely) |
| F | AI remark on the zigzag inside P4 | **REFUTED** (E6) |
| F | "Caution" (data fit (L−2)(L′−2)/2) | The fit is **REFUTED**. The refutation removes the caution's stated evidence but not its logical point (E9) |

### Errors

- **E1 (moderate).** (5,7) K=9 has no proof certificate. `p526/drat_results.log` covers only 5_5_K7, 5_6_K8 and 6_6_K10. The (5,7) claim rested on one CaDiCaL run (`enc/r57_K9.log`, 908 s). The referee reproduced UNSAT (CaDiCaL153, 860 s, `B/solve57_cad.log`), but that is the same solver family and still produces no certificate. The brief (§2b) lists it alongside the certified cases without saying this. Label (5,7) "solver UNSAT, uncertified" until a DRAT/LRAT check exists. The CNF itself is correct (its sha256 matches regeneration).
- **E2 (minor).** The encoder bounds only the *positive* cross sum (Σt ≥ K). The bound on |lk| needs one more sentence: reversing c gives a real configuration with negated sum. This is correct but not stated in the docstring or the brief.
- **E3 (minor, bookkeeping).** The `sha` printed in `enc/r*.log` is a hash of a different serialization (clauses joined, no header or terminating 0s). It does not match the CNF file's sha256. Only the 16-hex prefixes in `drat_results.log` are file hashes (and they match). Anyone comparing r*.log hashes with files will see false mismatches.
- **E4 (minor).** The hill-climb maxima in `twopoly.jsonl` are not monotone in (L, L′). Examples: (4,6)=3 < (4,5)=4; (5,7)=5, (6,6)=5 and (7,7)=5 are all below (5,6)=6. The true maximum is non-decreasing in each argument, because subdividing an edge at a nearby generic point does not change lk. So these are weak lower bounds ("best found"), not maxima. The brief's "found max |lk| = 6, 5, 5, 5" should say "best found". Implied lower bounds: real (4,6) ≥ 4, (5,7) ≥ 6, (6,6) ≥ 6, (7,7) ≥ 6.
- **E5 (minor).** Construction D was computed only for even n (n = 2k, k = 2..8, i.e. n = 4, 6, …, 16). The brief's "verified n = 4..16" reads as if it covered all n.
- **E6 (minor; inside an item labelled PROVED, but this is a commentary remark, not part of the proof).** P4 says that in the extremal zigzag family lk(c,−c′) = lk(c,c′) ≈ LL′/4, the twisted terms are ≈ 0, and "the budget is saturated by two terms". For the actual Construction D, computed exactly for k = 2..8, lk(c,−c′) = 2k−2 but lk(c,c′) = 0, and all six twisted terms are 0. The eight-term budget therefore holds L−2 out of LL′/2 = 2L, so it is far from saturated. The logical point stands (the identities alone allow lk(c,−c′) = LL′/2 with all other terms 0). The explanation given is false for the family in the brief.
- **E7 (minor).** P3's first statement (max-mean-cycle = min over potentials, for finite X) is correct and standard. The reformulation "(B) for c′ ⇔ a real 2-chain S with ∂S = −c′ and |I(arc,S)| ≤ L′/4" is imprecise. The "⇐" direction is fine. For "⇒", what one gets directly is a potential φ: S³ → ℝ, which may be an arbitrary, non-measurable function. It comes from φ(x) = sup over walks of Σ(ℓ−λ), and two-sided because ℓ is antisymmetric. Calling this a "real 2-chain" needs a regularity or limiting argument, which is not given. The claim "optimal S = ½(cone_{q_max} + cone_{q_min})" in the planar case is unproved. A rough calculation by the referee suggests cone_q = W − W(−q), so the labels may need to refer to the antipodes of the max/min-winding points. This was not verified.
- **E8 (minor, interpretation).** The DNN numbers (`dnn.jsonl`) are sound only as *floating-point upper bounds on the positive part of ½zᵀMz/‖z‖₁² over circulations on that particular point set, at that particular u*. The code maximizes +½tr(QX) only, with no −M run, so they say nothing about negative deg on those sets. Values ~1e−18 mean 0. They are relaxation bounds for one point set each, so they give no bound on κ (sup over point sets). The sym7/9/11 rows (DNN equal to the best step-polygon value) show the relaxation is tight on cyclic configurations. Mmat is in `circ.py`, which was not supplied, so the matrix construction was not reviewed.
- **E9 (moderate, interpretation).** On the "caution", see the F section. The real values (4,4)=3 and (4,5)=4 do refute "(L−2)(L′−2)/2 fits the data", and so does the abstract (4,6)=5. The AI's premise "lk(4,n) = n−2" is false as a statement about maxima. But the refutation goes *upward*: the data exceed the alternative formula, so it gives no support for (B) over a β = 1/2 growth law. It removes the AI's stated evidence for the caution, not the caution itself. The SAT results up to (6,6) and (5,7) still cannot tell β = 1/4 from β = 1/2, because the first size where LL′/4 and a (L−2)(L′−2)/2-type law separate in the wrong direction is (7,8)/(8,8).

---

## A. SAT encoder

Scripts: `A/myexact.py` (the referee's own exact evaluator: Fraction Gaussian elimination for det and for the cone coefficients λ, an independent method from the authors' Cramer signs), `A/testA.py`, `A/testA_high.py`, `A/gpcheck.py`.

1. **lit() convention.** `perm_sign([S.index(t) for t in tup])` is the sign of the permutation taking sorted S to tup, and det(tup) = sign·det(S). Checked exhaustively: for 5 random real configurations at each of (3,4), (4,5), (5,6), all ordered 4-tuples (every permutation) gave lit(tup, sign det tup) true under the real assignment. **0 errors.**
2. **Cone condition.** u = Σλ_p Q_p with λ_p = det(Q with slot p := u)/det Q (Cramer). So u ∈ int cone(Q) ⇔ all λ_p > 0 ⇔ sign det(Q_p←u) = sign det Q for p = 0..3. Exact for real vectors (u generic, so no zero λ). The referee's evaluator computes λ directly and agreed with the authors' `real_cross` on all 150 random configurations.
3. **Implications.** pos → (all 5 sign conditions with want = +1) means pos ⇒ term = +1. (All 5 with want = −1) → neg means term = −1 ⇒ neg. Hence Σt = #(+1) − #(−1) ≥ Σpos − Σneg. Conversely, a real configuration with Σt ≥ K satisfies the clauses with pos = [t = +1] and neg = [t = −1]. Sound in both directions as claimed.
4. **GP clauses.** For each (a,b) and x1<x2<x3<x4, every choice of (χp, χq) making all three signed products equal to e ∈ {±1} is forbidden. For uniform χ this is exactly "not all three terms of χ(abx1x2)χ(abx3x4) − χ(abx1x3)χ(abx2x4) + χ(abx1x4)χ(abx2x3) have the same sign". Checked semantically on 6 labels: over all 2^15 sign patterns, the clause set and the referee's own GP test agree on every pattern (0 disagreements). There are 3840 survivors, which equals the referee's independent count of uniform rank-2 chirotopes on 6 elements (the dual), and 3840 = 2^5·5!.
5. **Cardinality.** Σpos + Σ¬neg ≥ K + LL′ ⇔ Σpos − Σneg ≥ K. Seqcounter at-least is standard.
6. **Re-validation (≥ 50 configurations per size).** Random integer configurations (coordinates mixed between ±5, ±50 and ±10^4, general position checked exactly) with the real chirotope added as unit clauses: SAT at the real value, UNSAT at value+1. (3,4): 50, (4,5): 50, (5,6): 50, **0 mismatches** (`A/testA.log`). Because random values are concentrated near 0, the referee also tested high values (`A/testA_high.log`): the extremal real configurations from twopoly.jsonl, (5,6)=6, (4,4)=3, (4,5)=4, (4,6)=3, (5,5)=4, and Construction D k=2,3 (values 2, 4). All gave SAT at the value and UNSAT at value+1.

Verdict: **CONFIRMED.** The claim "UNSAT ⇒ every real configuration with disjoint vertex sets and generic u has cross sum < K" holds, and with E2 it gives |lk| < K.

## B. UNSAT claims

- Regenerated with the supplied `dump.py` (`B/` and `regen/`): sha256 is identical for all four CNFs.
  - 5_5_K7: b212c110…cff700
  - 5_6_K8: f5ed3738…f69e84
  - 6_6_K10: 8738b076…5abc5201
  - 5_7_K9: c0d7d66d…effff96c0

  The `drat_results.log` prefixes match the first three. The check logs report the same variable and clause counts (956/112196, 1391/223628, 1983/414468).
- DRAT logs: all three end with `s VERIFIED` (0 RAT lemmas). They match the stated files by size. Whether drat-trim was run on exactly these files can only be inferred from the counts and drat_results.log.
- Re-solved by the referee with pysat:
  - (5,5) K=7: Glucose4 UNSAT in 6 s.
  - (5,6) K=8: CaDiCaL153 UNSAT in 81 s, and Glucose4 UNSAT in 134 s.
- **Proofs:** pysat's Glucose4 `with_proof=True` emits DRUP. The referee wrote a minimal forward RUP checker (`B/rupcheck.c`, own code, deletions ignored, which is sound), sanity-tested it on PHP(5) (valid proof accepted, truncated proof rejected), and checked:
  - (5,5) K=7: 45,593 lemmas, 0 failures, empty clause derived, **VERIFIED** (`B/rup55.log`).
  - (5,6) K=8: 484,618 lemmas, 0 failures, empty clause derived, **VERIFIED** (`B/rup56.log`).
- (5,7) K=9: the referee's re-solve with CaDiCaL153 gave UNSAT in 860 s. No proof was produced (a Glucose proof run would exceed the time budget). See E1.

## C. Abstract maxima

`C/checkC.py`, `C/checkC.log`. The models were decoded and every 3-term GP relation on all N labels was checked independently:

| Model | GP violations | Cross sum recomputed from χ |
|---|---|---|
| model_4_4_K3 | 0 | 3 |
| model_4_5_K4 | 0 | 4 |
| model_4_6_K5 | 0 | 5 |

UNSAT at max+1 with both CaDiCaL153 and Glucose4: (4,4) K=4, (4,5) K=5, (4,6) K=6. **CONFIRMED** (4,4)=3, (4,5)=4, (4,6)=5.

Observation: these maxima equal LL′/4 − 1 at L = 4 (n−1 for (4,n), n = 4, 5, 6). (4,5)=4 equals the fan bound.

## D. Real configurations

`D/checkD.py`, `D/checkD.log`. The referee's exact evaluator was run on all 8 rows. General position was checked on all 4-subsets, and genericity of each u was checked (det(3 vertices, u) ≠ 0). Each row was evaluated at the 3 stated u plus 5 random u.

| (L,L′) | Values at 8 u | Claimed |
|---|---|---|
| (4,4) | 3 (all) | 3 ✓ |
| (4,5) | −4 (all) | 4 ✓ |
| (5,5) | −4 (all) | 4 ✓ |
| (5,6) | −6 (all) | 6 ✓ |
| (5,7) | −5 (all) | 5 ✓ |
| (6,6) | −5 (all) | 5 ✓ |
| (7,7) | −5 (all) | 5 ✓ |
| (4,6) | 3 (all) | 3 ✓ |

The values are u-independent. **CONFIRMED** (with the interpretation fix E4).

## E. P523 numerics

- **Construction D** (`E/checkE.py`, which replicates the RNG stream of p523.py exactly): k=2, 3, 5 (n = 4, 6, 10), general position True. lk = 2, 4, 8 at 6 u each (3 stated + 3 random), equal to n−2. **CONFIRMED.** `F/zigzag_twisted.log` reproduces k = 2..8 at one u, giving 2, 4, …, 14.
- **Writhe**, alternating C_k = (−1)^k(1,k,k²,k³). The referee's exact code used Fraction λ with the ±u test.
  - V=9: 40,038 random u; max|Wr_u| = 9 = (m−1)²; deg constant 6 = D(9); 0 budget violations.
  - V=11: 34,945 random u; max|Wr_u| = 16 = (m−1)²; deg constant 10; 0 violations.

  **CONFIRMED** (as a max over sampled u, i.e. a lower bound on max over all u).
- **DNN:** see E8.

## F. AI reply R5b

(R5_reply.md is a 1.2 kB truncated stub and contains nothing.) Scripts: `F/fastexact.py` (exact integers), `F/checkF.py`, `F/checkF.log`, `F/zigzag_twisted.py`.

- **P1 — CONFIRMED.** The fact that over-crossings and under-crossings each sum to lk is immediate from u-independence: replace u by −u, which is also generic. A cone int cone(a,b,x,y) is pointed, so it cannot contain both u and −u. Hence 2|lk| ≤ cr_u. The planar-sign remark is not needed for the bound.
  - Numerics: 400 random pairs, L, L′ ∈ 3..7, 4 u each, 1,600 tests. 0 failures of over = under = lk, 0 failures of 2|lk| ≤ cr_u, and u-independence held throughout.
  - On the extremal configurations, the bound is tight at (4,5) (cr_u = 8 = 2·4) and (4,6) (cr_u = 6). The "convex projection ⇒ |lk| ≤ L" corollary is plausible and was not checked.
- **P2 — CONFIRMED.** Steps 1–4 check out:
  - I(c,Σ) = 0, so W's constant drops out.
  - Each edge of c meets Σ at most once, so N ≤ L, N is even and the signs are balanced. This gives |lk| ≤ (N/2)(max W − min W).
  - The two arcs γ1, γ2 of a great circle differ by a closed curve on S², so their intersection numbers with c′ are equal. Their crossing sets are disjoint, and each edge meets the circle at most once, so the minimum is ≤ ⌊L′/2⌋.

  Numerics: c′ placed in x4 = 0 with |x4-perturbation| ≤ 3 at coordinates ~10^6, c random, both hill-climbed for 60 s per size at (3,4), (4,4), (4,5), (5,5), (5,6), (6,6), (5,7), (7,7). **0 violations.** The bound ⌊L/2⌋⌊L′/2⌋ was reached at (3,4) (2) and (5,5) (4). The hill-climb is weak elsewhere, so this checks validity, not sharpness.
- **P3 — CONFIRMED WITH FIXES** (E7).
- **P4 — CONFIRMED.** The chain identity Σ_e G_e = c + Ac − c^τ − Ac^τ was checked edge by edge by hand. In the referee's sign convention lk(x,y) := cross sum of (x, −y), numerical checks over 150 random instances gave 0 failures each for:
  - the great-circle identity with bound L⌊L′/2⌋ (even L);
  - the signed 16-cone identity Σ_{e,e′} s = 2Σ_{α,β}(−1)^{α+β}[lk(c^α,−c′^β) + lk(c^α,c′^β)];
  - the odd-L version, with c^τ the antipodally symmetric 2L-gon entering once: Σ G_e = c + Ac − c^τ.

  The accompanying zigzag remark is false (E6).
- **P5 — CONFIRMED.** c = P + Σ_j ear_j as 1-chains, and each ear has k_j + 2 < L edges, so minimality gives lk(P) > (L − Σk_j − 2g)L′/4 = (|P| − 2g)L′/4. The ear-triangle case follows from c = T_i + (c ∖ x_i), which needs L ≥ 4 (true, since (B) holds for min(L,L′) ≤ 4). The identity 2c = ΣT_i + c^{(2)} is a correct chain identity (for even L, c^{(2)} is two polygons). Numerics: 150 random instances, 0 failures.
- **Caution** — see E9. Assessment of the caller's question: yes, real (4,4)=3 > 2 and (4,5)=4 > 3 refute "(L−2)(L′−2)/2 fits the data", and abstract (4,6)=5 > 4 does too. Two qualifications:
  1. The refutation is of an exact-formula fit, in the upward direction. It does not count as evidence against β = 1/2.
  2. Construction D (n−2 at L′ = 4) is not optimal at small n (the true (4,4) value is 3), so "lk(4,n) = n−2" in R5b is wrong as stated.

  Neither the AI's alternative nor (B) is discriminated by data at sizes ≤ (6,6) or (5,7). The decisive test remains C1/C2 at (7,8)/(8,8).

## Files

- `A/`: myexact.py, testA.py (+log), testA_high.py (+log), gpcheck.py (+log)
- `B/`: rupcheck.c (+binary), rup55.log, rup56.log, solver logs; Glucose DRUP proofs in `work/*.drup`
- `regen/`: regenerated CNFs
- `C/`, `D/`, `E/`, `F/`: scripts and logs as named above
- `resolve.py`: pysat re-solve driver
