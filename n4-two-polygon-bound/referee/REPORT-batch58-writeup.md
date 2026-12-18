# Batch 58: cold write-up review of the forty-first addendum (n4-two-polygon-bound/)

Draft reviewed: /tmp/a41-draft (identical to n4-two-polygon-bound/ in the repo clone, `diff -r` clean) and the new front-page entry
(`git diff README.md`). Scratch work: /home/claude/batch58/scratch/ (copy of the draft), /home/claude/batch58/solve55.py. Everything
ran under nice -n 19 with PYTHONDONTWRITEBYTECODE=1. No edits to the draft or repo, no commits.

## Verdict

| Item | Verdict |
|---|---|
| W1 Faithfulness to the referee reports and logs | **CONFIRMED WITH FIXES** (E3, E4, E5, E13, E14) |
| W2 Mathematics as written | **CONFIRMED WITH FIXES**. The proofs are correct. There are no critical errors, but there are two moderate wording or notation errors (E1, E2) and several small gaps (E6–E12, E15). |
| W3 Reproducibility | **CONFIRMED** |
| W4 Literature and novelty wording | **CONFIRMED** |
| W5 Release integrity and style | **CONFIRMED WITH FIXES** (E5, E16) |

### W3 details
- `sha256sum -c SHA256SUMS`: all 23 files OK.
- Rebuilt CNFs and their sha256 all equal `logs/*SHA256SUMS`:
  - `dump.py`: 5 6 8 → f5ed3738…; 5 5 7 → b212c110…; 6 6 10 → 8738b076…; 5 7 9 → c0d7d66d…
  - `window_sat.py … dump`: 4 4 12 → 7aee3881…; 6 6 24 → eea63c6e…; 7 7 32 → 61bb5a9f… (header `p cnf 11156 2988052`, which matches the drat-trim log)
  - The variable and clause counts match the check logs.
- (5,5) K = 7 was re-solved with pysat: CaDiCaL 1.5.3 gives UNSAT in 5 s, and Glucose4 gives UNSAT in 5 s.
- `referee/scripts/t7_constrD.py` for k = 2..4 gives lk = {2}, {4}, {6} over 3 perturbations × 3 u (n − 2 as stated).
- `window_sat.py` counts M = s·[±u ∈ int cone]. That is the §5 M, so Σ over a window gives 2·lk and the factor 2kk′ in Prop 41.9 is right.
- Log numbers match the tables: solve 16/224/691/2157 s; proofs 3.3M/27M/86M/245M; (5,7) check 1,619 s with `s VERIFIED`; the (7,7) K32 proof is 134M and was verified in 854 s.

### W4 details
- The hedges required by batch-55 E7 are all present: "we did not find", the comparison with the trivial bound mn/2, 1/4 given as the conjectured constant, and a list of the literature that was not checked (Pach–Pollack–Welzl, the stick-number papers, MathSciNet and zbMATH).
- The Hsu URL resolves (HTTP 200). The PDF proves lk < mn/2, names improving it by a factor of 1/2 as its goal, and uses the Jin doubles (s = 2 + 2√(1+4lk), so lk ≈ mn/4).
- The Jin DOI resolves through Crossref to G. T. Jin, "Polygon Indices and Superbridge Indices of Torus Knots and Links", JKTR 6 (1997).
- No novelty is claimed anywhere.

## Errata

**E1 (moderate, notation; README §2 and the front page).** Elsewhere in the repo, D(V) is the *conjectured value* ⌊(V−3)/2⌋(⌊(V−3)/2⌋+1)/2 (thirty-ninth and fortieth addenda, and the front-page entry just below this one). This addendum uses D(V) for the true maximum. Read with the repo's D(V), "limsup D(V)/V² = κ" says κ = 1/8, which is the conjecture.
- README §2: replace "the maxima D(V) on C(V,4) satisfy D(V) ≤ κV² for every V, and limsup_{V→∞} D(V)/V² = κ. Consequently sup_V D(V)/V² = limsup_V D(V)/V² = κ" with: "write D_max(V) for the largest |deg| of a vertex map on C(V,4) (all 4 × 4 minors nonzero; the conjecture is D_max(V) = D(V)). Then D_max(V) ≤ κV² for every V, and limsup_{V→∞} D_max(V)/V² = κ. Consequently sup_V D_max(V)/V² = limsup_V D_max(V)/V² = κ". Make the same change of D to D_max in the proof: "So D_max(V) ≤ κV²" and "D_max(N‖z‖₁ + O(1)) ≥ …, limsup D_max(V)/V² ≥ …".
- Front page: replace "The asymptotic constant limsup D(V)/V² equals" with "The asymptotic constant limsup max|deg|/V² on C(V,4) equals".

**E2 (moderate, false statement; README §3 last paragraph and Prop 41.2).** "When both polygons lie in one open hemisphere, (B) is a statement about stick links in ℝ³" is wrong. If c and c′ lie in one open hemisphere H, then c bounds a disc in H, which misses −c′ ⊂ −H, so lk(c, −c′) = 0. §5 and `t7_constrD.py` use c in one hemisphere and c′ in the *opposite* one.
- Replace that sentence with: "When c and −c′ lie in one open hemisphere (that is, c and c′ in opposite open hemispheres), (B) is a statement about stick links in ℝ³ (§5)".
- In Prop 41.2, replace "(one hemisphere, §5)" with "(c and −q in one open hemisphere, i.e. a stick link in ℝ³, §5)".

**E3 (moderate, W1; §5 last line before "Where one-sided…").** "39 ≤ μ(8,8) ≤ 41" is not supported. Batch 55 says K = 42 UNSAT was *pending* (check log empty). No shipped log records a K = 42 result: `window_results.log` has only K39 SAT, and the K40–K42 CNF hashes are listed with no result. Replace "Computed but not reviewed: 39 ≤ μ(8,8) ≤ 41 (so windows of size 8 cannot give less than 39/128 ≈ 0.305)." with:
"Partial: μ(8,8) ≥ 39 (a model at K = 39, reproduced and checked by the batch-55 referee), so windows of size 8 cannot give less than 39/128 ≈ 0.305; the upper side was not settled at the time of review."
If a certified K = 42 run now exists, ship its log and label it "not reviewed".

**E4 (moderate, W1; §5 after the μ table).** "All values except (4,5) were reproduced by the batch-54/55 referees with independent encoders" overstates (7,7). Batch 54 did not recheck (7,7). Batch 55 re-solved *our* CNF (sha identical) and checked the K = 31 model with its own code. Replace with:
"The values (2,2)–(6,6) except (4,5) were reproduced by the batch-54 referee with an independent encoder; (4,5) rests on our own run (…unchanged…). (7,7) = 31: …(unchanged)…, re-solved UNSAT by the batch-55 referee on the same CNF (solver only); the K = 31 model was checked with the referee's own code."

**E5 (minor; Status line).** It says "four batches" but lists five, and the front page says five. Replace with:
"**Status:** cold-reviewed in five batches (51: …; 55: …). Every finding of those reviews that bears on this addendum is applied below. The §6 item on linear certificates comes from the batch-56 review, which is not part of this folder. The referees' reports are in [referee/](referee/). Write-up review: batch 58 (CONFIRMED WITH FIXES, applied)."

**E6 (minor, W2; Theorem 41.1 proof, u-independence).** "(and the form is u-independent on the circulation space, which these span)" does not follow as stated: a quadratic form can vanish on a spanning set without being zero. Replace with:
"(and on the whole circulation space: the all-ones vector on all directed edges is a circulation with full, connected support, so the nonnegative circulations contain a nonempty open subset of the circulation space, and a quadratic form that vanishes on an open set vanishes identically)".
This is the argument that batch-56 E4 accepted.

**E7 (minor, W2; Theorem 41.1, (≤)).** κ is defined with signed deg(z), while the bound concerns |deg|. After "So D_max(V) ≤ κV²", add:
"(a vertex map of negative degree becomes one of positive degree after reflecting one coordinate, which negates every 4 × 4 minor)".

**E8 (minor, W2; Prop 41.3).**
(a) A conformal decomposition of z ≥ 0 can contain 2-cycles (a,b),(b,a). After "directed simple cycles" add:
"(a 2-cycle contributes 0, since M_u((b,a), e′) = −M_u((a,b), e′); so (B) is needed only for L, L′ ≥ 3)".
(b) In "Conversely β ≤ 4κ", after "w c − w′ c′" add:
"(which is the nonnegative circulation w c + w′·rev(c′), with the same ‖·‖₁)".

**E9 (minor, W2; Lemma 41.4 proof).** The sentence "If e′ shares exactly one vertex with T, the condition would need a coefficient of order 1 on a vector whose true coefficient is O(ε): impossible." is garbled. Replace with:
"If e′ = (t_i, q) shares exactly one vertex with T, the only edge of T that can contribute is the one opposite t_i; in the basis t_1, t_2, t_3, q the vector u has coordinates (−1, −1, −1, 0) + O(ε), so u is in no such cone."

**E10 (minor, W2; Corollary 41.8 and Prop 41.9, shared vertices).**
- Cor 41.8: add "If c and c′ share vertices the bound still holds directly: a pair of edges with a common end has M = 0, so if all four pairs of a block cross, the six vertices a, v, b, a′, v′, b′ are distinct and Lemma 41.7 applies."
- Prop 41.9: before "a window of a real configuration" insert "after separating shared vertices by a small perturbation, which does not change lk (§4),".

**E11 (minor; introduction paragraph after item 4).** The 31/98 bound holds only for L, L′ ≥ 8, so it does not give a β bound by itself. Replace "and 31/98 gives 31/196 ≈ 0.158" with "and even if 31/98 held for every pair it would give only 31/196 ≈ 0.158".

**E12 (minor; §4 Remark (ii)).** (L−2)(L′−2)/2 exceeds ⌊LL′/4⌋ first at L + L′ = 15, namely (6,9) and (7,8); at (7,7) it exceeds LL′/4 only by 1/4. Replace "the first sizes where such a law exceeds LL′/4 are (7,8) and (8,8) (finding E9)" with:
"the first pairs where such a law exceeds ⌊LL′/4⌋ are (6,9) and (7,8), then (8,8) (finding E9)".

**E13 (minor, W1; §6 second bullet).** "(batch 52 B8, exact)": only lk(T, −y) = −5 is exact. sup_G |lk(y,G)| = 3 comes from sampling 2·10⁵ great circles ("sampling, not proof"). Replace "(batch 52 B8, exact)" with:
"(batch 52 B8: |lk(T, −y)| = 5 exactly; the value 3 of sup_G |lk(y, G)|, hence 4.5, is from sampling 2·10⁵ great circles, so this refutation is numerical)".

**E14 (minor, W1; §6 third bullet).** An exact feasible solution of the defining LP proves that the best such certificate is *at least* 3/23, and that is all the conclusion needs. Replace "the best such certificate is 3/23 > 1/8; we confirmed it in exact rational arithmetic (an exact rational feasible solution of the linear program that defines that certificate's best value, with value exactly 3/23)" with:
"the best such certificate is 3/23 > 1/8 (floating point, two solvers); we confirmed in exact rational arithmetic that it is at least 3/23 (an exact feasible solution, of value 3/23, of the linear program that defines the certificate's best value)".

**E15 (minor; §5 spiral paragraph).** Batch 54 confirmed only the per-wedge cap. Replace "(B) needs a genuinely two-sided argument" with "this suggests that (B) needs a genuinely two-sided argument".

**E16 (minor, release).**
(a) `logs/window_results.log` still shows `solve=-3s` for window_4_5_K15, a timestamp artefact (batch-55 E4). Add to §7: "(the `solve=-3s` entry for 4_5_K15 is a timestamp artefact; batch 55, E4)".
(b) The headers of `sat/twopoly_sat.py` and `sat/window_sat.py` say "UNREVIEWED". Add to §7: "(the 'UNREVIEWED' tags in the encoder headers predate batches 53–55)". Alternatively, note it in the README without touching the hashed files.
(c) The batch-51 excerpt keeps an unrelated line, (an unrelated result line). Drop it from the excerpt, or say the excerpt keeps one unrelated line.
(d) "CaDiCaL 2.1.3" in the Theorem 41.6 table is not recorded in any shipped log. Acceptable, but consider stating the build as in addendum 39 ("rel-2.1.3 (f13d744)").

## Checked and found correct (W2)
- **§1 disjointness and the linking form.** The cone sketch is the n4-linking argument. The general c ≠ c′ case was confirmed numerically in batch 52, B1.
- **Theorem 41.1.**
  - (≤) is correct, with E7.
  - The walk construction is correct: open conditions for edges with four distinct ends, and a robust miss of u for pairs that share an end.
  - u-independence is correct, with E6.
  - The disconnected-support connectors are O(N), and the limsup follows along V_N.
- **Prop 41.3.** Correct, with E8. β is defined with shared vertices and with c = c′, and it is used that way (the diagonal terms i = j need c = c′).
- **Lemma 41.4.**
  - Selection rule checked: u is in int cone(t_i, t_j, p, q) iff λ_i, λ_j > λ_k.
  - Sign rule checked: νφ(p) + ρφ(q) = 0.
  - The argument that no two consecutive edges are both + → − gives the bound in both signs.
  - Fan arithmetic checked: (5,5) 6 ≤ 6.25; (5,6) 8 > 7.5; (6,6) 12 > 9; (5,7) 9 > 8.75.
- **Lemma 41.7.** All six steps were re-derived.
  - Step 2: three transpositions give s = −oσ and s = −oτ.
  - Step 3: σ₀₁ = −σ₀₀ and τ₁₀ = −τ₀₀ by the crossing argument, then σ₁₁ = −σ₁₀ by the same argument at pair (1,0).
  - Steps 4–6: the lift and the affine chart are sound, and the nested order makes Q convex.
  - Batch-54 E1–E4 are applied.
- **Corollary 41.8.** Correct. Each entry lies in four blocks, and Σ M = 2 lk with the ±u convention, since no pointed cone contains both u and −u.
- **Prop 41.9.** Correct with E10. The batch-54 E5 symmetry is applied.
- **Stick-link translation.** Correct.
  - The negated lift gives −c′ = lift(d).
  - General position of the lifts ⇔ no four vertices coplanar.
  - A vertex can never be antipodal to a vertex of the other component.
  - Changing the coordinate convention ((x,1) here, (1,x) in t7) changes only the global sign.
- **The arithmetic in the μ/(2kk′) table, 3/16, and 31/98 ≈ 0.3163** is correct.
- **Front-page entry.** It matches the README, except for E1 (D(V)) and E5 (four vs five batches).

## Plain-language summary
The addendum's mathematics holds up. Every proof checks out when read line by line. The SAT formulas rebuild bit for bit, and a small case was re-solved as UNSAT. The literature hedges are in place, and every link resolves.

Four things should be fixed before publishing:
1. **E1:** the symbol D(V) means the *conjectured* value everywhere else in the repo. Used here for the true maximum, the main theorem reads as if it proved the conjecture.
2. **E2:** one sentence puts both polygons "in one hemisphere"; it should say *opposite* hemispheres. In one hemisphere the linking number is always 0.
3. **E3:** the upper bound μ(8,8) ≤ 41 has no supporting log, and the reviewer recorded it as pending.
4. **E4:** the (7,7) window value was re-solved by a referee on our own formula, not with an independent encoder.

The rest are small wording and precision fixes.
