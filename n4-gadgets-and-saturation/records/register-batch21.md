# Batch 21 cold review — outcome register (P428 Fable, P430, P429; 2026-12-13, 11:45 PT, Opus 5.5)

This register wins over the P428, P429 and P430 records.
- Report: `math-lab/REPORT-batch21-referee-2026-12-13.md` (SHA256 b28516df…3b76), shipped here as `context/batch21-referee-REPORT.md`.
- Referee code and logs: `math-lab/referee-batch21-2026-12-13.zip` (bca7fc5f…6cdf), unpacked in `math-lab/referee-batch21/` (shipped here as `tree/referee-batch21/`). `PKG=<unpacked package> sh run_all.sh` reruns it. Spot-checked here: drat logs show 17/17 (N = 12) and 13/13 (N = 11) "s VERIFIED"; N = 14 Σy ≥ 62 is VERIFIED.
- Package reviewed: `batch21-review-2026-12-13-pkg.zip` (e4e1a749…580d). Not covered: P425, P431, P432.
- Prereg outcome entry: `math-lab/g1arch/prereg11.txt`, 11:45 PT.

## 0. Headline
- **Nothing refuted.** The referee used its own library throughout: primal cells, a separately solved dual LP, a lex CNF, pysat cardinality, its own packing, CaDiCaL, and drat-trim as the only proof checker.
- **(D-end) is REFUTED, also for real planar paths.** The four P428 chirotopes reproduce exactly. P431's integer vectors give the four masks bit for bit. Random-phase sampling found 5 more both-ends failures, all with Φ = 64/3. (E_LP) is unaffected.
- **PROVED:**
  - **Lemma R6** and the **corner lemma**. The reduction to six labels was checked on paper. The 11,904 six-label chirotopes were enumerated independently and shown to equal the realisable set.
  - **Lemma E′.**
  - **Soundness of table-only packing with R6 gadgets.**
  - **(E_LP) at N = 11 with no LP at all** (computer-assisted): level formulas with gadget clauses, 13 UNSATs verified by drat-trim, Lemma G and Lemma R6.
- **Packing counts confirmed:** 709/793 (N = 10), 22/22 (N = 11), 33,553/36,114 (N = 12). A second route (R6 gadgets in the level clauses) gives the same residues as sets; at N = 12, 17 UNSATs verified.
- **Obstructions confirmed:** (PEEL) on all 30 chirotopes, more strongly than claimed (no saving at any reachable state, 1 or 2 vertices at a time); (SUB) at N = 8; (LOCAL) at N = 10.
- **(SPLIT) survives** (0 failures on all 28,985 N = 8 chirotopes with U ≥ 10, and on 6,911 + 1,058 random-phase N = 12 chirotopes). **NOT proved.** It is not an induction step by itself (§3).
- **P429:**
  - max U = 61 at N = 14, with Σy ≥ 62 **verified by drat-trim**;
  - hard counts at u = 61…53 reproduced;
  - with R6 gadgets, u = 61…50 leave **326 hard tables instead of 32,088**, of which only **64** fail Lemma E′.

## 1. Verdicts
| claim | verdict |
|---|---|
| 1a (D-end) false at N = 12 | **CONFIRMED**, also realisable; 5 more found |
| 1b Lemma R6 | **CONFIRMED (proved)**, wording fix E2 |
| 1c corner lemma | **CONFIRMED (proved)** |
| 1d Lemma E′ | **CONFIRMED WITH FIXES**: proof correct; counts right at N = 10, 11, 12; **N = 8 leaves 8 of 28, not 0** (E1) |
| 1e packing with R6 gadgets | **CONFIRMED** (sound; counts; second route drat-verified) |
| 1e (E_LP) at N = 11 with no LP | **CONFIRMED (computer-assisted proof)** |
| 1f (PEEL) | **CONFIRMED**, stronger |
| 1g (LOCAL) at N = 10, (SUB) at N = 8 | **CONFIRMED** |
| 1h (SPLIT) | **CONFIRMED as evidence; NOT PROVED** |
| 1i small facts | **CONFIRMED WITH FIXES**: free passes to minors (proved); saturated counts 2 and 3 (own enumeration); E4 |
| 1j certificate classes | NOT CHECKED |
| 2 P430 | **CONFIRMED** |
| 3a max U = 61 at N = 14 | **CONFIRMED** (drat-trim) |
| 3b level counts | **CONFIRMED where rerun** (u = 61…53) |
| 3c estimate | fairly labelled; too pessimistic once R6 gadgets are used |
| 4 process | **CONFIRMED WITH FIXES** (E1 misreports W4 at N = 8) |

## 2. Errors (correction headers added to the P428 record)
- **E1 (real, no effect on any proof).** Lemma E′ at N = 8 leaves **8** of 28 hard tables, not 0. The W4 prediction "halved at N = 8" **FAILED** (13 → 8). Cause: notebook cell W4 read the batch-20 referee's `lev8_u*_hard.json` (lists of pairs) as 0/1 vectors.
- **E2** Of the other four 4-subsets of the six pairs, 3 are chirotope-dependent; {13, 14, 25, 35} has value 4 on both of its chirotopes.
- **E3** "realisability not tested" is superseded: the four are realisable (P431).
- **E4** For U = B(n) + 1 the step needs a saving of at least 1 in the minor, which is stronger than "not free". "No chirotope with U = B(n) + 1 is free" is necessary, not sufficient.
- **E5** "(LOCAL) ⟹ (SPLIT) ⟹ Φ ≤ B(n), given (E_LP) at N − 2": the hypothesis is needed only for the first arrow.
- **E6** jobs428.cmd cell16 says "32 orders"; there are 16.

## 3. What (SPLIT) is, and what the referee proposed
- **(SPLIT) alone implies (E_LP) at N** (by Lemma E), with no hypothesis at N − 2. So it is a statement at N **stronger** than (E_LP), not an induction step.
- An induction needs a **strengthened hypothesis** H(N): Φ(γ) ≤ B(n) − s(γ). Here s must supply the minor's slack where the end band is heavy, must be computable from what the step controls, and must be checked at N ≤ 12.
- **New clean first target (the referee's): (FB).** Every **free** chirotope (Φ = U) has a_e ≤ n − 2 at some end. With "free passes to end minors" (proved), a one-line induction gives **free ⟹ U ≤ B(n) for every n**. (FB) holds for N ≤ 9 (complete) and on everything sampled at N = 10. **P433 (this batch) reports (FB) FALSE at N = 11, 12, 13.**
- **Related (not reviewed until now):** P431 and P432: the saturated chirotopes (free, U = B(n)) at N = 6, 8, 10, 12 are exactly k on the block-flip family.
- **Also suggested:** search for more table-only gadgets on longer or non-interval windows by the same exhaustive method (P433 §2.4 did this for 7 labels).

## 4. What this changed
- **The proved range is unchanged:** R1\* at k ≤ 5 (batch 20). (E_LP) at N = 11 now also has an LP-free proof.
- **k = 6 by computation became realistic** (blocks + R6 gadgets in the level clauses, then Lemma E′, then an LP only on what is left). P434 (this batch) sized it.
- **The proof route for every k:** (D-end) is dead; (SPLIT) needs a strengthened hypothesis; (FB) plus the saturated-family description were the cleanest first lemmas. P433 (this batch) refutes (FB) and proposes C_max.
