# Write-up review — "the pentagon chain" (Addendum 26), package n4-pentagon-chain-writeup-review-2026-12-09

Referee: fresh session, no context beyond the package; Addendum 25 (and, for the attributions, Addenda 21–24)
fetched from the public repository `github.com/laughingbear/topological-degree-n3k3`. Every script in `code/` and
`referee/p2_chain_rebuild.py` re-run from a clean unpack; every cited number re-derived; the linking numbers of the
review's best configurations recounted with my own code (scripts in the accompanying zip).

## Verdict

**CONFIRMED WITH FIXES.** Every number in the README is reproduced exactly; every proof is correct as written,
with one citation gap (F1) that needs a sentence: Theorem 26.4(b) applies Proposition 25.5 to a *pentagon*, while
Addendum 25 states that proposition for even n only. The mathematics behind the fix is sound (the proposition's
justification is parity-free, and I verified the identity numerically for the pentagon on all six shipped best
configurations), but as written the proof cites a statement whose hypothesis excludes the case being proved.
Three sentences overstate (F2, F4, F5) and two references are incomplete (F3, F6). A corrected README.md with all
fixes applied is attached.

| Item | Verdict |
|---|---|
| 1. Statement-by-statement audit vs referee/REPORT.md | CONFIRMED (wording fixes P3(b), P3(d), P2(c) all incorporated) |
| 2. Theorem 26.2 (chain re-run, rebuild re-run, own potential check) | CONFIRMED |
| 3. Theorem 26.3 (table, exactness claim, attributions, SAT re-runs, Scope, G₃) | CONFIRMED WITH FIXES (F2, F3) |
| 4. Theorem 26.4 (laps, triangle, reflection, small moves, R³; own lk recounts) | CONFIRMED WITH FIXES (F1) |
| 5(a) Correction to Addendum 25 | CONFIRMED |
| 5(b) Pentagon closed-chain maxima | CONFIRMED WITH FIXES (F4) |
| 5(c) Attainment by real vectors | CONFIRMED WITH FIXES (F5) |
| 5(d) Why the pentagon | CONFIRMED (optional precision, F8) |
| 6. Title, header, summary | CONFIRMED (summary already carries the "k ≤ 9" qualifier that §3 lacks) |
| 7. Section 6 and novelty | CONFIRMED (F2 touches its first item); literature search found nothing new |
| 8. Package hygiene | CONFIRMED WITH FIXES (F6, F7) |

## 1. Audit against referee/REPORT.md

The REPORT confirms P1, P2(a)–(c), P3(a)–(e); the README states exactly the confirmed claims, and all three wording
fixes of the review are incorporated: polygons well defined — "no two consecutive vectors antipodal" is in §1's
definition, so "A and B disjoint" is the only hypothesis of Theorem 26.4 (P3(b) fix); §4 says "the crossings of a
fixed hyperplane alternate in direction", not that sinks alternate (P3(d) fix); Theorem 26.2(c) and 26.3 state
general position per 7-set (P2(c) fix). Hypotheses (disjoint, S³ with R³ as a special case, sign maps vs real
vectors, which GP relations) match the REPORT everywhere I checked, including the Scope paragraph (REPORT §7).

Proofs read line by line:
- **Lemma 26.1.** The sink condition of row i uses exactly A₀, A_i, A_{i+1}, J, K; rows 4–6 of the octagon are rows
  1–3 of Q = (A₀, A₄, A₅, A₆, A₇) with replacement vector Q₀ = A₀; the relabelling 0,4,5,6,7 → 0,1,2,3,4 is order
  preserving. Correct, at sign-map level too (it is a literal identity of the five sink conditions). The hexagon
  case (triangle = row 4) likewise.
- **Theorem 26.2(b).** "The least φ ≥ 0 … exists": the feasible set is closed under pointwise minimum and bounded
  below by 0 on integers, so it does; the shipped iteration from 0 computes it. Telescoping gives
  Σw ≤ k + φ(end) − φ(start) ≤ k + 1. Correct.
- **Theorem 26.2(c).** Real signs satisfy all GP relations; a real step's weight ≤ max over extensions (right
  direction for an upper bound); restriction to {0,…,4,K} with K renamed J is order preserving, so the walk chains;
  free start is genuine (φ bound uses only φ ≥ 0, max φ = 1). Correct.
- **Theorem 26.3.** Immediate from 26.1 + 26.2(c) on P and Q; the two 7-set hypotheses are exactly what the two
  applications need. The G₃ sentence is accurate: in Addendum 23's definition, G₃ consists of the 3-term relations
  of the 6-subsets of {0,…,6} ∪ {c, c+1} plus the two last-row sets {0,1,6,7,c,c+1} and {0,5,6,7,c,c+1} — exactly
  two 6-sets through A₇ — and does not contain, e.g., any relation on {0,4,5,6,7,c}; neither statement implies the
  other, so "not a statement about G₃, and the all-k question inside G₃ is as it was" is right and not overstated
  in either direction.
- **Theorem 26.4.** Lap arithmetic: S ≤ 2m + 2/r → S ≤ 2m; S ≤ m + 1/r → S ≤ m; r·S ≤ rm + 1 + ⌈rm/2⌉ ≤ 3rm/2 + 3/2
  → S ≤ ⌊3m/2⌋. All correct (S is an integer, r → ∞). Triangle paragraph: the two displayed necessary conditions
  follow from the five sink literals (replace K, resp. J, by A₀ and sort: 3, resp. 2, transpositions), and the
  alternation of hyperplane crossings bounds the sinks of either sign by ⌈k/2⌉. Reflection negates every χ, hence
  every sink sign and S, giving the lower bound; B ↦ −B is a bijection on polygons; small moves: lk locally
  constant, a generic perturbation achieves general position and general position forces disjointness of arcs.
  n = 4 remark: verified algebraically and on 20,000 random real columns (0 adjacent same-sign sinks), so |w| ≤ 1
  per column and |lk| ≤ m with no laps needed. R³ as hemisphere via central projection is Addendum 25 §1. The one
  gap is the citation F1 below.

## 2. Numbers reproduced (all from a clean unpack, SHA256SUMS verified first: 70/70 OK, every file covered)

- `code/p322_pentagon_chain.py` (11 s here): output **byte-identical in content** to `logs/p322_pentagon_chain.log`
  — states 3,840; extensions 3,486,720; pairs 460,800; pair-weight histogram −2: 28, −1: 14,940, 0: 385,680,
  1: 59,188, 2: 964; L₅(k) = k + 1 for k = 1..40; potential fixed point after 12 sweeps, values 0: 3,270, 1: 570;
  0 violated transitions; max φ = 1.
- `referee/p2_chain_rebuild.py` re-run (189 s here): identical to `referee/p2_chain_rebuild.out`, including the
  extension-weight histogram −2: 1,440, −1: 233,952, 0: 3,015,936, 1: 233,952, 2: 1,440.
- My own potential check on the rebuilt chain matrix (own fixed-point iteration, own certificate loop, own DP):
  least φ has values 0 on 3,270 states, 1 on 570; φ ≥ 0; **0 violations of φ(s′) ≥ φ(s) + w − 1 on all 460,800
  transitions; max φ = 1**; window maxima = k + 1 for k = 1..45 (past the shipped 40).
- `p320_cyclic_sat.py`, 39 re-runs, all as claimed:
  octagon windows k = 1..5: SAT at 3, 6, 7, 10, 11 and UNSAT one above, and **"gain ≥ 2k + 3" UNSAT at k = 1..5**;
  pentagon closed m = 3..9: SAT/UNSAT pairs giving maxima 2, 4, 4, 6, 6, 8, 9; pentagon windows k = 1..6: maxima
  k + 1. All identical to `logs/p322_pentagon_sat.log` and to the referee's `.out` files.
- `code/c6_chain_own.py` standalone: byte-identical to Addendum 25's `referee/scripts/c6_chain_own.py` (so the §7
  attribution is exact), and reproduces 25's rung-2 chain (1,843,200 transitions, L₂(k) = ⌊(3k+2)/2⌋ for k ≤ 12,
  registers O ≤ 1, E ≤ 2).
- My own linking numbers (own sink routine from the §1 definition; own crossing counter after stereographic
  projection, two poles × two mesh sizes each, calibrated on Hopf pairs): for all twelve `referee/best_lk8_m*.npy`
  and `best_lk5_m*.npy`, **|lk(A, −B)| = |sink sum| exactly**, consistent across all four computations, with one
  global sign (lk(A, −B) = −S in my frame, matching the REPORT's convention remark), and every value within its
  bound: octagon 3, 6, 6, 8, 9, 11 ≤ 2m for m = 3..8; pentagon 2, 4, 4, 5, 6, 6 ≤ m for m = 3..8. My window
  recounts of `best_win_k*.npy` give 5, 6, 7, 8, 10, 9, 12 for k = 2..8, as reported, all within 2k + 2.
- Attributions checked against the public repo: Addendum 23 (n4-window-law, Thm 23.5) gives L₃(k) for k ≤ 6 and
  Addendum 24 (n4-window-ladder, Thm 24.1) gives 15, 18, 19 for k = 7, 8, 9, attained under all GP relations —
  so "Addenda 23–24: 3, 6, 7, 10, 11, 14, 15, 18, 19 for k = 1..9" is right; Addendum 24 states explicitly that no
  finite list of windows gives all k, and Addendum 25 §6/§8 list |lk| ≤ 2m as open — so "the bound that Addenda
  23–25 left open" and §5's first bullet are right. The values 6, 7, 11 attained really at k = 2, 3, 5 are in 25 §6.
- Section 5(d) block arithmetic, enumerated: best block rate (pentagon 1, quadrilateral 1, triangle 1/2 per column)
  is ≤ n/4 exactly for n ∈ {3, 4, 5, 6, 8} (equality at 4, 6, 8; 1/2 < 3/4 at n = 3, 1 < 5/4 at n = 5), and fails
  from n = 7, 9, 10 on; the heptagon piece for n = 10 lives on 7 + J = eight points. Correct.

## 3. Fixes (exact replacement text is in the attached corrected README.md)

**F1 (needed — citation gap, §4).** Theorem 26.4(b) derives S = lk(A, −B) for a *pentagon* from Proposition 25.5,
but Addendum 25 states 25.5 "for an n-gon A (n even, rows 1, …, n − 2)" — its setting defines gains only at rungs
n = 2j + 2, and the pentagon is outside the stated hypothesis. The content is fine: 25's justification (Lemma 25.1
row by row, the cone F_A) never uses the parity, and I verified lk(A, −B) = ±S numerically on all six pentagon best
configurations. But the write-up must say so. Fix: the parenthesis inserted after "equals lk(A, −B)" in §4.
Neither the cold review (REPORT §6(c)) nor the README had flagged this.

**F2 (needed — overstatement, §3 and §6).** The bolded "The bound is exact for even k and exceeds L₃(k) by one for
odd k" is unqualified, but exactness (attainment of 2k + 2) is known only for even k ≤ 8; at even k ≥ 10 the
sign-map attainment is open, so "what remains open … is the single unit at odd k ≥ 11" claims too much (at k ≥ 10
nothing but the upper bound is known, for either parity), and "the growth rate 2 … holds for all k" is proved only
as an upper bound. The summary paragraph already carries the correct qualifier "wherever the exact value is known
(k ≤ 9)". Fix: qualified bold sentence, "holds for all k as an upper bound", open statement for all k ≥ 10;
§6 first item becomes "The exact third-rung value for k ≥ 10 (conjecturally 2k + 2 at even k and 2k + 1 at odd k)".

**F3 (needed — incomplete reference, §3).** "re-derived for k ≤ 8 by the reviewer's encoder,
`referee/sat_rung3_win.out`": that file stops at k = 6; k = 7, 8 are in `referee/sat_extra_r3.out`. Fix: cite both.

**F4 (needed — wrong as stated, §5 second bullet).** "For sign maps satisfying all GP relations this fails: …
9, 10, 11 for m = 9, 10, 11 … against 2⌊m/2⌋ = 8, 10, 10." At m = 10 the two agree (10 = 10); the conjecture fails
at odd m only (REPORT §4 says "for odd m ≥ 9" correctly). Fix: "this fails at odd m: … — above it at m = 9 and 11,
equal at m = 10."

**F5 (needed — wrong as stated, §5 third bullet).** "the reviewer's searches stayed below the sign-map maxima" is
false unqualified: the pentagon searches *reached* them at m = 3, 4, 5 (2, 4, 4), and at m = 4 the best
configuration attains the bound of Theorem 26.4(b) itself (|lk| = 4 = m; recounted by my own crossing count; its
vertices fit no open hemisphere — LP check — so it is an S³ example only). Fix: restrict the sentence to the open
cases, and (optional but supported by shipped artifacts) state the m = 4 attainment, which §6's "beyond the cases
named in §5" then correctly covers. If the attainment sentence is not wanted, keep only "in these open cases …".

**F6 (hygiene, §7).** `referee/p2_chain_rebuild.py` writes `/home/claude/ref/…`, which `p2c_real_steps.py` reads
and `search_real.py` writes — absolute paths of the review session that fail elsewhere (I created the directory to
re-run). Addendum 25's §9 disclosed the analogous `/tmp` habit of `c6_chain_own.py`; this README should disclose
both. Fix: one sentence added to §7. (The prompt's warning about earlier-package paths covers `REPORT.md`'s
references to `CLAIMS.md`, which the README already explains.)

**F7 (hygiene, not a README edit).** Every line of `logs/p322_pentagon_sat.log` except the last two is truncated
mid-field at ~60 characters ("clause", "clau", …). The surviving content is correct (my 26 re-runs match line for
line), but the log should be regenerated untruncated before publication. `logs/p322_pentagon_chain.log` is clean.
Also: `c6_chain_own.py` emits a cosmetic SyntaxWarning (docstring `\{`) when run standalone; harmless, and
`p322_pentagon_chain.py` already works around it.

**F8 (optional wording).** (i) §5(d) "reaches the rate n/4 per column exactly for n = 3, 4, 5, 6, 8" reads as
equality, which fails at n = 3, 5 (rates 1/2 and 1); the corrected README says "rate at most n/4 … precisely for
…, with equality for n = 4, 6, 8". (ii) Summary: "sign maps satisfying the GP relations of the two pentagons" →
"… of the two pentagons with each pair of consecutive columns" (the relations live on the 7-sets). (iii) "Correction
to Addendum 25" is accurate about what 25 says (checked §6 and §8 verbatim), though 25 was not in error — "update"
would also do; left as is. (iv) I extended the header's review sentence to mention this write-up audit, as
Addendum 25's header does; adjust as you see fit.

## 4. Literature (item 7)

My own searches (maximum linking number vs edge/stick counts; mn/4; Gauss-integral bounds) found nothing beyond
what REPORT §8 and Addendum 25 §7 cite: Hsu's 2014 CSUSB REU report proves lk < mn/2 and names the factor-2
improvement as a goal; Diao–Ernst 2002 is lattice/thickness (order n₁n₂^{1/3}); the Rose-Hulman 2021 REU is book
embeddings only; the 2025/2026 stick-number papers (e.g. arXiv:2508.18263, arXiv:2608.01277) bound stick numbers or
count knot types, not lk by edge counts. No proof of |lk| ≤ 2m for an octagon, |lk| ≤ m for a pentagon, or
lk ≤ mn/4 found; the novelty sentence in §6, with its "neither search was exhaustive", is accurate and cautious.

## 5. Minor REPORT discrepancies (for the record; they do not touch the README)

- REPORT §5's octagon table note "(m = 7, 8 runs did not finish within the budget)" refers to the *SAT* maxima
  (the UNSAT runs of `sat_extra_octcyc.out`); the real-vector searches for m = 7, 8 did finish (9 and 11, in
  `search_lk8.out`) — mildly confusable but not wrong.
- REPORT's realisation addendum says "170 restarts" for the pentagon/9-gon model; `realize_5_9.out` logs every 20
  restarts and ends at 160 (964/1,001 from restart 100 on). Trivial.

## Files returned

`README.md` (corrected, all fixes applied), this report, and `writeup-referee-scripts.zip`: `sat_driver.sh` +
`p320_reruns.out` + `p320_pentwin.out` (54 SAT re-runs), `ref26_potential_check.py` (own potential/certificate/DP,
adjacent-row test, §5(d) enumeration), `ref26_lk_check.py` + `lkrun2.py` + `lkrun_final.out` (own sink routine and
crossing-count linking numbers; the earlier VOS/Gauss variants kept for honesty — they misbranched near close
passes and were replaced by the crossing counter), `p322.out`, `p2_rebuild.out`, `c6_standalone.out`.
