# Batch-9 cold review — outcome and corrections register (P366–P371) (2026-12-11, 09:36 PT by the clock tool, Opus 5.5)

Referee report: `claude/results/topdeg-batch9-coldreview-REPORT-2026-12-11.md` (math-lab `REPORT-batch9-referee-2026-12-11.md`, SHA256 a333d429…7435). Referee code: `math-lab/referee-batch9-2026-12-11.zip` (SHA256 913b922d…0a3e), unpacked in `math-lab/referee-batch9/`. Package reviewed: `math-lab/batch9-review-2026-12-11-package.zip` (SHA256 e0a135b5…a44a). **This register wins over the P366–P371 records where they differ.**

## 1. Verdicts
**No mathematical errors found.**

| claim | verdict |
|---|---|
| P366 Lemma S + corollary (Φ_P − k² ≤ E − D) | CONFIRMED |
| P368 Lemma 1, Cor M, Lemma 2 (R2, C1, C2), Cor 2a, Lemma 3, Theorem (Conjecture C) | CONFIRMED, all k |
| P370 window dictionary, (G), (A), (F), (B), Theorem W (both branches) | CONFIRMED, all k ((G) nit: weaker hypothesis suffices) |
| P371 gluing lemma (six cases), t₁/t₄ facts, window role conventions, same-kind propagation | CONFIRMED |
| P371 chirotope table (23,808; 198 patterns; 114 forced, 57 at +1 and 57 at −1) and its logic | CONFIRMED |
| Unrestricted sign law false | CONFIRMED (one failure redone by hand) |
| Reduction P‴ ⇒ P; relay371 `--guaranteed --mixed` implementation | CONFIRMED WITH FIXES (wording) |
| All certificate tables; P366 data; P367, P369 | evidence; reproduced |

Independent strengthening by the referee:
- **All 23,808 chirotopes are realisable** (four orbits under relabelling × reorientation, each realised by integers). So the list is exactly the set of generic real face chirotopes, and Goodman–Pollack is not needed even for "not forced".
- The count was confirmed two ways: 4 reorientation classes (Finschi–Fukuda) and 41 classes up to relabelling (OEIS A172144).

## 2. Now PROVED (reviewed), safe to build on
Inputs: the batch 4–8 setting (Gale dictionary with simpliciality and (F1), the 4-term Fact, L4, the parity tiling, Lemma G).
- **Lemma S** (P366): Φ_P ≤ Σ_blocks cap(c_f) + W_d; hence Φ_P − k² ≤ E − D.
- **P368 in full**: cycle order, Corollary M, R2/C1/C2, row and column rules, Lemma D, and Conjecture C.
- **P370**: (G) in the stronger form below, (A), (F), (B), Theorem W.
- **P371**: the gluing lemma, same-kind propagation, and the mixed-propagation table (finite, exhaustive, every entry realisable).
- **Reduction P‴ ⇒ P** (weak duality).
- **Negative result:** the unrestricted sign law is false.
- **New (referee, item 9): through every three-crossing block, the relation (H₁, H₂, H₃, F) is guaranteed for every non-H facet F on its cycle.** So "no guaranteed relation through an over-full block" cannot happen.

## 3. Corrections (apply these when reading the records)
1. **(G), record 3 §2.** The proof uses only that (i+1, i+3) crosses. Statement: if (i+1, i+3) crosses, then ι(i+1, i+3) = −ι(i, i+2) (ι of a non-crossing pair is still defined by R1). With only (i, i+2) crossing it fails.
2. **Guaranteed relation, record 4 §3 (iii).** Propagation is **one step**: the source facet must itself be anchored by the gluing lemma, not by propagation. That is what `relay371.py` does. On 329 states the transitive reading admits nothing extra.
3. **P‴ ⇒ P′, record 4 §4.** P′ asks for a weight-1 certificate, while the MILP allows integer weights (all came out 1). **Definition fixed: a guaranteed packing has weights in {0, 1}.** P‴ ⇒ P holds either way.
4. **relay371 law tally.** Mixed-propagated links were reported as "NO touching H-neighbour". **Fixed:** new category "mixed-propagated (chirotable)". Rerun on the 84 stored holdouts gives 83 mixed links and 0 "NO touching", equal to the referee's count (`math-lab/p371/relay371_fix4_ms.log`; relay371.py SHA256 12c834a2…9913).
5. **Provenance of `lawall371_stored_sample.log` / `lawall371_more.log`.** The exact commands were not recorded. They were runs on 150 and 120 states drawn from the stored, walk and conflict sets. The README command (`--every 40 --max 100` on `bw369_stored.json`) gives the same picture: 1,342 anchored occurrences, never failing; 394 non-anchored failures. The record's 1,612 + 256 / 362 + 6 are the shipped logs' numbers. **From now on every log records its command line.**
6. **Record 1 §1, last sentence.** "Z0 is the zero-price Lagrangian value" holds only on the data, because cap(c_f) is an upper bound on the block's local LP. Lemma S is unaffected.

## 4. Risks the referee flagged for the next step (must be addressed before a proof of P‴)
- **No tested state is tight.** The maximum parity LP over all 7,368 stored and walk states is k² − 1. P′ and P‴ have never been tested with zero slack.
- **Integrality gap exists.** The unrestricted integral optimum exceeds the parity LP by 1 on 7 of 200 sampled states (all V = 17, with an integer LP value, e.g. 47 vs 48). So P′ is strictly stronger than P pointwise. At a tight state (LP = k²), P′ and P‴ could fail while P holds.
- **One-face facts plus counting are probably not enough.** The signs are local, but the existence of a cheap covering depends on joint per-face data on overlapping faces. This fits P366's "window row as one global pool". **Suggested test:** run P / P‴ on abstract (non-realisable) uniform rank-3 chirotopes on N = 10–14. A failure would mean a proof must use realisability.
- About 39% of three-crossing blocks have no shared facet on their cycle. Their excess cannot be exported and must be paid elsewhere.

## 5. Next steps (agreed order, from the report)
1. Done: wording fixes (this register) and the relay371 tally fix.
2. **P372: adversarial search for tight states** (parity LP = k²), else states with an integrality gap at LP = k² − 1. Test P′ and P‴ there.
3. **P373: the abstract-chirotope test** (P / P‴ on non-realisable uniform rank-3 chirotopes, N = 10–14, by mutation walks).
4. Only then the global packing argument.
