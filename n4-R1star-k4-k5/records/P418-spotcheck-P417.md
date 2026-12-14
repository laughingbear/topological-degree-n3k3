# P418 — independent spot check of Fable's P417: the LP relaxation and the R-end violators reproduce, and the LP bound equals Φ_edge on all 130 stored optima (2026-12-12, 18:39–18:42 PT, Opus 5.5) — UNREVIEWED

**Status: UNREVIEWED.**
- Prereg `math-lab/g1arch/prereg11.txt`: P418 at 18:39, a NOTE at 18:41 labelling post-hoc part (d) before it ran, and RESULT at 18:42.
- Code and logs: `math-lab/p418/p418_code_logs.tar.xz` (SHA256 `19d07ddc…7c47`), extracted in `math-lab/p418/p418/`.
- **Independence.** Cells come from our `p413/edgecore.structure`, built from coordinates. The LP rows and the exact certificate (Lemma 2, in Fractions) are my own code. Neither Fable's code nor the referee's `core17` is imported. Fable's files were used only as data: the chirotope strings, realisation vectors and logged m-patterns.

## Results
**(a) Lemma 1 (the 4-term form of "≤ 2 sign changes").** Brute force over all 32,766 cyclic ±1 sequences of length 1–14: 0 mismatches.

**(b) The LP relaxation, with my own exact certificates:**

| path | certified bound | P417 |
|---|---|---|
| Theorem C k = 3, 4, 5, 6 | 9, 16, 25, 36 (= k²) | — |
| P416 kill paths (5) | 13 each | 13 |
| K6 | 25 | 25 |
| game-2 k7 | 33 | 33 |
| game-2 k8 | 137/3 (44 with parity) | 137/3 |

- **P408 k = 4 and k = 5** (100 paths each, LP solved on every path):
  - max bound − k² = −2 and −3;
  - the bound is never below the stored exact Φ_true (0 of 200).
- P417's histograms report the trivial bound U on paths with U ≤ k², so its "0" entries are U = k² paths. That convention differs from mine, and there is no conflict. My preregistered prediction "max = 0", as worded, failed for this reason.

**(c) The R-end violators**, from Fable's realisation vectors (exact):
- At N = 9 and N = 10 the chirotope of the vectors equals the logged string, and the crossing pairs and ι equal the log.
- An edge-rule η with the logged m exists. By direct count, it has at most 2 sign changes on all 74 and 179 cells respectively.
- **A = Z = 7 at N = 9 (budget 6), and A = Z = 8 at N = 10 (budget 7).** So R-end is false for edge-rule patterns on real paths, confirmed.

**(d) Post-hoc, labelled before it ran: the LP against stored Φ_edge.** On every P408 path with U > k² where P410's edge-rule MILP reached an optimum (61 at k = 4, 69 at k = 5), **the parity-floored LP bound equals Φ_edge exactly.** It is never below. On these paths the LP relaxation loses nothing against the integer edge rule.

## Not checked
- The N = 7 exhaustive run (3,486,720 chirotopes).
- The walks.
- (V2) on the violators.
- The Gordan certificates.
- Lemma 3: read only. The minor's rows are rows of γ, and B(n) − B(n−2) = n − 2. The argument looks correct. It goes to batch 18 with the rest.

## Reading
- P417's main new object is sound as far as it was tested. The edge rule is exactly the ±1 points of the LP polytope Q, and LP certificates give k² on everything tried.
- The LP equals Φ_edge after parity rounding on all 130 stored optima. So (E_LP) is not much stronger than (E) in practice, and a proof can work with **linear duality**.
- In that form, R1\* reduces to exhibiting, for each path, nonnegative multipliers on 4-term cell rows that sum to an objective bound of B(n).
