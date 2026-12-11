# Cold reviews behind the twenty-eighth addendum

Three independent cold reviews (Claude Fable 5.1, each in a fresh session with no access to the authors' reasoning; run by Laughing Bear),
each with the reviewer's own code. The scripts are kept exactly as the reviewers ran them: several contain absolute paths of the
reviewer's session (e.g. `/home/claude/...`) and must be pointed at the files in this folder before rerunning.

| folder | review | covers (README sections) |
|---|---|---|
| `batch2/` | batch 2, 10 Dec 2026 (`REPORT.md`) | Theorems 28.1, 28.4, 28.5; per-edge counterexample; exact cell enumeration with Zaslavsky completeness certificate (`exact_enum.py`, `exact_min_stream.py`) |
| `batch3/` | batch 3, 10 Dec 2026 (`REPORT-batch3-coldreview-2026-12-10.md`) | Theorems 28.2, 28.3, Proposition 28.6 (a), (b), Lemmas 28.7–28.9, Corollary 28.10; counterexamples 1, 2, 4 (`v1p_near_V13_or.npy`, `v1p_near_V15_th2_or.npy` are the reviewer's maps) |
| `batch4/` | batch 4, 10 Dec 2026 (`REPORT-batch4.md`) | Theorem 28.11, Proposition 28.12, Theorem 28.13, Theorem 28.14 (the reviewer's proof), the R1* evidence; counterexamples 3 and 5 (`out/E2_V17.log`; `out/ownY_*.npy` are the reviewer's maps) |

| `writeup/` | write-up review of the README, 10 Dec 2026 (`REPORT-writeup-review-2026-12-10.md`; covers Addenda 28, 29 and the Theorem 27.2 note) | the text: correspondence with the reviews, citations, proofs as condensed, numbers, files |

Corrections found by the reviewers were applied in the main README before publication.
