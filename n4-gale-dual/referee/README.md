# Cold reviews behind the twenty-ninth addendum

Two independent cold reviews (Claude Fable 5.1, each in a fresh session with no access to the authors' reasoning; run by Laughing Bear),
each with the reviewer's own code. The scripts are kept exactly as the reviewers ran them: some contain absolute paths of the reviewer's
session (e.g. `/home/claude/...`) and must be pointed at the files in this folder before rerunning.

| folder | review | covers (README sections) |
|---|---|---|
| `batch4/` | batch 4, 10 Dec 2026 (`REPORT-batch4.md`) | Theorems 29.1–29.3 (open-path form, planar model with the sign convention of ι, hierarchical heights; the refuted sentence on other dominance orders); exact maximum over heights by LP (`check_p351_data.py`) |
| `batch5/` | batch 5, 10 Dec 2026 (`REPORT-batch5-referee-2026-12-10.md`) | Theorem 29.4 (D1–D4, re-derived; adjacency classification by brute force for N ≤ 16), Theorem 29.5, Theorems 29.6–29.7: exhaustive enumeration of all simplicial 3-spheres on ≤ 8 vertices (`spheres_own.py`, `out/spheres_own.json`) and an independent F9 computation (`f9_own.py`, `out/f9_own.log`) |

| `writeup/` | write-up review of the README, 10 Dec 2026 (`REPORT-writeup-review-2026-12-10.md`; covers Addenda 28, 29 and the Theorem 27.2 note) | the text: correspondence with the reviews, citations, proofs as condensed, numbers, files |

Corrections found by the reviewers were applied in the main README before publication.
