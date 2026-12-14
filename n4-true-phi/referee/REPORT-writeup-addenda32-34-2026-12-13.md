# Write-up review of Addenda 32–34 (2026-12-13)

**Reviewer.** A fresh Opus 5.5 sub-agent with no access to how the drafts were written (a cold read by the same model family, not an
independent model). It read the three drafts, the batch 14–22 referee reports, the published Addenda 28–31, and the batch 19–21 outcome
registers; it ran `verify32.py`, `verify33.py` and `verify34.py` from copies (all ALL CHECKS PASSED, output byte-identical to the shipped
logs). It could not open the project, so the batch 14–18 and 22 registers were afterwards read by the authors, who rechecked the items
it had flagged against them (two of its blocking findings, the k = 5 minimum slack and the (DEG2) value, correct the registers' own
summaries of their reports).

**Verdicts.**

| draft | verdict | blocking | should-fix | nit |
|---|---|---|---|---|
| Addendum 32 `n4-true-phi` | READY AFTER FIXES | 3 | 10 | 4 |
| Addendum 33 `n4-R1star-k4-k5` | READY AFTER FIXES | 3 | 6 | 4 |
| Addendum 34 `n4-gadgets-and-saturation` | READY AFTER FIXES | 2 | 8 | 6 |

Every fix was applied verbatim; the exact old → new text of each is in `REPLACEMENTS-writeup-addenda32-34-2026-12-13.md` (R32.1–16,
R33.1–16, R34.1–15).

**Blocking issues (all fixed).**
- A32-1: Theorem 32.7's minimum slack over the 600 paths is 3, 4, 9 (P407 k = 5 has slack 4; batch-16 report §2), not 3, 5, 9.
- A32-2: not every listed failure in §7 has U > k² ((AC) #47 has U = 16, (P2both) #50 has U = 12; batch-16 E13).
- A32-3: the erratum omitted (C″) of Addendum 31 §7 failing on the k = 9 kill, the location of Conjecture P‴ (Addendum 30 §7), and
  sentences of Addenda 30 §5 and 31 that the counterexamples make false.
- A33-1: the 5-set rule and Φ_OM were undefined; the BSY reference is now complete (Backman, Santos, Yuen, Extension-lifting bijections
  for oriented matroids, Discrete Comput. Geom. 75 (2026) 969–994; arXiv:1904.03562v3, Lemma 2.6(2)).
- A33-2: the (E_H) counterexample is batch 18's, which checked the five stored paths only, not the count of 473.
- A33-3: (V2) is proved only for N ≤ 7, (V2_LP) at no N ≥ 6; the walk evidence was not referee-checked.
- A34-1, A34-2: (Addendum 34, held back; see below.)

**Addendum 34 is not published with this commit.** After the review, an unreviewed record (P437) reported that the 69 C_max
counterexamples are not attained by any real heights (they live only in the LP polytope Q). Addendum 34's wording was scoped to the LP
accordingly, and it is held until P437 has had its own cold review.
