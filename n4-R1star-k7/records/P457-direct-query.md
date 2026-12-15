# P457: the direct bound query QB0 beats (V2) by 2.4x (2026-12-14)

**Status: the QB0 encoding was confirmed in cold-review batch 27** (register `register-batch27.md`, which wins over this record).
Code and logs: `../logs/p457-logs-code-2026-12-14.tgz`.

## Which query to run at N = 16
The runs were on a laptop VM, with all five jobs in parallel on 4 cores, so the times are under load and each is one sample. The base is
the closed-polygon encoder of record P453 (`t6.py`); `p457.py` adds the new constraints.
- **V2:** all D2 ≥ n − 1.
- **QB0:** X(path) ≥ B(n) + 1, plus the lemmas X(path minus l, l+1) ≤ B(n − 2). For N = 16 these come from Addendum 35's QB(14), i.e.
  Theorem 35.1, proof step 1. The prereg cited Theorem 35.3 here, which is wrong for N − 2 = 14 (batch-27 E4).
- **QBL:** QB0 plus the implied D2 constraints.
- **QBA:** QBL plus the lemma for every deleted pair u < v.

| N | V2 | QB0 | QBL | QBA |
|---|---|---|---|---|
| 12, query | 55.8 s | 48.4 s | 40.4 s | 19.6 s |
| 14, query | 1,375.3 s | **576.7 s** | 1,178.2 s | 1,263.1 s |

Every query was UNSAT and every positive control SAT. Each model was rechecked by GP, by a direct X recount, by D2 and by the sub-path
values.

**Decision (preregistered rule):** run QB0 at N = 16. It asks Φ_OM ≥ 50 directly. UNSAT gives R1\* at k = 7 by itself (Φ_OM ≤ 49 = B(15)
at N = 16, then Lemma 35.5), without (V2).
