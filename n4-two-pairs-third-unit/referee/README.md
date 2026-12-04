# Cold review of this addendum

By a fresh Claude session that had not seen the work (2026-12-03, 17:46–18:35 PT). In the claims as submitted
(`CLAIMS-as-submitted.md`) Theorem 14.1 is called "Theorem TP3", and Lemmas 14.2–14.5 are "Lemma F", "Lemma U", the cases, the cover.
- `REPORT.md` — the report. Verdict: no error found; every item passes.
- `scripts/` — the referee's own encoder (`ref2.py`, written from the definitions only), and scripts `r4`–`r10`: every one of the 459
  case tables recomputed (4,137,281 entries, 0 differ), the cover rebuilt from the cubes alone, the max-plus step recomputed, exact
  maxima on full instances (V = 11–25), and an attack on the statement (no counterexample in 39 instances).
- `logs/` — the output of every script, and the referee's predictions written before the first run (`prereg-referee.txt`).
Three wording points of the report are applied in the README. The scripts are shipped as they were run.
