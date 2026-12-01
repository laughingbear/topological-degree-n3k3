# Review for the ninth addendum

The review was done in a separate session that saw only the package listed here, wrote its own code from the
definitions first, and ran the authors' scripts only at the end. The claims are reproduced **as submitted** (before the
corrections); the corrected statements are in [../README.md](../README.md).

| review | what it covered | verdict | files |
|---|---|---|---|
| adjacent (2026-12-01) | Lemma M, Lemma B, the bound β, Theorem P′, Theorem A, Theorem Q, the checks, the survey readings and Conjecture R | Lemma M, Lemma B, Theorem P′, Theorem Q confirmed, no error; Theorem A true for odd V ≥ 7 and false at V = 5 (explicit map); β's closed form wrong for X = ∅ at even V; Conjecture R refuted (real map at V = 6; sign patterns with h ≤ b at V = 14, 15); the claim "patterns fail only with a gap of 2" false at V = 15, h = 6; table footnote and wording corrected — all applied | `adjacent/`: `CLAIMS.md`, `REVIEW.md`, `referee-code/` (with `out/`), `submitted-code/` |

`adjacent/referee-code/`: the referee's code unchanged; `README.txt` there lists the scripts and their arguments.
Scripts that run the authors' code take its folder as an argument: use `../../solver/` together with
`../../../n4-sparse-and-V14/solver/` (for `pat.py`); survey logs are in `../../../n4-sparse-and-V14/logs/survey/`.
`adjacent/submitted-code/`: our real-map scripts as submitted (`realchk.py`, `pairfar.py`, with `real.py`, `model.py`);
their outputs are `../logs/realchk.txt`, `../logs/pairfar.txt`.
