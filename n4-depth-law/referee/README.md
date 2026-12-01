# Reviews for the seventh addendum

Each review was done in a separate session that saw only the package listed here, wrote its own code from the
definitions first, and ran the authors' scripts only at the end. The claims and records are reproduced **as submitted**
(before the corrections the reviews asked for); the corrected statements are in [../README.md](../README.md) and
[../h2-proof.md](../h2-proof.md).

| review | what it covered | verdict | files |
|---|---|---|---|
| pair, round 1 | Theorems 1–3 of h2-proof.md, Lemma 4 (six points), the affine form | all confirmed; one sign corrected (Proposition 3), setting and genericity wording fixed; proposed the proof of Theorem 5 (adjacent pairs) | `pair-round1/`: `CLAIMS.md`, `RECORD-as-submitted.md`, `REVIEW.md`, `referee-code/` |
| pair, round 2 | Theorem 4 (distance 2) and Theorem 5 | both confirmed; supplied the short proof of the chain lemma used in h2-proof.md | `pair-round2/`: `CLAIMS.md`, `RECORD-as-submitted.md`, `REVIEW.md`, `referee-code/` |
| half-space | twist-cost and half-space formulas, (H) for h ≤ 1, odd V from even V − 1, two-views identity, sign-flip law, length remark | all confirmed; supplied the proof of the two-views identity; found the even-V counterexamples of README §5; proved (H) for V ≤ 12 by SAT | `halfspace/`: `CLAIMS.md`, `REVIEW.md`, `referee-code/`, `submitted-code/` |
| WSQ | Lemma W, Theorem S | confirmed; same-sign maximum D(V) for V ≤ 19 by SAT | `WSQ/`: `CLAIMS.md`, `REVIEW.md`, `submitted-code/`, `submitted-logs/` (the referee's programs are not included) |

`WSQ/REVIEW.md` is the report as kept in our records (the referee's code archive was not kept), so the WSQ referee's
SAT results are quoted in the README as theirs without their programs. `halfspace/referee-code/` is the referee's code unchanged: most scripts add the referee's own working folder
(`/home/claude/ref`) to the import path, which is harmless when run from `halfspace/referee-code/`; `pairsat_validate.py`
and `verify_third.py` read `out/counterexamples_verified.txt` by that absolute path and need it edited. Scripts that
need the authors' code take the path of `../submitted-code/` as first argument.

`pair-round1/referee-code/` expects the authors' package for a few scripts (`REVIEW_PKG`); the maps it reads are in
`../data/even_pair_maps.json`. `pair-round2/referee-code/out/artefacts/` holds false hits from a first, unbounded search
(numerical overflow) together with their exact recheck; they are kept because the review explains them.
