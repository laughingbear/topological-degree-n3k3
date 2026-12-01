# Reviews for the eighth addendum

Each review was done in a separate session that saw only the package it was given, wrote its own code from the
definitions first, and ran the authors' scripts only at the end. The claims are reproduced **as submitted** (before the
corrections the reviews asked for); the corrected statements are in [../README.md](../README.md) and
[../t1-proof.md](../t1-proof.md).

| review | what it covered | verdict | files |
|---|---|---|---|
| h3-radon (2026-11-30) | Proposition T1 (Part T); the Radon relaxation `rad.py`, its controls and the depth law by computer at V = 12, 13, 14, 16 (Part R) | T1 confirmed, no gap; encoder confirmed sound; every computer result reproduced with a second encoder, a second solver and machine-checked proofs, and (14, 5) completed (79 classes); the locality table of our record was false beyond V = 10, "(R) alone" was a misnomer, and our reading of the pattern arguments (R6) was corrected — all corrections applied; supplied the configurations at the bound (`../data/extremal.json`) | `h3-radon/`: `CLAIMS.md`, `REVIEW.md`, `referee-code/` (with `out/`) |
| sparse (2026-12-01) | Lemma F, Lemma X, Theorem P, the Corollary, the survey of section 5 | Lemma F, Lemma X, Theorem P confirmed (3.56 M and 10.9 M exact tests, no failure); the depth law as restated in our claims had lost its range h ≤ b and is false without it (certificates); one sentence about even V at h = V/2 false; small log and wording issues — all corrections applied | `sparse/`: `CLAIMS.md`, `REVIEW.md`, `referee-code/` (with `out/`), `rerun_logs/`, `submitted-code/` |

Notes on running the referees' code.
- `h3-radon/referee-code/`: the referee's code unchanged. The shell scripts (`run*.sh`) `cd` into the referee's working
  folder (`/home/claude/ref`) and the authors' package path; edit those two paths. Python scripts that need the authors'
  encoder take its folder as an argument or at the top of the script; the published encoder is `../../solver/rad.py`.
  `rupcheck.cpp` is the RUP proof checker used for every "proof VERIFIED" line (`g++ -O2 -o rupcheck rupcheck.cpp`). The
  proof files themselves (several MB each) were deleted after checking; `PROOF=1 python3 my_results.py H V h` regenerates
  and rechecks them.
- `sparse/referee-code/`: the referee's code unchanged; `README-referee.txt` lists the scripts and their arguments.
  `cert_H.py` and `cert_sparse.py` take the folder of the submitted code as argument (`../submitted-code/`; they call its
  `real.degs` only as a second opinion on a degree); their outputs are `out/cert_H.txt` and `out/cert_sparse.txt`.
- `sparse/submitted-code/`: the scripts behind the logs of the submitted claims that are not in `../solver/`
  (`real.py`, `real2.py`, `real3.py`: random-map tests; `chk_survey.py`: reads the survey logs from `logs/`).
