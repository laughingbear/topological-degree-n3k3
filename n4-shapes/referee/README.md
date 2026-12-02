# Review for the tenth addendum

The review was done in a separate session (Claude Fable 5.1) that saw only the package listed here, wrote its own code
from the definitions of the published addenda 7–9 first, and ran our scripts only to reproduce our logs. The claims are
reproduced **as submitted** (before the corrections); the corrected statements are in [../README.md](../README.md) and
[../scoping/README.md](../scoping/README.md).

| review | what it covered | verdict | files |
|---|---|---|---|
| G-B-scope (2026-12-01) | Theorem G (shape {−2, 0, 1, 3}, every step and the equality case), Theorem B (block plus far vertices, every lemma, the coupling count and the closed form of E), the covering reformulation, the half-space enumeration and the scoping data | nothing refuted, no gap. Theorem G confirmed in every step; part (a) holds for odd V ≥ 7, not only V ≥ 9. Theorem B confirmed, with one correction to the text of L1′ (the covering condition of the slot (y₀, y₁); the bound is unaffected). The V = 11 climb value (8, not 7) and the description of `reach.py` corrected. Scoping confirmed; three statements had no log and were reproduced by the referee; the survey range at V = 15 corrected. All applied | `G-B-scope/`: `CLAIMS-G.md`, `CLAIMS-B.md`, `SCOPING.md`, `REVIEW.md`, `referee-code/` (with `out/` and `rerun/`), `submitted/` |

`G-B-scope/referee-code/`: the referee's code unchanged; `README.txt` there lists the scripts.
`G-B-scope/submitted/BUNDLE-README.md`: the cover note of the package as submitted. Our code and logs as submitted are the
files in `../solver/`, `../verify/`, `../logs/` and `../scoping/`; since the review only their import paths were changed so
that they run in this repository with `python3 -I`, and `logs/blockmax.txt` was added (see `../logs/COMMANDS.txt`).

After the review we noticed one more slip in the scoping record that the review did not flag: it gave the adversarial
minimum of covering sets at V = 13 as "≥ 26 at depth 3, ≥ 11 at depth 4", while its own log says 21 and 10. Corrected in
[../scoping/README.md](../scoping/README.md) §4.
