# referee/ — scripts and outputs of the referee

Written from the definitions in CLAIMS.md / README.md. Nothing imports `ours/`. Python 3.13, numpy 2.5; exact parts
use only the standard library. Run from this directory; `DATA` = path to `data/cyclic_systems.json`, `OURS` = path to `ours/`.

| file | what | output |
|---|---|---|
| `lib.py` | exact determinant, hull facets from the definition, Gale sets, README orientation rule (all adjacencies checked), n_0(u), exact triangle/arc intersection sign of section 2 evaluated literally, fan and cone chains, formal boundary check | — |
| `gauss.py` | floating point only: stereographic projection with an oriented frame, closed-form Gauss integral for polygons, certificate | — |
| `checks.py` | one full check of Theorem L for one vertex map | — |
| `00_conventions.py` | fixes every sign convention (exact chart orientation, R^3 link with known sign, Hopf link on S^3) | `out/00_conventions.txt` |
| `01_gale_hull.py` | rule 2: exact hulls of moment-curve points V = 5..16; Lemma B combinatorics; adjacency census | `out/01_gale_hull.txt` |
| `02_theorem_random.py 6` | rule 3 on 180 maps, V = 5..14 (random, torus-type, and maps composed with det < 0 matrices) | `out/02_theorem_random.txt`, `.json` (includes the maps) |
| `03_published.py DATA` | rule 3 on the published systems, cyclic order recovered from conv(A) | `out/03_published.txt` |
| `04_compare_ours.py OURS DATA` | your `lk_numeric` (source extracted unchanged) for seeds 0..11, and your cyclic-order heuristic | `out/04_compare_ours.txt` |
| (your `lkexact.py`, unchanged) | needs `pip install python-sat` because `oracle.py` imports it | `out/05_ours_lkexact_asis.txt` |
| `06_extras.py` | uncertified Gauss run redone; facet-minors-only hypothesis; V = 5; bound check | `out/06_extras.txt` |
| `07_side_claims.py DATA` | cyclic orders of C(6,4); torus-curve form of the published systems | `out/07_side_claims.txt` |

Columns of `out/02_theorem_random.txt`: family, V, deg (n_0, exact, same at 4 generic u and their negatives), exact lk
with fan from C_0, fan from C_{V/2}, cone from a random apex, lk(−Γ, Γ) with a fan spanning −Γ, the note's cone from −u
evaluated literally, (#intersection points of that cone)/(2·#covering facets), Gauss values for two poles, pieces per
arc, certificate, violations of Lemma A, of Lemma B, self-crossings of Γ, observed relation.
Seeds are fixed; reruns reproduce the files.
