# Referee programs and logs (cold review of review-2026-11-28-night.zip)

All programs are the referee's own (written from CLAIMS.md and the published README, not from the authors' code).
Python 3 with `python-sat`, `numpy`, `scipy`, `sympy`, `mpmath`; `drat-trim` (github.com/marijnheule/drat-trim) for the proof checks.
The scripts find their own folder; `drat_one.sh` takes the checker from `$DRAT_TRIM` (default `drat-trim` on PATH) and needs a `drat/` subfolder. `data/` = the `data/` folder of the reviewed bundle.

| result | one-line command | log |
|---|---|---|
| Section A, all nine maps, exact integers (minors, degree at 10 u, costs, cuts) | `python3 -I exactA.py data/maps.json` | `logA.txt` |
| encoder controls: GP clauses on real chirotopes; read-back of degree / every pair cost / cuts on the 9 maps and 18 random maps | `python3 -I ctl_basic.py data/maps.json` | `log_ctl_basic.txt` |
| one SAT query (B2: `cut V CAP D`; E1: `cheap V D K`; D2: `sum V D S`; no cut condition: `cut V none D`) | `python3 -I q.py cut 12 8 8` etc. | `runs/batch1.log`, `runs/batch2.log` |
| the whole first batch (controls + B2 + D2 + E1) | `cat jobs1.txt \| xargs -P 2 -I{} sh -c "python3 -I q.py {}"` | `runs/batch1.log` |
| UNSAT with a checked DRUP proof | `./drat_one.sh cut 12 8 8` | `runs/drat.log` |
| C1 (certified cut numbers, all cells) and C3 (random + structured) | `python3 -I c1c3.py data/maps.json` | `log_c1c3.txt` |
| C2: Alexander-polynomial values of the polygon vs torus knot | `python3 knot.py` | `log_knot.txt` |
| E3: the V = 13 candidate is not realisable (LP + exact certificate) | `python3 -I bfp.py data/model_cheap_V13_d12_k4.json` | `log_bfp.txt` |
| E3: standalone exact check of that certificate | `python3 -I verify_farkas.py data/model_cheap_V13_d12_k4.json model_cheap_V13_d12_k4.json.farkas.json` | `log_bfp.txt` |
| local searches (floating point) | `python3 -I climb.py cheap 14 data/maps.json S2_V14_deg15_sum86 2 420` etc. (`jobs_climb.sh`, `jobs_census.sh`) | `runs/climb_*.log`, `runs/census_*.log` |
| exact re-check of anything a search wrote | `python3 -I finalize.py runs/climb_*.json` | `log_finalize.txt` |

Notes on the logs
- `runs/batch1.log`: five early lines "TIMEOUT/ERR: cheap V d V" with tracebacks are a driver bug for k = V (no constraint to build); fixed, and the five queries are re-run at the end of the log.
- `runs/batch2.log`, `runs/batch1.log`: lines starting with STOPPED are queries given up undecided.
- `new_maps.json`: the referee's new integer maps (T* = points of (cos t, sin t, cos 3t, sin 3t) in order, first coordinate negated; Q* = (cos t, sin t, cos 2t, sin 2t); R15 = realised SAT model); exact evaluation in `log_new_maps.txt`, `log_fourcuts.txt`.
- `runs/model_cut_15_6_6.json`: SAT model (V = 15, at most 6 cuts, degree ≥ 6); `runs/real_model_cut_15_6_6.json`: its realisation.
- `famcmp.py` and `finalize.py` expect to be run from this folder; `famcmp.py` reads the bundle's `data/maps.json` from the path written in it.
