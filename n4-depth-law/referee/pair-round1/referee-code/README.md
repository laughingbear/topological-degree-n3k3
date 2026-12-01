# Referee code and outputs (review-pair-2026-11-30)

Everything here was written from the definitions in CLAIMS.md, independently of the authors' scripts.
Set `REVIEW_PKG` to the unpacked author package (needed only by scripts that read `data/`), then run from this folder.
Python 3 with numpy and scipy.

| file | what it does | output in `out/` |
|---|---|---|
| `core.py` | Gale-evenness facets, propagated orientation, link degrees (float and exact integer), wedge counts ω_v | |
| `t0_setting.py` | facet count, orientation vs the stated ordering, independence of u, Lemma W, A1 | `t0_setting.txt` |
| `t_c1c2.py` | C1 on all pairs, C2 patterns, Edge Lemma, on random / climbed maps and the authors' data | `t_c1c2.txt` |
| `t_c5.py` | Proposition A in exact arithmetic (both sign conventions), fact (F) | `t_c5.txt` |
| `t_sign_example.py` | the two explicit integer examples for the sign correction | `t_sign_example.txt` |
| `t_lemmaA.py` | Lemma A sampling (3-D formulation, four distributions, control), eight-point check of 4.2 | `t_lemmaA.txt` |
| `search.py V d seconds seed [hs]` | annealing search for S = 2b at the pair (0,d); `hs` = half-space pair (points in R^3); hits verified exactly | `search_V*_d*_{gen,hs}_s*.json`, `search_all.log` |
| `seeded.py V d seconds seed` | same, started from (b,b,0) maps at even distance ("moving the pair") | `seeded_*.json` |
| `hs_walk.py V d seconds seed [target]` | walk inside {S = 2b} towards a half-space pair; with target = 2b-1 a positive control | `hswalk_*.json` |
| `t_hits.py` | structure of the control hits (exactness, sign of deg, patterns, gap vertices, w_M) | `t_hits.txt` |
| `t_patterns.py` | helper: slot patterns from the definition, half-space LP | |
| `t_adjacent.py` | intermediate steps of the referee's adjacent-pair argument (REPORT section 6.1) | `t_adjacent.txt` |
| `summarize.py` | tables of all searches | `summary.txt` |
| `jobs.txt`, `jobs2.txt` | the job lists that were run (`xargs -P 2 -L 1 python3 search.py` for the first, `python3` for the second); the adjacent-pair runs (`search.py V 1 … 3`) were added afterwards | `batch2.log` |

`out/authors_rerun/` holds the logs from rerunning the authors' scripts: seven deterministic logs (byte-identical to the supplied ones)
and `budgeted_short_runs.txt` for the time-limited scripts (job list in `budgeted_jobs.txt`).
Searches are time-budgeted, so restart counts depend on the machine; seeds are fixed.
`out/hswalk_V8_d4_s1.json` is from a first run made before the control option was added (same walk, target 2b).
