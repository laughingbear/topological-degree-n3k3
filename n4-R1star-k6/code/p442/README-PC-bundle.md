# P442 PC bundle — leftover exhaustive runs (UNREVIEWED code; nothing here has been cold-reviewed)

What it runs (each line is exhaustive over all uniform rank-3 chirotopes on N labels, at the lifting level):

| run | statement if every query is UNSAT | size in this session |
|---|---|---|
| `cmaxsat.py 14 … only=QL` | the heavy-end half of C_max(14): Phi + l_L <= B(13) + 11 | not finished here (stopped twice to free a core) |
| `cmaxsat.py 16 … only=QB` | Phi_OM <= B(15) = 49 on 16 labels (lifting form of R1* at k = 7) | not started here |
| `xcheck442.py N QB 0 …` | the same QB statement in the second encoding, with a glucose4 DRAT proof checked by drat-trim | done here for the sizes listed in the record |

Needs: python3 with `python-sat` (pip install python-sat), the unpacked `p442-package/` (set `P442_PK` to its path), and for DRAT
checks a built `drat-trim` (github.com/marijnheule/drat-trim, commit 2e3b2dc was used here).

Commands (from this folder; one per core; each query prints one line and appends one JSON line):

```
export P442_PK=/path/to/p442-package ; export PYTHONPATH=.
python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a12.jsonl only=QL amin=12 amax=12 > logs/cmaxsat_N14_QL_a12.log 2>&1
python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a13.jsonl only=QL amin=13 amax=13 > logs/cmaxsat_N14_QL_a13.log 2>&1
python3 cmaxsat.py 14 86400 out/cmaxsat_N14_QL_a14p.jsonl only=QL amin=14 amax=21 > logs/cmaxsat_N14_QL_a14p.log 2>&1
python3 cmaxsat.py 16 172800 out/cmaxsat_N16_QB.jsonl only=QB > logs/cmaxsat_N16_QB.log 2>&1
```

Reading the output: `UNSAT` = no chirotope and lifting(s) reach the threshold; `SAT` prints a mask and must then be checked
(`gp_ok` in the JSON, and a real-height decision with P441's `stage_R`) before anything is said about it; `TIMEOUT` = no verdict.
A size is "done" only if every query of it is UNSAT. Kill by pid only.
