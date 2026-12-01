# Referee code, round 2 (2026-11-30)

Everything here was written from the definitions in CLAIMS.md, not from the authors' code.

| file | what it does |
|---|---|
| `lib.py` | facets, deg, w_T (float and exact Fractions), wedge counts in R^3, lift, hit reader |
| `search.c` | search kernel: modes A (general maps, maximise sg*S), B (R^4 with a free functional: S and half-space margin), P (points in R^3) |
| `search2.c` | adds one-sided modes O, X (R^3), G, H (R^4) and the first, UNBOUNDED heavy-tailed mode Q (produced overflow artefacts) |
| `search4.c` | mode Q corrected (points confined to radius 1e3; each hit confirmed with 3 fresh test vectors) |
| `search5.c` | adds mode C (control: S exactly 2b-1 with positive half-space margin) |
| `runq1.sh`, `runq2.sh`, `runq3.sh` | the search queues (D1 attack and controls; D2 attack and controls; corrected R^3 attack) |
| `verify_hits.py` | exact rational re-verification of stored hits |
| `test_inputs_section1.py` | assumed inputs, Proposition A slot by slot, D1 section 1, fan sums used by D2 |
| `test_D1_steps.py` | (S1)-(S5), section 3, the short proof (invariant), chain lemma as exact identity and as LP |
| `test_D2.py` | every intermediate statement of D2 |
| `out/` | all logs and (trimmed) hit files; `out/artefacts/` = the overflow artefacts and their exact recheck; `out/authors_rerun/` = outputs of the authors' scripts |

Build: `gcc -O2 -o search search.c -lm` (same for the others). Usage: `./search V d mode sg cap seconds seed outfile [steps]`.
Hit files were trimmed to 150 hits per key after the tests ran, so rerunning the tests on the trimmed files gives smaller counts for the one-sided families than those in the logs.
Empty hit files (`hits_B_d2.txt`, `hits_Q_d2.txt`, `hits_P_d2.txt`, `hits_A_d1.txt`, `hits_G_d1_odd.txt`) are the attacks: no hit.
