> Excerpt from the batch-55 cold review: its Item 1 (V = 21), the Item 1 row of its summary and its errors E1–E3, E5, E6. Items 2–4
> (other work) and their errors are omitted.

# Batch 55 cold review: V = 21

Referee: cold, own code, cloud container (2 cores, nice 19). No downloads; pysat 1.9.dev27 (bundled CaDiCaL 1.5.3).
Working folder /home/claude/batch55/work (scripts kept, see end).

## Summary

| Item | Claim | Verdict |
|---|---|---|
| 1 | max \|deg\| on C(21,4) = 45 (G(21), K = 46, 16 cubes UNSAT + DRAT) | **CONFIRMED** (provenance, CNF, cubes, exhaustiveness, variable meaning, and logs all check out). DRAT checks were run on the project's machines and the proofs were deleted, so the certificates cannot be re-checked by a third party (E3). |

No critical errors. One moderate point: E3, about the standard of evidence for Item 1, not about correctness. The rest are minor.

## Item 1: V = 21

### (a) Provenance
- `in/v21/enc.txt` is **not byte-identical** to the A39 `enc.py`. The diff shows only removed comments and docstrings (module docstring, `lit` docstring, five inline comments). With docstrings stripped, the two ASTs are identical (`astcmp.py` (encoder AST comparison), `gen.sh` (base CNF), `mkcubes.py` (copy of mkcubes.txt), `audit.py` (cube hashes), `cube_shas.txt`, `smallV.py`, `v21_realcheck.py` + `.log` (V = 21 real-chirotope checks). (Scripts for the omitted items are not listed.)
- A39 archive `SHA256SUMS` checks OK. Reading the A39 README: G(V) has the C(V,4) sign variables of (w = −C_0, C_1..C_{V−1}), the 3-term GP relations through w, cell indicators P/N, and the sequential counter for ΣP − ΣN ≥ K. Any real map with deg ≥ K gives a model, so UNSAT at K = D(V)+1 gives deg ≤ D(V), and the mirror map gives the lower side. D(21) = C(10,2) = 45, so K = 46 is correct. `prove.sh` uses n = V−1 = 20, which matches the arguments `20 46 w seqcounter`.

### (b) Base CNF and cubes
- I regenerated the base with the A39 `enc.py` and with the PC copy. Both give sha256 `3912228cc132fa8a42cac4821297d246295a0d93a719f41a08c4f947725b6d8f` and header `p cnf 27584 3764556`, as recorded. Generation takes 13 s.
- I rebuilt all 16 cubes with `mkcubes.txt` (vars 781,859,690,925). All 8 PC cube sha256 values in `pc_cube_audit.json` match my files in full. The body hashes also match. The base body minus its last 4 lines gives sha16 `f551a968babbef9e`, and the full base body without the header gives `e7afab3b684aff0d`, which equals every cube's body minus its 4 unit lines. So every cube = base body + header with +4 clauses + 4 units, as claimed.
- The 8 PC cubes cover exactly the 8 sign vectors with 781 positive (pmmm … pppp).
- **Instabox side** (from `extra/instabox_audit.txt`, which the coordinator pulled; I could not reach the machine myself, which puts it on the same footing as the PC audit): base sha prefix 3912228cc132fa8a, same header, same f551… body hash. The 8 m-cubes have header +4, body hash e7afab3b684aff0d, and the correct units. **All 8 Instabox sha16 values equal the first 16 hex digits of my regenerated m-cubes** (764cd965…, 111d508b…, aa3bcbd9…, 46b91f8d…, ca3de883…, 948c88d2…, 8ac54433…, 5d41b121…). So the 16 cubes together cover all 2^4 sign vectors.
- Variable meaning (lexicographic `combinations(range(21),4)`, 1-based): 781 = (0,7,8,13), 859 = (0,8,9,14), 690 = (0,6,7,12), 925 = (0,9,10,15). The claim is correct, and all four are sign variables (≤ 5985). As noted, any 4 variables give an exhaustive split. The meaning matters only for documentation.

### (c) Logs
- PC: the 8 `*_res.txt` files and `log_morning.txt`/`log_lost.txt` all show rc=20 (UNSAT) and drat='s VERIFIED'. Every `sha=` field equals the first 16 hex digits of the full sha of the cube with the same name. The names and timestamps in the res files match the two lane logs exactly.
- Instabox: the 8 `.res` lines show rc=20 and 's VERIFIED', and their sha prefixes match the audit and my regeneration. The timeline agrees with the prereg record. At 20:17 UTC (line 37) mmpm (18:38), mmpp (19:03) and mmmp (19:18) were done and mmmm was running. mmmm finished at 20:26, consistent with line 46's 9982 s + 7124 s. mppm at 00:37:51 is the "ALL DONE" time in line 77. mppp's solve+check (≈4.2 h) starts right when mmmm ended, which fits the queued slot.
- The proof sizes for all 16 cubes are 670–889 MB. One plausibility observation (**E5**, minor): the last two Instabox checks (mppm 1836 s, mppp 1038 s) are 3–9× faster than the other drat-trim checks for proofs of similar size, possibly because load fell when the other workers finished. The logs give no reason to doubt them, but only the one-line summaries exist.
- Side observation: the extremal map C_k = (−1)^k(1,k,k²,k³) lies in cube **mppm** (781 −, 859 +, 690 +, 925 −). That is the cube with the longest solve (17,296 s), which is plausible: it contains a deg-45 configuration.

### (d) Pipeline sanity
- Small V with the A39 encoder and pysat CaDiCaL: V = 7, 9, 11, 12, 13 are SAT at K = D(V) and UNSAT at K = D(V)+1. The CNF sha prefixes for K = D+1 equal A39's `cnf.SHA256SUMS` (V7, V9, V11, V12, V13).
- **At V = 21 itself** (`v21_realcheck.py`, own Bareiss determinants, chirotope fixed by assumptions):
  - extremal map, J = 45: SAT at K = 45, UNSAT at K = 46;
  - two random integer configurations, J = 3 and J = 2: SAT at J, UNSAT at J + 1.

  So the V = 21 formula accepts real chirotopes and computes the count correctly.
- A39 `witness.py` confirms deg = 45 at V = 21.

### Verdict, Item 1
The CNF, the cube split and its exhaustiveness, the variable identities, and the logs for all 16 cubes are consistent and reproducible. On the evidence given, "max |deg| on C(21,4) = 45" holds. **Difference from A39's standard (E3, moderate):** for V = 17 and 19 the batch-46 referee produced and checked the DRAT proofs itself. Here the proofs (≈12.5 GB) were checked by drat-trim on the project's own machines and then deleted. What remains is one-line summaries, not full drat-trim output (compare `p530/*.check.log`), and the run script `run()` was not supplied. Re-solving (~45 core-hours plus checks) is not feasible here. Recommended wording: "each cube UNSAT with a DRAT proof checked by drat-trim (logs); CNFs rebuildable byte for byte; proofs not retained". Ideally keep the full drat-trim output for any rerun. Within that limit, the result is established to the same standard as A39.

## Errors
- **E1** (minor): enc.txt is described as "the encoder"; it is the A39 enc.py with comments removed. It is functionally identical (identical AST and identical CNF) but not byte-identical.
- **E2** (minor, record): the launch entry says the PC was excluded (disk) and assigns the p-cubes to other machines. A PC/WSL lane then runs pmmm/pmmp/ppmm/ppmp from 16:07:47, and no entry records that reassignment or what became of the other lanes. The final tally (line 77) is consistent with the logs.
- **E3** (moderate, evidence standard): the V = 21 DRAT proofs were deleted after the authors' own checks, and only one-line summaries remain, so no independent re-check is possible (unlike A39 V = 17, 19). The result stands, and the wording should say so.
- **E5** (minor): the last two Instabox drat-trim checks are much faster than the others. Probably load; noted only.
- **E6** (minor, record): line 77 cites "exhaustiveness checked on the Instabox copies" but lists no Instabox shas. They are now supplied (`instabox_audit.txt`) and match.

## Scripts (in /home/claude/batch55/work)
`astcmp.py` (encoder AST comparison), `gen.sh` (base CNF), `mkcubes.py` (copy of mkcubes.txt), `audit.py` (cube hashes), `cube_shas.txt`, `smallV.py`, `v21_realcheck.py` + `.log` (V = 21 real-chirotope checks), `win/solve77.py`, `win/solvekk.py`, `win/check_model.py` (independent GP and window-sum checker), `win/model*.json`, `win/solve77_K32.log`, `p531_check.py`. Large CNFs (base_a39.cnf, base_pc.cnf, cubes/) can be deleted.
