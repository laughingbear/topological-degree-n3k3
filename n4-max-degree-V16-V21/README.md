# n = 4: the maximal topological degree on C(16,4) is 21 and on C(21,4) is 45 (2026-12-18)

> **Status:** cold-reviewed. V = 16 was reviewed in batch 48 (CONFIRMED; two cubes re-solved and re-checked by the referee),
> V = 21 in batch 55 (CONFIRMED; formula and all 16 cubes rebuilt byte for byte, exhaustiveness and logs checked; no cube
> re-solved). The referees' reports (the parts about these two values) are in [referee/](referee/). Write-up reviewed in batch 57
> (one further V = 16 cube, `mpmm`, re-solved and re-checked).

Fortieth addendum. For every vertex map on the boundary of the cyclic polytope C(V,4) (all 4 × 4 minors nonzero, as throughout)
the topological degree satisfies |deg| ≤ D(V) at V = 16 and V = 21, and the bound is attained. With the earlier addenda this
gives the exact maximum for every V ≤ 17 and for V = 19, 21. The method is the one SAT question of the thirty-ninth addendum
([n4-max-degree-V17-V19/](../n4-max-degree-V17-V19/README.md)), with the same encoder, split into 16 cubes on four sign
variables. Every cube was solved with a DRAT proof that drat-trim checked; the proofs themselves were not kept (§3). No novelty
is claimed beyond the two values. Found with Claude.

## 1. Statement

D(V) = C(m, 2) with m = ⌊(V−1)/2⌋, as in the twentieth addendum ([n4-same-sign/](../n4-same-sign/README.md)). D(16) = 21,
D(21) = 45.

**Theorem 40.1.** For V = 16 and V = 21, the largest |deg| of a vertex map on C(V,4) (all 4 × 4 minors nonzero) is exactly D(V).

**Lower bound.** The map C_k = (−1)^k(1, k, k², k³) has deg = D(V): `python3 witness.py 21` in the thirty-ninth addendum's folder
prints deg = 21 at V = 16 and deg = 45 at V = 21 (exact integers).

**Upper bound.** The formula G(V) of the thirty-ninth addendum (§2 there: the one-vertex count at vertex 0, only the three-term
Grassmann–Plücker relations through that vertex, and a cardinality constraint Σ P − Σ N ≥ D(V) + 1) is unsatisfiable for
V = 16 and V = 21. Any real map with deg ≥ D(V) + 1 would give a model; the mirror map gives deg ≥ −D(V). The encoder is the
thirty-ninth addendum's `enc.py`, unchanged (`enc.py 15 22 w seqcounter` and `enc.py 20 46 w seqcounter`). ∎

**Exact maxima known now.** V ≤ 13: earlier addenda; V = 14, 15: [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md); V = 16, 21:
this addendum; V = 17, 19: the thirty-ninth addendum. V = 18, 20 and V ≥ 22 are open.

## 2. The split into cubes

G(16) and G(21) are each split into 16 cubes: the base formula plus four unit clauses fixing the signs of four sign variables,
one cube for each of the 2⁴ sign vectors (`mkcubes.py`). Since every sign vector appears, the cubes are UNSAT together exactly
when the base formula is. The four variables (lexicographic order of 4-subsets of {0, …, V − 1}, 1-based) are

| V | base formula: variables / clauses | sha256 (prefix) | cube variables | which minors |
|---|---|---|---|---|
| 16 | 7,576 / 732,432 | fa626192… | 295, 340, 240, 376 | χ(0,5,6,11), χ(0,6,7,12), χ(0,4,5,10), χ(0,7,8,13) |
| 21 | 27,584 / 3,764,556 | 3912228c… | 781, 859, 690, 925 | χ(0,7,8,13), χ(0,8,9,14), χ(0,6,7,12), χ(0,9,10,15) |

Any four variables would give an exhaustive split; these were chosen as middle minors through vertex 0 (label 0 is w = −C_0, as in the thirty-ninth
addendum §2). `build.sh 16` or
`build.sh 21` rebuilds the base formula and the 16 cubes and prints their sha256 (compare with `cnf.SHA256SUMS`; with
python-sat 1.9.dev27 all 34 match). It writes into the current directory (about 2 GB at V = 21); `sha256sum -c
--ignore-missing PATH/cnf.SHA256SUMS` there checks the files built. The cube names give the signs: `cube_pmpm` has the first variable positive, the second
negative, and so on.

## 3. The certificates

CaDiCaL 2.1.3 (f13d744), each cube with a DRAT proof, checked by drat-trim (2e3b2dc) (the version is not recorded in the logs; at V = 16 the referee's re-solves with this version
reproduced the logged proof sizes exactly); after a successful check the proof was
deleted to save disk. The logs record, for each cube, the first 16 hex digits of its sha256, the solver's exit code (20 =
UNSAT), times, the proof size and drat-trim's verdict. All 32 cubes: rc = 20 and `s VERIFIED`.

| V | where | solve per cube | proof per cube | drat-trim per cube | logs |
|---|---|---|---|---|---|
| 16 | Instabox, 4 workers (`drive16.sh`), about 65 min wall | 453–757 s | 139–202 MB | 236–405 s | `logs/V16_results.log` |
| 21 | 8 cubes on the Instabox, 8 on a PC (WSL), about 9 h wall | 4,997–17,296 s | 670–889 MB | 1,038–9,434 s | `logs/V21_instabox_res.log`, `logs/V21_pc_lanes.log` |

On the PC the cubes ppmm, pmmm, ppmp, pmmp ran in one lane (from 16:07 UTC) and pmpm, pmpp, pppm, pppp in a second (from
20:18 UTC, "lost lane" in the log); the p-cubes had first been assigned to other machines, and the PC took them over (batch 55,
E2). Each cube has exactly one completed log line.

**Standard of evidence (please read).** In the thirty-ninth addendum the referee produced and checked the DRAT proofs itself.
Here the proofs (about 2.6 GB at V = 16 and 12.5 GB at V = 21) were checked by drat-trim on the project's own machines and then
deleted; only the one-line summaries above remain. What a third party can check:
- the base formulas and all 32 cubes rebuild byte for byte (`build.sh`, `cnf.SHA256SUMS`), and their sha256 prefixes equal those
  in the logs;
- any cube can be re-solved and re-checked (`CADICAL -q cube.cnf p.drat; DRAT-TRIM cube.cnf p.drat`). At V = 16 a cube takes about
  10 minutes plus 5 to check; at V = 21 about 1.5–5 hours plus 0.5–2.5 hours on the machines used (about 45 core-hours of solving for all 16).

The V = 16 referee did exactly this for two randomly drawn cubes (`mpmp`, `pmmm`): both UNSAT and `s VERIFIED`, with proofs of
exactly the logged sizes (147,890,124 and 166,173,459 bytes). The V = 21 referee could not re-solve in its time limit
(≈ 45 core-hours plus checks); it rebuilt all 16 cubes, checked the split, the variable meanings and every log line, and checked
the formula itself on real configurations at V = 21 (the extremal map: SAT at K = 45, UNSAT at K = 46). The V = 21 driver script
is not shipped; it used the same per-cube procedure as `drive16.sh` (solve with DRAT, drat-trim, one log line, delete the proof).

## 4. Remarks

1. **Nothing new in the method.** One-vertex count, three-term relations through one vertex, cardinality constraint: all from the
   thirty-ninth addendum, which gives the soundness argument; the split into cubes only makes the runs parallel.
2. **Even V.** The thirty-ninth addendum (§4, remark 2) reported no answer for G(16) within 1,150 s; split into 16 cubes it took
   about 65 minutes on 4 workers. V = 16 is the first even value above 14 to be settled; as remarked there, the even values are
   where the content is.
3. **Odd V and Lemma A.** V = 21 is odd. By Lemma A of the fifth addendum ([n4-two-removal/](../n4-two-removal/README.md)) the
   maximum at V = 2m + 1 is at most the maximum at V = 2m plus m − 1, so V = 21 would also follow from V = 20 (open). It was
   computed directly instead.
4. **Where the extremal map sits.** The map C_k = (−1)^k(1, k, k², k³) lies in cube `mppm` at both V = 16 and V = 21 (V = 21:
   the batch-55 referee's observation; V = 16: checked in the write-up review). At V = 21 that cube had the longest solve, at
   V = 16 the shortest, so the solve times say nothing about it.
5. **Not claimed.** Nothing at V = 18, 20 or V ≥ 22; nothing beyond cyclic polytopes. The general conjecture (|deg| ≤ D(V) for all
   V, the constant 1/8) is open; the best bound proved for every V is U38(V) ≤ (3/20)V² + V/20 + 17/5
   ([n4-heptagon-rate/](../n4-heptagon-rate/README.md)). *(Update 2026-12-19: now min(U38(V), ⌊9V²/64⌋); the second is smaller at
   V = 19 and from V = 22 on (checked to 3000); [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md).)*

## 5. Files

- `README.md`; `build.sh` (rebuild base formulas and cubes, print sha256); `mkcubes.py` (the cube split); `drive16.sh` (the V = 16
  driver as run); `cnf.SHA256SUMS` (full sha256 of the two base formulas and all 32 cubes);
- `logs/V16_results.log` (16 cube lines + ALL DONE); `logs/V21_instabox_res.log` (8 cubes); `logs/V21_pc_lanes.log` (8 cubes, two
  lanes); `logs/V21_pc_cube_audit.json`, `logs/V21_instabox_cube_audit.txt` (header, body hash and unit clauses of each cube, as
  audited on each machine);
- `referee/REPORT-batch48-V16.md`, `referee/REPORT-batch55-V21.md` (excerpts: the parts of each cold review about these values);
  `referee/REPORT-batch57-writeup.md` (the write-up review);
- `SHA256SUMS`.

## 6. Review

The V = 16 run was cold-reviewed in batch 48: the referee rebuilt the formula from the published encoder (byte-identical), rebuilt
the 16 cubes (all sha prefixes match), checked that the split is exhaustive, and re-solved two random cubes with DRAT proofs
checked by drat-trim. Its one finding (E1): say where the proofs were checked and that they were not kept (§3). The V = 21 run was
cold-reviewed in batch 55: formula and cubes rebuilt byte for byte from the published encoder, all 16 sign vectors present, the
four variables identified, every log line checked against the rebuilt files, and the formula tested on real configurations at
V = 21. Its moderate finding (E3) is the evidence standard of §3, stated here as it recommended. Of its minor findings, one (E5) concerns
the evidence: the last two Instabox drat-trim checks (mppm 1,836 s, mppp 1,038 s) were 3–9 times faster than the others, probably
because the machine's load fell; the logs give no other reason for doubt. Another (E1): the PC lane used a copy of `enc.py` with the
comments removed, which gives the same formula byte for byte. The rest were about the project's records. The write-up review
(batch 57) re-checked every number, rebuilt all 34 files, and re-solved one more V = 16 cube (`mpmm`, CaDiCaL 3.1.1): UNSAT,
`s VERIFIED`.

## 7. References inside this repository
Formula, encoder, soundness: [n4-max-degree-V17-V19/](../n4-max-degree-V17-V19/README.md) (thirty-ninth addendum). One-vertex count,
D(V): [n4-same-sign/](../n4-same-sign/README.md). V ≤ 15: [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md). Lemma A:
[n4-two-removal/](../n4-two-removal/README.md).
