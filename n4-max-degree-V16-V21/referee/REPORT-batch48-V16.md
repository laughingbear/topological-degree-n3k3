> Excerpt from the batch-48 cold review: the parts about V = 16 (its Item 1, error E1, and the V = 16 line of its plain-language
> summary). Item 2 of that review concerns other, unpublished work and is omitted.

# Batch 48 cold review: P506 (max |deg| on C(16,4) = 21)

Referee: Claude (Opus 5.5) subagent, 2026-12-17. Cloud container only (2 cores, shared with the V = 21 job). Inputs
`/home/claude/review48/docs/` read only (all checksums in `docs.SHA256SUMS` OK at the start). All work in
`/home/claude/review48/work/`. No network, email or git.

## Verdict

| item | verdict | errors |
|---|---|---|
| **P506**: max \|deg\| on C(16,4) = D(16) = 21 | **CONFIRMED** | E1 (minor) |

- **E1 (minor, P506).** The run was on Instabox (outside this container). `results.log` is the only record of 14 of
  the 16 certificates. The cube files match byte for byte and my two independent re-solves reproduce the logged proof
  sizes exactly. The README for the V = 16 result should still say where the 16 proofs were checked, and that they were
  not kept.

## Item 1: P506

**C1, the base CNF.** `enc.py` in `docs/P506/` is byte-identical to the published `repo/n4-max-degree-V17-V19/enc.py`
(diff empty). Running `python3 -I enc.py 15 22 w seqcounter V16.cnf` with python-sat 1.9.dev27 gave 7,576 variables
and 732,432 clauses in 2.7 s. sha256 = fa62619283cd5c2b68d1b669eca44ef3e04e566826253736a25fffacc6e36602. This equals
`base.sha` and the sha256 of the unzipped `V16_K22_w_seqcounter.cnf.gz`.

K: D(16) = ⌊13/2⌋(⌊13/2⌋+1)/2 = 6·7/2 = 21 (equivalently C(7,2), m = ⌊15/2⌋ = 7), so K = 22 and n = V − 1 = 15. This is
what prove.sh would compute.

Soundness: the argument of Addendum 39 §2 does not depend on V. It uses the one-vertex count at vertex 0, the cells
1 ≤ i, i+2 ≤ j ≤ n−1 (that is, the facets of C(16,4) avoiding 0), the three-term relations through w, and
Σ P − Σ N ≥ K. A real map with deg ≥ 22 gives a model. The mirror map handles deg ≤ −22. The encoder was reviewed in
batch 46. Nothing else changes at V = 16.

**C2, the cube split.** I rebuilt the cubes with `mkcubes.py V16.cnf 295,340,240,376`. Each of the 16 files has the
header `p cnf 7576 732436`, its body starts with the base body byte for byte, and it ends in exactly 4 unit clauses
equal to the signs given by its name. All 16 sign vectors in {±}⁴ are present, so the split is exhaustive. All 16
16-hex sha prefixes in `results.log` match my rebuilt files.

**C3, the results.** `results.log` has 16 lines, each with rc = 20 and `s VERIFIED`, followed by ALL DONE. My
re-solves used two cubes drawn with `secrets.SystemRandom` (`work/c1/pick.txt`): cube_mpmp and cube_pmmm. Each ran
with CaDiCaL 2.1.3 under nice 19, writing a DRAT proof that drat-trim 2e3b2dc then checked
(`work/c1/solve1.sh`, `solve.log`):

| cube | cadical | solve | proof | drat-trim | check |
|---|---|---|---|---|---|
| cube_mpmp | s UNSATISFIABLE (rc 20) | 547 s | 147,890,124 B | **s VERIFIED** | 359 s |
| cube_pmmm | s UNSATISFIABLE (rc 20) | 639 s | 166,173,459 B | **s VERIFIED** | 503 s |

Both proof sizes equal the logged sizes exactly (147,890,124 B and 166,173,459 B), which is strong evidence that the
Instabox runs were the same deterministic CaDiCaL runs.

**C4, the lower bound and the "exact for V ≤ 17 and 19" statement.** `witness.py 17` gives deg = 21 = D(16) at V = 16
(exact integers), and 15, 21, 28 at V = 14, 15, 17. The exact maxima are known as follows:
- V ≤ 13: earlier addenda;
- V = 14, 15: Theorem M14, n4-sparse-and-V14;
- V = 16: this item;
- V = 17, 19: Addendum 39, whose V = 17 certificate also covers V = 16 + Lemma A: 21 + 7 = 28;
- V = 18: open.

So "exact maximum known for every V ≤ 17 and V = 19" is correct once P506 is accepted. The Addendum 39 README must be
updated: §1 and §4 remark 2 still say V = 16 is open, and sparse-and-V14 §7 lists 21 at V = 16 as "computed but not
reviewed".

## What I ran (Item 1)
- Encoder and cube rebuild: about 10 s.
- Two cube re-solves under nice 19, one at a time, each solve and check capped at 1200 s:
  cube_mpmp 547 s solve + 359 s check; cube_pmmm 639 s solve + 503 s check.

## Plain-language summary (V = 16)
The proof that no map on the 16-vertex cyclic polytope has degree above 21 holds up. I rebuilt the formula and all 16
pieces it was split into, byte for byte. The pieces cover every case. I re-solved two randomly chosen pieces from scratch
and had a separate checker verify the proofs; both produced proofs of exactly the logged sizes. Degree 21 is actually
reached, so 21 is the exact maximum. Exact values are now known for every V ≤ 17 and for V = 19.
