# P462 logs (UNREVIEWED; Remark 36.4)

A snapshot taken at 2026-12-15 15:28 UTC of the DRAT run over the N = 16 QB0 cubes, made with `../code/p462.sh` and
`../code/p462b.sh`. CaDiCaL 2.1.3 (tag rel-2.1.3, commit f13d74439a5b5c963ac5b02d05ce93a8098018b8) wrote each proof; drat-trim checked
it. The proofs were then deleted.

For each cube m, `cube<m>.log` holds:
- the cube CNF's sha256 prefix;
- the solver's time and exit code (20 = UNSAT);
- the size of the proof.

`cube<m>.dt` is drat-trim's raw output. Its verdict line `s VERIFIED` is preceded by a carriage return, so read it with
`tr '\r' '\n' < cube<m>.dt | grep '^s '`. The pipeline's own `VERIFIED` marker in `p462.sh` missed it for that reason; `p462b.sh` fixes
this.

Included: the 12 cubes verified by the snapshot time (0, 2, 4, 8, 10, 32, 51, 55, 56, 59, 62, 63). None failed. The run over the other
cubes was still in progress.
