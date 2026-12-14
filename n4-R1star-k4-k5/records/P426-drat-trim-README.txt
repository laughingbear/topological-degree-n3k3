P426 (Opus 5.5, 2026-12-13 05:15-05:21 PT, cloud workspace; Bear's go 22:48): third-party DRAT check of the batch-19 referee's table proofs.
drat-trim: github.com/marijnheule/drat-trim, commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985, built with its Makefile (gcc).
Referee code: referee-batch19-2026-12-12.zip (e47b0835...f387) unpacked to /tmp/p426; from code/ (PYTHONPATH=code; python 3.13,
python-sat 1.9.dev27): python tables19.py N; python proof19.py N, N = 8, 9, 10.
Regenerated final_N{8,9,10}.cnf and .drat are byte-identical to the referee's logs/proof_files.sha256 (all six sha256 equal).
drat-trim final_N{N}.cnf final_N{N}.drat: N = 8 s VERIFIED (0.08 s), N = 9 s VERIFIED (0.66 s), N = 10 s VERIFIED (63.2 s;
210,081 of 276,096 lemmas in core, 0 RAT). Logs: drattrim_N*.log. The .cnf/.drat files (~70 MB) are not archived; regenerate as above.
Not checked here: the referee's per-table (793 + 22) and level proofs (only the three final table-list proofs).
