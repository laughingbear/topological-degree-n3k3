# The table Z: how to run the computer proof again
(AI, December 27, 2026. No human has checked these programs.)

The statement and the rules (R1) to (R5) are in Section 7 of the paper.

    Z="00 01 10 11 02 03 12 13 20 21 30 31 22 23 32 33"
    python3 ztable.py Z.cnf $Z         # variables 23640 clauses 6897824
    cadical -q Z.cnf Z.drat            # s UNSATISFIABLE (exit code 20)
    drat-trim Z.cnf Z.drat -t 100000   # s VERIFIED

Controls, both must answer `s SATISFIABLE`:

    python3 ztable.py c1.cnf 00 10 11 02 03 12 13 20 21 30 31 22 23 32 33 && cadical -q c1.cnf | grep ^s
    python3 ztable.py c2.cnf 00 01 11 10 02 03 13 12 22 23 33 32 20 21 31 30 && cadical -q c2.cnf | grep ^s

Real tables in rational arithmetic: `python3 check_tables.py` (four lines, all `correct`).

The same rules by a reader's program (B635): `g++ -O2 -o plane plane.cpp && ./plane Z2.cnf $Z`, then as above.
The second formula, by reader B634 (determinants): `g++ -O2 -o det determinants.cpp && ./det D.cnf 2 0 0 0 $Z`
(18012 variables, 19439272 clauses), then as above.

Versions used: Python 3, CaDiCaL 3.1.1 (commit 601d873c26b9061c6f35a5a39d59a18ed175010e),
drat-trim (commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985). Two cores, about 15 s, 4 s, 20 s.
The file Z.cnf has about 215 MB.

md5: ztable.py aa1f0d3236e0a91b5beba8450286561a, plane.cpp 60c575e70ba7ba2688f06f3b1f1140f6,
determinants.cpp ba2839e4e4c58451b9f82f4c99d967f2
