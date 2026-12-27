# Tests

These programs test single steps on small examples. They found no failure. They are evidence for correct bookkeeping, not a proof, and nothing in the paper rests on them. They use whole numbers and fractions unless said otherwise. Python 3 (with `numpy` for `facets/`) and a C++ compiler.

**`plane/`**: the facts (E1), (E2) and Lemmas A, B, C of the section on time and the Cut Lemma.

    cd plane
    python3 test.py 1 60              # number for the random generator, seconds; uses up.py
    python3 reader_B609.py 11 60      # another program, by reader B609

The paper's numbers are the sums over the runs in `test_output.txt` (604 + 581 + 625 + 659 = 2469 configurations) and `reader_B609_output.txt` (entry `R5cfg`: 10877 + 10959 = 21836). How many configurations a run reaches depends on the machine. In all these lines the counts whose names end in `bad` must be 0. The entries with `ctrl` are controls where a needed condition is left out; there failures are expected.

**`orders/`**: does an order of pairs contain the table Z?

    cd orders
    g++ -O2 -o emb emb.cpp
    python3 gen.py  | ./emb           # sizes 4 to 64
    python3 gen2.py | ./emb           # sizes 32 and 64
    g++ -O2 -o reader reader_B635.cpp && ./reader      # sizes 8 to 64, by reader B635

The run of reader B635 with 128 elements used the same program with 128 in its list of sizes.

**`facets/`**: pulling the vertices of real 4-polytopes.

    cd facets
    python3 test_author.py
    python3 test_reader_B641.py

**Rules of the table Z.** The test of the rules (R1) to (R5) on random real configurations (floating point) is part of the program `../ztable/plane.cpp`; `violated 0` is right:

    g++ -O2 -o plane ../ztable/plane.cpp
    for s in $(seq 1 15); do ./plane TEST $s 00 01 10 11 02 03 12 13 20 21 30 31 22 23 32 33; done
