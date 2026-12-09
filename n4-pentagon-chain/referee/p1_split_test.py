# p1_split_test.py -- P1: w_A = w_P + w_Q row by row for octagons, w_A = w_P + w_triangle for hexagons.
# Own sink routine (common.py) applied directly to the definition; the pentagon Q = (A_0, A_4, A_5, A_6, A_7) is RELABELLED
# as its own base (Q_0..Q_4) and the pentagon routine is run on it with no knowledge of A.
import numpy as np, sys, time
from common import gain, row_gains, rand_vectors, in_general_position
rng = np.random.default_rng(20261209)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
t0 = time.time(); kinds = ['gauss', 'clustered', 'flat', 'sphere']
bad = 0; done = 0; hist = {}; skipped = 0; hexbad = 0; hexdone = 0
while done < N:
    kind = kinds[done % 4]
    A = rand_vectors(rng, 8, kind); J = rand_vectors(rng, 1, kind)[0]; K = rand_vectors(rng, 1, kind)[0]
    V = np.vstack([A, J, K])
    if not in_general_position(V, 1e-12): skipped += 1; continue
    rA = row_gains(A, J, K)                      # rows 1..6 of the octagon
    P = A[[0, 1, 2, 3, 4]]; Q = A[[0, 4, 5, 6, 7]]  # relabelled pentagons, Q_0 = A_0, Q_1 = A_4, ...
    rP = row_gains(P, J, K); rQ = row_gains(Q, J, K)
    if rA != rP + rQ: bad += 1; print('MISMATCH octagon', kind, rA, rP, rQ)
    hist[sum(rA)] = hist.get(sum(rA), 0) + 1
    # hexagon = first 6 vertices: rows 1..4; pentagon (A_0..A_4) rows 1..3 + triangle (A_0, A_4, A_5) row 1
    H = A[:6]; rH = row_gains(H, J, K); T = A[[0, 4, 5]]; rT = row_gains(T, J, K)
    if rH != rP + rT: hexbad += 1; print('MISMATCH hexagon', kind, rH, rP, rT)
    done += 1; hexdone += 1
print(f'octagon splitting: {done} columns, {bad} mismatches; hexagon splitting: {hexdone} columns, {hexbad} mismatches; '
      f'skipped (not GP at 1e-12): {skipped}; octagon column-gain histogram {dict(sorted(hist.items()))}  [{time.time()-t0:.0f}s]')
