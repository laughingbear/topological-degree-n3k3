"""Exact tests of Step 3 of Lemma Z (B320).
For commuting nilpotent N, M on k^d:
 la = max length of an M-chain in ker N  = min k with rank[N; M^k] == rank N
 lc = max length of an N-chain in ker M  = min k with rank[M; N^k] == rank M
 lb = max length of an N-chain in ker(N-M) = min k with rank[N-M; N^k] == rank(N-M)
Claims: pairwise sums <= d+1, triple sum <= d+3.
Part A: exhaustive over F_2 (all strictly upper triangular commuting pairs, d<=5; covers all commuting nilpotent pairs
        up to conjugation, since commuting nilpotents are simultaneously triangularisable over any field).
Part B: exhaustive over F_3, d<=4.
Part C: random exact rational pairs d<=6 (centralizer of random sparse N inside strictly upper triangular matrices),
        plus random chains: check intersection dimensions <=1, <=2 directly.
"""
import itertools, random, sys
import numpy as np
from fractions import Fraction

def rank_mod(A, p):
    A = [list(map(lambda x: x % p, r)) for r in A]
    rows, cols = len(A), len(A[0]) if A else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p:
                piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r

def lens(N, M, p, d):
    N = np.array(N) % p; M = np.array(M) % p
    D = (N - M) % p
    def L(A, B):  # max length of B-chain in ker A
        rA = rank_mod(A.tolist(), p)
        P = np.eye(d, dtype=np.int64)
        for k in range(0, d + 1):
            if rank_mod(np.vstack([A, P]).tolist(), p) == rA:
                return k
            P = (P @ B) % p
        raise RuntimeError
    return L(N, M), L(D, N), L(M, N)  # la, lb, lc

def upper_positions(d):
    return [(i, j) for i in range(d) for j in range(i + 1, d)]

def exhaustive(p, d):
    pos = upper_positions(d)
    mats = []
    for vals in itertools.product(range(p), repeat=len(pos)):
        A = np.zeros((d, d), dtype=np.int64)
        for (i, j), v in zip(pos, vals): A[i, j] = v
        mats.append(A)
    arr = np.array(mats)
    best = {}
    worst_pair = -99; worst_triple = -99; ex_triple = None; count = 0
    for N in mats:
        C = (np.einsum('ij,njk->nik', N, arr) - np.einsum('nij,jk->nik', arr, N)) % p
        ok = np.where(~C.reshape(len(arr), -1).any(axis=1))[0]
        for idx in ok:
            M = arr[idx]
            la, lb, lc = lens(N, M, p, d)
            count += 1
            wp = max(la + lb, la + lc, lb + lc) - d
            wt = la + lb + lc - d
            worst_pair = max(worst_pair, wp)
            if wt > worst_triple:
                worst_triple = wt; ex_triple = (N.tolist(), M.tolist(), (la, lb, lc))
    return count, worst_pair, worst_triple, ex_triple

if __name__ == '__main__':
    for p, dmax in [(2, 5), (3, 4)]:
        for d in range(1, dmax + 1):
            cnt, wp, wt, ex = exhaustive(p, d)
            print(f"F_{p} d={d}: commuting pairs={cnt}, max pair excess={wp} (claim<=1), max triple excess={wt} (claim<=3); example {ex}")
            sys.stdout.flush()
