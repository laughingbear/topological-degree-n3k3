# GF(2) relaxation: are the parity identities (PL) plus the fixed splits already inconsistent as a linear system?
import sys
from itertools import combinations
import numpy as np
NMS = ['v', 'u', 'w', 'x', 'y', 'z', "z'", 'a', 'b', 'c']
def nm(S): return ''.join(NMS[i] for i in S)
def run(n, sh, with_sum=True):
    idx = {}
    def X(T, six):
        six = tuple(sorted(six)); T = tuple(sorted(T))
        if six[0] not in T: T = tuple(sorted(set(six) - set(T)))
        k = (six, T)
        if k not in idx: idx[k] = len(idx)
        return idx[k]
    rows = []  # (list of vars, rhs, label)
    fixed = {}
    for (T, B) in sh:
        for p in range(n):
            if p in T or p in B: continue
            six = tuple(sorted(T + B + (p,))); fixed[six] = tuple(sorted(T + (p,)))
    for six in combinations(range(n), 6):
        allT = [t for t in combinations(six, 3) if six[0] in t]
        if six in fixed:
            for t in allT:
                rows.append(([X(t, six)], 1 if X(t, six) == X(fixed[six], six) else 0, ('fix', six)))
        elif with_sum:
            rows.append(([X(t, six) for t in allT], 1, ('sum', six)))
    for T in combinations(range(n), 3):
        rest = [e for e in range(n) if e not in T]
        for Q in combinations(rest, 4):
            rows.append(([X(T, T + tuple(sorted(set(Q) - {q}))) for q in Q], 0, ('pl', T, Q)))
    N = len(idx); m = len(rows)
    # Gaussian elimination over GF(2) with bitsets (python ints), tracking combinations
    piv = {}  # pivot col -> (rowbits, rhs, combo)
    for i, (vs, r, lab) in enumerate(rows):
        bits = 0
        for v in vs: bits ^= (1 << v)
        combo = 1 << i
        while bits:
            p = bits.bit_length() - 1
            if p in piv:
                pb, pr, pc = piv[p]; bits ^= pb; r ^= pr; combo ^= pc
            else:
                piv[p] = (bits, r, combo); break
        if bits == 0 and r == 1:
            used = [rows[j][2] for j in range(m) if (combo >> j) & 1]
            return used
    return None
v, u, w, x, y, z, zp, a, b, c = range(10)
cases = {'-': [a, b, c], 'x': [x, a, b], 'z': [z, a, b], 'xy': [x, y, a], 'xz': [x, z, a], 'zz': [z, zp, a], 'xyz': [x, y, z]}
for cs in sys.argv[1:]:
    t = cases[cs]; n = max([zp] + t) + 1
    used = run(n, [((v, u), (x, y, z)), ((v, w), (x, y, zp)), ((u, w), tuple(t))])
    if used is None: print(cs, 'GF(2) system consistent: no linear certificate'); continue
    print(cs, 'linear certificate with', len(used), 'rows:', sum(1 for r in used if r[0]=='pl'), 'PL,', sum(1 for r in used if r[0]=='fix'), 'fixed,', sum(1 for r in used if r[0]=='sum'), 'sum')
