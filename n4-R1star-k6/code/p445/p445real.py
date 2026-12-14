"""p445real.py (P445, Opus): corrected real-height check (fixes batch-25 E1 in p439real.real_check).
Changes vs p439real: (a) an exact realisable(...) == 'yes' is a FOUND height pattern (its heights are verified exactly against the
lifting signs, trying h and -h); (b) heights_lp normalises each row before solving and rounds at several scales, verifying exactly;
(c) 'unknown' answers are counted separately and make the verdict undecided, never 'not real'.
real_check2 returns dict(n, complete, found=(signs, h) or None, no=#exact Gordan certs, unknown=#undecided patterns)."""
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from fractions import Fraction as Fr
from p439real import crv, parse_hex_g
from realise17 import realisable

def lift_sign(G, S, h):
    v = -sum(c * h[i] for c, i in zip(crv(G, S), S))
    return 0 if v == 0 else (1 if v > 0 else -1)

def verify(G, signs, h):
    return all(lift_sign(G, S, h) == sg for S, sg in signs.items())

def heights_lp2(G, signs):
    N = len(G); A = []
    for S, s in signs.items():
        row = np.zeros(N)
        for x, i in zip(crv(G, S), S): row[i] += float(-s * x)
        m = np.abs(row).max(); A.append(row / m if m > 0 else row)
    A = np.array(A); nv = N + 1; c = np.zeros(nv); c[-1] = -1
    Aub = np.hstack([-A, np.ones((len(A), 1))])
    r = linprog(c, A_ub=Aub, b_ub=np.zeros(len(A)), bounds=[(-1, 1)] * N + [(None, 1)], method='highs')
    if r.status != 0 or -r.fun <= 1e-12: return None
    for scale in (10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15):
        h = [Fr(round(x * scale)) for x in r.x[:N]]
        if verify(G, signs, h): return h
    return None

def real_check2(G, inst, used, cap=20000):
    chi = inst.chi; n = 0; no = 0; unk = 0
    with Solver(name='cadical153', bootstrap_with=inst.cl) as s:
        while s.solve():
            val = inst.values(s.get_model()); n += 1
            signs = {S: val[S] for S in used}
            h = heights_lp2(G, signs)
            if h is not None: return dict(n=n, complete=False, found=(signs, h), no=no, unknown=unk)
            pat = {S: -chi[(S[1], S[2], S[3])] * signs[S] for S in used}
            st, w = realisable(G, pat)
            if st == 'yes':
                for hh in (w, [-x for x in w]):
                    if verify(G, signs, hh): return dict(n=n, complete=False, found=(signs, hh), no=no, unknown=unk)
                raise AssertionError('realisable said yes but its heights do not give the lifting signs: convention error')
            if st == 'no': no += 1
            else: unk += 1
            s.add_clause([-inst.lit(S, signs[S]) for S in used])
            if n >= cap: return dict(n=n, complete=False, found=None, no=no, unknown=unk)
    return dict(n=n, complete=True, found=None, no=no, unknown=unk)
