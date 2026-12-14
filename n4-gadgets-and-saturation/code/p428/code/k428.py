
"""P428 kill tests K1 (SPLIT), K2 (LOCAL), K3 (PEEL) on chirotopes sampled per crossing table (own driver; uses the referee's om20/lp20/enc20).
usage: python3 k428.py N TABLES.json OUT.jsonl CAP [STRIDE_OF_FIRST=300]   TABLES.json = list of 0/1 tables in om20.pairs(N) order.
Per table: the first FIRST SAT models with y = table (cadical195, full blocking clause on the triples), every k-th kept, up to CAP (CAP=0: all models).
Per chirotope, all exact (Fractions; 'exact' iff every LP has dual certificate == primal point): Phi, lL, lR, Phi(g_L), Phi(g_R), Psi."""
import sys, json, time, itertools
from math import comb
from fractions import Fraction as Fr
from functools import lru_cache
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import om20, lp20
from om20 import Struct, Bn, pairs
from p428lib import minor, local
from enc20 import Enc
from pysat.solvers import Solver
def norm(N, m):
    return m if not (m & 1) else ((1 << comb(N, 3)) - 1) ^ m
@lru_cache(maxsize=200000)
def Psi(N, m):
    if N <= 3: return Fr(0), True
    st = Struct(N, m)
    if N == 4: return Fr(len(st.iota)), True
    best = None; ex = True
    for e, labs in (('L', list(range(2, N))), ('R', list(range(0, N - 2)))):
        b, v, _ = local(st, e); ex = ex and v is not None
        p, e2 = Psi(N - 2, norm(N - 2, minor(m, labs))); ex = ex and e2
        if best is None or b + p < best: best = b + p
    return best, ex
@lru_cache(maxsize=200000)
def Phi(N, m):
    if N <= 3: return Fr(0), True
    b, v, _ = lp20.solve(Struct(N, m)); return b, v is not None
def analyse(N, m, want_psi=True):
    st = Struct(N, m); n = N - 1
    b, v, _ = lp20.solve(st); ex = v is not None
    lL, vL, _ = local(st, 'L'); lR, vR, _ = local(st, 'R'); ex = ex and vL is not None and vR is not None
    pL, eL = Phi(N - 2, norm(N - 2, minor(m, list(range(2, N))))); pR, eR = Phi(N - 2, norm(N - 2, minor(m, list(range(0, N - 2)))))
    r = dict(mask=hex(m), U=len(st.iota), phi=str(b), lL=str(lL), lR=str(lR), pL=str(pL), pR=str(pR),
             aL=sum(1 for S in st.iota if S[1] <= 2), aR=sum(1 for S in st.iota if S[3] >= n - 1), exact=bool(ex and eL and eR))
    if want_psi:
        ps, e3 = Psi(N, m); r['psi'] = str(ps); r['exact'] = bool(r['exact'] and e3)
    return r
if __name__ == '__main__':
    N = int(sys.argv[1]); H = json.load(open(sys.argv[2])); out = open(sys.argv[3], 'a'); CAP = int(sys.argv[4]); FIRST = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    PSI = (sys.argv[6] != 'nopsi') if len(sys.argv) > 6 else True
    e = Enc(N); P = pairs(N); t0 = time.time(); tot = 0
    for k, tab in enumerate(H):
        s = Solver(name='cadical195', bootstrap_with=e.cl + [[e.y[p] if v else -e.y[p]] for p, v in zip(P, tab)]); ms = []
        while s.solve():
            M = s.get_model(); ms.append(e.mask(M)); s.add_clause([-v if M[v - 1] > 0 else v for v in range(1, e.nt + 1)])
            if CAP and len(ms) >= FIRST: break
        s.delete(); nm = len(ms)
        if CAP and nm > CAP: ms = ms[::max(1, nm // CAP)][:CAP]
        for m in ms:
            r = analyse(N, m, PSI); r['table'] = k; r['models_seen'] = nm; assert r['U'] == sum(tab)
            out.write(json.dumps(r) + '\n'); tot += 1
        out.flush(); print('table %d/%d: %d models seen, %d analysed, total %d, %.0fs' % (k + 1, len(H), nm, len(ms), tot, time.time() - t0), flush=True)
