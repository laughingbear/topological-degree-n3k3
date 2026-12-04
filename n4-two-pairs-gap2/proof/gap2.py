# gap2.py -- P110 (2026-12-04, Opus 5.5). Two adjacent pairs with a gap of 2: U = (0,1,4,5), transfer family, one ordering, fan side +1.
# For each V: exact max of the total, of FIX (slots on edges V-1..5) and of ARC (edges 6..V-2), and the profile max ARC given FIX >= f.
# Fast encoding: totalizer on negated slot literals, one assumption per threshold.  Usage: python3 -I gap2.py TPDIR out.jsonl V1 V2 ...
import sys, json, time
sys.path.insert(0, sys.argv[1])
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
def negs(E, terms):
    L = []
    for (u, j) in terms: p, m = E.slot(u, j); L += [-p, m]
    return L
def at_least(tot, n_neg, nslots, K):
    k = n_neg - (K + nslots)
    if k < 0: return None
    return [] if k >= n_neg else [-tot.rhs[k]]
out = sys.argv[2]
for V in [int(x) for x in sys.argv[3:]]:
    t0 = time.time(); U = (0, 1, 4, 5); E = tp.build(V, U, 'transfer'); b = (V-3)//2; law = 4*b - 6
    fe = {(V-1) % V, 0, 1, 2, 3, 4, 5}
    T = E.terms(); FIX = [t for t in T if t[1] in fe]; ARC = [t for t in T if t[1] not in fe]
    assert len(T) == 4*(V-4)
    fn, an, tn = negs(E, FIX), negs(E, ARC), negs(E, T)
    ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id); tt = ITotalizer(lits=tn, ubound=len(tn), top_id=at.top_id)
    S = Solver(name='cadical195', bootstrap_with=E.cl + ft.cnf.clauses + at.cnf.clauses + tt.cnf.clauses)
    def mx(tot, n_neg, ns, start, extra=()):
        K = start
        while True:
            a = at_least(tot, n_neg, ns, K)
            if a is not None and S.solve(assumptions=list(extra) + a): return K
            K -= 1
            if K < -ns: return None
    tot = mx(tt, len(tn), len(T), law + 1)
    fmax = mx(ft, len(fn), len(FIX), len(FIX)); amax = mx(at, len(an), len(ARC), len(ARC))
    prof = {}
    for f in range(fmax, -1, -1):
        fa = at_least(ft, len(fn), len(FIX), f); prof[f] = mx(at, len(an), len(ARC), amax, fa)
    r = dict(V=V, b=b, law=law, total=tot, deficit=law - tot, m=V-8, nFIX=len(FIX), nARC=len(ARC), FIXmax=fmax, ARCmax=amax,
             profile={str(f): prof[f] for f in prof}, f_plus_arc={str(f): f + prof[f] for f in prof}, sec=round(time.time()-t0, 1))
    S.delete(); print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
