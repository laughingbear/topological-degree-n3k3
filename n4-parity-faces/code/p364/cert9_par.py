"""P364: weight-1 certificates of R1* at V = 9 that use ONLY the parity faces T(1,4), T(3,6), T(1,6) (no middle window T(2,5)),
for all 241 labelled complexes with U >= 10 (the set of p358/out/certificates_V9_U10.json = p360/out/cert_V9_Fstar.json).
Each certificate is an optimal clean packing (exact ILP, scipy milp): weight-1 4-term relations, H-facets covered at most once, non-H facets
cancelled exactly.  Output out/cert_V9_par.json in the format of p360/check_cert.py.  Run: python3 cert9_par.py && (cd ../p360 && python3 check_cert.py 8 8 ../p364/out/cert_V9_par.json)"""
import sys, os, json, itertools, collections, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p359')); sys.path.insert(0, os.path.join(H_, '..', 'p356'))
import famlib; famlib.NN[0] = 8
from famlib import tri_cycles
from fliplib import Setting
from scipy.optimize import milp, LinearConstraint, Bounds
S = Setting(8)
cert = json.load(open(os.path.join(H_, '..', 'p358', 'out', 'certificates_V9_U10.json')))
cx = {}
for C in cert: cx.setdefault(frozenset(C['facets']), C['U'])
out = []
for key in cx:
    A = S.analyse(set(key)); fl = A['facets']; pos = {F: t for t, F in enumerate(fl)}
    io = {pos[F]: s for F, s in A['iota'].items()}
    Q = [(tuple(c[s] for s in sub), a, b) for a, b, c in tri_cycles(S, A) if a % 2 == 1 and b % 2 == 0 and b - a != 4
         for sub in itertools.combinations(range(len(c)), 4)]
    cand = [(q, o, a, b) for q, a, b in Q for o in (1, -1) if all(io[F] == o * (-1) ** p for p, F in enumerate(q) if F in io)]
    Hl = list(io); hid = {F: i for i, F in enumerate(Hl)}
    nonH = sorted({F for q, *_ in cand for F in q if F not in io}); nid = {F: i for i, F in enumerate(nonH)}
    n = len(cand); A1 = np.zeros((len(Hl), n)); A2 = np.zeros((len(nonH), n)); c = np.zeros(n)
    for v, (q, o, a, b) in enumerate(cand):
        nH = 0
        for p, F in enumerate(q):
            if F in io: A1[hid[F], v] += 1; nH += 1
            else: A2[nid[F], v] += o * (-1) ** p
        c[v] = 2 - nH
    cons = [LinearConstraint(A1, -np.inf, 1)] + ([LinearConstraint(A2, 0, 0)] if len(nonH) else [])
    r = milp(c, constraints=cons, integrality=np.ones(n), bounds=Bounds(0, 1)); assert r.status == 0
    used = [cand[v] for v in range(n) if r.x[v] > 0.5]; cost = int(round(len(Hl) + r.fun))
    order = sorted(range(len(fl)), key=lambda t: fl[t]); newpos = {old: new for new, old in enumerate(order)}
    out.append(dict(src='P364 parity-face clean packing', U=int(A['U']), lp=str(cost), cost=str(cost), facets=[int(fl[t]) for t in order],
                    relations=[dict(q=[newpos[t] for t in q], s=int(o), mu='1', a=int(a), b=int(b)) for q, o, a, b in used], g=None))
os.makedirs(os.path.join(H_, 'out'), exist_ok=True)
json.dump(out, open(os.path.join(H_, 'out', 'cert_V9_par.json'), 'w'))
print('certificates', len(out), 'costs', dict(collections.Counter(C['cost'] for C in out)),
      'faces used', dict(collections.Counter((R['a'], R['b']) for C in out for R in C['relations'])))
