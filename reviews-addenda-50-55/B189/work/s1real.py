# Reader A: realise (numerically, then verify EXACTLY with integers) a sign system that meets every hypothesis of
# ROUTE-A 1.4 except ring positivity (ring facets kept) -> refutes the SEARCH remark "the ring can be dropped".
import s1sat as S, s1ring as R, itertools, random
import numpy as np
from pysat.solvers import Glucose4
m = R.build(geom=True, lev2u=True, s33=True)
s = Glucose4(bootstrap_with=m.clauses); assert s.solve(); mod = s.get_model()
val = lambda lit: lit[1]*(1 if mod[lit[0]-1] > 0 else -1)
E = S.E
chi_t = {c: val(S.chi(*c)) for c in itertools.combinations(E, 5)}
phi_t = {c: val(S.phi(*c)) for c in itertools.combinations(E, 4)}
idx = {e:i for i,e in enumerate(E)}
def fit(target, dim, homog):
    rng = np.random.default_rng(1)
    best = None
    for start in range(400):
        X = rng.normal(size=(7, dim))
        def err(X):
            bad = 0
            for c, t in target.items():
                rows = [X[idx[e]] for e in c]
                M = np.array([list(r)+[1] for r in rows]) if homog else np.array(rows)
                if np.sign(np.linalg.det(M)) != t: bad += 1
            return bad
        e = err(X)
        for it in range(3000):
            if e == 0: break
            Y = X.copy(); i = rng.integers(7); Y[i] += rng.normal(size=dim)*0.3
            f = err(Y)
            if f <= e: X, e = Y, f
        if e == 0: return X
    return None
P = fit(chi_t, 4, True); C = fit(phi_t, 4, False)
print('found', P is not None, C is not None)
from s2scan import det
Pi = [[int(round(x*1000)) for x in r] for r in P]; Ci = [[int(round(x*1000)) for x in r] for r in C]
okc = all((lambda d: (d>0)-(d<0))(det([Pi[idx[e]]+[1] for e in c])) == t for c,t in chi_t.items())
okp = all((lambda d: (d>0)-(d<0))(det([Ci[idx[e]] for e in c])) == t for c,t in phi_t.items())
print('exact integer check chi', okc, 'phi', okp)
ring = []
for (i,j) in S.RING:
    e = [x for x in S.LINK if x not in (i,j)][0]
    ring.append(val(S.chi('v','u',i,j,e))*val(S.phi('v','u',i,j)))
print('ring tetrahedra signs', ring)
print('points', Pi); print('vectors', Ci)
