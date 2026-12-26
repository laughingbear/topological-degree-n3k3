# Reader A: does the ring (positivity of the five tetrahedra at vu) follow from the rest at sign level?
import s1sat as S, itertools
from pysat.solvers import Glucose4
def split33(m):
    for six in itertools.combinations(S.E, 6):
        lits = [S.chi(*[t for t in six if t != s]) for s in six]
        m.add(lits, lambda v: sum(((-1)**i)*v[i] for i in range(6)) == 0)
def build(nopos=True, geom=True, lev2u=True, s33=True, facets=True):
    m = S.build(dict(ring=False, geom=geom, lev2_u=lev2u))
    if facets:
        for (i,j) in S.RING:
            others=[e for e in S.LINK if e not in (i,j)]
            rest = [e for e in S.E if e not in ('v','u',i,j)]
            for e in rest[1:]:
                S.same_side(m, ('v','u',i,j), rest[0], e, True)
    if s33: split33(m)
    if not nopos:
        for (i,j) in S.RING:
            others=[e for e in S.LINK if e not in (i,j)]
            Ssq=('v','u',i,j,others[0]); lits, values = S.lam_lits(Ssq)
            m.add(lits, lambda v, Ssq=Ssq: values(v)[Ssq[4]]==1)
    return m
for kw in [dict(), dict(s33=False), dict(geom=False, lev2u=False, s33=False), dict(nopos=False)]:
    m = build(**kw); s = Glucose4(bootstrap_with=m.clauses)
    print(kw, 'POSSIBLE' if s.solve() else 'IMPOSSIBLE')
