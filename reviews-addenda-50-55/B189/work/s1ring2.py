import s1sat as S, s1ring as R
from pysat.solvers import Glucose4
m = R.build(geom=False, lev2u=False, s33=False)
s = Glucose4(bootstrap_with=m.clauses); assert s.solve(); mod = set(l for l in s.get_model() if l>0)
val = lambda lit: lit[1]*(1 if lit[0] in mod else -1)
print('chi(vu123)=', val(S.chi('v','u','1','2','3')))
for (i,j) in S.RING:
    print('ring', i, j, 'chi*[v u i j] =', val(S.chi('v','u',i,j,[e for e in S.LINK if e not in (i,j)][0]))*val(S.phi('v','u',i,j)))
# how many ring signs can be negative? count models by ring sign vector
import itertools
seen=set()
for bits in itertools.product([1,-1],repeat=5):
    m2 = R.build(geom=False, lev2u=False, s33=False)
    s2 = Glucose4(bootstrap_with=m2.clauses)
    for (b,(i,j)) in zip(bits,S.RING):
        Ssq=('v','u',i,j,[e for e in S.LINK if e not in (i,j)][0]); lits, values = S.lam_lits(Ssq)
        m3 = S.Model(); m3.add(lits, lambda v, Ssq=Ssq, b=b: values(v)[Ssq[4]]==b)
        for c in m3.clauses: s2.add_clause(c)
    if s2.solve(): seen.add(bits)
print('possible ring sign vectors (with link rule etc.):', sorted(seen))
