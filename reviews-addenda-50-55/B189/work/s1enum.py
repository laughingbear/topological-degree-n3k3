# Reader A: enumerate ALL sign systems (chi on 21 five-sets, phi on 35 four-sets, full GP) meeting every hypothesis of
# ROUTE-A 1.4 except the link-five rule; evaluate the link rule directly in Python on each.
import s1sat as S
from pysat.solvers import Glucose4
m = S.build(dict(link=False))
s = Glucose4(bootstrap_with=m.clauses)
n = 0; bad = 0; nvar = len(S.VAR)
def val(mod, lit): return lit[1] * (1 if mod[lit[0]-1] > 0 else -1)
while s.solve():
    mod = s.get_model()[:nvar]
    n += 1
    X = ('1','2','3','4','5')
    lam = [((-1)**i) * val(mod, S.chi(*X)) * val(mod, S.phi(*[t for t in X if t != x])) for i, x in enumerate(X)]
    if sum(1 for l in lam if l == 1) % 2 == 1: bad += 1
    s.add_clause([-l for l in mod])
print('sign systems meeting all but the link rule:', n, '; of these obeying the link rule:', bad)
