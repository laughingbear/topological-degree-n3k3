# Reader A: the "exactly what is used" list of ROUTE-A 1.4, encoded with my s1sat.py primitives.
import s1sat as S
three = [('1','4','v','2','3','5'), ('2','5','u','1','3','4'), ('2','3','u','1','4','5')]
base = dict(gp_phi=False, gp_chi=False, gp_phi_single=three)
def run(name, **kw):
    o = dict(base); o.update(kw)
    print(f'{name:55s}', 'POSSIBLE' if S.solve(o)[0] else 'IMPOSSIBLE')
run('minimal list')
run('  drop link rule', link=False)
run('  drop level 2', lev2_v=False)
for k in range(3):
    run(f'  drop GP rule {three[k][:2]}', gp_phi_single=[t for i,t in enumerate(three) if i!=k])
for k in range(3):
    run(f'  drop fan_v pattern {S.FAN_V[k]}', drop_fan_v=[k])
for k in range(3):
    run(f'  drop fan_u pattern {S.FAN_U[k]}', drop_fan_u=[k])
run('  drop ring positivity and facets', ring=False)
# ring facets kept, positivity dropped: need a variant
import itertools
def build_nopos(opts):
    m = S.build(dict(opts, ring=False))
    for (i,j) in S.RING:
        others=[e for e in S.LINK if e not in (i,j)]
        for e in others[1:]:
            S.same_side(m, ('v','u',i,j), others[0], e, True)
    return m
from pysat.solvers import Glucose4
for nm, o in [('minimal list, ring facets kept, ring positivity dropped', base),
              ('full GP model, ring facets kept, ring positivity dropped', {})]:
    m = build_nopos(o); s = Glucose4(bootstrap_with=m.clauses); print(f'{nm:55s}', 'POSSIBLE' if s.solve() else 'IMPOSSIBLE')
