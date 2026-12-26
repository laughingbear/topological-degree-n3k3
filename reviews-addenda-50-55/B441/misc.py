import json,itertools,time
from circ import circle,lp_feasible
g=json.load(open('../GRID-7x7-47-members-no-circle.json'));print({k:(type(v).__name__,len(v) if hasattr(v,'__len__') else v) for k,v in g.items()})
print(str(g)[:600])
from rule2 import P
mn={}
for p,r in P.items():
    if r:
        n=len({x[0] for x in p})+len({x[1] for x in p})+len({x[0]-x[1] for x in p});mn.setdefault(n,[]).append(p)
print({k:(len(v),v[0]) for k,v in sorted(mn.items())})
