import sys; import os as _os; sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # P414: was sys.path.insert(0,'/tmp/work')
from om import *
rng=np.random.default_rng(1)
bad=0
for trial in range(300):
    C=randconf(5,rng)
    subs,pats=allowed5_exact(C,range(5))
    assert len(pats)==10, len(pats)
    # Las Vergnas 3-element form: for each 3 of the 5 circuits, allowed triple patterns = projections
    ok=set()
    for p in itertools.product([1,-1],repeat=5):
        good=True
        for tri in itertools.combinations(range(5),3):
            if tuple(p[t] for t in tri) not in {tuple(q[t] for t in tri) for q in pats}: good=False;break
        if good: ok.add(p)
    if ok!=pats: bad+=1
    # each triple has exactly 6 of 8 patterns
    for tri in itertools.combinations(range(5),3):
        assert len({tuple(q[t] for t in tri) for q in pats})==6
print("300 random 5-sets: always 10 patterns; triple form == 10-pattern form; mismatches:",bad)
# two-sign-change check around the antipodal 10-cycle: order the circuit vectors in the 2-dim dependency space
