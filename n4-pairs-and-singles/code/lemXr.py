# Does z's own fan carry the pair-single unit?  max over chi of w_z(chi) + w_z(chi^P), P an adjacent pair far from z,
# with relations (R) (5-sets) and GP (6-sets) restricted to W_z ∪ W_P ∪ {j, j+1} for every edge j (W = point +- 1)  ["transfer-like"],
# or to Win_z ∪ Win_P (points +- 2) only ["window"].  Compare with the pattern value V - 3 - 2 + 1.
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from xmix import Enc
def run(V,z,P,fam):
    E=Enc(V); lits=[]; nm=0
    Wz={(z+d)%V for d in (-1,0,1)}; WP={(p+d)%V for p in P for d in (-1,0,1)}
    sets=[]
    if fam=='transfer':
        for j in range(V): sets.append(sorted(Wz|WP|{j,(j+1)%V}))
    elif fam=='window': sets.append(sorted({(z+d)%V for d in range(-2,3)}|{(p+d)%V for p in P for d in range(-2,3)}))
    d5=set(); d6=set()
    for S in sets:
        if fam=='none': break
        for Q in itertools.combinations(S,5):
            if Q not in d5: d5.add(Q); E.R(Q)
        for Q in itertools.combinations(S,6):
            if Q not in d6: d6.add(Q); E.gp(Q)
    for N in ((),tuple(sorted(P))):
        for d in range(2,V-2):
            p,m=E.slot(z,(z+d)%V,N); lits+=[p,-m]; nm+=1
    lo,hi=-nm,nm
    while lo<hi:
        mid=(lo+hi+1)//2; cnf=CardEnc.atleast(lits=lits,bound=mid+nm,top_id=E.n,encoding=EncType.totalizer)
        S=Cadical153(bootstrap_with=E.cl+cnf.clauses); r=S.solve(); S.delete()
        if r: lo=mid
        else: hi=mid-1
    return lo,len(d5),len(d6)
for V,P in [(13,(5,6)),(15,(6,7)),(17,(7,8)),(17,(5,6))]:
    for fam in ('none','window','transfer'):
        mx,n5,n6=run(V,0,P,fam); print(f'V={V} z=0 P={P} fam={fam}: max w_z(chi)+w_z(chi^P) = {mx} (pattern bound V-4 = {V-4}); R sets {n5}, GP sets {n6}',flush=True)
