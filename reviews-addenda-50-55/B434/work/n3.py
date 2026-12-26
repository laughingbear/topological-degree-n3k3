# can a degree-3 edge xy (link abc) have three degree-3 link sides ab, bc, ca (third corners z1,z2,z3) when V>=7 ?  points only
from itertools import combinations
from pysat.solvers import Solver
import sat
class Q(sat.M):
    def __init__(s): s.var={};s.n=0
def test(zs,extra,use=3,which=(0,1,2)):
    m=Q();S=Solver(name='cadical153');add=S.add_clause
    x,y,a,b,c=range(5);z=[5+i for i in zs];n=5+max(zs)+1+extra;P=list(range(n))
    m.geo(P,None,lambda cl:add(cl))
    F=[(x,y,a,b),(x,y,b,c),(x,y,c,a)]
    for j,(u,v) in enumerate(((a,b),(b,c),(c,a))):
        if j in which: F+=[(x,z[j],u,v),(y,z[j],u,v)]
    for T in F:
        o=[p for p in P if p not in T]
        for p in o[1:]:
            A=m.g(T+(o[0],));B=m.g(T+(p,));add([-A,B]);add([A,-B])
    return n,S.solve()
for zs,e in (((0,0,0),0),((0,0,0),1),((0,0,1),0),((0,1,2),0),((0,0,1),1),((0,1,2),1)):
    print('z pattern',zs,'extra',e,'(V,possible)=',test(zs,e))
print('control two deg-3 sides',test((0,1,1),0,which=(0,1)),test((0,0,0),1,which=(0,1)))
