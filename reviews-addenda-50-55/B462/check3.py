import sys; sys.path.insert(0,'/home/claude/cone/B462')
import test_link as T
from scipy.optimize import linprog
from collections import Counter
from z3 import Reals,Solver,sat,RealVal
C=Counter(); T.rnd.seed(77)
R=lambda x:RealVal(str(x))
for kind,m,reps in [('box',4,6),('sphere',5,6),('grid1',3,15),('grid2',4,15),('hubs=sums',4,15)]:
    for _ in range(reps):
        P,Q,B=T.inst(kind,m); geo,strict=T.m3_members(P,Q,B)
        S=[(T.add(p,q),(i,j)) for i,p in enumerate(P) for j,q in enumerate(Q)]
        for c,(i,j) in S:
            for k,b in enumerate(B):
                others=[z for z,l in S if l!=(i,j)]+[z for r,z in enumerate(B) if r!=k]
                w=Reals('a b c e'); ev=lambda z:sum(w[r]*R(z[r]) for r in range(3))+w[3]
                s=Solver(); s.add(ev(c)==0,ev(b)==0); [s.add(ev(z)>0) for z in others]
                ex=s.check()==sat; own=(i,j,k) in strict
                C[(kind,'z3',ex,'own',own,'c=b',c==b)]+=1
for k,v in sorted(C.items(),key=str): print(k,v)
