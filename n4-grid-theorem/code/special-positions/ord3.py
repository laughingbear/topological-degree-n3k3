from z3 import *
import sat,itertools,time,sys
t0=time.time();X=sat.Mod(3,3);I=[-2,-1,0,1,2];good=[]
for o in itertools.permutations(I):   # o = hubs from smallest t to largest
    X.s.push()
    for a,b in zip(o,o[1:]): X.s.add(X.o('T',a,b))
    r=str(X.s.check());X.s.pop()
    if r!='unsat': good.append(o)
print(len(good),'orders of 120 survive on 3x3; %.0fs'%(time.time()-t0))
for g in good: print(g)
