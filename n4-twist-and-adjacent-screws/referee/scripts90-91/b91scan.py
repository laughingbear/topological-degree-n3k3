"""Batch 91 P1(a)/(c): signed x, x2, sigma on exact screws P(V;r,s), 1<=r<s<V/2, V=7..40."""
import sys, json, math; sys.path.insert(0,'/home/claude/rev91/review90/rev')
import lkw
from lkw import screw, safe
from crit import v2
def coinc(V,r,s): return any(((2*r*m+V)%(2*V)==0 and (2*s*m+V)%(2*V)==0) for m in range(V))
rows=[]
for V in range(7,41):
    for r in range(1,V):
        for s in range(r+1,V):
            if 2*s>=V: continue
            P=screw(V,r,s); R=dict(V=V,r=r,s=s,coinc=coinc(V,r,s),samev2=v2(r)==v2(s),g=math.gcd(r,s))
            R['x']=safe(lkw.x,P); R['xneg']=safe(lkw.x,screw(V,r,-s))
            if V%2==0: R['x2']=safe(lkw.x2,P); R['sig']=safe(lkw.sigma,P)
            rows.append(R)
json.dump(rows,open('b91scan.json','w')); print(len(rows))
