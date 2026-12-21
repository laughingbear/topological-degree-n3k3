"""Screw family V=12..24 even, 1<=r<s<V/2: exact (certified) x, x2 and twisted x*, x2*, sigma; perturbed values;
sector-criterion predictions (open form, Theorem S).  Output: family.json + family.log"""
import sys, json, math; sys.path.insert(0,'/home/claude/review90/rev')
import numpy as np, lkw
from lkw import screw, safe
from crit import crit, red, v2
rng=np.random.default_rng(90)
def pv(P,f,k=4,eta=1e-6):
    return sorted(set(safe(f,lkw.perturbed(P,eta,rng)) for _ in range(k)),key=lambda t:(t is None,t))
rows=[]
for V in range(12,25,2):
    for r in range(1,V//2):
        for s in range(r+1,V//2):
            P=screw(V,r,s); Ps=P.twist()
            row=dict(V=V,r=r,s=s,g=math.gcd(r,s),samev2=(v2(r)==v2(s)))
            for name,G,(a,b) in (('',P,(r,s)),('*',Ps,(red(r+V//2,V),red(s+V//2,V)))):
                row['ab'+name]=(a,b)
                row['x'+name]=safe(lkw.x,G); row['x2'+name]=safe(lkw.x2,G)
                row['px'+name]=pv(G,lkw.x); row['px2'+name]=pv(G,lkw.x2)
                if a is None or b is None: row['cx'+name]=row['cx2'+name]=(False,None)
                else: row['cx'+name]=crit(V,a,b,'x'); row['cx2'+name]=crit(V,a,b,'x2')
            row['sig']=safe(lkw.sigma,P); row['psig']=pv(P,lkw.sigma)
            row['csig']=crit(V,r,s,'sig')
            rows.append(row)
json.dump(rows,open('family.json','w'),default=str)
print(len(rows),'screws')
