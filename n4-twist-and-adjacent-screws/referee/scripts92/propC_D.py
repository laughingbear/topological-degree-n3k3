"""Prop C (FLOAT exploration): count torus crossings of pi(P) with pi(AP) for screws P(V; r, s), z freq r, w freq s.
c0 = crossings of edge 0 of P with all edges of AP (float sign-change search, N samples per pair); D_pred = V*c0/2
(one of each pair q, q+(pi,pi) has P below).  Compare with rs - x from b91scan."""
import json, math
from fractions import Fraction as Fr
from thmB import float_crossings
d=json.load(open('lk/b91scan.json'))
rows=[];bad=[]
for o in d:
    if o['x'] is None or o['V']>30: continue
    V,r,s,x=o['V'],o['r'],o['s'],o['x']
    p1=Fr(2*r,V); p2=Fr(2*s,V)
    e=(Fr(0),Fr(0),p1,p2); c0=0
    for m in range(V):
        f=(m*p1+1,m*p2+1,p1,p2); c0+=float_crossings(e,f,N=4000)
    Dp=V*c0/2
    if Dp!=r*s-x: bad.append((V,r,s,x,r*s,c0,Dp))
    rows.append((V,r,s,x,c0))
print('screws',len(rows),'mismatch D_pred vs rs-x:',len(bad)); print(bad[:30])
for t in [(18,5,8),(14,2,6),(30,4,12)]:
    print(t,[ (V,r,s,x,c0,V*c0/2) for (V,r,s,x,c0) in rows if (V,r,s)==t])
from math import gcd
def bothodd(r,s):
    g=gcd(r,s); return (r//g)%2==1 and (s//g)%2==1
b2=[t for t in bad if not bothodd(t[1],t[2])]
print('mismatches with r/g, s/g not both odd:',len(b2),b2)
print('screws with r/g,s/g not both odd:',sum(1 for t in rows if not bothodd(t[1],t[2])))
