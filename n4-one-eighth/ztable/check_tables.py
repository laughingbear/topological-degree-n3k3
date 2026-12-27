#!/usr/bin/env python3
"""Checks the tables of regular_tables_private_hubs.json in rational arithmetic.
For each table: (1) (SEP): each of the three groups is strictly separated from the
other two together; (2) there are times t_1<t_2<... such that at time t_m the m-th
member is a strict lower face of the points lifted to the heights height_at_0+t*speed.
Python standard library only (AI, December 27, 2026)."""
import json, sys, os
from fractions import Fraction as F
from itertools import combinations
def orient(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def separated(U,V):
    # strictly separable iff some line through two of the points has U weakly on one side, V weakly on
    # the other, and with no other point on it (no three points on a line is checked) and it can be turned
    P=[(p,0) for p in U]+[(p,1) for p in V]
    for (p,a),(q,b) in combinations(P,2):
        s={(1 if orient(p,q,r)>0 else -1)*(1 if c else -1) for r,c in P if r!=p and r!=q}
        if len(s)<=1 and a!=b: return True
    return False
f=os.path.join(os.path.dirname(os.path.abspath(__file__)),'regular_tables_private_hubs.json')
bad=0
for T in json.load(open(f)):
    P=[(F(a),F(b)) for a,b in T['points']]; s=[F(x) for x in T['height_at_0']]; d=[F(x) for x in T['speed']]
    n=len(P); G=[P[:4],P[4:8],P[8:]]
    ok=all(orient(*t)!=0 for t in combinations(P,3))
    ok&=all(separated(G[i],[p for j in range(3) if j!=i for p in G[j]]) for i in range(3))
    last=None; end=None
    for m,(i,j) in enumerate(T['members_in_time_order']):
        c=(i,4+j,8+m); lo,hi=None,None
        o=orient(*[P[v] for v in c])
        for v in range(n):
            if v in c: continue
            # height of v above the plane of the member = al + be*t > 0
            w=[orient(P[v],P[c[1]],P[c[2]])/o, orient(P[c[0]],P[v],P[c[2]])/o, orient(P[c[0]],P[c[1]],P[v])/o]
            al=s[v]-sum(x*s[k] for x,k in zip(w,c)); be=d[v]-sum(x*d[k] for x,k in zip(w,c))
            if be==0: ok&=al>0
            elif be>0: lo=-al/be if lo is None else max(lo,-al/be)
            else: hi=-al/be if hi is None else min(hi,-al/be)
        # open interval (lo,hi) of times; keep the infimum `last` of possible times
        if last is not None: lo=last if lo is None else max(lo,last)
        if hi is not None and lo is not None and lo>=hi: ok=False
        last=lo if lo is not None else last
    print(T['name'],'|',' '.join('%d%d'%tuple(x) for x in T['members_in_time_order']),'|','correct' if ok else 'WRONG'); bad+=not ok
sys.exit(bad)
