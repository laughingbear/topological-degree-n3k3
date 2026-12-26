# halving: every pair (p,q) separated exactly once, each p,q in 2 configurations a step, every configuration has signs (+)
import random
from fractions import Fraction as Fr
from collections import Counter
def ang(g): # key of the line through 0 (projective), exact: slope ordering, half (0,pi)
    x,y=g; 
    if y<0 or (y==0 and x<0): x,y=-x,-y
    return Fr(-x,y) if y else Fr(-10**9)
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def plus(P,Q):
    # exist d: d.p>0>d.q and e: e.p>0,e.q>0  <=> all of P u -Q, resp. P u Q, in an open half plane
    def half(S): 
        for s in S:   # s extreme: all others on det>=0 side, none opposite
            if all(det(s,t)>0 or (det(s,t)==0 and s[0]*t[0]+s[1]*t[1]>0) for t in S): return True
        return False
    return half(P+[(-a,-b) for a,b in Q]) and half(P+Q)
rng=random.Random(5)
for T in range(200):
    n=rng.randint(2,30); m=rng.randint(2,30); seen=set(); L=[]
    while len(L)<n+m:
        g=(rng.randint(-99,99),rng.randint(-99,99))
        if g==(0,0) or ang(g) in seen: continue
        seen.add(ang(g)); L.append(g)
    P=L[:n]; Q=sorted(L[n:],key=ang); sep=Counter(); blocks=[(Q,P)]
    sg=lambda g: (g[1]>0 or (g[1]==0 and g[0]>0))
    for step in range(6):
        nb=[]; use=Counter(); nc=0
        for q,p in blocks:
            h=len(q)//2; q1,q2=q[:h],q[h:]
            if not q2: nb.append((q,p)); continue
            c=ang(q2[0]); p1=[z for z in p if ang(z)<c]; p2=[z for z in p if ang(z)>c]
            for A,B in ((p1,q2),(p2,q1)):
                for s in (True,False):
                    for t in (True,False):
                        a=[z for z in A if bool(sg(z))==s]; b=[z for z in B if bool(sg(z))==t]; nc+=1
                        for z in a: use['p',z]+=1
                        for z in b: use['q',z]+=1
                        if a and b: assert plus(a,b)
                        for z in a:
                            for w in b: sep[z,w]+=1
            nb+=[(q1,p1),(q2,p2)]
        assert max(use.values(),default=0)<=2 and nc<=4*2**(step+1); blocks=nb
        rest=sum(len(a)*len(b) for a,b in blocks); assert rest<=n*(m/2**(step+1)+1) and rest+len(sep)==n*m
    assert max(sep.values(),default=1)==1
print('halving ok')
