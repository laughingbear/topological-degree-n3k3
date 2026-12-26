"""Gate: real 3 x 3 tracks must break no rule (signs + all sat); P822's rays must break circle rules only; 11 of 12 files."""
import sys; from om import *; from lp import load
from fractions import Fraction as F
def signs(o,rays):
    ax=[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]; A=rays+ax; M=[None]*(o.nv+1); bad=0
    for v in range(1,o.nv+1):
        d=detsgn([A[i] for i in o.key[v]]); assert d!=0; M[v]=d>0
    for c,z in o.val.items():
        if z in('T','F',0) : 
            d=detsgn([A[i] for i in c]); bad+= (d>0)!=(z=='T') if z!=0 else d!=0
    r=o.S.solve(assumptions=[v if M[v] else -v for v in range(1,o.nv+1)])
    return M,bad,r
import random
def jig(L,rn,e): return [[z*(1+F(rn.randint(-10**6,10**6),10**6)*e) for z in r[:2]]+list(r[2:]) for r in L]
def rays(P,Q,X,sh): 
    return [[p[0],p[1],-1,0] for p in P]+[[q[0],q[1],0,-1] for q in Q]+[[0,0,-1,-X[sh.index(x)][0]] for x in range(len(X))]
if __name__=='__main__':
    o={}
    for fn,sh in [('../../h11-ruleout/TRACK33.txt','012')]+[('../../h10-build/p3/m33_%d.txt'%i,'012') for i in (1,2,3)]+[('../out/s33_%s.txt'%s,s[:3]) for s in ('012_1','012_2','021_1','021_2','102_1')]+[('../../h10-build/p3/m34_%d.txt'%i,'0123') for i in (1,2,5,11,12,13)]:
        P,Q,X=load(fn); k=(len(P),len(X)); sh=[int(z) for z in sh]
        from lp import T,track
        ms=track(k[0],k[1],sh); base=[m for m in ms]; rn=random.Random(1)
        for e in (F(1,10**6),F(1,10**9),F(1,10**12),F(1,10**15)):
            P2,Q2=jig(P,rn,e),jig(Q,rn,e); X2=[[x[0]*(1+F(rn.randint(-10**6,10**6),10**6)*e/1000)]+x[1:] for x in X]
            full=T([p[:2] for p in P2],[q[:2] for q in Q2],[x[0] for x in X2],ms).ok(ms)
            if full or k!=(3,3): break
        P,Q,X=P2,Q2,X2; o.setdefault(k,OM(*k)); s=o[k]
        M,bad,r=signs(s,rays(P,Q,X,sh)); v=s.violated(M,9)
        print(fn,sh,'moved by',float(e),'all members together (exact):',full,'|','wrong constants',bad,'sign rules ok',r,'violated 6-ray rules',len(v),'shortest',min(map(len,v),default=None),flush=True)
