# (1) M3 test against an LP written separately; (2) P flat: hubs p -> t near -1 (sign of t), exact (PP)-type test with t<0 allowed
import sys; sys.path.insert(0,'/home/claude/cone/B462')
import test_link as T, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
T.rnd.seed(77); bad=n=0
for kind,m,reps in [('box',4,6),('sphere',5,6),('grid1',3,15),('grid2',4,15),('hubs=sums',4,15)]:
    for _ in range(reps):
        P,Q,B=T.inst(kind,m); geo,strict=T.m3_members(P,Q,B)
        S=[(T.add(p,q),(i,j)) for i,p in enumerate(P) for j,q in enumerate(Q)]
        for c,(i,j) in S:
            for k,b in enumerate(B):
                others=[z for z,l in S if l!=(i,j)]+[z for r,z in enumerate(B) if r!=k]
                sc=max(1,max(abs(float(x)) for z in others+[c,b] for x in z)); f=lambda z:[float(x)/sc for x in z]+[1]
                A=[[-x for x in f(z)]+[1] for z in others]   # w.z+e>=s, max s
                r=linprog([0]*4+[-1],A_ub=A,b_ub=[0]*len(A),A_eq=[f(c)+[0],f(b)+[0]],b_eq=[0,0],bounds=[(-1,1)]*4+[(None,None)])
                lp=r.status==0 and -r.fun>1e-9; n+=1
                if lp!=((i,j,k) in strict): bad+=1
print('strict M3 members, own test against scipy LP: cases',n,'disagree',bad)
# (2)
kept=tot=0; ts=set()
def ppany(p,q,k,Pt,Qt,X):  # same test without the assertion t>0
    import types
    src=T.pp_member
    g=dict(T.__dict__); code=open('/home/claude/cone/B462/test_link.py').read().split('def pp_member')[1].split('\ndef ')[0]
    exec('def pp_member'+code.replace('    assert t>0\n',''),g); return g['pp_member'](p,q,k,Pt,Qt,X)
for _ in range(12):
    H,Q,F=T.inst('sphere',6)[2],T.inst('sphere',6)[1],T.inst('sphere',6)[0]
    P=[(x/2,y/2,z/2) for x,y,z in H]; B=[(2*x,2*y,2*z) for x,y,z in F]
    geo,st=T.m3_members(P,Q,B); eps=Fr(1,10**12)
    # y1'=y1, y2'=y2-y1: p=(1,-1+eps p1; p) hub, b=(1,0;b), p'=(0,1;p'). eta1'=eta3, eta2'=eta1-(y2'+y1')/eps, eta3'=eta2
    X=[(-1+eps*p[0],p[1]) for p in P]; ts|={t<0 for t,_ in X}
    Bt=[(b[2],b[0]-1/eps,b[1]) for b in B]; Qt=[(q[2],q[0]-1/eps,q[1]) for q in Q]
    ng=lambda L:[(a,b,-c) for a,b,c in L]
    for i,j,k in st:
        tot+=1; kept+= (ppany(k,j,i,Bt,Qt,X) is True) or (ppany(k,j,i,ng(Bt),ng(Qt),[(t,-h) for t,h in X]) is True)
print('P flat: members',tot,'found as members of f + t g - h with t near -1:',kept,'t<0 always:',ts)
