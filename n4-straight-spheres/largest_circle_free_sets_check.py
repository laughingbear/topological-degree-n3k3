import sys, itertools
from z3 import *
def run(m,M,corner):
    q=4*(M+m); sc=q**(2*m)
    B=lambda j:(1,-(M+j),0,q**(2*j-1)); C=lambda k:(1,M+k,q**(2*k),0)
    A=lambda i:(0,0,sc,sc*q**(2*i) if i>=0 else sc//q**(-2*i))
    mem=[(j,k) for j in range(1,m+1) for k in range(1,m+1) if (j-k)%2==0 and (corner or not(m%2 and (j,k)==(m,1)))]
    cs=lambda t:{('A',t[0]-t[1]):A(t[0]-t[1]),('B',t[0]):B(t[0]),('C',t[1]):C(t[1])}
    bad=[]
    for T in itertools.combinations(mem,3):
        s=Solver(); Y=[RealVector('y%d'%i,4) for i in range(3)]; D=[cs(t) for t in T]
        ev=lambda y,p:Sum([y[i]*p[i] for i in range(4)])
        for i in range(3):
            for l in range(3):
                if i!=l:
                    for n,p in D[i].items():
                        s.add(ev(Y[i],p)==ev(Y[l],p) if n in D[l] else ev(Y[i],p)>ev(Y[l],p))
        r=s.check(); assert r!=unknown
        if r==unsat: bad.append(T)
    O=Optimize(); x={t:Bool('x_%d_%d'%t) for t in mem}
    for T in bad: O.add(Or([Not(x[t]) for t in T]))
    h=O.maximize(Sum([If(v,1,0) for v in x.values()])); assert O.check()==sat
    print(m,M,'with (m,1)' if corner else 'without',len(mem),len(bad),O.upper(h),3*m-6,flush=True)
for m,M in [(4,1),(5,1),(5,0),(6,1),(7,1),(7,0)]:
    for c in ([0,1] if m%2 else [0]): run(m,M,c)
