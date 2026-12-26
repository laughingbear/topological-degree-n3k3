import json, numpy as np, sympy as sp
from fractions import Fraction as F
from itertools import combinations
from scipy.optimize import linprog
found=json.load(open('p7.json'))
ev=lambda f,p: sum(a*b for a,b in zip(f,p))
for P0,_ in found:
    P=[tuple(F(str(x)) for x in p) for p in P0]; Pf=np.array(P0); ms=[(3*i,3*i+1,3*i+2) for i in range(4)]
    cop=sum(sp.Matrix([list(map(lambda x: sp.Rational(x.numerator,x.denominator),P[i])) for i in q]).det()==0 for q in combinations(range(12),4))
    # triples: rational affine functions
    ok=True; Afs={}
    for tr in combinations(range(4),3):
        A=[]
        for j in tr:
            for i in tr:
                if i!=j:
                    for c in ms[i]:
                        row=np.zeros(13); row[4*tr.index(j):4*tr.index(j)+4]=Pf[c]; row[4*tr.index(i):4*tr.index(i)+4]-=Pf[c]; row[12]=1; A.append(row)
        c=np.zeros(13);c[12]=-1
        r=linprog(c,A_ub=np.array(A),b_ub=np.zeros(len(A)),bounds=[(-1000,1000)]*12+[(0,1)],method='highs')
        f=[[F(x).limit_denominator(10**7) for x in r.x[4*k:4*k+4]] for k in range(3)]; Afs[tr]=f
        ok&=all(ev(f[a],P[c])<ev(f[b],P[c]) for a in range(3) for b in range(3) if a!=b for c in ms[tr[b]])
    # four: exact Farkas certificate
    var=[(j,c) for j in range(4) for c in range(12) if c not in ms[j]]
    E=[[F(0)]*len(var) for _ in range(16)]
    for k,(j,c) in enumerate(var):
        for r in range(4): E[4*j+r][k]+=P[c][r]; E[4*(c//3)+r][k]-=P[c][r]
    Ef=np.array([[float(x) for x in r] for r in E])
    r=linprog(np.random.default_rng(1).uniform(1,2,len(var)),A_eq=np.vstack([Ef,np.ones(len(var))]),b_eq=[0]*16+[1],bounds=[(0,None)]*len(var),method='highs-ds')
    S=[k for k in range(len(var)) if r.x[k]>1e-9]
    M=sp.Matrix([[sp.Rational(E[i][k].numerator,E[i][k].denominator) for k in S] for i in range(16)])
    ns=M.nullspace(); cert=len(ns)==1 and (all(x>0 for x in ns[0]) or all(x<0 for x in ns[0]))
    print("coplanar 4-sets",cop,"every three exact:",ok,"| four contradictory, exact certificate:",cert,"support",len(S))
    # bodies with m=6: T_i + one small triangle on one side near the centroid; check every three bodies exactly by the page's formula
    good=True
    eps=None
    N=[];copy=[]
    for i in range(4):
        a,b,c=[P[q][:3] for q in ms[i]]
        u=[y-x for x,y in zip(a,b)];v=[y-x for x,y in zip(a,c)]
        nn=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]); l=(*nn,-ev(nn,a)); N.append(l)
        g=[sum(z)/3 for z in zip(a,b,c)]; d=F(1,10**6)
        import random; random.seed(i)
        copy.append([tuple([g[r]+d*(nn[r]+F(random.randint(-50,50),100)) for r in range(3)]+[F(1)]) for _ in range(3)])
        assert all(ev(l,p)>0 for p in copy[-1])
    for tr,f in Afs.items():
        pts=[];fun=[]
        for k,i in enumerate(tr):
            l=N[i]; hM=F(1); cs=10*hM/min(ev(l,p) for p in copy[i])
            e=F(1,10**9)
            # inner heights: T_i height 1, function 1-cs*l ; copy height 0 , function 0 + C l is not needed: heights 0, function 0
            f1=[a+e*(b-cs*c) for a,b,c in zip(f[k],(0,0,0,1),l)]; f2=list(f[k])
            for q in ms[i]: pts.append((P[q],ev(f[k],P[q])+e*hM,(k,0)))
            for p in copy[i]: pts.append((p,ev(f[k],p),(k,1)))
            fun+=[((k,0),f1),((k,1),f2)]
        for name,g in fun:
            for p,h,o in pts:
                d=h-ev(g,p); good&= (d==0) if o==name else d>0
    print("   bodies m=6 (8 members, 24 points): every three bodies have exact common heights:",good)
