from sympy import *
S,q,u,w=symbols('S q u w')
B=lambda d:(1,-d,0,q**(2*d-1)); C=lambda d:(1,S+d,q**(2*d),0)
A0=(0,0,1,1); Ap=(0,0,1,q**-4)
P={'A0':A0,"A'":Ap,**{'B%d'%d:B(d) for d in range(-1,4)},**{'C%d'%d:C(d) for d in range(0,4)}}
F=[(("A'",'B-1','B0'),('C0','C2')),(("A'",'B0','C0'),('B-1','C1')),(("A'",'B0','C2'),('B-1','C3')),(("A'",'B2','C3'),('B3','C2')),(('A0','C0','C1'),('B0','B2')),(('B0','C0','C1'),("A'",'A0')),(('B2','B3','C3'),("A'",'A0'))]
det=lambda L:Matrix([P[a] for a in L]).det()
D0=S*q**2-S*q-1;D5=S*q**2-S*q+5*q**2-5*q-1;D1=q**2-q+1-S*(q-1);D2=q**2-2*q+2-S*(q-1);G=S*q**2-S*q-q**2+q-1;N=(q-1)*(q**2+1)
W=[q**6*N*D0*D1*D5*(S*q**4-S*q**3+4*q**4-4*q**3-q**2-2*q+2),
q**6*N*D0*D2*D5*(S**2*q**5-S**2*q**4+4*S*q**5-4*S*q**4-S*q**3-2*q**2+2*q-2),
q**5*(S+4)*N*D0*D1*G*D5,(S+5)*N*D0*D2*D1*G,q**3*N*D2*D1*G*D5,
q**6*D2*G*D5*(S**2*q**7-2*S**2*q**6+S**2*q**5+4*S*q**7-8*S*q**6+2*S*q**5+S*q**4+2*S*q**3-2*S*q**2+2*S*q-S-3*q**5+8*q**3-7*q**2+6*q-3),
q**4*D0*(q**2-5*q+5-S*(q-1))*D2*D1*G]
rows=[]
for s,(x,y) in F:
    # a x + b y = sum g s : coefficients by cofactors; normalise a>0
    s1,s2,s3=s
    a=det((y,s1,s2,s3)); b=-det((x,s1,s2,s3))
    g=[-det((x,y,s2,s3))*-1, 0,0]
    # relation: det expansion sum over five vectors
    L=[x,y,s1,s2,s3]; co=[(-1)**i*det([L[j] for j in range(5) if j!=i]) for i in range(5)]
    n0=co[0].subs({S:6,q:20}); sg=1 if n0>0 else -1
    co=[factor(sg*c) for c in co]
    rows.append(dict(zip(L,co))); print(s,x,y,'outer',co[0],'|',co[1])
for name in P:
    print(name, simplify(sum(W[i]*rows[i].get(name,0) for i in range(7))))
ok=lambda e: all(c>=0 for c in Poly(expand(e.subs(q,2*S+u).subs(S,4+w)),u,w).coeffs()) and expand(e.subs(q,2*S+u).subs(S,4+w)).subs({u:0,w:0})>0
for i,x in enumerate(W): 
    fs=[f for f,_ in factor_list(x)[1]]; print(i+1,[ok(f if f.subs({S:6,q:20})>0 else -f) for f in fs], x.subs({S:6,q:20})>0)
