# Theorem 2 steps 2,3 from the text: symbolic
from sympy import *
S,q,u,w=symbols('S q u w')
B=lambda d:Matrix([1,-d,0,q**(2*d-1)])
C=lambda d:Matrix([1,S+d,q**(2*d),0])
A0=Matrix([0,0,1,1]); A1=Matrix([0,0,1,q**-4])
P={'A0':A0,'A1':A1,**{f'B{d}':B(d) for d in range(-1,4)},**{f'C{d}':C(d) for d in range(4)}}
F=[(['A1','B-1','B0'],'C0','C2'),(['A1','B0','C0'],'B-1','C1'),(['A1','B0','C2'],'B-1','C3'),(['A1','B2','C3'],'B3','C2'),
(['A0','C0','C1'],'B0','B2'),(['B0','C0','C1'],'A1','A0'),(['B2','B3','C3'],'A1','A0')]
names=list(P)
def pos(e):
    n,d=fraction(together(e)); 
    p=Poly(expand(n.subs(q,2*S+u).subs(S,4+w)),u,w); pd=Poly(expand(d.subs(q,2*S+u).subs(S,4+w)),u,w)
    return all(c>0 for c in p.coeffs()) and p.eval((0,0))>0 and all(c>0 for c in pd.coeffs())
rows=[]
for s,x,y in F:
    five=[x,y]+s
    co=[(-1)**i*Matrix.hstack(*[P[n] for j,n in enumerate(five) if j!=i]).det() for i in range(5)]
    co=[factor(c) for c in co]
    # sign so that alpha>0 at S=4,q=16
    if co[0].subs({S:4,q:16})<0: co=[factor(-c) for c in co]
    assert simplify(sum((c*P[n] for c,n in zip(co,five)),zeros(4,1)))==zeros(4,1)
    print(x,y,s,'alpha=',co[0],' beta=',co[1],' pos:',pos(co[0]),pos(co[1]))
    rows.append([dict(zip(five,co)).get(n,0) for n in names])
R=Matrix(rows)
print('rank at S=5,q=28:',R.subs({S:5,q:28}).rank())
D0=S*q**2-S*q-1; D5=S*q**2-S*q+5*q**2-5*q-1; D1=q**2-q+1-S*(q-1); D2=q**2-2*q+2-S*(q-1); G=S*q**2-S*q-q**2+q-1; N=(q-1)*(q**2+1)
p1=S*q**4-S*q**3+4*q**4-4*q**3-q**2-2*q+2
p2=S**2*q**5-S**2*q**4+4*S*q**5-4*S*q**4-S*q**3-2*q**2+2*q-2
p6=S**2*q**7-2*S**2*q**6+S**2*q**5+4*S*q**7-8*S*q**6+2*S*q**5+S*q**4+2*S*q**3-2*S*q**2+2*S*q-S-3*q**5+8*q**3-7*q**2+6*q-3
p7=q**2-5*q+5-S*(q-1)
W=[q**6*N*D0*D1*D5*p1,q**6*N*D0*D2*D5*p2,q**5*(S+4)*N*D0*D1*G*D5,(S+5)*N*D0*D2*D1*G,q**3*N*D2*D1*G*D5,q**6*D2*G*D5*p6,q**4*D0*p7*D2*D1*G]
print('cancel with raw determinants:',[expand(simplify(sum(W[r]*R[r,c] for r in range(7)))) for c in range(len(names))])
print('factors positive:',{n:pos(e) for n,e in dict(D0=D0,D5=D5,D1=D1,D2=D2,G=G,N=N,p1=p1,p2=p2,p6=p6,p7=p7).items()})
for n,e in dict(D0=D0,D1=D1,D2=D2,p7=p7,p6=p6).items(): print(n,expand(e.subs(q,2*S+u).subs(S,4+w)))
# true kernel
K=R.subs({S:5,q:28}).T.nullspace(); print('kernel dim',len(K)); 
k=K[0]; ww=[t.subs({S:5,q:28}) for t in W]; print('ratios text/kernel',[ (Rational(a)/b)/(Rational(ww[0])/k[0]) for a,b in zip(ww,k)])
