from sympy import *
S,q=symbols('S q',positive=True)
P={}
for d in (-1,0,2,3): P['b%d'%d]=Matrix([1,-d,0,q**(2*d-1)])
for d in (0,1,2,3): P['k%d'%d]=Matrix([1,S+d,q**(2*d),0])
P['A0']=Matrix([0,0,1,1]); P['A1']=Matrix([0,0,1,q**-4])
F=[(('A1','b-1','b0'),('k0','k2')),(('A1','b0','k0'),('b-1','k1')),(('A1','b0','k2'),('b-1','k3')),(('A1','b2','k3'),('b3','k2')),(('A0','k0','k1'),('b0','b2')),(('b0','k0','k1'),('A1','A0')),(('b2','b3','k3'),('A1','A0'))]
D0=S*q**2-S*q-1;D5=S*q**2-S*q+5*q**2-5*q-1;D1=q**2-q+1-S*(q-1);D2=q**2-2*q+2-S*(q-1);G=S*q**2-S*q-q**2+q-1;N=(q-1)*(q**2+1);L=q**2-5*q+5-S*(q-1)
w=[q**6*N*D0*D1*D5*(S*q**4-S*q**3+4*q**4-4*q**3-q**2-2*q+2),
q**6*N*D0*D2*D5*(S**2*q**5-S**2*q**4+4*S*q**5-4*S*q**4-S*q**3-2*q**2+2*q-2),
q**5*(S+4)*N*D0*D1*G*D5,(S+5)*N*D0*D2*D1*G,q**3*N*D2*D1*G*D5,
q**6*D2*G*D5*(S**2*q**7-2*S**2*q**6+S**2*q**5+4*S*q**7-8*S*q**6+2*S*q**5+S*q**4+2*S*q**3-2*S*q**2+2*S*q-S-3*q**5+8*q**3-7*q**2+6*q-3),
q**4*D0*L*D2*D1*G]
tab=[(D2/q**3,G/q**4),(D1/q**4,G/q**4),((S*q**2-S*q+2*q**2-2*q-1)/q,D2/q**3),(L,q**2*D5),(q**2-3*q+3-S*(q-1),D0/q),(D0/q,D1/q**4),(q**3*(q**2-6*q+6-S*(q-1)),q**2*D5)]
names=list(P); rows=[]
sub={S:4,q:16}
for n,(tr,ou) in enumerate(F):
    vs=list(tr)+list(ou); row={}
    for i,v in enumerate(vs):
        oth=[P[u] for u in vs if u!=v]
        row[v]=factor((-1)**i*Matrix.hstack(*oth).det())
    sg=sign(row[ou[0]].subs(sub)); 
    row={k:factor(sg*x) for k,x in row.items()}
    print(n+1,[simplify(row[ou[i]]/(q+1)-tab[n][i])==0 for i in (0,1)], [factor(row[t]/(q+1)) for t in tr] , [row[ou[i]].subs(sub)>0 for i in (0,1)])
    rows.append(row)
print('sum',[simplify(sum(w[n]*rows[n].get(v,0) for n in range(7))) for v in names])
cols=['A0','A1','b-1','b0','b2','k0']
M=Matrix([[rows[n].get(v,0) for v in cols] for n in range(6)])
d=factor(M.det()); print(d)
print('claim ratio',factor(d/(q**-5*(q-1)**2*(q+1)**7*D0*D1*D2*G*L)))
o,u=symbols('o u')
for X in [D0,D1,D2,D5,G,N,L,w[0],w[1],w[5]]:
    pp=Poly(expand(X.subs(q,2*S+u).subs(S,4+o)),o,u); print(min(pp.coeffs())>=0, pp.eval((0,0)))
