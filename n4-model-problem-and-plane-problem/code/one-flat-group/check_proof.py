"""Checks every algebraic / logical step of the hand proof of Lemma V (REPORT.md), and the symmetries V->W,V',W'.
sympy: identities.  z3: each logical step, 'unsat' = negation impossible.  Part D: whole lemmas in raw coordinates."""
import sympy as sp, z3, time
al,be,si,rho,t,x,chi,z,e=sp.symbols('alpha beta sigma rho t x chi zeta eta')
P=sp.Matrix(sp.symbols('p1:5')); Q=sp.Matrix(sp.symbols('q1:5'))
# u_p' = al u_p + be u_q' ; u_q' = si u_p' + rho u_q ; third and fourth coordinates of p',q' are free
P1=sp.Matrix(sp.symbols('pp1:5')); Q1=sp.Matrix(sp.symbols('qq1:5'))
k=1-be*si
sol={P1[i]:(al*P[i]+be*rho*Q[i])/k for i in (0,1)}; sol.update({Q1[i]:(si*al*P[i]+rho*Q[i])/k for i in (0,1)})
P1=P1.subs(sol); Q1=Q1.subs(sol)
Z=lambda v: sp.simplify(v)==0
assert all(Z(P1[i]-al*P[i]-be*Q1[i]) and Z(Q1[i]-si*P1[i]-rho*Q[i]) for i in (0,1))
a=lambda c:t*c[2]-c[3]
F=si*a(P1)+rho*a(Q)-a(Q1); G=al*a(P)+be*a(Q1)-a(P1); H=al*a(P)+be*rho*a(Q)-k*a(P1)
d=lambda c:z*c[0]+e*c[1]-x*t*c[2]+x*c[3]          # chi = x t : d vanishes on the hub line at time t
S=be*d(Q1)-d(P1)
I={ 'I0 H=G+beta F':H-G-be*F,
 'I1 si d(p1)+rho d(q)-d(q1)=-xF':si*d(P1)+rho*d(Q)-d(Q1)+x*F,
 'I2 al d(p)+be d(q1)-d(p1)=-xG':al*d(P)+be*d(Q1)-d(P1)+x*G,
 'I3 al d(p)+be rho d(q)-(1-be si)d(p1)=-xH':al*d(P)+be*rho*d(Q)-k*d(P1)+x*H,
 'I4 si S=-(1-be si)d(q1)+rho d(q)+xF':si*S+k*d(Q1)-rho*d(Q)-x*F,
 'I5 S=-al d(p)-xG':S+al*d(P)+x*G}
for n,v in I.items(): assert Z(sp.expand(v)),n; print('identity ok  ',n)
R=z3.Real
def unsat(name,*c,timeout=120000):
    s=z3.Solver(); s.set('timeout',timeout); s.add(*c); t0=time.time(); r=s.check()
    if name.startswith('whole'): open('whole_'+name.split()[2].strip(',').replace("'",'p')+'.smt2','w').write('(set-logic QF_NRA)\n'+s.to_smt2())
    print(f'{str(r):7}{name}  ({time.time()-t0:.2f}s)',flush=True); return r
pos=lambda *v:[w>0 for w in v]
A_,B_,S_,R_=map(R,'al be si rho'.split())
P_=pos(A_,B_,S_,R_)
f0,f1,g0,g1=map(R,'f0 f1 g0 g1'.split()); Ff=lambda t:f0+f1*t; Gf=lambda t:g0+g1*t; Hf=lambda t:Gf(t)+B_*Ff(t)
s1,t1,t2,s2=map(R,'s1 t1 t2 s2'.split())
dp,dq,dp1,dq1,X,Fv,Gv,Hv=map(R,'dp dq dp1 dq1 X Fv Gv Hv'.split())
ok=[]
# step 0: 1-beta sigma>0 from the half plane (second coordinate of all u is <0; write positive values y)
yp,yq,yp1,yq1=map(R,'yp yq yp1 yq1'.split())
ok.append(unsat('step 0: 1-be si>0',*P_,*pos(yp,yq,yp1,yq1),yp1==A_*yp+B_*yq1,yq1==S_*yp1+R_*yq,1-B_*S_<=0))
kk=1-B_*S_
i1=S_*dp1+R_*dq-dq1==-X*Fv; i2=A_*dp+B_*dq1-dp1==-X*Gv; i3=A_*dp+B_*R_*dq-kk*dp1==-X*Hv
ok.append(unsat('step 1: pair A-O => F>0',*P_,X>0,i1,dp1==0,dq<0,dq1>0,Fv<=0))
ok.append(unsat('step 2: pair a-B => G<0',*P_,X>0,i2,dp1<0,dp>0,dq1>0,Gv>=0))
ok.append(unsat('step 3: d12 => H(t1)<0',*P_,kk>0,X>0,i3,dp1<0,dp>0,dq>0,Hv>=0))
ok.append(unsat('step 4: d23 => H(t2)>0',*P_,kk>0,X>0,i3,dp1>0,dp<0,dq<0,Hv<=0))
ok.append(unsat('step 5: => F(t1)>0 and G(t2)<0',*P_,s1<t1,t1<t2,t2<s2,Ff(s1)>0,Gf(s2)<0,Hf(t1)<0,Hf(t2)>0,z3.Or(Ff(t1)<=0,Gf(t2)>=0)))
SS=R('S')
ok.append(unsat('step 6: S(d12)>0',*P_,kk>0,X>0,S_*SS==-kk*dq1+R_*dq+X*Fv,dq1<0,dq>0,Fv>0,SS<=0))
ok.append(unsat('step 7: S(d23)>0',*P_,X>0,SS==-A_*dp-X*Gv,dp<0,Gv<0,SS<=0))
ok.append(unsat('step 8: S(d13)<0',*P_,SS==B_*dq1-dp1,dp1==0,dq1<0,SS>=0))
assert all(r==z3.unsat for r in ok); print('ALL STEPS CONFIRMED')
# Part D: whole lemmas, raw coordinates, all unknown. frame p'=(1,0,0,0), q'=(0,1,0,0)
def whole(name,order):
    T={h:R('t'+h) for h in 'AOeaB'}; o=[T[h] for h in order]
    p=[R(f'p{i}') for i in range(4)]; q=[R(f'q{i}') for i in range(4)]; w=[R(f'w{i}') for i in range(4)]
    C={'p':p,'q':q,"p'":[1,0,0,0],"q'":[0,1,0,0],'*':w}
    third="p'" if name in 'VW' else "q'"
    tri={'A':["p'",'q'],'O':["p'","q'"],'e':['p','q'],'a':[third,'*'],'B':['p',"q'"]}
    c=[o[i]<o[i+1] for i in range(4)]+[p[0]>0,p[1]<0,q[0]<0,q[1]>0,p[0]*q[1]-p[1]*q[0]>0]
    def D(i,j,tag):
        if T[i] is not None and order.index(i)>order.index(j): i,j=j,i
        v=[R(f'd{tag}{m}') for m in range(4)]      # d=(v0,v1,-v2,v3)
        val=lambda c_:v[0]*c_[0]+v[1]*c_[1]-v[2]*c_[2]+v[3]*c_[3]
        out=[v[3]*T[i]-v[2]<0,v[3]*T[j]-v[2]>0]
        for m in set(tri[i])|set(tri[j]):
            y=val(C[m]); out.append(y==0 if m in tri[i] and m in tri[j] else (y<0 if m in tri[i] else y>0))
        return v,out
    three=[h for h in order if h in 'Oea']; v12,c12=D(three[0],three[1],'x'); v23,c23=D(three[1],three[2],'y'); v13,c13=D(three[0],three[2],'z')
    c+=c12+c23+c13+[v13[m]==v12[m]+v23[m] for m in range(4)]
    prs=[('A','O'),('a','B')] if name in 'VW' else [('B','O'),('a','A')]
    for n,(i,j) in enumerate(prs): c+=D(i,j,'k%d'%n)[1]
    return unsat(f'whole Lemma {name}, order {order}, pairs used {prs}',*c)
import sys
if 'whole' in sys.argv:
    whole('V','AOeaB'); whole('W','BaeOA')
    whole("V'",'AaeOB'); whole("W'",'BOeaA')
