from lib import *
import sympy as S, itertools
# (1) identities behind the reader's proof of V, W with free corners
xp,xP,xQ,xq=S.symbols('xp xP xQ xq'); A3=dict(zip('pPQq',S.symbols('b1:5')));A4=dict(zip('pPQq',S.symbols('c1:5')))
X=dict(p=xp,P=xP,Q=xQ,q=xq); T,z0=S.symbols('T z0')
vec={k:S.Matrix([X[k],-1,A3[k],A4[k]]) for k in 'pPQq'}
def bary(i,j,r): return (X[j]-X[r])/(X[j]-X[i]),(X[r]-X[i])/(X[j]-X[i])   # u_r=l u_i+m u_j
def ph(i,j,r):
    l,m=bary(i,j,r); f=lambda c:T*A3[c]-A4[c]; return S.expand(l*f(i)+m*f(j)-f(r))
c1=(xQ-xp)/(xQ-xP); c2=c1-1                      # u_p = c1 u_P - c2 u_Q
E=c1*vec['P']-c2*vec['Q']                         # the test vector E = c1 P - c2 Q
l,m=bary('P','q','Q'); 
f1=ph('p','Q','P'); f2=ph('P','q','Q')
hub=S.Matrix([0,0,1,T])
# a_v(T)=T v3 - v4 ;  claims:  a_{E-p} = -c1*Phi_{pQ;P} ;  E = (c1/l-c2) Q - (c1 m/l) q + (hub-line vector with a = (c1/l) Phi_{Pq;Q})
g1=(E-vec['p']); g2=E-((c1/l-c2)*vec['Q']-(c1*m/l)*vec['q'])
print('identity 1:',S.simplify(g1[0]),S.simplify(g1[1]),S.simplify(T*g1[2]-g1[3]+c1*f1))
print('identity 2:',S.simplify(g2[0]),S.simplify(g2[1]),S.simplify(T*g2[2]-g2[3]-(c1/l)*f2))
print('c1/l-c2 =',S.factor(c1/l-c2),' c1*m/l =',S.factor(c1*m/l),' c2 =',S.factor(c2))
# (2) test: V and W in random free position when both Phi increase and have the zeros the lemma needs
def circle(Ts,C):  # no common heights for the three triangles seen alone
    Cs={k:C[k] for t in Ts for k in t}
    k=4; d=[[z3.Real('d%d_%d'%(i,j)) for j in range(4)] for i in range(2)]; s=z3.Solver()
    D={(0,1):d[0],(1,2):d[1],(0,2):[a_+b_ for a_,b_ in zip(*d)]}
    for (i,j),v in D.items():
        for c in set(Ts[i])|set(Ts[j]):
            e=ldot(v,C[c]); s.add(e==0 if c in Ts[i] and c in Ts[j] else (e<0 if c in Ts[i] else e>0))
    return s.check()==z3.unsat
random.seed(31); R=lambda n=40:F(random.randint(-n,n),4)
res={}
for name in 'VW':
    n=bad=tr=pf=0; neg=[0,0]
    while tr<60000 and n<250:
        tr+=1
        xs=sorted(random.sample(range(-40,40),4)); C={k:(F(x,4),F(-1),R(),R()) for k,x in zip('pPQq',xs)}
        C['s']=(R(),F(random.choice([-1,1])),R(),R())
        A,O,e,a_,B=sorted(random.sample(range(-30,30),5)); 
        if name=='W': B,a_,e,O,A=A,O,e,a_,B
        A,O,e,a_,B=[F(x,4) for x in(A,O,e,a_,B)]
        f1=lambda t:Phi(C['p'],C['Q'],C['P'],t); f2=lambda t:Phi(C['P'],C['q'],C['Q'],t)
        inc=f1(F(1))>f1(F(0)) and f2(F(1))>f2(F(0))
        ok=inc and ((f2(O)>0 and f1(a_)<0) if name=='V' else (f2(O)<0 and f1(a_)>0))
        C.update(e=(0,0,1,e),O=(0,0,1,O),a=(0,0,1,a_))
        Ts=[('O','P','Q'),('e','p','q'),('a','P','s')]
        if ok: n+=1; bad+=not circle(Ts,C)
        elif neg[0]<250: neg[0]+=1; neg[1]+=circle(Ts,C)
    print(name,'cases',n,'not a circle',bad,'| control without the conditions: circles',neg[1],'of',neg[0],flush=True)
# (3) T7: 5-space, P961 (III): group a flat (3-dim span in R^6), hubs on a line of the 4-space picture
n=4
C={**{('a',x):(x*x,-2*x,0,1,0,0) for x in range(n)},**{('b',y):(y*y,0,-2*y,0,1,0) for y in range(n)},**{('c',z):(z*z,2*z,2*z,1,1,2) for z in range(-2*(n-1),1)}}
C={k:tuple(map(F,v)) for k,v in C.items()}
T5=[(('a',i),('b',j),('c',-i-j)) for i in range(n) for j in range(n)]
Y=[tuple(map(F,(1,i,j,i*i,j*j,i*j))) for i in range(n) for j in range(n)]
assert all((dot(y,C[c])==0)==(c in t) and dot(y,C[c])>=0 for y,t in zip(Y,T5) for c in C)
print('5-space faces',len(T5),'ranks of the three groups',[S.Matrix([list(map(int,v)) for k,v in C.items() if k[0]==g]).rank() for g in 'abc'])
# view: hubs a_x = (x^2,-2x,.,1): v = a_0 + 2 a_1-like point; coordinates e3,e5,e6 = quotient (u), W=span(e1,e2,e4)
x0,x1=C[('a',0)],C[('a',1)]; v=tuple(p+2*q_ for p,q_ in zip(x0,x1))   # (2,-4,0,3,0,0)
Bs=S.Matrix([[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],list(map(int,C[('a',2)])),list(map(int,x1)),list(map(int,v))]).T
inv=Bs.inv(); D={k:[F(int(q_.p),int(q_.q)) for q_ in inv*S.Matrix([int(t) for t in c])] for k,c in C.items()}
kept=[t for t in T5 if t[0][1]>=2]
print('kept hubs (u1,u2,u3,x,t):',[tuple(map(str,D[('a',x)][:5])) for x in range(2,n)])
print('v positive on all witnesses:',all(dot(y,v)>0 for y in Y))
rays={k:tuple(w[:5]) for k,w in D.items() if not(k[0]=='a' and k[1]<2)}
print('kept faces have common heights over a hub LINE in R^5:',common(kept,rays) is not None)
cnt=0
for t in T5:
    for r in C:
        if r[0]=='a' or r in t: continue
        M=S.Matrix([[S.Rational(str(q_)) for q_ in rays[c][:3]] for c in(t[1],t[2],r)])
        cnt+= M.det()==0
print('third corners whose direction lies even in the PLANE of u_p,u_q:',cnt,'(Rule R never applies if 0)')
