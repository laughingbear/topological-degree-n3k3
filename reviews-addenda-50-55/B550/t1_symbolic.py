import sympy as S, z3
p=S.symbols('p1:5');q=S.symbols('q1:5');r=S.symbols('r1:5');t=S.symbols('t')
D=p[0]*q[1]-p[1]*q[0]; l=(r[0]*q[1]-r[1]*q[0])/D; m=(p[0]*r[1]-p[1]*r[0])/D
a=lambda c:t*c[2]-c[3]
Phi=l*a(p)+m*a(q)-a(r)
print('Phi*det(u_p,u_q)-det(A,p,q,r) =',S.simplify(S.expand(S.cancel(Phi*D)-S.Matrix([[0,0,1,t],p,q,r]).det())))
# planar fact, all unknown (normalised u=(x,-1))
xs=z3.Reals('xp xp1 xq1 xq'); as_=z3.Reals('ap ap1 aq1 aq')
def P(i,j,r): # sign of Phi_{ij;r}, i<r<j ; multiplied by (x_j-x_i)>0
    return (xs[j]-xs[r])*as_[i]+(xs[r]-xs[i])*as_[j]-(xs[j]-xs[i])*as_[r]
for sg in (1,-1):
    s=z3.Solver(); s.add(xs[0]<xs[1],xs[1]<xs[2],xs[2]<xs[3],sg*P(0,3,2)>0,sg*P(1,3,2)<0,sg*P(0,2,1)<0); print('planar fact sign',sg,s.check())
# Lemma N' and M' as polynomial statements, using only Rule R: 'Phi>0 somewhere in open (t,h)' <=> max at ends >0
def Phit(X,A3,A4,i,j,r,T): 
    f=lambda c:T*A3[c]-A4[c]
    return (X[j]-X[r])*f(i)+(X[r]-X[i])*f(j)-(X[j]-X[i])*f(r)
def rule(X,A3,A4,i,j,r,t,h,later): 
    u,v=Phit(X,A3,A4,i,j,r,t),Phit(X,A3,A4,i,j,r,h)
    return z3.Or(u>0,v>0) if later else z3.Or(u<0,v<0)
X=z3.Reals('x0:4'.replace('0:4','0 x1 x2 x3')); A3=z3.Reals('b0 b1 b2 b3');A4=z3.Reals('c0 c1 c2 c3')
e,A,B,h,g,k1,k2,k3=z3.Reals('e A B h g k1 k2 k3')
base=[X[i]<X[i+1] for i in range(3)]+[e<h,h<=g,g<B,h<A]
R=lambda i,j,r,t,H,l:rule(X,A3,A4,i,j,r,t,H,l)
main=[R(0,3,2,e,h,True),R(1,3,2,A,h,False),R(0,2,1,B,g,False)]
extra=[z3.And(k1<e,R(0,3,2,e,k1,False)),z3.And(k2>A,R(1,3,2,A,k2,True)),z3.And(k3>B,R(0,2,1,B,k3,True))]
import itertools
for sub in itertools.product([0,1],repeat=3):
    s=z3.Solver(); s.set('timeout',60000); s.add(base+main+[x for x,b in zip(extra,sub) if b]); 
    print("N' with extra hubs (q' before e, q' after A, p' after B) =",sub,s.check(),flush=True)
