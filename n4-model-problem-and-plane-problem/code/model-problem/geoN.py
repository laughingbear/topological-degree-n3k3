# explicit M3 configuration with hubs in one plane, any N: EXACT check. p_l=y/Y^2-2x/Y, q_l=same with x->1-x, Y=4*8^i; p=0,p^=M x; q=0,q^=M(1-x)
# hubs (t=1) w_j=(4/5)y/y_j^2-(9/5)/y_j, y_j=8^j. bundles: S walls near x=0 (x<0) and near x=1 (x>1)
import sys;from fractions import Fraction as F
N=int(sys.argv[1]);S=int(sys.argv[2]);d=F(1,10**6*8**N)
ev=lambda r,z:r[0]*z[0]+r[1]*z[1]+r[2]
yj=[F(8)**j for j in range(N)];Yl=[4*y for y in yj]
mir=lambda r:(-r[0],r[1],r[2]+r[0])
bun=[(F(0),F(0),F(0))]
for r in range(S):  # wall r at x=-r d, slope grows by e each time
    e=F(1,10**3);a=bun[-1];bun.append((a[0]+e,F(0),a[2]+e*r*d))
P=bun+[(-2/Y,1/Y**2,F(0)) for Y in Yl];Q=[mir(p) for p in P]
X=[(F(0),F(4,5)/y**2,-F(9,5)/y) for y in yj]
f=lambda z:min(ev(p,z) for p in P);g=lambda z:min(ev(q,z) for q in Q)
def seg(a,b,test,k=0):  # subdivision
    if test(a,b):return 1
    assert k<14;c=((a[0]+b[0])/2,(a[1]+b[1])/2);return seg(a,c,test,k+1)+seg(c,b,test,k+1)
arg=lambda T,z:min(T,key=lambda r:ev(r,z))
lo,hi=-S*d,1+S*d
for j,y in enumerate(yj):   # U row covered by the single hub j (F_j concave: ends suffice), R row: all hubs < 0
    w=X[j]
    for x in (lo,hi):z=(x,y);assert f(z)+g(z)>ev(w,z)
    def R(a,b):
        m=((a[0]+b[0])/2,a[1]);p=arg(P,m);q=arg(Q,m)
        return all(ev(p,z)+ev(q,z)<min(ev(v,z) for v in X) for z in (a,b))
    seg((lo,2*y),(hi,2*y),R)
# walls active along |rows|: consecutive bundle pieces both minimal at x=-r d for y in [1,2 y_N]
for r in range(S):
    for y in (F(1),2*yj[-1]):
        for T,x in ((P,-r*d),(Q,1+r*d)):z=(x,y);m=min(ev(p,z) for p in T);assert ev(T[r],z)==m==ev(T[r+1],z)
# on each wall between U row j and R row j: who is on the border?
own=0
for r in range(S):
    for j,y in enumerate(yj):
        for x in (-r*d,1+r*d):
            h=lambda t:max((f((x,t))+g((x,t))-ev(v,(x,t)),i) for i,v in enumerate(X))
            a,b=y,2*y
            for _ in range(30):
                c=(a+b)/2
                if h(c)[0]>=0:a=c
                else:b=c
            own+=h(a)[1]==j
print('N',N,'S',S,'sizes',len(P),len(Q),len(X),'rows certified; border point on the way up belongs to hub j in',own,'of',2*S*N,'; sum over hubs of min(p-changes,q-changes) >=',N*S,'; n^2 =',max(len(P),len(X))**2)
