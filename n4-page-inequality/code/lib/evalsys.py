"""independent evaluation of a page system (H, q_k): x, sumP, tau-, tau+, m (ray definition), criterion check"""
import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rq import det4, sg, dot, add, sc, lk, Deg, cross3
import random
def evaluate(H,Q,x=None):
    n=len(H); V=lambda i:H[i%n]; X=(3,-7,11,5)
    D=lambda k,y: det4(V(k),Q[k],V(k+1),y)
    P=[0]*n
    for k in range(n):
        den=sg(det4(V(k),V(k+1),Q[k],X))
        for l in range(n):
            if l in ((k-1)%n,k,(k+1)%n): continue
            d0,d1=D(k,V(l)),D(k,V(l+1))
            if d0==0 or d1==0: raise Deg
            if d0*d1<0:
                c=add(sc(abs(d1),V(l)),sc(abs(d0),V(l+1)))
                t=sg(det4(V(k),V(k+1),c,X))*den
                if t==0: raise Deg
                if sg(det4(V(k),V(k+1),V(l),V(l+1)))>0 and t>0: P[k]+=1
    a=[sg(D(k,V(k-1))) for k in range(n)]; b=[sg(D(k,V(k+2))) for k in range(n)]
    tm=sum(a[k]>0>b[k] for k in range(n)); tp=sum(a[k]<0<b[k] for k in range(n))
    inc=[]; crit_ok=True
    for k in range(n):
        Nk=cross3(V(k),Q[k],V(k+1)); Nm=cross3(V(k-1),Q[(k-1)%n],V(k)); g=cross3(Nk,Nm,V(k))
        t1=sg(det4(V(k),V(k+1),g,X))*sg(det4(V(k),V(k+1),Q[k],X))
        t2=sg(det4(V(k-1),V(k),g,X))*sg(det4(V(k-1),V(k),Q[(k-1)%n],X))
        if 0 in (t1,t2): raise Deg
        inc.append(t1!=t2); crit_ok &= ((t1==t2)==(b[(k-1)%n]==a[k]))
    if x is None:
        r=random.Random(5); M=10**12
        K=[tuple(-M*c+r.randint(-10**6,10**6) for c in v) for v in H]; x=lk(H,K,(12345,-6789,1011,-1213))
    return dict(x=x,SP=sum(P),P=P,tau_m=tm,tau_p=tp,m=sum(inc),crit_ok=crit_ok,
                word=' '.join(('+' if a[k]>0 else '-')+('+' if b[k]>0 else '-') for k in range(n)))
