# Theorem 1 (helper 7): exact, both in the plane and as faces in R^5
from fractions import Fraction as Fr
def build(a):
    e=Fr(1,4*a+1)
    P=[(Fr(1,2*i),Fr(0),Fr(i,2)) for i in range(1,a+1)]
    Q=[(Fr(-1),-2*e*e*j,e*e*j*j) for j in range(1,a+1)]
    mu=Fr(1,1000*a**3); R=Fr(10**9)*a**6
    def B(r): return ((Fr(-2*r)+mu,Fr(1)),(Fr(2*r)/e**2,-1/e**2))
    def shift(c,r):
        b=B(r); g=(R*(c[0]*b[0][0]+c[1]*b[1][0]),R*(c[0]*b[0][1]+c[1]*b[1][1]))
        return (g[0],g[1],c[2]-g[0]*r-g[1]*r*r)
    PP=[shift(c,r) for r in range(1,a+1) for c in P]
    QQ=[shift(c,r) for r in range(1,a+1) for c in Q]
    T=[Fr(i)+e*j for i in range(1,a+1) for j in range(1,a+1)]
    X=[(1/(2*t),t/2) for t in T]
    mem=[]
    for r in range(1,a+1):
        b=B(r); det=b[0][0]*b[1][1]-b[0][1]*b[1][0]
        for i in range(1,a+1):
            for j in range(1,a+1):
                w=(Fr(i*i)+2*i*e*j,Fr(j))
                u=((b[1][1]*w[0]-b[0][1]*w[1])/det/R,(-b[1][0]*w[0]+b[0][0]*w[1])/det/R)
                mem.append(((r-1)*a+i-1,(r-1)*a+j-1,(i-1)*a+j-1,(r+u[0],r*r+u[1])))
    return PP,QQ,X,mem
if __name__=="__main__":
  for a in range(1,7):
    P,Q,X,mem=build(a)
    ev=lambda c,v:c[0]*v[0]+c[1]*v[1]+c[2]
    vec=[(1,0)+p for p in P]+[(0,1)+q for q in Q]+[(1,x[0],0,0,x[1]) for x in X]
    n=a*a; ok=True; rest={}
    for (p,q,x,v) in mem:
        f=ev(P[p],v); g=ev(Q[q],v); y=(-f,-g,v[0],v[1],1)
        val=[sum(s*t for s,t in zip(y,w)) for w in vec]
        ok&=[k for k in range(3*n) if val[k]==0]==[p,n+q,2*n+x] and min(val)>=0
        rest.setdefault(x,set()).add((y[0],y[1]))
    S=lambda k:len({tuple(m[i] for i in k) for m in mem})
    print(a,len(mem),ok,"pairs distinct",S((0,1))==S((0,2))==S((1,2))==len(mem),"levels per hub",max(map(len,rest.values())),"bound",round(2*(2*n*n*n)**.5+2*n,1),flush=True)
