# exact tests for NEXT.md: hubs (t,w) with w affine, common direction (1,0): p1+t q1-w1>0 for all triples. Random configurations, fractions.
import random,sys,time,collections;from fractions import Fraction as F
ev=lambda r,z:r[0]*z[0]+r[1]*z[1]+r[2]
def trace(P,Q,X,y0,y1):
    comb=lambda i,j,k:tuple(P[i][r]+X[k][0]*Q[j][r]-X[k][1][r] for r in range(3))
    # Gamma at height y0: min over hubs of max over (p,q) of the zero
    best=None
    for k in range(len(X)):
        r=max((-(c[1]*y0+c[2])/c[0],i,j) for i in range(len(P)) for j in range(len(Q)) for c in [comb(i,j,k)])
        if best is None or r[0]<best[0]:best=(r[0],r[1],r[2],k)
    x,i,j,k=best;y=y0;W=[]
    while y<y1:
        c=comb(i,j,k);dx=-c[1]/c[0];b=(y1-y,None)
        def tryit(val,sl,tag):
            nonlocal b
            if sl<0:
                s=val/-sl
                if s<b[0]:b=(s,tag)
        for r in range(len(P)):
            if r!=i:d=[P[r][m]-P[i][m] for m in range(3)];tryit(ev(d,(x,y)),d[0]*dx+d[1],(0,r))
        for r in range(len(Q)):
            if r!=j:d=[Q[r][m]-Q[j][m] for m in range(3)];tryit(ev(d,(x,y)),d[0]*dx+d[1],(1,r))
        for r in range(len(X)):
            if r!=k:d=comb(i,j,r);tryit(-ev(d,(x,y)),-(d[0]*dx+d[1]),(2,r))
        assert b[0]>=0
        W.append(((i,j,k),(x+dx*b[0]/2,y+b[0]/2),(x+dx*b[0],y+b[0]),b[1]))
        x+=dx*b[0];y+=b[0]
        if b[1] is None:break
        if b[1][0]==0:i=b[1][1]
        elif b[1][0]==1:j=b[1][1]
        else:k=b[1][1]
    return W
def check(P,Q,X,W,m3):
    st=collections.Counter();fw=collections.defaultdict(list);gw=collections.defaultdict(list)
    for (m,_,e,t) in W:
        if t and t[0]==0:fw[tuple(sorted((m[0],t[1])))].append(e)
        if t and t[0]==1:gw[tuple(sorted((m[1],t[1])))].append(e)
    # Lemma 1': a, b, a' ; b in cell q EAST of W -> all hubs negative for (p,q) at c. and the same with f,g exchanged
    for walls,A,B,o in ((fw,P,Q,1),(gw,Q,P,0)):
        for (i,_),L in walls.items():
            if len(L)<2:continue
            D=(L[-1][0]-L[0][0])/(L[-1][1]-L[0][1])
            for (m,v,_,_) in W:
                if L[0][1]<v[1]<L[-1][1]:
                    c=(L[0][0]+(v[1]-L[0][1])*D,v[1])
                    if v[0]<=c[0]:continue
                    q=B[m[o]];p=A[i];st['lemma1']+=1
                    for t,w in X:
                        s=ev(p,c)+t*ev(q,c) if o==1 else ev(q,c)+t*ev(p,c)
                        assert s-ev(w,c)<0,'LEMMA FAILS'
    mr=0
    for x in fw.values():
        for z in gw.values():
            s=sorted([(a[1],0) for a in x]+[(a[1],1) for a in z]);mr=max(mr,1+sum(a[1]!=b[1] for a,b in zip(s,s[1:])))
    arcs=1+sum(1 for w in W if w[3] and w[3][0]==2);assert mr<=10
    if m3:assert arcs<=2*len(X)-1,'ARCS'
    return st['lemma1'],mr,arcs
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]));T=time.time();tot=0;h=collections.Counter();ha=collections.Counter();nc=0;cells=0
    R=lambda s:F(rng.randint(-1000,1000),1000)*s
    while time.time()-T<float(sys.argv[2]):
        n=rng.randint(4,14);m3=rng.random()<.7;kf,kg=F(rng.randint(2,30),10),F(rng.randint(2,30),10);nar=F(1,rng.choice([1,3,10]))
        # tangent planes of concave roofs -k/2|v|^2 ; roof of k follows f+g, disturbed; add big slope in x to f so that the direction (1,0) works
        def tan(k,a):
            v=(R(nar),R(1));return (-k*v[0]+a,-k*v[1],k*(v[0]**2+v[1]**2)/2+R(F(1,rng.choice([20,200,2000]))))
        big=rng.choice([0,1,3])*(kf+kg)*nar
        P=[tan(kf,big) for _ in range(n)];Q=[tan(kg,F(0)) for _ in range(n)]
        X=[(F(1) if m3 else F(rng.randint(50,200),100),None) for _ in range(n)]
        X=[(t,tan(kf+t*kg,F(0))) for t,_ in X]
        lo=min(p[0] for p in P)+min(t*min(q[0] for q in Q) for t,_ in X)-max(w[0] for _,w in X)
        if lo<=0:P=[(p[0]-lo+F(1,rng.choice([10,100])),p[1],p[2]) for p in P]
        W=trace(P,Q,X,F(-3,2),F(3,2));a,mr,ar=check(P,Q,X,W,m3);tot+=a;h[mr]+=1;ha[(m3,ar>2*n-1)]+=1;nc+=1;cells+=len(W)
    print('configs',nc,'cells',cells,'Lemma 1 checks',tot,'max runs',dict(sorted(h.items())),'(M3?, arcs>2n-1)',dict(ha))
