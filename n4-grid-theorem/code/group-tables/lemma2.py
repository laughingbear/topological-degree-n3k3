# exact check of the gluing lemma (copies glued along roots, every other point in at most two members): builds the points by the formula and tests every member
from glue import *;from fractions import Fraction as F
def kern(rows,n):
    A=[[F(x) for x in r] for r in rows];piv=[];r=0
    for c in range(n):
        q=next((i for i in range(r,len(A)) if A[i][c]),None)
        if q is None:continue
        A[r],A[q]=A[q],A[r];d=A[r][c];A[r]=[x/d for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:g=A[i][c];A[i]=[x-g*y for x,y in zip(A[i],A[r])]
        piv.append(c);r+=1
    out=[]
    for f in [c for c in range(n) if c not in piv]:
        v=[F(0)]*n;v[f]=F(1)
        for i,c in enumerate(piv):v[c]=-A[i][f]
        out.append(v)
    return out
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def support(R,t):    # w: 0 on t, >0 elsewhere (sum of the two extreme ones)
    k=kern([R[i] for i in t],5);o=[(dot(k[0],R[p]),dot(k[1],R[p])) for p in range(len(R)) if p not in t]
    cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
    lo=next(a for a in o if all(cr(a,b)>=0 for b in o));hi=next(a for a in o if all(cr(a,b)<=0 for b in o))
    n=lambda a,s:(-a[1]*s,a[0]*s);sc=lambda a:a[0]*a[0]+a[1]*a[1]
    a,b=n(lo,F(1)),n(hi,F(-1));al,bl=F(1),F(int(1000*float(sc(lo)/sc(hi))**.5)+1,1000);c=(a[0]*al+b[0]*bl,a[1]*al+b[1]*bl)
    w=[c[0]*x+c[1]*y for x,y in zip(k[0],k[1])];assert all(dot(w,R[p])>0 for p in range(len(R)) if p not in t);return w
def solve(A,b):
    n=len(A);M=[list(map(F,r))+[F(x)] for r,x in zip(A,b)]
    for c in range(n):
        q=next(i for i in range(c,n) if M[i][c]);M[c],M[q]=M[q],M[c];d=M[c][c];M[c]=[x/d for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]:g=M[i][c];M[i]=[x-g*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
def check(Q,roots,t,seed=5):
    v,E,P=num(Q);R,m=realise(v,E,seed=seed,sec=30)
    e=[sum(R[p][k] for p in range(v)) for k in range(5)]
    j=max(range(5),key=lambda k:abs(e[k]));B=[[F(int(k==i)) for k in range(5)] for i in range(5) if i!=j]   # basis: 4 unit vectors, e
    def co(X):s=F(X[j],e[j]);return [X[i]-s*e[i] for i in range(5) if i!=j]+[s]
    C=[co(X) for X in R];pt=[c[:4] for c in C];h=[c[4] for c in C];Y=[]
    for T in E:
        w=support(R,T);we=dot(w,e);assert we>0;Y.append([-w[i]/we for i in range(5) if i!=j])
    for T,y in zip(E,Y):
        for p in range(v):assert (dot(y,pt[p])==h[p]) if p in T else dot(y,pt[p])<h[p]
    N=[kern([pt[p] for p in T],4)[0] for T in E];V={}
    rts=[P.index(r) for r in roots]
    for u in range(v):
        if u in rts:continue
        ts=[i for i,T in enumerate(E) if u in T];assert 1<=len(ts)<=2
        if len(ts)==2:
            a,b=ts;ks=kern([[x-z for x,z in zip(Y[a],Y[b])],[x-z for x,z in zip(N[a],N[b])]],4);vv=next(k for k in ks if dot(N[a],k)!=0)
        else:a=ts[0];vv=[F(int(k==0)) for k in range(4)];vv=vv if dot(N[a],vv)!=0 else [F(1)]*4
        s=1 if dot(N[a],vv)>0 else -1;mx=max(abs(x) for x in vv);sz=max(abs(x) for x in pt[u]);V[u]=([s*x*sz/mx for x in vv],a)
    for k in range(2,30):
        ep=F(1,4**k);X=[];name={}
        for r in rts:name[r,None]=len(X);X.append(pt[r]+[h[r]])
        for i in range(t):
            for u,(vv,a) in V.items():
                name[u,i]=len(X);X.append([x+ep*i*z for x,z in zip(pt[u],vv)]+[h[u]+ep*i*dot(Y[a],vv)+ep*ep*i*i*dot(N[a],vv)])
        ok=True
        for i in range(t):
            for j,T in enumerate(E):
                T2=[name[p,None] if p in rts else name[p,i] for p in T]
                z=max(range(4),key=lambda c:abs(N[j][c]));z=[F(int(c==z)) for c in range(4)]     # fourth vector, n(z) != 0
                y=solve([X[p][:4] for p in T2]+[z],[X[p][4] for p in T2]+[dot(Y[j],z)+2*ep*i*dot(N[j],z)])
                if not all(dot(y,X[p][:4])<X[p][4] for p in range(len(X)) if p not in T2):ok=False;break
            if not ok:break
        if ok:return 'points',len(X),'members',t*len(E),'eps 4^-%d'%k,'EXACT: common heights, by the functions of the proof'
    return 'no eps found'
print('half of the 15-point core, roots z s r:');[print('  copies',t,*check(C9,('z','s','r'),t),flush=True) for t in (2,5,10)]
print('triangle (6,3), roots x y:');print('  copies',12,*check(TRI,('x','y'),12),flush=True)
