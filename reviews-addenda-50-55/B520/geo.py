# exact tests of Lemma 1*, 2*, Lemma 3 (runs), Lemma A (arcs), Thm 6 count. integers, plane, M3 (t=1), DIR or not
import random,sys,time
from fractions import Fraction as Fr
from collections import defaultdict
def conf(rng,n,m,dirn,tang):
    R=10**5
    if tang:   # pieces tangent to concave surfaces, so many cells visible
        def pt(s): 
            x=rng.uniform(-1,1);y=rng.uniform(-1,1);return (x,y,(x*x+y*y)*s)
    P=[];Q=[];X=[]
    if tang==0:
        P=[tuple(rng.randint(-R,R) for _ in range(3)) for _ in range(n)]
        Q=[tuple(rng.randint(-R,R) for _ in range(3)) for _ in range(n)]
        X=[tuple(rng.randint(-R,R) for _ in range(3)) for _ in range(m)]
    else:
        for L in (P,Q):
            for _ in range(n):
                x=rng.uniform(-1,1);y=rng.uniform(-1,1)
                L.append((int(R*x),int(R*y),int(R*(x*x+y*y)*tang)+rng.randint(-50,50)))
        for _ in range(m):
            x=rng.uniform(-1.4,1.4);y=rng.uniform(-1.4,1.4)
            X.append((int(R*x),int(R*y),int(R*(x*x+y*y)*tang*.5)+rng.randint(-50,50)))
    if dirn:
        lo=min(p[0] for p in P)+min(q[0] for q in Q); hi=max(x[0] for x in X)
        s=hi-lo+rng.choice([1,1000,R//2]);P=[(p[0]+s,p[1],p[2]) for p in P]
    return P,Q,X
def ev(a,v): return a[0]*v[0]+a[1]*v[1]+a[2]
def gx(P,Q,x,y):
    # east-graph: smallest v1 with f+g-w>=0 at height y : solve f+g=w : max over (p,q) of root
    best=None
    for p in P:
        for q in Q:
            c=p[0]+q[0]-x[0]; r=Fr(-( (p[1]+q[1]-x[1])*y+(p[2]+q[2]-x[2])),c)
            if best is None or r>best: best=r
    return best
def sweep(P,Q,X):
    n,m=len(P),len(X)
    lines={} # x -> list of (slope,icpt,p,q)  v1 = s*y+c
    for k,w in enumerate(X):
        L=[]
        for i,p in enumerate(P):
            for j,q in enumerate(Q):
                c=p[0]+q[0]-w[0]; assert c>0
                L.append((Fr(-(p[1]+q[1]-w[1]),c),Fr(-(p[2]+q[2]-w[2]),c),i,j))
        # upper envelope (max of lines) for each x, exact
        L.sort(key=lambda t:(t[0],t[1])); H=[]
        for l in L:
            if H and H[-1][0]==l[0]: H.pop()
            while len(H)>=2:
                a,b=H[-2],H[-1]
                # b useless if intersection(a,l) <= intersection(a,b)
                if (a[1]-l[1])*(b[0]-a[0])<=(a[1]-b[1])*(l[0]-a[0]): H.pop()
                else: break
            H.append(l)
        br=[(H[i][1]-H[i+1][1])/(H[i+1][0]-H[i][0]) for i in range(len(H)-1)]
        lines[k]=(H,br)
    # lower envelope of the convex g_k : go through all breakpoints + crossings
    ys=sorted(set(b for k in lines for b in lines[k][1]))
    import bisect
    def piece(k,y): # piece valid just right of y (y=None -> -inf)
        H,br=lines[k]; return H[0] if y is None else H[bisect.bisect_right(br,y)]
    cells=[None]+ys; out=[]
    for ci,y0 in enumerate(cells):
        y1=ys[ci] if ci<len(ys) else None
        act=[(piece(k,y0),k) for k in range(m)]
        # lower envelope of lines on (y0,y1)
        if y0 is None: cur=max(act,key=lambda t:(t[0][0],-t[0][1]))  # y->-inf: min value = largest slope
        else: cur=min(act,key=lambda t:(t[0][0]*y0+t[0][1],t[0][0]))
        y=y0
        while True:
            out.append((y,cur[0][2],cur[0][3],cur[1],cur[0]))
            best=None
            for l,k in act:
                if l[0]<cur[0][0]:
                    yy=(cur[0][1]-l[1])/(l[0]-cur[0][0])
                    if (best is None or yy<best[0]) and (y is None or yy>=y): best=(yy,(l,k))
            if best is None or (y1 is not None and best[0]>=y1): break
            y,cur=best
    # merge equal
    S=[out[0]]
    for o in out[1:]:
        if o[1:4]!=S[-1][1:4]: S.append(o)
    return S
def analyse(P,Q,X,ctl):
    S=sweep(P,Q,X); st={}
    arcs=1+sum(S[i][3]!=S[i-1][3] for i in range(1,len(S)))
    ev_=[] # wall crossings with order
    pts=[]
    for i in range(1,len(S)):
        y=S[i][0]; l=S[i][4]; v=(l[0]*y+l[1],y)
        a,b=S[i-1],S[i]
        if a[1]!=b[1]: ev_.append((i,'a',frozenset((a[1],b[1])),v))
        if a[2]!=b[2]: ev_.append((i,'b',frozenset((a[2],b[2])),v))
        pts.append((v,b[2]))
        if a[2]!=b[2]: pts.append((v,a[2]))
    # interior points
    for i in range(len(S)):
        y0=S[i][0];y1=S[i+1][0] if i+1<len(S) else None
        y=(y0+y1)/2 if y0 is not None and y1 is not None else (y1-1 if y0 is None and y1 is not None else (y0+1 if y0 is not None else Fr(0)))
        l=S[i][4]; pts.append(((l[0]*y+l[1],y),S[i][2]))
    aw=defaultdict(list);bw=defaultdict(list)
    for i,t,w,v in ev_: (aw if t=='a' else bw)[w].append((i,v))
    mr=0
    for w,A in aw.items():
        for z,B in bw.items():
            wd=''.join(t for _,t in sorted([(i,'a') for i,_ in A]+[(i,'b') for i,_ in B]))
            r=1+sum(wd[i]!=wd[i-1] for i in range(1,len(wd))); mr=max(mr,r)
    ck=[0,0,0,0]
    for w,A in aw.items():
        if len(A)<2: continue
        i1,i2=tuple(w); p=P[i1];ps=P[i2]
        lo=min(v[1] for _,v in A);hi=max(v[1] for _,v in A)
        d=(p[0]-ps[0],p[1]-ps[1],p[2]-ps[2])
        if d[0]==0: continue
        for v,q in pts:
            if lo<v[1]<hi:
                c=(Fr(-(d[1]*v[1]+d[2]))/d[0],v[1])
                if c[0]==v[0]: continue
                east=v[0]>c[0]
                val=max(ev(p,c)+ev(Q[q],c)-ev(x,c) for x in X)
                j=0 if east else 2
                ck[j]+=1
                if val>=0: ck[j+1]+=1
    return arcs,len(X),mr,ck,len(S)
if __name__=='__main__':
    T=float(sys.argv[1]);seed=int(sys.argv[2]);rng=random.Random(seed);t=time.time()
    tot=[0,0,0,0];mr=0;c=0;viol=0;tight=0;ma=0;pcs=0
    while time.time()-t<T:
        n=rng.randint(2,9);m=rng.randint(2,8);tg=rng.choice([0,.3,1,3])
        P,Q,X=conf(rng,n,m,True,tg)
        if tg: # random shear mixing y
            pass
        a,mm,r,ck,ln=analyse(P,Q,X,1);c+=1
        viol+=a>2*mm-1;tight+=a==2*mm-1;ma=max(ma,a);mr=max(mr,r);pcs=max(pcs,ln)
        tot=[u+v for u,v in zip(tot,ck)]
    print('configs',c,'arc viol',viol,'tight',tight,'maxarcs',ma,'max runs',mr,'max pieces',pcs,'east tests',tot[0],'fail',tot[1],'west control',tot[2],'fail',tot[3])
