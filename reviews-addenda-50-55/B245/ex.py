import sys,random,math,time
try:
    from gmpy2 import mpq as Q
except Exception:
    from fractions import Fraction as Q
def env(lines,h0,h1):  # lower envelope of (s,t,id): list of (id,s,t,ha,hb)
    h=h0; out=[]
    cur=min(lines,key=lambda l:(l[0]*h+l[1],l[0]))
    while True:
        nh=h1; nx=None
        for l in lines:
            if l[0]<cur[0]:
                x=(l[1]-cur[1])/(cur[0]-l[0])
                if x<nh or (x==nh and nx is not None and l[0]<nx[0]): nh=x;nx=l
        if nh>h: out.append((cur[2],cur[0],cur[1],h,nh))
        if nx is None: return out
        cur=nx;h=nh
def analyse(P,Pf,B,lam=None,allmem=True,nonflat=False):
    """P points; Pf flat points (first coord 0); sum point = P + lam*Pf; max convention.
    returns stats"""
    a=len(P); lam=lam or [Q(1)]*a
    st=dict(a=a,a1=len(Pf),N=len(B),rowmax=Q(0),chart={},viol=0,members=[],full={},hubviol=0,partial=0)
    for ch in (1,-1):
        for side in (1,-1):
            S=lambda v:(v[0]*side,v[1],v[2]*ch)
            p=[S(v) for v in P]; q=[S(v) for v in Pf]; b=[S(v) for v in B]
            order=sorted(range(a),key=lambda i:p[i][0]); idx={i:k+1 for k,i in enumerate(order)}
            al=[p[i][0] for i in order]; assert len(set(al))==a
            m=[sum(1 for x in al if x<bb[0]) for bb in b]
            assert all(bb[0] not in al for bb in b)
            # rows: upper envelope of q2 h+q3
            BIG=Q(10**6)
            rows=env([(-v[1],-v[2],j) for j,v in enumerate(q)],-BIG,BIG)
            tot=0; hubr={}
            for r,(j,_,_,h0,h1) in enumerate(rows):
                outer=r in(0,len(rows)-1)
                M={}
                for k,bb in enumerate(b):
                    R=[];L=[]
                    for i in range(a):
                        c=p[i]; D=c[0]-bb[0]
                        s=(bb[1]-c[1]-lam[i]*q[j][1])/D; t=(bb[2]-c[2]-lam[i]*q[j][2])/D
                        (R if D>0 else L).append((s,t,i) if D>0 else (-s,-t,i))
                    if not R: continue
                    def val(ls,h): return min(l[0]*h+l[1] for l in ls)
                    # R-L = val(R)+val(L) concave
                    f=(lambda h:val(R,h)+val(L,h)) if L else (lambda h:Q(1))
                    f0,f1=f(h0),f(h1)
                    e=None
                    if f0<0 or f1<0:
                        if not allmem: continue
                        e=env(R,h0,h1); eL=env(L,h0,h1)
                        bp=sorted({x[3] for x in e}|{x[4] for x in e}|{x[3] for x in eL}|{x[4] for x in eL})
                        fv=[f(x) for x in bp]
                        if max(fv)<=0: continue
                        lo,hi=None,None
                        for u in range(len(bp)):
                            if fv[u]>=0 and lo is None:
                                lo=bp[u] if u==0 else bp[u-1]+(bp[u]-bp[u-1])*(-fv[u-1])/(fv[u]-fv[u-1])
                            if fv[u]>=0: hi=bp[u] if u==len(bp)-1 or fv[u+1]>=0 else bp[u]+(bp[u+1]-bp[u])*fv[u]/(fv[u]-fv[u+1])
                        full=False
                    else: lo,hi=h0,h1; full=not outer; e=env(R,h0,h1)
                    segs=[]
                    for (i,s,t,ha,hb) in e:
                        ha=max(ha,lo);hb=min(hb,hi)
                        if ha>=hb: continue
                        A,Z=ha,hb
                        for kk,b2 in enumerate(b):
                            if kk==k: continue
                            # (b-b2).(s h+t,h,1)>0
                            u=(bb[0]-b2[0])*s+bb[1]-b2[1]; w=(bb[0]-b2[0])*t+bb[2]-b2[2]
                            if u==0:
                                if w<=0: Z=A;break
                            elif u>0: A=max(A,-w/u)
                            else: Z=min(Z,-w/u)
                            if A>=Z: break
                        if A>ha or Z<hb: full=False
                        if A<Z: segs.append((i,s,t,A,Z))
                    if segs:
                        if not full: st['partial']+=1
                        for (i,s,t,A,Z) in segs:
                            h=(A+Z)/2
                            st['members'].append((i,j,k,((s*h+t)*side,h,Q(ch)),full,ch,side))
                    if full and segs:
                        assert m[k] not in M,('2b',)
                        M[m[k]]=(k,[idx[x[0]] for x in segs])
                ms=sorted(M); nxt=dict(zip(ms,ms[1:]+[a]))
                rs=0
                for mm in ms:
                    k,cs=M[mm]
                    if not(min(cs)>mm and max(cs)<=nxt[mm]): st['viol']+=1
                    rs+=max(cs)-mm
                st['rowmax']=max(st['rowmax'],Q(rs,a) if a else 0); tot+=rs
            st['chart'][(ch,side)]=tot
    return st
def greedy(mem,tries=30,seed=0,filt=None):
    rnd=random.Random(seed); best=[]
    T=list({(i,j,k) for (i,j,k,*r) in mem if filt is None or filt(r)})
    T.sort()
    for _ in range(tries):
        rnd.shuffle(T);u=set();F=[]
        for (i,j,k) in T:
            c=((0,i,j),(1,i,k),(2,j,k))
            if any(x in u for x in c): continue
            u.update(c);F.append((i,j,k))
        if len(F)>len(best):best=F
    return best
def check(P,Pf,B,st,lam=None):
    lam=lam or [Q(1)]*len(P); bad=0
    dot=lambda y,v:sum(s*t for s,t in zip(y,v))
    for (i,j,k,y,*_) in st['members']:
        h=[dot(y,v) for v in Pf]; hj=max(h)
        K=[dot(y,v)+l*hj for v,l in zip(P,lam)]; g=[dot(y,v) for v in B]
        ok=h[j]==hj and h.count(hj)==1 and K[i]==max(K) and K.count(K[i])==1 and g[k]==K[i]==max(g) and g.count(g[k])==1
        bad+=not ok
    return bad
def report(name,P,Pf,B,lam=None,allmem=True,tries=30):
    t0=time.time(); st=analyse(P,Pf,B,lam,allmem); a,a1,N=st['a'],st['a1'],st['N']
    F=greedy(st['members'],tries); bd=4*math.sqrt(2*N*a*a1)+19*N
    # per hub/side reaches: family restricted to full pieces
    ff=max((len(greedy(st['members'],5,filt=lambda r,c=c,s=s:r[1] and r[2]==c and r[3]==s)) for c in(1,-1) for s in(1,-1)))
    print(f"{name}: a={a} a'={a1} N={N} edges={len(st['members'])} falseEdges={check(P,Pf,B,st,lam)} fam>={len(F)} bound={bd:.0f} sqrt={math.sqrt(N*a*a1):.0f} fullfam/chart-side={ff} (<= {math.sqrt(2*N*a*a1):.0f}) maxrow/a={float(st['rowmax']):.3f} max chartsum/aa'={max(st['chart'].values())/(a*a1):.3f} LemmaN viol={st['viol']} partial pairs={st['partial']} (<= {18*N}) {time.time()-t0:.0f}s",flush=True)
    return st
