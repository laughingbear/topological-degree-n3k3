# B381 own exact check of a real-height data file (Form 2 of CP). Fractions/whole numbers only.
import sys, json, itertools, time
from fractions import Fraction as F
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def orient(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def D(z,h,i,j,k,v):
    # det [[x,y,1,h]] rows i,j,k,v, expanded along the last column
    rows=[(z[a][0],z[a][1],1) for a in (i,j,k,v)]; hh=[h[a] for a in (i,j,k,v)]
    tot=0
    for r in range(4):
        minor=det3(*[rows[x] for x in range(4) if x!=r])
        tot+=(-1)**(r+3)*hh[r]*minor
    return tot
def interval(z,s,t,i,j,k,m):
    o=orient(z[i],z[j],z[k]); assert o!=0
    L=F(0); U=F(1)
    for v in range(m):
        if v in (i,j,k): continue
        a=F(D(z,s,i,j,k,v),o); b=F(D(z,t,i,j,k,v),o)   # value at theta: a+theta*(b-a), must be >0
        if b-a>0: L=max(L,-a/(b-a))
        elif b-a<0: U=min(U,a/(a-b))
        elif a<=0: return None
        if L>=U: return None
    return (L,U)
def mis(nodes,adj):
    best=[0,None]
    idx={t:n for n,t in enumerate(nodes)}
    A=[0]*len(nodes)
    for x in nodes:
        for y in adj[x]: A[idx[x]]|=1<<idx[y]
    def rec(P,cur,chosen):
        if cur+bin(P).count('1')<=best[0]: return
        if P==0: best[0]=cur; best[1]=list(chosen); return
        bv=-1;bd=-1;Q=P
        while Q:
            v=(Q&-Q).bit_length()-1; Q&=Q-1
            d=bin(A[v]&P).count('1')
            if d<=1:
                chosen.append(v); rec(P&~A[v]&~(1<<v),cur+1,chosen); chosen.pop(); return
            if d>bd: bd=d;bv=v
        chosen.append(bv); rec(P&~A[bv]&~(1<<bv),cur+1,chosen); chosen.pop()
        rec(P&~(1<<bv),cur,chosen)
    rec((1<<len(nodes))-1,0,[])
    return best[0]
for fn in sys.argv[1:]:
    t0=time.time()
    d=json.load(open(fn)); m=d['m']; z=[tuple(p) for p in d['z']]; s=d['s']; t=d['t']
    assert len(z)==len(s)==len(t)==m and all(isinstance(x,int) for p in z for x in p) and all(isinstance(x,int) for x in s+t)
    # strictly convex position, corners in counterclockwise cyclic order
    for i,j,k in itertools.combinations(range(m),3): assert orient(z[i],z[j],z[k])>0, "not convex ccw"
    iv={}
    for tri in itertools.combinations(range(m),3):
        r=interval(z,s,t,*tri,m)
        if r is not None: iv[tri]=r
    occ=set(iv)
    fam=[tuple(sorted(x)) for x in d['family']]
    assert len(set(fam))==len(fam)
    missing=[x for x in fam if x not in occ]
    pairs={}
    clash=[]
    for x in fam:
        for p in itertools.combinations(x,2):
            if p in pairs: clash.append((pairs[p],x))
            pairs[p]=x
    # sanity: at the midpoint of every gap between consecutive breakpoints the alive triangles form a triangulation
    bps=sorted(set([F(0),F(1)]+[e for r in iv.values() for e in r]))
    okT=True
    for a,b in zip(bps,bps[1:]):
        th=(a+b)/2
        alive=[x for x,(L,U) in iv.items() if L<th<U]
        if len(alive)!=m-2: okT=False
        # the triangles must tile: every non-side edge in exactly two triangles, sides in one
        cnt={}
        for x in alive:
            for p in itertools.combinations(x,2): cnt[p]=cnt.get(p,0)+1
        for (u,v),c in cnt.items():
            side=(v-u) in (1,m-1)
            if c!=(1 if side else 2): okT=False
    adj={x:[y for y in occ if y!=x and len(set(x)&set(y))>=2] for x in occ}
    opt=mis(sorted(occ),adj) if len(occ)<=70 else None
    print('%s: m=%d |Occ|=%d (file says %s) family=%d all occur=%s no shared pair=%s; triangulation at all %d gap midpoints=%s; own max packing of Occ=%s  %.1fs'%(
        fn.split('/')[-1],m,len(occ),d.get('occ_size'),len(fam),not missing,not clash,len(bps)-1,okT,opt,time.time()-t0))
    if missing: print('   MISSING:',missing)
    if clash: print('   CLASH:',clash)
    if fn.endswith('r2_m10.json'):
        for x in fam: print('   member',x,'alive for theta in (%.6f, %.6f)'%(float(iv[x][0]),float(iv[x][1])))
