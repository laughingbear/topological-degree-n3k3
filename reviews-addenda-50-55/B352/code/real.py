from tr import *
import glob
def load(f):
    if f.endswith('.json'):
        d=json.load(open(f));F=lambda r:[Fr(z) for z in r]
        H=[F(h) for h in d[[k for k in d if k.startswith('hub')][0]]]
        return [F(r) for r in d['p']],[F(r) for r in d['q']],[[t/s,h/s] for s,t,h in H]
    L=[l.split() for l in open(f) if l.strip()];K,Q,R=map(int,L[0][:3]);L=[[Fr(z) for z in l] for l in L[1:]]
    return L[:K],L[K:K+Q],[l[:2] for l in L[K+Q:K+Q+R]]
def member(P,Q,H,m):
    k,j,x=m;p,q=P[k],Q[j];t,h=H[x]
    A,B,C=[p[i]+t*q[i] for i in range(3)];C-=h
    # line A v1+B v2+C=0, point + s*dir
    if A==0 and B==0: return None
    n=A*A+B*B;b=(-C*A/n,-C*B/n);d=(-B,A);lo,hi=None,None
    def con(a):  # a.v>0
        nonlocal lo,hi
        c0=a[0]*b[0]+a[1]*b[1]+a[2];c1=a[0]*d[0]+a[1]*d[1]
        if c1==0: return c0>0
        z=-c0/c1
        if c1>0: lo=z if lo is None else max(lo,z)
        else: hi=z if hi is None else min(hi,z)
        return True
    cs=[[a-b_ for a,b_ in zip(P[i],p)] for i in range(len(P)) if i!=k]+[[a-b_ for a,b_ in zip(Q[i],q)] for i in range(len(Q)) if i!=j]
    for y,(ty,hy) in enumerate(H):
        if y!=x: a=[-(p[i]+ty*q[i]) for i in range(3)];a[2]+=hy;cs.append(a)
    if not all(con(a) for a in cs): return None
    if lo is not None and hi is not None and lo>=hi: return None
    s=(lo+hi)/2 if None not in(lo,hi) else (lo+1 if lo is not None else (hi-1 if hi is not None else Fr(0)))
    v=(b[0]+s*d[0],b[1]+s*d[1]);assert all(a[0]*v[0]+a[1]*v[1]+a[2]>0 for a in cs) and A*v[0]+B*v[1]+C==0
    return v
def signs(T,P,Q,H):
    M=rays([r[:2] for r in P],[r[:2] for r in Q],[h[0] for h in H]);M=[[Fr(z) for z in r] for r in M]
    s={c:sgn(det([M[i] for i in c])) for c in itertools.combinations(range(T.n),4)}
    return s
def allm(P,Q,H): return [(k,j,x) for k in range(len(P)) for j in range(len(Q)) for x in range(len(H)) if member(P,Q,H,(k,j,x))]
def test(f,plus=True,rnd=random.Random(3)):
    P,Q,H=load(f);K,R=len(P),len(H);full=[(k,k+x,x) for k in range(K) for x in range(R)]
    am=allm(P,Q,H);have=[m for m in full if m in am]
    pl=all(a>0 and b>0 for a,b,_ in P) and all(a>0>b for a,b,_ in Q) and all(t>0 for t,_ in H)
    T=Track(K,R,plus=plus);moved=0
    for e in range(8,40,3):
        s=signs(T,P,Q,H)
        if all(s[c] for c in T.var): break
        P2,Q2,H2=[[[z*(1+Fr(rnd.randint(-10**6,10**6),10**(6+e))) for z in r[:-1]]+[r[-1]] for r in X] for X in (P,Q,H)]
        if set(allm(P2,Q2,H2))>=set(am): P,Q,H=P2,Q2,H2;moved=e
    s=signs(T,P,Q,H);assert all(s[c] for c in T.var)
    badc=[c for c,v in T.val.items() if v!=s[c]]
    sig={v:s[c] for c,v in T.var.items()}
    trk=T.broken(sig,[(k,K+j,K+T.Q+x) for k,j,x in have])
    alll=T.broken(sig,[(k,K+j,K+T.Q+x) for k,j,x in am])
    fullb=T.broken(sig)
    print(f.split('/')[-1],'%dx%d'%(K,R),'signs+',pl,'track members',len(have),'missing',[m for m in full if m not in have],'all true members',len(am),'moved',moved,'| wrong constants',len(badc),'broken by true track members',len(trk),'by all true members',len(alll),'by claimed full track',len(fullb),flush=True)
B='/home/claude/blitzC/'
if __name__=='__main__':
    test(B+'h11-ruleout/code/cert_diag_4_3.json',plus=False)
    for f in [B+'h11-ruleout/TRACK33.txt']+sorted(glob.glob(B+'h12-prover/out/s33_*.txt'))+sorted(glob.glob(B+'h10-build/p3/m43_*.txt'))+sorted(glob.glob(B+'h13-builder/a/m43_*.txt')): test(f)
