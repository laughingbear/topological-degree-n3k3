# direct exact check of the theorem: at every place (j,k), j-k even, 2<=j<=m-3, 1<=k<=m-4, seven folds of the P822 sphere have a positive cancelling combination; sets pairwise disjoint
from heights import *; import flint
SEV=[("A-2","B-1","B0"),("A-2","B0","C0"),("A-2","B0","C2"),("A-2","B2","C3"),("A0","C0","C1"),("B0","C0","C1"),("B2","B3","C3")]
OUT=[("C0","C2"),("B-1","C1"),("B-1","C3"),("B3","C2"),("B0","B2"),("A-2","A0"),("A-2","A0")]
def run(m,M=1):
    s=p822(m,2,0,None,M); T,R=s[3],s[4]; idx={x:n for n,x in enumerate(s[6])}; tr=defaultdict(list)
    for t in T:
        for x in t: tr[tuple(y for y in t if y!=x)].append(x)
    used=set(); places=0; dis=True
    for j in range(2,m-2):
        for k in range(1,m-3):
            i=j-k
            if i%2: continue
            g=lambda x: idx[(x[0],int(x[1:])+(i if x[0]=='A' else j if x[0]=='B' else k))]
            fs=[norm(g(x) for x in f) for f in SEV]; rel=[]
            for f,o in zip(fs,OUT):
                assert sorted(tr[f])==sorted(g(x) for x in o); x,y=tr[f]; five=[x,y]+list(f); c=[(-1)**a*idet([list(R[five[b]]) for b in range(5) if b!=a]) for a in range(5)]
                assert c[0]*c[1]>0; sg=1 if c[0]>0 else -1; rel.append({p:sg*v for p,v in zip(five,c)})
            cs=sorted(set(p for r in rel for p in r)); Mx=flint.fmpz_mat([[int(r.get(p,0)) for r in rel] for p in cs]); N,nul=Mx.nullspace(); assert nul==1
            v=[N[a,0] for a in range(7)]; assert all(x>0 for x in v) or all(x<0 for x in v)
            if used&set(fs): dis=False
            used|=set(fs); places+=1
    V=3*m; print('m',m,'M',M,'V',V,'places',places,'formula',((m-4)**2+((m-4)%2))//2,'all seven-fold sets certified; pairwise disjoint:',dis,'| folds',len(tr),'| at least broken / folds %.3f, /V^2 %.4f (1/18 = 0.0556), members %d'%(places/len(tr),places/V**2,m*m//2),flush=True)
for m,M in ((5,1),(6,1),(8,1),(10,2),(12,1),(12,9),(16,1),(24,1),(40,1)): run(m,M)
