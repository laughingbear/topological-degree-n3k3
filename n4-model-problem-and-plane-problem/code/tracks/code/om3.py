"""Sign patterns of determinants for the K x R track, all hub orders at once.
Unknowns: sign of det of every 4 of the rays (p, q, hubs, 4 axis rays). Rules: 3-term Grassmann-Pluecker; signs (+); pair and circle
rules on every 6 rays (added when violated). UNSAT = no such track."""
import itertools, random, sys, time
from pysat.solvers import Solver
PR=2**31-1
def detsgn(M):   # exact integer determinant
    from fractions import Fraction as F
    M=[[F(x) for x in r] for r in M]; d=F(1); n=len(M)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return 0
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
class OM:
    def __init__(s,K,R,plus=True,axes=True,sh=None):
        s.K,s.R=K,R; nq=K+R-1; s.nr=K+nq+R; s.N=s.nr+(4 if axes else 0)
        s.name=['p%d'%i for i in range(K)]+['q%d'%i for i in range(nq)]+['x%d'%i for i in range(R)]+['E1','E2','E3','E4']
        s.mem=[(k,K+k+x,K+nq+x) for x in range(R) for k in range(K)]
        rn=random.Random(5)
        def rays():
            L=[[rn.randint(1,99999),rn.randint(1,99999),-1,0] for _ in range(K)]+[[rn.randint(1,99999),-rn.randint(1,99999),0,-1] for _ in range(nq)]
            return L+[[0,0,-1,-rn.randint(1,99999)] for _ in range(R)]+[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]
        A,B=rays(),rays(); s.val={}; s.nv=0; s.key=[None]
        for c in itertools.combinations(range(s.N),4):
            a=detsgn([A[i] for i in c]); b=detsgn([B[i] for i in c])
            if a==0 and b==0: s.val[c]=0
            elif plus and sum(i>=s.nr for i in c)>=3: assert (a>0)==(b>0); s.val[c]='T' if a>0 else 'F'
            else: s.nv+=1; s.val[c]=s.nv; s.key.append(c)
        s.S=Solver(name='cadical153'); s.ncl=0; s.cert=[]; s.skip=()
        for ab in itertools.combinations(range(s.N),2):
            rest=[i for i in range(s.N) if i not in ab]
            for c,d,e,f in itertools.combinations(rest,4):
                T=[s.prod(ab+(c,d),ab+(e,f),1),s.prod(ab+(c,e),ab+(d,f),-1),s.prod(ab+(c,f),ab+(d,e),1)]
                T=[t for t in T if t]
                if not T: continue
                assert len(T)>1
                # not all products of one sign
                for sg in (1,-1):
                    ch=[]
                    for (l1,l2,z) in T: ch.append([(l1,l2 if z*sg>0 else -l2),(-l1,-l2 if z*sg>0 else l2)])
                    for pick in itertools.product(*ch): s.add([-l for pr in pick for l in pr])
    def lit(s,seq):
        """literal (int), or 'T','F', or 0 for det(seq)>0"""
        o=sorted(seq); inv=sum(1 for i in range(4) for j in range(i) if seq[j]>seq[i]); v=s.val[tuple(o)]
        if v==0: return 0
        if v in ('T','F'): v=10**9 if v=='T' else -10**9
        return -v if inv%2 else v
    def prod(s,a,b,z):
        x,y=s.lit(a),s.lit(b)
        return (x,y,z) if x and y else None
    def add(s,cl):
        c=set()
        for l in cl:
            if l==10**9: return
            if l==-10**9: continue
            if -l in c: return
            c.add(l)
        s.S.add_clause(sorted(c)); s.ncl+=1
    def sgn(s,l,M):
        if l==0: return 0
        if abs(l)==10**9: return 1 if l>0 else -1
        return 1 if (l>0)==M[abs(l)] else -1
    def gale(s,E,i,j):    # literal for det(g_i,g_j)>0, i,j positions in E
        if i==j: return 0
        a,b=min(i,j),max(i,j); v=s.val[tuple(E[k] for k in range(6) if k not in (a,b))]
        if v==0: return 0
        if v in ('T','F'): v=10**9 if v=='T' else -10**9
        if (a+b)%2: v=-v
        return v if i<j else -v
    def violated(s,M,per=2):
        out=[]
        for E in itertools.combinations([i for i in range(s.nr) if s.name[i] not in s.skip],6):
            G=[[s.gale(E,i,j) for j in range(6)] for i in range(6)]
            V=[[s.sgn(G[i][j],M) for j in range(6)] for i in range(6)]
            offs={frozenset(k for k in range(6) if E[k] not in m) for m in s.mem}
            offs=[o for o in offs if not any(z<o for z in offs)]
            al={}      # (s,sigma) -> best premise list
            for o in offs:
                for c in range(6):
                    for sg in (1,-1):
                        L=[]; ok=True; strict=False
                        for r in o:
                            v=V[c][r]*sg
                            if v<0: ok=False;break
                            if v>0: strict=True; L.append(G[c][r]*sg)
                        if ok and strict and (len(L)<len(al.get((c,sg),[0]*99))): al.setdefault((c,sg),[]); al[(c,sg)]=L
                # note: for a pair the two members must differ; same member cannot allow both signs with strictness on the same ray
            f=[]
            for c in range(6):
                if (c,1) in al and (c,-1) in al: f.append((al[(c,1)]+al[(c,-1)],[(c,1),(c,-1)]))
            ks=list(al)
            for a,b,c in itertools.combinations(ks,3):
                if len({a[0],b[0],c[0]})<3: continue
                x=V[a[0]][b[0]]*a[1]*b[1]; y=V[b[0]][c[0]]*b[1]*c[1]; z=V[c[0]][a[0]]*c[1]*a[1]
                if x and x==y==z:
                    f.append((al[a]+al[b]+al[c]+[G[a[0]][b[0]]*a[1]*b[1]*x,G[b[0]][c[0]]*b[1]*c[1]*x,G[c[0]][a[0]]*c[1]*a[1]*x],[a,b,c]))
            f=[(sorted(set(l for l in z if l!=10**9)),E,w) for z,w in f]; f.sort(key=lambda z:len(z[0]))
            out+=f[:per]
        return out
    def model(s):
        m=s.S.get_model(); M=[None]*(s.nv+1)
        for l in m:
            if abs(l)<=s.nv: M[abs(l)]=l>0
        return M
    def order(s,M):   # hubs by growing t, p and q by angle
        import functools
        n=s.nr; r=s.name
        ty=lambda a,b,x,y: s.sgn(s.lit([a,b,x,y]),M)
        def srt(L,x,y,ref): 
            return [r[i] for i in sorted(L,key=functools.cmp_to_key(lambda a,b:ty(a,b,x,y)*ref))]
        P=range(s.K);Q=range(s.K,s.K+s.K+s.R-1);X=range(s.nr-s.R,s.nr)
        return srt(P,n+2,n+3,-1),srt(Q,n+2,n+3,-1),srt(X,n,n+1,-1)
def run(o,limit,verbose=True,per=2):
    t0=time.time(); it=0
    while True:
        it+=1; r=o.S.solve()
        if not r: print('UNSAT rounds',it,'clauses',o.ncl,'time %.0f'%(time.time()-t0),flush=True); return False
        M=o.model(); v=o.violated(M,per)
        if verbose and (it<4 or it%10==0): print(' round',it,'violations',len(v),'time %.0f'%(time.time()-t0),flush=True)
        if not v: print('SAT (all 6-ray rules hold) rounds',it,'time %.0f'%(time.time()-t0),'orders',o.order(M) if o.N>o.nr else '',flush=True); return M
        for c,E,w in v: o.add([-l for l in c]); o.cert.append((E,w))
        if time.time()-t0>limit: print('time limit, rounds',it,flush=True); return None
if __name__=='__main__':
    K,R,lim=map(int,sys.argv[1:4]); t=time.time(); o=OM(K,R); print(K,R,'variables',o.nv,'clauses',o.ncl,'setup %.0f'%(time.time()-t),flush=True); run(o,lim)
