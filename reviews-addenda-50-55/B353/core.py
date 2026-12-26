# B353 own program, written from CLAIM.md text only
import itertools, random, sys, time, numpy as np
from fractions import Fraction as Fr
class Track:
    def __init__(s,K,R,drop=(),plus='full'):
        s.K,s.R=K,R; s.nq=K+R-1; s.P=list(range(K)); s.Q=list(range(K,K+s.nq)); s.X=list(range(K+s.nq,K+s.nq+R))
        s.N=K+s.nq+R; s.A=[s.N,s.N+1,s.N+2,s.N+3]; s.T=s.N+4
        s.mem=[(s.P[k],s.Q[k+x],s.X[x]) for k in range(K) for x in range(R) if (k,x) not in drop]
        s.plus=plus
        s.const={}  # sorted 4-tuple -> 0/+1/-1
        G1=set(s.P+s.A[:3]);G2=set(s.Q+[s.A[0],s.A[1],s.A[3]]);G3=set(s.X+s.A[2:])
        for q in itertools.combinations(range(s.T),4):
            S=set(q)
            if S<=G1 or S<=G2 or len(S&G3)>=3: s.const[q]=0
        # nonzero constants: >=3 axes = one coordinate up to sign
        ax=s.A
        for q in itertools.combinations(range(s.T),4):
            if q in s.const: continue
            na=[r for r in q if r in ax]
            if len(na)==4: s.const[q]=1   # E1E2E3E4 = diag(1,1,-1,-1), det=+1
            elif len(na)==3:
                r=[z for z in q if z not in ax][0]; miss=[i for i in range(4) if ax[i] not in q][0]
                co=s.coord(r,miss)
                if co is None: continue
                # det with rows r, axes (r first)
                sg=(-1)**miss*co
                for i in range(4):
                    if i!=miss and i>=2: sg=-sg
                s.const[q]=sg
        s.var={}
        for q in itertools.combinations(range(s.T),4):
            if q not in s.const: s.var[q]=len(s.var)+1
    def coord(s,r,i):
        if r in s.P: v=[1,1,-1,0][i]
        elif r in s.Q: v=[1,-1,0,-1][i]
        else: return [0,0,-1,-1][i]
        if i<2 and s.plus!='full': return None
        return v
    def lit(s,q):  # ordered tuple -> ('c',sign) or ('v',+-var)
        inv=sum(1 for i in range(4) for j in range(i) if q[j]>q[i]); sg=-1 if inv&1 else 1
        t=tuple(sorted(q))
        if t in s.const: return (0,sg*s.const[t])
        return (1,sg*s.var[t])
    def S_clauses(s):
        for a,b in itertools.combinations(range(s.T),2):
            rest=[r for r in range(s.T) if r not in(a,b)]
            for c,d,e,f in itertools.combinations(rest,4):
                terms=[]
                for sg,u,v in((1,(c,d),(e,f)),(-1,(c,e),(d,f)),(1,(c,f),(d,e))):
                    L1=s.lit((a,b)+u);L2=s.lit((a,b)+v)
                    vs=[];z=False
                    for ty,x in(L1,L2):
                        if ty==0:
                            if x==0:z=True
                            else: sg*=x
                        else:
                            if x<0:sg=-sg
                            vs.append(abs(x))
                    if not z: terms.append((sg,vs))
                if not terms: continue
                assert len(terms)>=2,(a,b,c,d,e,f)
                for goal in(1,-1):
                    opts=[]
                    for sg,vs in terms:
                        need=goal*sg
                        if len(vs)==0: opts.append([()] if need==1 else [])
                        elif len(vs)==1: opts.append([(need*vs[0],)])
                        else: opts.append([(vs[0],need*vs[1]),(-vs[0],-need*vs[1])])
                    for ch in itertools.product(*opts):
                        st=set(x for o in ch for x in o)
                        if any(-x in st for x in st): continue
                        yield [-x for x in st]
    def setup(s):
        s.E=list(itertools.combinations(range(s.N),6)); s.nE=len(s.E)
        s.Bl=np.zeros((s.nE,6,6),int); s.Bc=np.zeros((s.nE,6,6),int) # var signed / const
        for e,E in enumerate(s.E):
            for i,j in itertools.combinations(range(6),2):
                ty,x=s.lit(tuple(E[k] for k in range(6) if k not in(i,j)))
                sg=(-1)**(i+j)
                if ty: s.Bl[e,i,j]=sg*x; s.Bl[e,j,i]=-sg*x
                else: s.Bc[e,i,j]=sg*x; s.Bc[e,j,i]=-sg*x
        s.M=np.array([[[r in m for r in E] for m in s.mem] for E in s.E])
        s.W=[(0,1,2,)+() for _ in()]
        s.trip=list(itertools.combinations(range(6),3))
    def B(s,val): # val[var]=+-1
        return np.where(s.Bl!=0,np.sign(s.Bl)*val[abs(s.Bl)],s.Bc)
    def need(s,e,i,j,g,st):
        """add condition g*beta(i,j)>=0; returns False if constant refuses"""
        x=s.Bl[e,i,j]
        if x: st.add(int(g*x)); return True
        return g*s.Bc[e,i,j]>=0
    def pair_all(s):
        """every rule n=2: E minus one place"""
        out=set()
        for F in itertools.combinations(range(s.N),5):
            ls=[]
            for i in range(5):
                ty,x=s.lit(tuple(F[k] for k in range(5) if k!=i)); ls.append((ty,(-1)**i*x))
            for m1 in s.mem:
                for m2 in s.mem:
                    st=set();ok=True;strict=False
                    for r,(ty,x) in zip(F,ls):
                        for m,g in((m1,1),(m2,-1)):
                            if r in m: continue
                            if ty: st.add(g*x); strict=True
                            elif g*x<0: ok=False
                            elif g*x>0: strict=True
                    if ok and strict and not any(-x in st for x in st): out.add(tuple(sorted(-x for x in st)))
        return out
    def broken(s,val,cap=10**9,percase=3):
        """all broken triple cases; returns list of clauses (shortest few per case), number of broken (E,s,sigma,m) uses"""
        B=s.B(val); out=set(); cnt=0
        o=~s.M[:,None,:,:]                  # E,1,m,r
        neg=((B[:,:,None,:]<0)&o).any(3); pos=((B[:,:,None,:]>0)&o).any(3)
        feas={1:~neg,-1:~pos}
        for a,b,c in s.trip:
            w=[B[:,b,c],-B[:,a,c],B[:,a,b]]
            nz=(w[0]!=0)&(w[1]!=0)&(w[2]!=0)
            for sig in(1,-1):
                F=[]
                for i,wi in zip((a,b,c),w):
                    F.append(np.where((sig*wi>0)[:,None],feas[1][:,i],feas[-1][:,i]))
                good=nz&F[0].any(1)&F[1].any(1)&F[2].any(1)
                for e in np.nonzero(good)[0]:
                    L=[np.nonzero(f[e])[0] for f in F]; cl=[]
                    for ms in itertools.product(*L):
                        st=set();strict=False;
                        for (i,j) in((b,c),(a,c),(a,b)):
                            assert s.need(e,i,j,int(B[e,i,j]),st)
                        for i,wi,m in zip((a,b,c),w,ms):
                            g=int(sig*wi[e])
                            for r in range(6):
                                if r!=i and not s.M[e,m,r]:
                                    if not s.need(e,i,r,g,st): raise Exception
                                    if B[e,i,r]!=0: strict=True
                        if strict: cl.append(tuple(sorted(-x for x in st))); cnt+=1
                    cl=sorted(set(cl),key=len)[:percase]
                    out.update(cl)
        return out,cnt
    def vals(s,rays):
        """signs from exact rays (list of 13 rays); axes appended; returns val, list of failures"""
        A=[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]
        R=[list(map(Fr,r)) for r in rays]+[list(map(Fr,r)) for r in A]
        val=np.zeros(len(s.var)+1,int);bad=[]
        for q in itertools.combinations(range(s.T),4):
            d=det([R[i] for i in q]); sg=(d>0)-(d<0)
            if q in s.var:
                val[s.var[q]]=sg
                if sg==0: bad.append(('zero',q))
            elif s.const[q]!=sg: bad.append(('const',q,sg,s.const[q]))
        return val,bad
def det(M):
    M=[r[:] for r in M];n=len(M);d=Fr(1)
    for i in range(n):
        p=next((k for k in range(i,n) if M[k][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for k in range(i+1,n):
            f=M[k][i]/M[i][i]
            if f:
                for j in range(i,n): M[k][j]-=f*M[i][j]
    return d
def selftest(K,R):
    s=Track(K,R); rnd=random.Random(5)
    def f(): return Fr(rnd.randint(1,10**6),rnd.randint(1,1000))
    for _ in range(3):
        rays=[[f(),f(),-1,0] for _ in s.P]+[[f(),-f(),0,-1] for _ in s.Q]+[[0,0,-1,-f()] for _ in s.X]
        v,b=s.vals(rays); assert not b,b[:5]
    return s
if __name__=='__main__':
    for K,R in((3,3),(4,3)):
        s=selftest(K,R); print(K,R,'dets',len(s.var)+len(s.const),'zero',sum(v==0 for v in s.const.values()),'known',sum(v!=0 for v in s.const.values()),'unknown',len(s.var),flush=True)
        t=time.time();pr=s.pair_all();print(' distinct pair clauses',len(pr),time.time()-t,flush=True)
