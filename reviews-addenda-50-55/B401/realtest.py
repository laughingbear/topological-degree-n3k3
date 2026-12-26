"""For patterns that the sign model does not exclude: look for REAL point sets containing the geometric part of the pattern
(nodes, border triangles, hidden faces, ring sides) and decide with the TRUE position facts of all corners whether
vector signs with charges < rho exist; then look for real vectors.
python3 realtest.py FILE.pat ids|all  Vmax walks seed"""
import sys,time
from signmodel import *
from shapes import *
def matches(pt,R,N,F,p,q,g,V):
    n=pt.n;k=len(R)
    if k<n: return
    NS=set(frozenset(x) for x in N);FS=set(map(frozenset,F))
    ND={frozenset(x):frozenset((frozenset((x[0],x[2])),frozenset(('q',)))) for x in N}
    dq={frozenset(x):frozenset((x[0],x[2])) for x in N}
    ge=Geo(pt);seen=set()
    for sub in I.combinations(range(k),n):
        for r in range(n):
            m=sub[r:]+sub[:r]
            if not all(dq.get(frozenset(m[i] for i in nd))==frozenset((m[nd[0]],m[nd[2]])) for nd in pt.nodes): continue
            M=[R[i] for i in m]+[p,q]
            if not all((m[a]-m[b])%k in (1,k-1) for a,b in map(tuple,ge.ringsides)): continue
            if not all(frozenset(M[i] for i in x) in FS for x in ge.surf): continue
            ok=True
            for T,B in ge.facts():
                T=[M[i] for i in T];B=[M[i] for i in B]
                rest=[x for x in range(V) if x not in T]
                s=[x for x in rest if g(*T,x)>0];
                if not(sorted(s)==sorted(B) or sorted(set(rest)-set(s))==sorted(B)): ok=False;break
            if ok: yield M
def table(X):
    g0=gsign(X);D={}
    for t in I.combinations(range(len(X)),5):
        v=g0(*t)
        D[t]=v
    def g(*t): return par(t)*D[tuple(sorted(t))]
    return g
def solve_real(pt,M,g,V,want_vec=True,rng=None):
    mo=Model(pt)
    for t,v in mo.A.v.items(): mo.S.add_clause([v*g(*[M[i] for i in t])])
    rest=[x for x in range(V) if x not in M]
    for (T,sg),u in mo.U.items():
        ex=any(g(*[M[i] for i in T],x)==sg for x in rest)
        mo.S.add_clause([u if ex else -u])
    if not mo.S.solve(): return None
    # collect several chi patterns and try to realise with real vectors
    return mo
def realise(mo,rng,tries=60,steps=4000):
    """local search for vectors whose sign vector satisfies the model: minimise the number of wrong signs against a model, re-solving"""
    from numpy.linalg import det
    N=mo.N;tt=list(mo.chi);idx=np.array(tt)
    for _ in range(tries):
        ass=[v*int(rng.choice([1,-1])) for v in list(mo.chi.values())]
        rng.shuffle(ass);k=[]
        for a in ass[:25]:
            if mo.S.solve(assumptions=k+[int(a)]): k.append(int(a))
        mo.S.solve(assumptions=k);m=mo.S.get_model()
        W=rng.normal(size=(len(N),4));tg=np.array([1 if m[mo.chi[t]-1]>0 else -1 for t in tt])
        f=lambda W:(det(W[idx])*tg<=0).sum()
        b=f(W)
        for s in range(steps):
            i=rng.integers(len(N));Y=W.copy();Y[i]=Y[i]+rng.normal(size=4)*10**rng.uniform(-2,.3);Y[i]/=np.linalg.norm(Y[i]);c=f(Y)
            if c<=b: W,b=Y,c
            if b==0: return W
            if s%200==199:   # move target towards what W realises
                ch=np.where(det(W[idx])>0,1,-1);ass=[mo.chi[t]*int(ch[j]) for j,t in enumerate(tt)]
                if mo.S.solve(assumptions=ass): return W
                L=list(ass);rng.shuffle(L);k=[]
                while True:
                    if mo.S.solve(assumptions=[int(x) for x in L]): break
                    co=set(mo.S.get_core());L=[x for x in L if x not in co or rng.random()<.6]
                m=mo.S.get_model();tg=np.array([1 if m[mo.chi[t]-1]>0 else -1 for t in tt]);b=f(W)
    return None
if __name__=='__main__':
    P=read_patterns(sys.argv[1]);ids=sys.argv[2].split(',')
    if ids!=['all']: P=[x for x in P if x.id in ids]
    Vmax,walks,seed=map(int,sys.argv[3:6]);rng=np.random.default_rng(seed)
    st={x.id:[0,0,0] for x in P};seen=set()
    for w in range(walks):
        print('walk',w,{k:v for k,v in st.items()},file=sys.stderr,flush=True)
        V=int(rng.integers(7,Vmax+1))
        X=start(V,rng)
        for seg in range(12):
            X,F=walk(X,rng,60)
            for refl in (0,1):
                Y=X.copy();Y[:,0]*=(-1)**refl;g=table(Y)
                for p,q in I.permutations(range(V),2):
                    R,N=star(Y,F,p,q)
                    if len(R)<5: continue
                    for pt in P:
                        if st[pt.id][2]>0 : continue
                        for M in matches(pt,R,N,F,p,q,g,V):
                            st[pt.id][0]+=1
                            kk=(pt.id,tuple(g(*[M[i] for i in t]) for t in I.combinations(range(pt.n+2),5)),tuple(tuple(sorted(set(g(*[M[i] for i in t],x) for x in range(V) if x not in M))) for t in I.combinations(range(pt.n+2),4)))
                            if kk in seen: continue
                            seen.add(kk)
                            mo=solve_real(pt,M,g,V)
                            if mo is None: continue
                            st[pt.id][1]+=1
                            if st[pt.id][1]<=6:
                              W=realise(mo,rng,tries=3,steps=1500)
                              if W is not None and st[pt.id][2]==0:
                                st[pt.id][2]=1
                                print('REAL EXAMPLE pattern',pt.id,'rho',pt.rho,'V',V,'corners (ring..,p,q)',M,'X=',Y.tolist(),'W(named)=',W.tolist(),flush=True)
    for k,v in st.items(): print(k,'geometric occurrences',v[0],'sign-possible',v[1],'real vectors',v[2])
