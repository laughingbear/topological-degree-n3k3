import numpy as np, itertools, random, sys
# cyclic 4-polytope C(V,4), facets by Gale evenness {i,i+1,j,j+1} cyc. Shape on trig curve; map vertex i -> trig curve w/ freq p,q
def facets(V):
    S=set()
    for i in range(V):
        for j in range(V):
            f=frozenset([i,(i+1)%V,j,(j+1)%V])
            if len(f)==4: S.add(f)
    return [tuple(sorted(f)) for f in S]
def pts(V,p,q,sc=10**6):
    return [[round(sc*x) for x in (np.cos(2*np.pi*p*i/V),np.sin(2*np.pi*p*i/V),np.cos(2*np.pi*q*i/V),np.sin(2*np.pi*q*i/V))] for i in range(V)]
def det4(M):
    M=[r[:] for r in M]; n=len(M); s=1; p=1
    for i in range(n):
        q=next((r for r in range(i,n) if M[r][i]!=0),None)
        if q is None: return 0
        if q!=i: M[i],M[q]=M[q],M[i]; s=-s
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//p
        p=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
def orient(P,F):
    return {f:sg(det4([P[i] for i in f])) for f in F} # 0 inside shape: outward orientation sign up to global sign
def degree(W,F,o,u):
    d=0;n=0
    for f in F:
        M=[W[i] for i in f]; D=det4(M)
        if D==0: continue
        s=sg(D); ok=True
        for k in range(4):
            N=M[:k]+[u]+M[k+1:]
            t=sg(det4(N))
            assert t!=0
            if t!=s: ok=False;break
        if ok: d+=s*o[f]; n+=1
    return d,n
if __name__=="__main__":
    random.seed(3)
    for V in (7,9,11,13,17,21):
        F=facets(V);P=pts(V,1,2);o=orient(P,F);assert 0 not in o.values()
        best=(0,)
        for p in range(1,V//2+1):
            for q in range(p+1,V//2+1):
                W=pts(V,p,q); 
                ds=[]
                for _ in range(2):
                    u=[random.randint(-10**6,10**6) for _ in range(4)]
                    a,na=degree(W,F,o,u); b,nb=degree(W,F,o,[-x for x in u]); ds+=[a,b]; assert na+nb<=len(F)
                if len(set(ds))>1: continue   # map not defined (0 in a facet image)
                if abs(ds[0])>abs(best[0]):
                    sig=[sg(det4([W[i] for i in f]))*o[f] for f in F]
                    best=(ds[0],p,q,sig.count(1),sig.count(-1))
        print(V,"F",len(F),"best",best,"(V-1)(V-3)/8=",(V-1)*(V-3)/8,flush=True)
