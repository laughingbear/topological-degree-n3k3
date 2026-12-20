"""Independent short-arc tree-certificate counter (reviewer code).  Definition taken from trees.py docstring:
triangulation T of the n-gon on 'sphere indices' 0..n-1 (sides {k-1,k} <-> G_k = S_{k-1} cap S_k <-> -v_k);
each triangle {a,b,c} gets a point +-g, g spanning S_a cap S_b cap S_c; all arcs short; fan curve on S_k:
-v_k -> -v_{k+1} -> pt(first fan triangle) -> ... -> pt(last fan triangle) -> -v_k; condition: every fan curve simple."""
import sys, random, itertools
sys.path.insert(0,'/home/claude/review78/rev')
from mylib import det4, sg, neg, cross4, Degen
def rand_vec(rng,R):
    while True:
        v=tuple(rng.randint(-R,R) for _ in range(4))
        if any(v): return v
def triangulations(n):
    from functools import lru_cache
    @lru_cache(None)
    def tri(i,j):
        if j-i<2: return ((),)
        out=[]
        for m in range(i+1,j):
            for L in tri(i,m):
                for R in tri(m,j): out.append(L+R+((i,m,j),))
        return tuple(out)
    return [list(t) for t in tri(0,n-1)]
def kern4(a,b,c,d):
    """kernel of 4 vectors spanning a 3-space in R^4: via adjugate (3x3 minors)"""
    M=[a,b,c,d]   # rows
    # find coefficients x with sum x_i M_i = 0: x_i = (-1)^i det(M without row i, col j removed) for a column j giving nonzero
    for j in range(4):
        cols=[cc for cc in range(4) if cc!=j]
        from mylib import det3
        x=[(-1)**i*det3(*[[M[r][cc] for cc in cols] for r in range(4) if r!=i]) for i in range(4)]
        if any(x):
            # verify
            assert all(sum(x[i]*M[i][cc] for i in range(4))==0 for cc in range(4))
            return x
    raise Degen
def arcs_cross(A,B):
    """open short arcs A=(a,b), B=(c,d) on a common 2-sphere: intersect?"""
    x=kern4(A[0],A[1],B[0],B[1])
    if 0 in x: raise Degen
    s=sg(x[0]); return sg(x[1])==s and sg(x[2])==-s and sg(x[3])==-s
def simple_closed(P):
    m=len(P)
    if len(set(P))<m: return False
    for i in range(m):
        for j in range(i+1,m):
            if j==i+1 or (i==0 and j==m-1): continue   # adjacent short arcs on distinct circles meet only at the joint
            if arcs_cross((P[i],P[(i+1)%m]),(P[j],P[(j+1)%m])): return False
    return True
def count(H,qs):
    n=len(H); Nm=[cross4(H[k],qs[k],H[(k+1)%n]) for k in range(n)]
    nv=[neg(v) for v in H]; res=[]
    for T in triangulations(n):
        tris=[tuple(sorted(t)) for t in T]
        g={t:cross4(Nm[t[0]],Nm[t[1]],Nm[t[2]]) for t in tris}
        fans={}
        for k in range(n):
            ft=[t for t in tris if k in t]
            def key(t):
                o=sorted(((x-k)%n) for x in t if x!=k); return o
            ft.sort(key=key)
            assert key(ft[0])[0]==1 and key(ft[-1])[1]==n-1
            for t1,t2 in zip(ft,ft[1:]): assert key(t1)[1]==key(t2)[0]
            fans[k]=ft
        c=0; good=[]
        for signs in itertools.product((1,-1),repeat=len(tris)):
            pt={t:tuple(s*x for x in g[t]) for t,s in zip(tris,signs)}
            ok=True
            for k in range(n):
                P=[nv[k],nv[(k+1)%n]]+[pt[t] for t in fans[k]]
                assert all(sum(a*b for a,b in zip(Nm[k],p))==0 for p in P)
                try:
                    if not simple_closed(P): ok=False; break
                except Degen:
                    raise
            if ok: c+=1; good.append(signs)
        res.append((tris,c,good))
    return res
def instance(n,seed):
    rng=random.Random(seed); H=[rand_vec(rng,10**6) for _ in range(n)]; qs=[rand_vec(rng,10**6) for _ in range(n)]; return H,qs
if __name__=='__main__':
    import json
    n=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3])
    for s in range(a,b):
        H,qs=instance(n,s); r=count(H,qs)
        print(json.dumps({'n':n,'seed':s,'short_total':sum(c for _,c,_ in r),'tri_with_short':sum(1 for _,c,_ in r if c)}),flush=True)
