# Theorem B's identities on the convex realisations of Theorem C (large d); c5 monotone step
import re
src=open('testC.py').read().split("tot=0")[0].replace("return V,abs(d0),f","return P,C,K,abs(d0)")
exec(src)
srcB=open('testB.py').read().split("t0=time.time()")[0].replace("int(sys.argv[1])","5")
exec(srcB)
_qh=hull
def hull(P,idx=None):   # qhull works on floats: use an exact incremental fallback if certification fails
    r=_qh(P,idx)
    if r is not None: return r
    idx=list(range(len(P))) if idx is None else list(idx)
    b=idx[:6]
    F=[tuple(x for x in b if x!=y) for y in b]
    cen=[sum(Fr(P[i][k]) for i in b)/6 for k in range(5)]
    pl={}
    def mk(f):
        A,B=plane([P[i] for i in f]); s=sg(sum(x*y for x,y in zip(A,cen))+B); assert s; pl[f]=(A,B,s)
    for f in F: mk(f)
    for i in idx[6:]:
        vis=[f for f,(A,B,s) in pl.items() if (lambda z:(1/0 if z==0 else z!=s))(sg(sum(x*y for x,y in zip(A,P[i]))+B))]
        rc={}
        for f in vis:
            for r in itertools.combinations(f,4): rc[r]=rc.get(r,0)+1
            del pl[f]
        for r,c in rc.items():
            if c==1: mk(tuple(sorted(r+(i,))))
    return certify(P,list(pl),idx)
def ints(P):
    out=[]
    for p in P: out.append([Fr(x) for x in p])
    return out
for m,n in((5,0),(5,1),(5,2),(7,1),(9,1),(5,3)):
    P,C,K,d=build(m,n,True)
    V=len(P)
    # tiny exact perturbation: general position (cyclic part lies in a hyperplane)
    for t in range(9):
        P2=[[x+Fr(random.randint(-10**6,10**6),10**(13+t)) for x in p] for p in P]
        K2=certify(P2,[tuple(sorted(f)) for f in K],range(V))
        if K2 is not None: break
    C2=[[x+random.randint(-9,9) for x in C[v]] for v in range(V)]
    b=cnt['C family']; run(P2,C2,'C family'); print(m,n,'V',V,'d',d,'theorem B identities ok' if cnt['C family']>b else 'SKIPPED',flush=True)
    # monotone step
    f=random.choice(K); cen=[sum(p[k] for p in P)/V for k in range(5)]; mid=[sum(P[i][k] for i in f)/5 for k in range(5)]; e=Fr(1)
    while True:
        q=[x+e*(x-y) for x,y in zip(mid,cen)]
        K3=[g for g in K if g!=f]+[tuple(V if z==t else z for z in f) for t in f]
        if certify(P+[q],[tuple(sorted(g)) for g in K3],range(V+1)) is not None: break
        e/=2
    C3=dict(C); C3[V]=[sum(random.randint(1,9)*0+C[i][k] for i in f) for k in range(5)]
    assert abs(degree(K3,C3,rvec(5,S)))==d
print(dict(cnt),rat)
