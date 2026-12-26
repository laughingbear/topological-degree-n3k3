# brute force by all pairs of fans of a labelled k-gon (no tree used to build them; the tree is found by peeling), compared with star.cpp count.
# brute.py K FILE.pat|none : prints the same lines as "star count" (rooted numbers = 2 * sum over labelled stars of (leaves) / k)
import sys,itertools
from collections import Counter,defaultdict
from functools import lru_cache
import sat
E=lambda a,b:(a,b) if a<b else (b,a)
@lru_cache(None)
def fans(vs):
    if len(vs)<3: return [frozenset()]
    out=[];a,b=vs[0],vs[-1]
    for i in range(1,len(vs)-1):
        for L in fans(vs[:i+1]):
            for R in fans(vs[i:]): out.append(L|R|{(a,vs[i],b)})
    return out
def sides(t): return (t[0],t[1]),(t[1],t[2]),(t[0],t[2])
def tree(Fp,Fq,ring):
    """peel corners: ear in one fan, exactly two triangles in the other. returns the tetrahedra as sorted 4-sets or None (all orders give the same sets)"""
    ring=list(ring);Fp=set(Fp);Fq=set(Fq);out=[]
    while len(ring)>3:
        for a in ring:
            A=[t for t in Fp if a in t];B=[t for t in Fq if a in t]
            if len(A)==1 and len(B)==2: X,Y,AA,BB=Fp,Fq,A,B
            elif len(A)==2 and len(B)==1: X,Y,AA,BB=Fq,Fp,B,A
            else: continue
            S=set(BB[0])|set(BB[1])
            if len(S)!=4 or not set(AA[0])<=S: continue
            X.remove(AA[0]);Y.remove(BB[0]);Y.remove(BB[1]);Y.add(tuple(sorted(S-{a})));ring.remove(a);out.append(tuple(sorted(S)));break
        else: return None
    return sorted(out) if Fp==Fq else None
KN=["mark","u","a1","a2","M","Xb","h","b2","bs","bi"]
def kindings(F,k):
    """all clean ways to give signs and surface bits: list of (features, neg: triangle->set of negative sides, surf: set)"""
    inner=[d for d in {s for t in F for s in sides(t)} if (d[1]-d[0]) not in (1,k-1)]
    at={d:[t for t in F if d in sides(t)] for d in inner}
    out=[]
    for ch in itertools.product((0,1),repeat=len(inner)):
        neg={t:set() for t in F}
        for d,c in zip(inner,ch): neg[at[d][c]].add(d)
        if any(len(x)==1 for x in neg.values()): continue
        opt=[]
        for t in F:
            i=sum(s in at for s in sides(t));m=len(neg[t])
            if m==0: opt.append([(t,1,{1:0,2:2,3:8}[i]),(t,0,{1:1,2:3,3:9}[i])])
            elif m==2: opt.append([(t,0,4 if i==2 else 7)])
            else: opt.append([(t,1,5),(t,0,6)])
        for c in itertools.product(*opt):
            fe=[0]*10
            for x in c: fe[x[2]]+=1
            out.append((tuple(fe),neg,{x[0] for x in c if x[1]}))
    return out
def occurs(P,k,T4,F,neg,surf):
    """does pattern P sit in the star? own direct search over cyclic (also mirrored) placements of the corners, both ways of naming the ends"""
    n=P.n
    if n>k: return False
    Ps=[tuple(t) for t in P.tets]
    def rec(m,i):
        if i==len(order): return check(m)
        t=order[i];known=[c for c in t if c in m];img={m[c] for c in known}
        for S in T4:
            if not img<=S: continue
            rest=[c for c in t if c not in m]
            for pr in itertools.permutations(S-img):
                m2=dict(m);m2.update(zip(rest,pr))
                if len(set(m2.values()))<len(m2) or not cyc(m2): continue
                if rec(m2,i+1): return True
        return False
    def cyc(m):
        s=[m[c] for c in sorted(m)];l=len(s)
        d=sum(s[(i+1)%l]<s[i] for i in range(l))
        return d==1 or d==l-1 or l<3
    order=[Ps[0]];left=Ps[1:]
    while left:
        t=next(t for t in left if any(len(set(t)&set(o))==3 for o in order));order.append(t);left.remove(t)
    def check(m):
        if len({frozenset(m[c] for c in t) for t in Ps})<len(Ps): return False
        for sw in ((0,1),(1,0)):
            f={'p':sw[0],'q':sw[1]};ok=True
            for o in P.objs:
                if o[0]=='S':
                    if (m[o[1][0]]-m[o[1][1]])%k not in (1,k-1): ok=False
                else:
                    s=f[o[1]];t=tuple(sorted(m[c] for c in o[2]))
                    if t not in F[s]: ok=False
                    elif o[0] in 'MH' and t not in surf[s]: ok=False
                    elif o[0]=='M' and any((m[o[2][0]]-m[x])%k not in (1,k-1) for x in o[2][1:]): ok=False
                    elif o[0]=='T' and o[3]!='*':
                        N=neg[s][t]
                        if o[3]=='5': ok=not N
                        elif o[3]=='X': ok=len(N)==3
                        else: c=m[int(o[3][2:])];ok=N=={e for e in sides(t) if c in e}
                if not ok: break
            if ok: return True
        return False
    return rec({},0)
TAB={}
def signs(k,T4,F,neg,surf):
    """number of ways to give the two signs to every glued triangle so that each tetrahedron is allowed by table2.txt"""
    from nodetab import key,FC
    if not TAB:
        for l in open('table2.txt'):
            a=l.split();TAB[int(a[0])]={tuple(map(int,x)) for x in a[3:]}
    qs={s for t in F[1] for s in sides(t)};ngp=set().union(*[ [(s,t) for s in n] for t,n in neg[0].items()]) if 0 else None
    # negative triangle (corner opposite) of each inner side
    where={}
    for s in (0,1):
        for t,n in neg[s].items():
            for d in n: where[d]=[c for c in t if c not in d][0]
    L=[]
    for S in T4:
        a,b,c,d=fr=(lambda s:tuple(s) if (s[0],s[2]) in qs else tuple(s[1:]+s[:1]))(sorted(S))
        def inside(x,y):  # third corner of the negative triangle on the arc that holds the other two corners?
            e=tuple(sorted((x,y)))
            if (x-y)%k in(1,k-1): return 0
            return 2 if 0<(where[e]-x)%k<(y-x)%k else 1
        e=(inside(a,b),inside(b,c),inside(c,d),inside(d,a))
        between=lambda x,y,z:0<(z-x)%k<(y-x)%k
        ac=0 if between(a,c,where[tuple(sorted((a,c)))]) else 1        # b side -> face abc
        bd=1 if between(b,d,where[tuple(sorted((b,d)))]) else 0        # c side -> face bcd
        fs=[];g=[]
        for f in range(4):
            t=tuple(sorted(fr[x] for x in FC[f]));s=1 if f<2 else 0
            if t in F[s]: fs.append(2 if t in surf[s] else 1)
            else: fs.append(0);g.append(t)
        L.append((g,TAB[key(e,ac,bd,tuple(fs))]))
    def rec(i,m):
        if i==len(L): return 1
        g,al=L[i];n=0
        for w in al:
            m2=dict(m);ok=True
            for j,t in enumerate(g):
                v=w[2*j:2*j+2]
                if m2.setdefault(t,v)!=v: ok=False;break
            if ok: n+=rec(i+1,m2)
        return n
    return rec(0,{})
def main(K,fn,table=False):
    PS=[] if fn=='none' else sat.read(fn)
    for k in range(5,K+1):
        R=Counter();all_=fans(tuple(range(k)));inn={F:{s for t in F for s in sides(t) if s[1]-s[0] not in(1,k-1)} for F in all_};kd={}
        KD=lambda F:kd.setdefault(F,None) or kd.__setitem__(F,kindings(F,k)) or kd[F]
        seen={}
        rot=lambda F,r:frozenset(tuple(sorted((x+r)%k for x in t)) for t in F)
        npairs=0
        for Fp in all_:
            orb={rot(Fp,r) for r in range(k)}
            if any(o in seen for o in orb): continue
            seen[Fp]=1;mult=len(orb)
            for Fq in all_:
                if inn[Fp]&inn[Fq]: continue
                T=tree(Fp,Fq,range(k))
                if T is None: continue
                npairs+=mult;T4=[frozenset(t) for t in T]
                leaves=sum(1 for t in T if sum(len(set(t)&set(u))==3 for u in T)==1)
                w=2*leaves*mult
                if not PS and not table:
                    a=Counter(x[0] for x in KD(Fp));b=Counter(x[0] for x in KD(Fq))
                    for x,c in a.items():
                        for y,d in b.items(): R[tuple(i+j for i,j in zip(x,y))]+=w*c*d
                else:
                    for x in KD(Fp):
                        for y in KD(Fq):
                            if not any(occurs(P,k,T4,(Fp,Fq),(x[1],y[1]),(x[2],y[2])) for P in PS): R[tuple(i+j for i,j in zip(x[0],y[0]))]+=w*(signs(k,T4,(Fp,Fq),(x[1],y[1]),(x[2],y[2])) if table else 1)
        print('pairs of fans',k,npairs,file=sys.stderr)
        for fe in sorted(f for f in R if R[f]):
            assert R[fe]%k==0;print('k',k,*fe,':',R[fe]//k)
if __name__=='__main__': main(int(sys.argv[1]),sys.argv[2],len(sys.argv)>3)
