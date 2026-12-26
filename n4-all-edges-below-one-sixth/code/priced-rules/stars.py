# all clean labelled stars of one edge pq of degree k (complete ring named), up to symmetry
# fan at end s: list of triangles; each with kind ('5','X','1:c') and hidden bit; features order u a1 a2 M Xb h b2 bs bi + marks
import itertools,functools
@functools.lru_cache(None)
def triang(i,j):
    if j-i<2: return [()]
    return [a+b+((i,m,j),) for m in range(i+1,j) for a in triang(i,m) for b in triang(m,j)]
def diag(F,k):
    D=set()
    for t in F:
        for a,b in itertools.combinations(t,2):
            if (b-a)%k not in(1,k-1): D.add((a,b))
    return D
def kinds(F,k):
    """all choices: each diagonal negative from exactly one side; kinds legal; returns list of tuples of (tri,kind)"""
    D=sorted(diag(F,k)); at={d:[i for i,t in enumerate(F) if d[0] in t and d[1] in t] for d in D}
    inner=[sum(1 for e in itertools.combinations(t,2) if e in at) for t in F]
    out=[]
    for ch in itertools.product((0,1),repeat=len(D)):
        neg=[[] for _ in F]
        for d,c in zip(D,ch): neg[at[d][c]].append(d)
        if any(len(n)==1 for n in neg): continue
        ks=[]
        for t,n in zip(F,neg):
            ks.append('5' if not n else 'X' if len(n)==3 else '1:%d'%(set(n[0])&set(n[1])).pop())
        out.append(tuple(zip(F,ks,inner)))
    return out
FE=['mark','u','a1','a2','M','Xb','h','b2','bs','bi']
def feat(ins,kd,h):
    if kd=='5': return [('u','mark'),('a2','a1'),('bi','bs')][ins-1][h]
    if kd=='X': return ('h','Xb')[h]
    return 'M' if ins==2 else 'b2'
def bits(lab):
    """all hidden bit choices"""
    opts=[(0,1) if kd in('5','X') else (0,) for t,kd,i in lab]
    for b in itertools.product(*opts): yield tuple((t,kd,i,h) for (t,kd,i),h in zip(lab,b))
def mapst(st,k,f,sw):
    def m(l):
        return tuple(sorted((tuple(sorted(f(x) for x in t)),kd if kd[0]!='1' else '1:%d'%f(int(kd[2:])),i,h) for t,kd,i,h in l))
    a,b=m(st[0]),m(st[1]); return (b,a) if sw else (a,b)
def canon(st,k):
    best=None
    for r in range(k):
        for s in(1,-1):
            f=lambda x:(s*x+r)%k
            for sw in(0,1):
                c=mapst(st,k,f,sw)
                if best is None or c<best: best=c
    return best
def features(st):
    v=dict.fromkeys(FE,0)
    for l in st:
        for t,kd,i,h in l: v[feat(i,kd,h)]+=1
    return tuple(v[x] for x in FE)
def allstars(k,wt=None,limit=None):
    """wt: dict weight per feature with 'c'; keep only stars with total<limit"""
    Fs=triang(0,k-1); Ds=[diag(F,k) for F in Fs]
    lab=[[b for l in kinds(F,k) for b in bits(l)] for F in Fs]
    seen=set(); out=[]
    # rotate only first fan to canonical representative under dihedral group
    def crep(F):
        return min(tuple(sorted(tuple(sorted((s*x+r)%k for x in t)) for t in F)) for r in range(k) for s in(1,-1))
    reps={}
    for i,F in enumerate(Fs):
        c=crep(F)
        if tuple(sorted(F))==c: reps[c]=i
    def w(l): return sum(wt[feat(i,kd,h)] for t,kd,i,h in l)
    for i in reps.values():
        for j in range(len(Fs)):
            if Ds[i]&Ds[j]: continue
            for a in lab[i]:
                wa=w(a) if wt else 0
                for b in lab[j]:
                    if wt and wa+w(b)+wt['c']>=limit: continue
                    # both marks at the same corner or neighbouring equal marks cannot occur; hidden bits of same corner
                    c=canon((a,b),k)
                    if c not in seen: seen.add(c); out.append(c)
    return out
if __name__=='__main__':
    import sys,collections
    for k in map(int,sys.argv[1:]):
        S=allstars(k); print(k,len(S),len({features(s) for s in S}),flush=True)
