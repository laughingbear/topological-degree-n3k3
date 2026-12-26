import itertools as I,random,subprocess,sys,math
from fractions import Fraction as Fr
def det(M):
    M=[r[:] for r in M];n=len(M);s=1;pr=1
    for k in range(n-1):
        if M[k][k]==0:
            r=next((r for r in range(k+1,n) if M[r][k]),None)
            if r is None:return 0
            M[k],M[r]=M[r],M[k];s=-s
        for i in range(k+1,n):
            for j in range(k+1,n):M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//pr
        pr=M[k][k]
    return s*M[-1][-1]
def isface(R,t):
    "R whole-number vectors in R^5; t (2 or 3 corners) is a face of the cone: some w has w.R=0 on t, >0 elsewhere. t=3: exact half-plane test"
    n=len(R);o=[p for p in range(n) if p not in t]
    # values mod t: 2-dim quotient; sign(det(t,p,q)) = orientation of p,q
    X={(p,q):det([R[i] for i in t]+[R[p],R[q]]) for p,q in I.combinations(o,2)}
    f=lambda p,q:X[p,q] if p<q else -X[q,p]
    # open half plane: some p with f(p,q)>0 for all q (strict; ties fail)
    return any(all(f(p,q)>0 for q in o if q!=p) for p in o)
def realise(v,E,pairs=(),seed=1,sec=20):
    s='%d %d %d\n'%(v,len(E),len(pairs))+'\n'.join(' '.join(map(str,t)) for t in list(E)+list(pairs))
    o=subprocess.run(['./real',str(seed),str(sec)],input=s,capture_output=True,text=True).stdout.split('\n')
    if not o[0].startswith('FOUND'):return None,o[0]
    X=[[float(z) for z in l.split()] for l in o[1:1+v]]
    for sc in (10**4,10**6,10**9):
        R=[[round(z*sc) for z in x] for x in X]
        if all(isface(R,t) for t in E):return R,o[0]+' EXACT scale %d'%sc
    return None,o[0]+' but exact test failed'
def sparse(E):
    "smallest (points - members) over sub-patterns with >=2 members"
    m=99
    for k in range(2,len(E)+1):
        for s in I.combinations(E,k):m=min(m,len({p for t in s for p in t})-k)
    return m
def core2(E):
    E=list(E)
    while 1:
        d={}
        for t in E:
            for p in t:d[p]=d.get(p,0)+1
        F=[t for t in E if all(d[p]>1 for p in t)]
        if len(F)==len(E):return F
        E=F
def threecol(E):
    P=sorted({p for t in E for p in t});c={}
    def go(i):
        if i==len(E):return True
        t=E[i]
        for z in I.permutations(range(3)):
            if all(c.get(p,q)==q for p,q in zip(t,z)):
                new=[p for p in t if p not in c]
                for p,q in zip(t,z):c[p]=q
                if go(i+1):return True
                for p in new:del c[p]
        return False
    return dict(c) if go(0) else None
