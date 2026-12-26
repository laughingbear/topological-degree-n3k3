"""SECOND PROGRAM (own conventions, shares no code with om.py). Reads only the list (6 rays, [(left-out ray, sign)]) and rebuilds every rule.
Rays here: p=(a,b,1,0), q=(c,-d,0,1), hub=(0,0,1,t), axes e1..e4 = unit vectors.  Variables: X[S]= 'det of S > 0', S in the order of NAMES."""
import json,sys,itertools,random
from pysat.solvers import Solver
K,R=int(sys.argv[2]),int(sys.argv[3]); drop=set(sys.argv[5].split(',')) if len(sys.argv)>5 else set()
NAMES=['e1','e2','e3','e4']+['x%d'%i for i in range(R)]+['q%d'%i for i in range(1,K+R-2)]+['p%d'%i for i in range(K)]
pos={n:i for i,n in enumerate(NAMES)}
MEM=[('p%d'%k,'q%d'%(k+x),'x%d'%x) for k in range(K) for x in range(R) if '%d%d'%(k,x) not in drop and 0<k+x<K+R-2]
def zero(S):   # structural zeros, by reason
    t=lambda f:sum(1 for n in S if f(n))
    return t(lambda n:n[0]=='p' or n in('e1','e2','e3'))==4 or t(lambda n:n[0]=='q' or n in('e1','e2','e4'))==4 or t(lambda n:n[0]=='x' or n in('e3','e4'))>=3
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
rn=random.Random(77); U=lambda:rn.randint(1,10**6)
def sample():
    d={'e%d'%(i+1):[int(i==j) for j in range(4)] for i in range(4)}
    for n in NAMES:
        if n[0]=='p': d[n]=[U(),U(),1,0]
        if n[0]=='q': d[n]=[U(),-U(),0,1]
        if n[0]=='x': d[n]=[0,0,1,U()]
    return d
SAM=[sample() for _ in range(3)]
VAR={};CON={}
for S in itertools.combinations(NAMES,4):
    ds=[det([m[n] for n in S]) for m in SAM]
    if zero(S): assert ds==[0]*3; CON[S]=0
    else:
        assert 0 not in ds
        if sum(n[0]=='e' for n in S)>=3: assert len({d>0 for d in ds})==1; CON[S]=1 if ds[0]>0 else -1     # one coordinate of one ray, up to sign
        else: VAR[S]=len(VAR)+1
def L(seq):   # ('c',value) or signed variable for det(seq)>0
    S=tuple(sorted(seq,key=pos.get)); i=[pos[n] for n in seq]; sg=(-1)**sum(i[a]>i[b] for a in range(4) for b in range(a+1,4))
    return ('c',CON[S]*sg) if S in CON else sg*VAR[S]
CNF=[]
def forbid(lits):   # lits: things that cannot all be true
    out=[]
    for l in lits:
        if isinstance(l,tuple):
            if l[1]<=0: return          # already false
            continue                    # true constant
        out.append(-l)
    out=sorted(set(out),key=abs)
    if any(-a in out for a in out): return
    CNF.append(out)
neg=lambda l:('c',-l[1]) if isinstance(l,tuple) else -l
# (1) three-term rule: [abcd][abef]-[abce][abdf]+[abcf][abde]=0, checked on samples, then: not all three terms >=0 with one >0
LABG={}
def gp(a,b,c,d,e,f):
    T=[((a,b,c,d),(a,b,e,f),1),((a,b,c,e),(a,b,d,f),-1),((a,b,c,f),(a,b,d,e),1)]
    for side in (1,-1):
        opts=[]
        for A,B,z in T:
            la,lb=L(A),L(B)
            if la==('c',0) or lb==('c',0): continue
            if z*side<0: lb=neg(lb)
            opts.append([(la,lb),(neg(la),neg(lb))])
        if opts:
            for ch in itertools.product(*opts):
                n1=len(CNF); forbid([l for pr in ch for l in pr])
                if len(CNF)>n1: LABG.setdefault(tuple(CNF[-1]),(a,b,c,d,e,f))
n=0
for a,b in itertools.combinations(NAMES,2):
    for q in itertools.combinations([z for z in NAMES if z not in(a,b)],4):
        gp(a,b,*q); n+=1
        if n%5000==0:
            m=SAM[0]; D=lambda *s:det([m[z] for z in s]); c,d,e,f=q; assert D(a,b,c,d)*D(a,b,e,f)-D(a,b,c,e)*D(a,b,d,f)+D(a,b,c,f)*D(a,b,d,e)==0
ngp=len(CNF)
# (2) rules from certificates.  Dependency of the 5 rays E-s (order of E kept): coefficient of r = (-1)^(place of r in E-s) det(E-s-r)
def dep(E,s,sg):
    F=[z for z in E if z!=s]; out={}
    for i,r in enumerate(F):
        l=L(tuple(z for z in F if z!=r)); out[r]=l if (-1)**i*sg>0 else neg(l)
    return out
def depval(E,s,m):
    F=[z for z in E if z!=s]; return {r:(-1)**i*det([m[z] for z in F if z!=r]) for i,r in enumerate(F)}
# identity between the three dependencies, by places: c1 det(E-s2-s3) D_s1 + c2 det(E-s1-s3) D_s2 + c3 det(E-s1-s2) D_s3 = 0,
# checked with whole numbers on 3 random sets of 6 vectors in 4-space (Pluecker: the three dependencies lie in a plane)
IDENT={}
GEN=[[[rn.randint(-99999,99999) for _ in range(4)] for _ in range(6)] for _ in range(3)]
for t in itertools.combinations(range(6),3):
    ok=[]
    for c in itertools.product((1,-1),repeat=3):
        if c[0]<0: continue
        good=True
        for g in GEN:
            m=dict(enumerate(g)); W=[tuple(z for z in range(6) if z not in u) for u in ((t[1],t[2]),(t[0],t[2]),(t[0],t[1]))]
            dv=[depval(tuple(range(6)),z,m) for z in t]; assert all(sum(D[r]*m[r][j] for r in D)==0 for D in dv for j in range(4))
            good=good and all(sum(ci*det([m[z] for z in Wi])*D.get(r,0) for ci,Wi,D in zip(c,W,dv))==0 for r in range(6))
        if good: ok.append(c)
    assert len(ok)==1; IDENT[t]=ok[0]
USED=[];bad=0;LAB={}
LIST=[]     # only the 6 rays and the left-out rays are taken from the list; all sign choices are tried here
for E,w in json.load(open(sys.argv[1])):
    t=(tuple(E),tuple(sorted({a for a,_ in w})))
    if t not in LIST[-50:] : LIST.append(t)
LIST=sorted(set(LIST)); print('different (6 rays; left-out rays):',len(LIST))
JOBS=[(E,list(zip(t,g))) for E,t in LIST for g in (itertools.product((1,-1),repeat=3) if len(t)==3 else [])]+[(E,[(t[0],1),(t[0],-1)]) for E,t in LIST if len(t)==1]
for E,w in JOBS:
    E=tuple(E); ds=[dep(E,s,g) for s,g in w]
    # members whose complement can be >=0, given the least set of premises: choose for each part the member of the track meeting E most helpfully -> try all
    par=[]
    for (s,g),d in zip(w,ds):
        o=[]; seen=set()
        for m in MEM:
            off=[r for r in E if r not in m]; key=tuple(off)
            if key in seen: continue
            seen.add(key); pr=[d[r] for r in off if r in d]
            if any(isinstance(l,tuple) and l[1]<0 for l in pr): continue
            if not any((not isinstance(l,tuple)) or l[1]>0 for l in pr): continue   # needs one strict coefficient
            o.append(([l for l in pr if l!=('c',0)],m))
        o=[(set(x),m) for x,m in o]; o=[x for i,x in enumerate(o) if not any(y[0]<x[0] or (y[0]==x[0] and j<i) for j,y in enumerate(o))]; par.append([(list(x),m) for x,m in o])
    # weights: for two parts the dependencies must be opposite; for three parts  w1 D1+w2 D2+w3 D3=0 with w_i = det(E - the other two) up to sign
    if len(w)==2:
        assert w[0][0]==w[1][0] and w[0][1]==-w[1][1]; pos_l=[[]]
    else:
        (s1,g1),(s2,g2),(s3,g3)=w; assert len({s1,s2,s3})==3
        W=[tuple(z for z in E if z not in t) for t in ((s2,s3),(s1,s3),(s1,s2))]
        c=IDENT[tuple(E.index(z) for z in (s1,s2,s3))]
        l=[L(Wi) if ci*gi>0 else neg(L(Wi)) for ci,Wi,(_,gi) in zip(c,W,w)]     # all three >0, or all three <0
        pos_l=[l,[neg(z) for z in l]]
    n0=len(CNF)
    for pre in pos_l:
        for ch in itertools.product(*par):
            n1=len(CNF); forbid([z for c in ch for z in c[0]]+pre)
            if len(CNF)>n1: LAB.setdefault(tuple(CNF[-1]),(E,w,[c[1] for c in ch]))
    USED.append((n0,len(CNF)))
CNF=CNF[:ngp]+[list(c) for c in sorted(set(map(tuple,CNF[ngp:])))]
print('variables',len(VAR),'sign-rule clauses',ngp,'member-rule clauses',len(CNF)-ngp,flush=True)
if __name__=='__main__':
    for nm in sys.argv[4].split(','):
        with Solver(name=nm,bootstrap_with=CNF) as S: print(nm,'satisfiable:',S.solve(),flush=True)
    with Solver(name='glucose4',bootstrap_with=CNF[:ngp]) as S: print('sign rules alone satisfiable:',S.solve())
