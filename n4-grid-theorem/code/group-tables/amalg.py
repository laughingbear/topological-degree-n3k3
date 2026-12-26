# random sparse, 3-coloured unions of look-alike 2x2 windows; all windows get equal signs; relations + no crossing + circle conditions (learned). args seed seconds vmax
import sys,itertools as I,random,time,json
seed,SEC,VM=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);rg=random.Random(seed)
from t3 import excess,excess2
v3=open('../grid2/coord/v3.py').read();cut=lambda a,b:v3[v3.index(a):v3.index(b)]
exec('from pysat.solvers import Solver\n'+cut('def srt(t)','# union-find'));exec(cut('def root(q)',"HOM='nohom'"));exec('def chi(*t):\n    s,q=srt(t); a,q=root(q); return s*a*num[q]')
exec(cut('def gp(X','base=set()'))
exec(cut('def dep(v)','for T,U in I.combinations(M,2)'));exec(cut('class Lift','lifts={}'))
Q=['a-','a0','a+','b0','b1','c0','c1'];QM=[(1,3,5),(1,4,6),(2,4,5),(0,3,6)]
lifts={}
def test(n,M,W,use=True):
    global par,num
    par={q:(1,q) for q in I.combinations(range(n),4)}
    for w in W[1:]:
        for f in I.combinations(range(7),4):
            s,q=srt([W[0][i] for i in f]);r,p=srt([w[i] for i in f]);a,q=root(q);b,p=root(p);e=s*a*r*b
            if q==p:
                if e!=1:return 'NEGATIVE',0
            else:par[q]=(e,p)
    num={q:i+1 for i,q in enumerate(sorted({root(q)[1] for q in par}))}
    S=Solver(name='cadical153')
    for c in gp(chi,n,4):
        c=norm(c)
        if c:S.add_clause(c)
    for T,U in I.combinations(M,2):
        for c in nofree(T,U):
            c=norm(c)
            if c:S.add_clause(c)
    if not S.solve():return 'UNSAT by crossings',0
    for it in range(400):
        mod=set(l for l in S.get_model());found=0
        for tr in I.combinations(M,3):
            P,sh=shape(tr)
            if sh not in lifts:lifts[sh]=Lift(sh,len(P))
            core=lifts[sh].test({f:chi(*[P[i] for i in f]) in mod for f in I.combinations(range(len(P)),4)})
            if core:
                found+=1;l=[(1 if b else -1)*chi(*[P[i] for i in f]) for f,b in core]
                for s in(1,-1):
                    c=norm([-s*x for x in l])
                    if c:S.add_clause(c)
        if not found:return 'SAT',it
        if not S.solve():return 'UNSAT with circles',it
    return 'undecided',it
t0=time.time();st={};seen=0
while time.time()-t0<SEC:
    n=7;W=[list(range(7))];cls=[0,0,0,1,1,2,2];M=[tuple(QM[i]) for i in range(4)]
    k=rg.choice((3,4,5,6))
    for tr in range(400):
        if len(W)>=k:break
        s=rg.choice((3,3,4,4,5,5,6));w=[None]*7;pos=rg.sample(range(7),s)
        for i in pos:
            o=[p for p in range(n) if cls[p]==(0,0,0,1,1,2,2)[i] and p not in w]
            if o:w[i]=rg.choice(o)
        m=n;c2=cls[:]
        for i in range(7):
            if w[i] is None:w[i]=m;m+=1;c2.append((0,0,0,1,1,2,2)[i])
        if m>VM or w in W:continue
        M2=sorted(set(M)|{tuple(w[i] for i in t) for t in QM},key=str)
        if any(len(set(x)&set(y))>1 for x,y in I.combinations(M2,2)) or excess2(M2)<3:continue
        if min((len({p for t in M2 for p in t})-len(M2)),9)<3:continue
        n,cls,M=m,c2,M2;W.append(w)
    if len(W)<3 or (n-len(M))>4:continue
    r,it=test(n,M,W);seen+=1;st[r]=st.get(r,0)+1
    if r!='SAT':print(r,'points',n,'members',len(M),'windows',len(W),'least v-e',excess(M),M,W,flush=True)
    if seen%20==0:print(seen,st,'last: points',n,'members',len(M),'windows',len(W),'%.0fs'%(time.time()-t0),flush=True)
print('END',seen,st)
