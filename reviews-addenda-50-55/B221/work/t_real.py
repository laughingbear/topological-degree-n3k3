# every real occurrence of a listed pattern: is there any choice of vector signs that keeps all real facts (P1',P2') right and has the kinds of the pattern?
import sys,random,time,pickle
from collections import Counter
from geo import *;import sgn
RARE={41,64,80,89,91,92,94,95,96,97,99,100,101,102,103,105,106,107,117,122,130}
PS=read('/home/claude/gap1/B220/work/final137.pat')
def shapewalk(V,steps,rng):
    import math
    while True:
        X=[[1]+[round(1000*f(m*2*math.pi*(i+.2*rng.random())/V)) for m in(1,2) for f in(math.cos,math.sin)] for i in range(V)]
        S=Shape(X)
        if S.ok:break
    for _ in range(steps):
        i=rng.randrange(V);r=rng.choice([30,100,300,800]);Y=[x[:] for x in X];Y[i]=[1]+[x+rng.randint(-r,r) for x in Y[i][1:]]
        T=Shape(Y)
        if T.ok and sum(k==3 for k in T.E.values())>=sum(k==3 for k in S.E.values())-rng.choice((0,0,1)):X,S=Y,T
    return S
def check(sh,occ,res,cap,rng):
    seenp=set()
    for (p,q) in sh.E:
        if sh.E[p,q]<5:continue
        st=sh.star(p,q);occ['stars']+=1
        for P in PS:
            if occ[P["id"],"geo"]>=(cap if P["id"] not in RARE else 9999):continue
            for m,sw in match(P,st):
                occ[P['id'],'geo']+=1
                if occ[P['id'],'geo']>cap:break
                ends={'p':(p,q),'q':(q,p)} if not sw else {'p':(q,p),'q':(p,q)}
                cor=[st.R[m[c]] for c in range(P['n'])];named=[p,q]+cor;ix={c:i for i,c in enumerate(named)}
                own=set();kn=[]
                for ty,f,c,kd in P['obj']:
                    if ty=='S':continue
                    for e in I.combinations(c,2):own.add(frozenset(ix[cor[x]] for x in e))
                    v,u=ends[f];t=tuple(cor[x] for x in c)
                    if kd and kd!='*':kn.append((v,u,t,kd if kd in '5X' else cor[int(kd[2:])]))
                    if ty=='M':kn.append((v,u,t,'5'))
                S,C,nf,_,_=sgn.clauses(sh,named,own,kn);r,_=sgn.solve(S,C)
                if r:
                    un=[g for g in range(sh.V) if g not in named];g=[]
                    for x in un[:4]:
                        S,C,nf,_,_=sgn.clauses(sh,named,own,kn,gs=x);g.append(sgn.solve(S,C)[0])
                    res[P['id'],'possible without parity','with parity',tuple(g)]+=1
                    if not g or any(g):print('POSSIBLE',P['id'],P['mode'],'V',sh.V,'edge',p,q,'named',named,'parity for g',g,flush=True)
                else:res['impossible']+=1
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]));T=float(sys.argv[2]);cap=int(sys.argv[3]);t0=time.time();occ=Counter();res=Counter();n=0
    b='/mnt/user-data/uploads/math-lab/g1arch/nbdata/'
    L=[('f',P) for P in load(b+'neighborly10_4inscribed.txt')]+[('f',P) for P in load(b+'neighborly11_4inscribed.txt',set(rng.sample(range(13935),400)))]
    import glob
    R=[]
    for f in sorted(glob.glob('rec/**/*V*.txt',recursive=True)):
        P=[]
        for l in open(f):
            a=[int(x) for x in re.findall(r'-?\d+',l)]
            if not l.startswith('#') and len(a)==4:P.append([1]+a)
        if len(P)>=8:R.append((f,P))
    rng.shuffle(L);i=0;src=Counter()
    while time.time()-t0<T:
        i+=1
        if R:f,P=R.pop();S=None;k='rec'
        elif i%2 and L:f,P=L.pop();k='list'
        else:P=None;k='walk'
        try:S=Shape(P) if P else shapewalk(rng.choice((10,11,12,13)),rng.choice((20,60)),rng)
        except Exception as e:print('skip',f,e);continue
        if not S.ok:src[k,'not usable']+=1;continue
        src[k]+=1;check(S,occ,res,cap,rng)
    print('shapes',dict(src),'stars',occ['stars']);g={p['id']:occ[p['id'],'geo'] for p in PS}
    print('patterns met',sum(v>0 for v in g.values()),'never met',[k for k,v in g.items() if not v]);print('occurrences',sum(min(v,cap) for v in g.values()));print(dict(res),'%.0fs'%(time.time()-t0))
