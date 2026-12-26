# random walk through large pattern-free stars (k 20..60) that tries to make F small. The walk uses the automaton (starfix eval) as a filter;
# at the end (and at every new record) the star is tested by the direct object matcher and F is computed from the counted objects. usage: seed seconds
import random,sys,subprocess,time,math,itertools,sat,brute
from fractions import Fraction as Q
from brute import sides,occurs,signs,tree
import weights
random.seed(int(sys.argv[1])); TM=float(sys.argv[2]); PAT='patterns.pat'; PS=sat.read(PAT)
W=weights.w([Q(x) for x in ('0','5/2','19/10','8/5','-10','16/5')])
pr=subprocess.Popen(['./starfix','eval',PAT],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
def inner(F,k): return {s for t in F for s in sides(t) if s[1]-s[0] not in(1,k-1)}
def feats(S):
    k,F,neg,surf=S;fe=[0]*10
    for s in(0,1):
        for t in F[s]:
            i=sum(e[1]-e[0] not in(1,k-1) for e in sides(t));m=len(neg[s][t]);z=t in surf[s]
            fe[(({1:0,2:2,3:8} if z else {1:1,2:3,3:9})[i]) if m==0 else ((4 if i==2 else 7) if m==2 else (5 if z else 6))]+=1
    return fe
def F_(S): return W[0]+sum(a*b for a,b in zip(W[1:],feats(S)))
def line(S,T):
    k,F,neg,surf=S; l=[k,len(T)]+[x for t in T for x in t]+[2*(k-2)]
    for s in(0,1):
        for t in F[s]: l+=[s,*t,int(t in surf[s]),len(neg[s][t])]+[x for e in neg[s][t] for x in e]
    return ' '.join(map(str,l))
def free(S,T):
    pr.stdin.write(line(S,T)+'\n');pr.stdin.flush();return pr.stdout.readline().strip()=='1'
def resign(S,s,start,r):
    """new clean signs for up to r connected inner sides of fan s near the triangles in start"""
    k,F,neg,surf=S;I=inner(F[s],k);at={d:[t for t in F[s] if d in sides(t)] for d in I}
    D=[];front=[d for t in start for d in sides(t) if d in I]
    while front and len(D)<r:
        d=front.pop(random.randrange(len(front)))
        if d in D: continue
        D.append(d);front+=[e for t in at[d] for e in sides(t) if e in I and e not in D]
    ts={t for d in D for t in at[d]};base={t:{e for e in neg[s][t] if e not in D} for t in ts};good=[]
    for ch in itertools.product((0,1),repeat=len(D)):
        n={t:set(base[t]) for t in ts}
        for d,c in zip(D,ch): n[at[d][c]].add(d)
        if all(len(x)!=1 for x in n.values()): good.append(n)
    if not good: return None
    n2=dict(neg[s]);n2.update(random.choice(good)); N=list(neg);N[s]=n2
    sf=list(surf);sf[s]={t for t in F[s] if len(n2[t])!=2 and (t in surf[s] or (t in ts and random.random()<.3))}
    return (k,F,tuple(N),tuple(sf))
def grow(S):
    k,F,neg,surf=S;i=random.randrange(k);X=random.randrange(2);mp=lambda c:c if c<=i else c+1;m3=lambda t:tuple(sorted(map(mp,t)))
    F2=[{m3(t) for t in f} for f in F];n2=[{m3(t):{tuple(sorted(map(mp,e))) for e in v} for t,v in n.items()} for n in neg];s2=[{m3(t) for t in f} for f in surf]
    a=i+1;b=i;d=(i+2)%(k+1);t=[t for t in F2[1-X] if b in t and d in t][0];c=[x for x in t if x not in(b,d)][0]
    F2[1-X].remove(t);nt=[tuple(sorted((a,b,c))),tuple(sorted((a,c,d)))];F2[1-X]|=set(nt);o=n2[1-X].pop(t);s2[1-X].discard(t)
    for u in nt: n2[1-X][u]={e for e in o if e in sides(u)}
    n2[1-X][random.choice(nt)].add(tuple(sorted((a,c))))
    e=tuple(sorted((a,b,d)));F2[X].add(e);n2[X][e]=set()
    y=[u for u in F2[X] if u!=e and b in u and d in u][0];n2[X][random.choice([y,e])].add(tuple(sorted((b,d))))
    S=(k+1,tuple(map(frozenset,F2)),tuple(n2),tuple(s2))
    S=resign(S,1-X,nt,random.randint(1,5));S=S and resign(S,X,[e],random.randint(1,5))
    if S and any(len(v)==1 for s in(0,1) for v in S[2][s].values()): return None
    return S
def shrinkc(S):
    k,F,neg,surf=S;L=[]
    for X in(0,1):
        for t in F[X]:
            for j in t:
                if all((j-u)%k in(1,k-1) for u in t if u!=j) and sum(j in u for u in F[1-X])==2: L.append((X,t,j))
    X,t,a=random.choice(L);b,d=(a-1)%k,(a+1)%k
    uv=[u for u in F[1-X] if a in u];c=[x for x in uv[0] if x in uv[1] and x!=a][0];mp=lambda x:x if x<a else x-1;m3=lambda t:tuple(sorted(map(mp,t)))
    F2=[set(F[0]),set(F[1])];n=[dict(neg[0]),dict(neg[1])];s2=[set(surf[0]),set(surf[1])]
    F2[X].remove(t);n[X].pop(t);nt=tuple(sorted((b,c,d)));bd=tuple(sorted((b,d)))
    y=[u for u in F2[X] if b in u and d in u][0];n[X][y]=n[X][y]-{bd}
    v=set()
    for u in uv: F2[1-X].remove(u);v|=n[1-X].pop(u)
    F2[1-X].add(nt);n[1-X][nt]={e for e in v if e in sides(nt)}
    S=(k-1,tuple(frozenset(m3(t) for t in f) for f in F2),tuple({m3(t):{tuple(sorted(map(mp,e))) for e in w} for t,w in q.items()} for q in n),tuple({m3(t) for t in q if t in g} for q,g in zip(s2,F2)))
    S=resign(S,1-X,[m3(nt)],random.randint(1,5));S=S and resign(S,X,[m3(y)],random.randint(1,5))
    if S and any(len(w)==1 for s in(0,1) for w in S[2][s].values()): return None
    return S
def ok(S): T=tree(S[1][0],S[1][1],range(S[0]));return T
t0=time.time();import trees
def seedstar():
    """a pattern-free star with 20..60 corners from the automaton, for random weights"""
    while True:
        A=list(map(int,open('weights.txt').read().split()));w=[0]+([random.randint(-60,100) for _ in range(10)] if random.random()<.3 else [round(x*random.uniform(.8,1.2))+random.randint(-9,9) for x in A[1:]]);fn='wr_%s.txt'%sys.argv[1];open(fn,'w').write(' '.join(map(str,w)))
        o=subprocess.run(['./starfix','fix',PAT,fn,'eps','1000000000','want','200','rounds','13','trees'],capture_output=True,text=True,env={'OMP_NUM_THREADS':'1'}).stdout.splitlines()
        c=[l for l in o if l.startswith('tree') and 17<=len(l.split())-1<=57]
        if c:
            k,T4,F,neg,surf,fe=trees.parse(random.choice(c));return (k,tuple(map(frozenset,F)),neg,surf)
S=seedstar();assert free(S,ok(S))
steps=acc=0;K=[];target=random.randint(20,60);cur=F_(S);rec={};nchk=0;low=None;seen=set();ks=[]
while time.time()-t0<TM:
    steps+=1;r=random.random();k=S[0]
    if r<.35 and k<60: N=grow(S) if (k<target or random.random()<.4) else None
    elif r<.5: N=shrinkc(S) if k>20 and (k>target or random.random()<.4) else None
    elif r<.75: s=random.randrange(2);N=resign(S,s,[random.choice(list(S[1][s]))],random.randint(1,6))
    else:
        s=random.randrange(2);t=random.choice([t for t in S[1][s] if len(S[2][s][t])!=2]);q=list(S[3]);q[s]=set(q[s])^{t};N=(k,S[1],S[2],tuple(q))
    if N is None: continue
    f=F_(N)
    if f>cur and random.random()>math.exp(-float(f-cur)/.7) and N[0]<=k: continue
    T=ok(N)
    if not T or not free(N,T): continue
    S,cur=N,f;acc+=1;K.append(S[0])
    if (low is None or f<low or acc%200==0):
        T4=[frozenset(t) for t in T];h=[P.idx for P in PS if occurs(P,S[0],T4,S[1],S[2],S[3])];sg=signs(S[0],T4,S[1],S[2],S[3]) if 0 else 1
        nchk+=1;ks.append(S[0]);assert not h,h;low=f if low is None else min(low,f)
        assert f>=Q(1,10),('BELOW',S)
    if acc%1500==0: target=random.randint(20,60)
    if steps%3000==0: S=seedstar();cur=F_(S);acc=acc//400*400+399
print('steps',steps,'accepted',acc,'checked by the direct matcher',nchk,'k from',min(ks),'to',max(ks),'least F',low,float(low),flush=True)
