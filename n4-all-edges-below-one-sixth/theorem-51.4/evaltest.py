# random larger stars (grown around the part of a random pattern): automaton against direct search (brute.occurs, brute.signs)
import random,sys,subprocess,sat,brute
from brute import *
random.seed(int(sys.argv[2])); N=int(sys.argv[3]); PS=sat.read(sys.argv[1]); big=[P for P in PS if P.n>=int(sys.argv[4])]
def fromtets(P):
    k=P.n;cnt={}
    for t in P.tets:
        for i,f in enumerate(((0,1,2),(2,3,0),(3,0,1),(1,2,3))):
            cnt.setdefault(tuple(sorted(t[x] for x in f)),[]).append(1 if i<2 else 0)
    F=(set(),set())
    for t,s in cnt.items():
        if len(s)==1: F[s[0]].add(t)
    return k,F
def grow(k,F):
    i=random.randrange(k); X=random.randrange(2)     # new corner between i and i+1: ear in fan X
    mp=lambda c:c if c<=i else c+1
    F=[{tuple(sorted(map(mp,t))) for t in f} for f in F]; a=i+1;b=i;d=(i+2)%(k+1)
    t=[t for t in F[1-X] if b in t and d in t][0]; c=[x for x in t if x not in(b,d)][0]
    F[1-X].remove(t);F[1-X]|={tuple(sorted((a,b,c))),tuple(sorted((a,c,d)))};F[X].add(tuple(sorted((a,b,d))))
    return k+1,F
def clean(F,k,must):
    inner=[d for d in {s for t in F for s in sides(t)} if d[1]-d[0] not in(1,k-1)];at={d:[t for t in F if d in sides(t)] for d in inner};c=[]
    for ch in itertools.product((0,1),repeat=len(inner)):
        neg={t:set() for t in F}
        for d,x in zip(inner,ch): neg[at[d][x]].add(d)
        if any(len(x)==1 for x in neg.values()) or any(len(neg[t])==2 for t in must if t in neg): continue
        c.append(neg)
    return random.choice(c) if c else None
S=[];txt=[]
while len(S)<N:
    P=random.choice(big);k,F=fromtets(P)
    for _ in range(random.randint(0,3)): k,F=grow(k,F)
    if k>13 or {s for t in F[0] for s in sides(t) if s[1]-s[0] not in(1,k-1)}&{s for t in F[1] for s in sides(t) if s[1]-s[0] not in(1,k-1)}: continue
    T=tree(F[0],F[1],range(k)); assert T
    must=[{tuple(sorted(o[2])) for o in P.objs if o[0] in 'HM' and o[1]=='pq'[s]} if k==P.n else set() for s in(0,1)]
    neg=[clean(F[s],k,must[s]) for s in(0,1)]
    if None in neg: continue
    surf=[{t for t in F[s] if len(neg[s][t])!=2 and (t in must[s] or random.random()<.6)} for s in(0,1)]
    S.append((k,[frozenset(t) for t in T],F,neg,surf))
    l=[k,len(T)]+[x for t in T for x in t]+[len(F[0])+len(F[1])]
    for s in(0,1):
        for t in F[s]: l+=[s,*t,int(t in surf[s]),len(neg[s][t])]+[x for e in neg[s][t] for x in e]
    txt.append(' '.join(map(str,l)))
o=subprocess.run(['./starfix','eval',sys.argv[1]],input='\n'.join(txt)+'\n',capture_output=True,text=True).stdout.split()
bad=0;c=[0,0,0];bighit=0
for s,r in zip(S,o):
    k,T4,F,neg,surf=s; h=[P for P in PS if occurs(P,k,T4,F,neg,surf)]; sg=signs(k,T4,F,neg,surf)>0
    w=int(not h and sg); c[0 if h else 1 if not sg else 2]+=1; bighit+=bool(h) and all(P.n>=int(sys.argv[4]) for P in h)
    if w!=int(r): bad+=1; print('DIFF',r,w,[P.idx for P in h],sg,s)
    if bad>2: break
print('stars',len(o),'differences',bad,'with pattern / no signs / free',c,'only big patterns',bighit)
