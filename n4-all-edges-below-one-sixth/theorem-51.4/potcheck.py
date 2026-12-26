# reads the list of arms (states with values) dumped by starfix and checks the inequalities one by one:
# for every production and every choice of listed states for its glued faces the new state is dominated by a listed one; every complete star has F >= eps.
import sys,itertools
A={};P=[];R=[]
for l in open(sys.argv[1]):
    if l.startswith('arm'):
        a=list(map(int,l.split()[1:])); A.setdefault(a[0],[]).append((frozenset(a[2:]),a[1]))
    else:
        h,cb,own,cond,forb=l.split('|'); k,b,w=h.split(); N=lambda x:list(map(int,x.split())); c=N(cond);f=N(forb)
        (P if k=='prod' else R).append((int(b),int(w),N(cb),frozenset(N(own)),[(c[i],c[i+1:i+5]) for i in range(0,len(c),5)],[f[i:i+4] for i in range(0,len(f),4)]))
const,eps=int(sys.argv[2]),int(sys.argv[3]); D=int(sys.argv[4]) if len(sys.argv)>4 else None
if D is not None:
    for b in range(80): assert any(not s and c<=D for s,c in A.get(b,[]))or any(c<=D and not s for s,c in A.get(b,[])),b
n=0;least=None
def choices(p,openroot=False):
    g=[f for f in range(4) if p[2][f]>=0]; L=[]
    for f in g:
        rel=frozenset([q[1][f] for q in p[4]]+[q[f] for q in p[5]]); d={}
        for s,c in A.get(p[2][f],[]):
            s=s&rel
            if c<d.get(s,1<<60): d[s]=c
        L.append([(s,c) for s,c in d.items() if not any((t<s and e<=c) or (t==s and e<c) for t,e in d.items())])
    for ch in itertools.product(*L):
        m=dict(zip(g,ch)); hold=lambda need:all(x<0 or x in m[f][0] for f,x in enumerate(need))
        if any(hold(q) for q in p[5]): continue
        yield m,hold,p[1]+sum(c for _,c in ch)
for p in P:
    memo=set()
    for m,hold,co in choices(p):
        s=p[3]|{e for e,need in p[4] if hold(need)}; n+=1
        if (s,co) in memo: continue
        memo.add((s,co)); assert any(c<=co and t<=s for t,c in A.get(p[0],[])),('not closed',p[0],co)
for p in R:
    for m,hold,co in choices(p):
        n+=1; t=co+const; least=t if least is None else min(least,t); assert t>=eps,('star',t)
print('states',sum(map(len,A.values())),'productions',len(P),'root forms',len(R),'inequalities checked',n,'least total',least)
