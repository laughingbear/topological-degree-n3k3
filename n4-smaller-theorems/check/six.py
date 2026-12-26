# forcing check of the six-member theorem: rules 1 to 3 only, no solver, no case split
import itertools as it
def run(n,mem):
    T=len(mem); Q=list(it.combinations(range(n),4)); dom={}
    for t in range(T):
        for q in Q: dom[t,q]={0,1}      # 0: diagonal places 0-2, 1: places 1-3
    fan={(t,p):set(range(5)) for t in range(T) for p in it.combinations(range(n),5)}
    def diag_with(q,v): return q.index(v)%2
    for t,m in enumerate(mem):
        for k in range(n):
            if k in m: continue
            q=tuple(sorted(m+(k,))); dom[t,q]&={1-diag_with(q,k)}
    ch=True
    while ch:
        ch=False
        for (t,p),F in fan.items():
            for i in list(F):
                v=p[i]
                if any(diag_with(q,v) not in dom[t,q] for q in it.combinations(p,4) if v in q): F.discard(i); ch=True
            if not F: return 'contradiction at time %d, five corners %s'%(t+1,p)
            for q in it.combinations(p,4):
                ok=set()
                for i in F: ok|= {diag_with(q,p[i])} if p[i] in q else {0,1}
                if not dom[t,q]<=ok:
                    dom[t,q]&=ok; ch=True
                    if not dom[t,q]: return 'contradiction'
        for q in Q:   # one change
            kn=[(t,next(iter(dom[t,q]))) for t in range(T) if len(dom[t,q])==1]
            for (a,x),(b,y) in it.combinations(kn,2):
                rng = range(b,T) if x!=y else range(a,b)
                for t in rng:
                    if len(dom[t,q])==2: dom[t,q]={y}; ch=True
                    elif dom[t,q]!={y}: return 'contradiction'
                if x!=y:
                    for t in range(0,a+1):
                        if len(dom[t,q])==2: dom[t,q]={x}; ch=True
                        elif dom[t,q]!={x}: return 'contradiction'
    return 'no contradiction'
p,q,r,y1,y2,y3,y4,z1,z2,z3,z4=range(11)
S=[lambda *a:tuple(sorted(a))][0]
L1=[S(q,y4,z1),S(r,y3,z1),S(p,y4,z2),S(q,y2,z3),S(r,y1,z3),S(p,y2,z4)]
print('list 1:',run(11,L1))
for i in range(6): print(' without',i+1,run(11,L1[:i]+L1[i+1:]))
Z1,Z2,Z3,Z4,Z5,Z6=range(7,13)
L2=[S(q,y4,Z1),S(r,y3,Z2),S(p,y4,Z3),S(q,y2,Z4),S(r,y1,Z5),S(p,y2,Z6)]
print('list 2:',run(13,L2))
c=0
for o in it.permutations(range(6)): c+= run(11,[L1[i] for i in o]).startswith('contr')
print('orders of list 1 with a contradiction:',c,'of 720')
