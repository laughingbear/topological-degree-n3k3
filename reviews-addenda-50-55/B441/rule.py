import pickle,glob
P={}
for f in glob.glob('tri_*.pkl'):
    m,M,c,Z,bad,cache=pickle.load(open(f,'rb'))
    for (S,p),r in cache.items(): P.setdefault(p,{}).setdefault(r,set()).add((m,M,S))
mix=[p for p in P if len(P[p])>1]
print('patterns',len(P),'mixed',len(mix)); 
for p in mix[:10]: print(p,{r:sorted(s)[:4] for r,s in P[p].items()})
B=sorted((p for p in P if True in P[p]),key=lambda p:(max(max(x) for x in p),p))
print(len(B))
def ty(p):
    # signs/order type
    return p
for p in B[:60]: print(p,[a-b for a,b in p])
