import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# Is the family of size-b half-space sets of a depth-b configuration exactly the set of independent b-sets of some Hamiltonian cycle?
# (pairs that never lie together in a size-b half-space set must form one V-cycle, and every independent b-set of it must occur)
import json, sys, itertools
from hs import *
def check(C):
    V=len(C); b=(V-3)//2; H=[U for U in halfspace_sets(C,b+1) if len(U)==b]
    together=set()
    for U in H:
        for p in itertools.combinations(sorted(U),2): together.add(p)
    E=[p for p in itertools.combinations(range(V),2) if p not in together]
    deg={v:0 for v in range(V)}; adjl={v:[] for v in range(V)}
    for a,c in E: deg[a]+=1; deg[c]+=1; adjl[a].append(c); adjl[c].append(a)
    if any(d!=2 for d in deg.values()): return False, len(E)
    seen=[0]; prev=None; cur=0
    while True:
        nxt=[w for w in adjl[cur] if w!=prev][0] if prev is not None else adjl[cur][0]
        if nxt==0: break
        seen.append(nxt); prev,cur=cur,nxt
    if len(seen)!=V: return False, 'not one cycle'
    pos={v:i for i,v in enumerate(seen)}
    indep={frozenset(S) for S in itertools.combinations(range(V),b) if all((pos[x]-pos[y])%V not in (1,V-1) for x,y in itertools.combinations(S,2))}
    return indep==set(H), len(H)
for fn in sys.argv[1:]:
    res=[check(C) for C in json.load(open(fn))]
    print(fn, 'size-b sets = independent b-sets of a Hamiltonian cycle:', [r[0] for r in res])
