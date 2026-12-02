import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# pattern max of (1/m) * sum over a list of orderings of the (A1) sums, fans side +1; compare with h(V-2-h)/2
import sys, itertools, collections
from lin import *
def summax(V, orders, side=1, radon=()):
    cnt=collections.Counter()
    for o in orders:
        for i,u in enumerate(o): cnt[(u%V, tuple(sorted(k%V for k in o[:i])))]+=1
    terms=[(c,u,list(N),side) for (u,N),c in cnt.items()]
    return maxcomb(V, terms, radon=radon, lo=-400, hi=400), len(orders)
def blockorders(K, Z, mode):
    """mode 'allperm': every permutation of the block then Z in order, plus reverses; 'ends': ..."""
    out=[]
    if mode=='allperm':
        for p in itertools.permutations(K): o=list(p)+list(Z); out+= [o, o[::-1]]
    if mode=='rot':   # cyclic shifts of the block order (y..), plus reverse
        for r in range(len(K)):
            p=K[r:]+K[:r]; o=list(p)+list(Z); out+=[o,o[::-1]]
    if mode=='two':   # increasing and decreasing block order (generalises (y,x),(x,y)), plus reverses
        for p in (list(K), list(K)[::-1]): o=p+list(Z); out+=[o,o[::-1]]
    return out
if __name__=='__main__':
    for V,K,Z in [(11,[0,1,2],[]),(11,[0,1,2],[6]),(13,[0,1,2],[6]),(13,[0,1,2,3],[8]),(13,[0,1,2],[6,9]),(15,[0,1,2,3],[8,11])]:
        h=len(K)+len(Z); q=h*(V-2-h)/2
        for mode in ('two','rot','allperm'):
            if mode=='allperm' and len(K)>3: continue
            mx,m=summax(V, blockorders(K,Z,mode))
            print(f'V={V} block {K} Z={Z}: mode {mode:8s} ({m} orderings): max of sum = {mx}  -> S <= {mx/m:.2f};  target h(V-2-h)/2 = {q}', flush=True)
