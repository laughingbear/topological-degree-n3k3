import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# exact minimum, over ALL labelings, of the number of half-space sets (<= b+1) with a hand-proved shape (h<=2, P, Q)
import sys, json, itertools, numpy as np, collections
import cover
from hs import *
def mincov(C, allowed=('h<=2','P','Q')):
    V=len(C); b=(V-3)//2
    H=[sorted(U) for U in halfspace_sets(C,b+1)]
    good=np.zeros(1<<V,dtype=np.int64)
    for mask in range(1,1<<V):
        if bin(mask).count('1')>b+1: continue
        U=frozenset(i for i in range(V) if mask>>i&1); good[mask]= cover.proved(U,V) in allowed
    Hm=np.zeros((len(H),V),dtype=np.int64)
    for r,U in enumerate(H): Hm[r,U]=1
    hist=collections.Counter(); ex=None; mn=10**9; ch=[]
    def flush(ch):
        nonlocal mn,ex
        P=np.array(ch,dtype=np.int64); cnt=good[(1<<P)@Hm.T].sum(axis=1)
        hist.update(cnt.tolist()); i=int(cnt.argmin())
        if cnt[i]<mn: mn=int(cnt[i]); ex=P[i].tolist()
    for p in itertools.permutations(range(1,V)):
        ch.append((0,)+p)
        if len(ch)==200000: flush(ch); ch=[]
    if ch: flush(ch)
    return mn, ex, dict(sorted(hist.items())[:8]), len(H)
if __name__=='__main__':
    for V in map(int, sys.argv[1:]):
        mn,ex,h,nH=mincov(trigmap(V)); print(f'trig V={V}: min #covering sets over all labelings = {mn} (of {nH}); example {ex}; histogram (lowest counts) {h}',flush=True)
