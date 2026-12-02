import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# For each configuration in a json list: exhaustive over labelings (vector 0 -> label 0), predicate = hand-proved shapes.
# allowed shapes: h<=2 (add. 7), P (sparse, Thm P), Q (Thm Q); optional extra: G, Pp (Thm P').  Reports uncovered labelings and,
# for them, which shape classes (of half-space sets <= b+1) would cover them (greedy hitting set over shape classes).
import sys, json, itertools, numpy as np, collections, functools
import cover
from hs import *
def analyse(C, allowed=('h<=2','P','Q'), tag='', keep=2000):
    V=len(C); b=(V-3)//2; D=(V-1)*(V-3)//8
    H=[sorted(U) for U in halfspace_sets(C,b+1)]
    sizes=collections.Counter(len(U) for U in H)
    good=np.zeros(1<<V,dtype=bool); cls=np.full(1<<V,-1,dtype=np.int64); shapes=[]; sid={}
    for mask in range(1,1<<V):
        h=bin(mask).count('1')
        if h>b+1: continue
        U=frozenset(i for i in range(V) if mask>>i&1); p=cover.proved(U,V); f=h*b-h*(h-1)//2
        g = p in allowed
        if 'Pp' in allowed and not g: g = cover.bound(U,V)[0]<=D
        good[mask]=g
        c=canon(U,V)
        if c not in sid: sid[c]=len(shapes); shapes.append(c)
        cls[mask]=sid[c]
    Hm=np.zeros((len(H),V),dtype=np.int64)
    for r,U in enumerate(H): Hm[r,U]=1
    bad=0; total=0; badsets=[]
    def flush(ch):
        nonlocal bad,total
        P=np.array(ch,dtype=np.int64); masks=(1<<P)@Hm.T; cov=good[masks].any(axis=1)
        total+=len(ch); idx=np.where(~cov)[0]; bad+=len(idx)
        for i in idx[:max(0,keep-len(badsets))]: badsets.append(frozenset(cls[masks[i]].tolist()))
    ch=[]
    for p in itertools.permutations(range(1,V)):
        ch.append((0,)+p)
        if len(ch)==200000: flush(ch); ch=[]
    if ch: flush(ch)
    hit=[]
    rem=list(badsets)
    while rem:
        cnt=collections.Counter(s for B in rem for s in B)
        s,c=cnt.most_common(1)[0]; hit.append((shapes[s],c)); rem=[B for B in rem if s not in B]
    print(f'{tag} V={V}: #half-space sets by size {dict(sorted(sizes.items()))}; labelings {total}; uncovered {bad}'
          + (f'; greedy shapes to add (shape, #uncovered labelings it covers among {len(badsets)} kept): {hit[:6]}' if bad else ''), flush=True)
    return bad
if __name__=='__main__':
    fn=sys.argv[1]; allowed=tuple(sys.argv[2].split(',')) if len(sys.argv)>2 else ('h<=2','P','Q')
    for i,C in enumerate(json.load(open(fn))): analyse(C, allowed, tag=f'{fn}#{i} allowed={allowed}')
