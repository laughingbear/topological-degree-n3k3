import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# Exhaustive over ALL labelings of a fixed configuration: is some half-space set (|U|<=b+1) of a shape with a hand-proved bound <= D?
# good(shape) uses: h<=2 (add. 7), sparse (Thm P), Thm Q, [Thm G if --G], Thm P' (sum of beta)/2.  Labelings mod rotation (fix vector 0 -> label 0).
import sys, itertools, numpy as np, json
from cover import *
def run(C, useG=True, tag=''):
    V=len(C); b=(V-3)//2; D=(V-1)*(V-3)//8
    H=[sorted(U) for U in halfspace_sets(C,b+1)]
    good=np.zeros(1<<V,dtype=bool); src={}
    for mask in range(1<<V):
        h=bin(mask).count('1')
        if h==0 or h>b+1: continue
        U=frozenset(i for i in range(V) if mask>>i&1)
        bd,s=bound(U,V)
        if not useG and s=='G': bd=sum(model.beta(V,frozenset(U-{y}),y) for y in U)//2
        good[mask]= bd<=D
    Hm=np.zeros((len(H),V),dtype=np.int64)
    for r,U in enumerate(H): Hm[r,U]=1
    bad=0; total=0; badex=None
    rest=list(range(1,V))
    chunk=[]
    def flush(ch):
        nonlocal bad,total,badex
        P=np.array(ch,dtype=np.int64)              # P[n,k] = label of vector k
        bits=(1<<P)                                 # N x V
        masks=bits@Hm.T                             # N x |H|
        cov=good[masks].any(axis=1)
        total+=len(ch); nb=(~cov).sum(); bad+=int(nb)
        if nb and badex is None: badex=P[np.where(~cov)[0][0]].tolist()
    for p in itertools.permutations(rest):
        chunk.append((0,)+p)
        if len(chunk)==200000: flush(chunk); chunk=[]
    if chunk: flush(chunk)
    print(f'{tag} V={V}: half-space sets <= b+1: {len(H)}; labelings checked {total}; NOT covered: {bad}' + (f'; example labeling {badex}' if badex else ''), flush=True)
    return bad, badex
if __name__=='__main__':
    V=int(sys.argv[1]); useG = (len(sys.argv)<3 or sys.argv[2]!='noG')
    run(trigmap(V), useG, tag=f'trig map, G={useG}')
