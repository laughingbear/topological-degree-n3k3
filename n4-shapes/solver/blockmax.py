import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# joint pattern max of the block part sum_j Q_j, of 2*sum_z B_z, and of the whole 4-sum, over (V, l, k)
import sys, itertools
from lin import maxcomb
from pieces import pieces
def zspread(V,l,k):
    free=list(range(l+2,V-2))
    if k==0: return []
    if k==1: return [free[len(free)//2]]
    Z=[free[round(i*(len(free)-1)/(k-1))] for i in range(k)]
    return Z if all((a-c)%V not in (1,V-1) for a,c in itertools.combinations(Z,2)) else None
V=int(sys.argv[1]); b=(V-3)//2; n=V-4
for l in range(2,b+2):
    for k in range(0,3):
        if l+k>b+1: continue
        Z=zspread(V,l,k)
        if Z is None: continue
        K=list(range(l)); P=pieces(K,Z)
        QT=[t for key,T in P.items() if key[0]=='Q' for t in T]
        BT=[(2*c,u,N,s) for key,T in P.items() if key[0]=='B' for c,u,N,s in T]
        mq=maxcomb(V,QT,lo=-200,hi=200); mb=maxcomb(V,BT,lo=-200,hi=200) if BT else 0
        h=l+k
        print(f'V={V} n={n} l={l} k={k}: max sum Q = {mq}; max 2sum B = {mb}; target 2h(V-2-h) = {2*h*(V-2-h)}', flush=True)
