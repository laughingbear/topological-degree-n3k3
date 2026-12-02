import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# which pieces of the 4-ordering sum are coupled?  joint max of two pieces vs sum of separate maxima (pattern level)
import sys, itertools
from lin import maxcomb
from pieces import pieces
for V,K,Z in [(13,[0,1,2],[5,10]),(13,[0,1,2,3],[8]),(15,[0,1,2],[6,10])]:
    P=pieces(K,Z); w={k:(2 if k[0]=='B' else 1) for k in P}
    single={k:maxcomb(V,[(c*w[k],u,N,s) for c,u,N,s in T],lo=-150,hi=150) for k,T in P.items()}
    out=[]
    for a,c in itertools.combinations(P,2):
        j=maxcomb(V,[(x*w[a],u,N,s) for x,u,N,s in P[a]]+[(x*w[c],u,N,s) for x,u,N,s in P[c]],lo=-300,hi=300)
        if j<single[a]+single[c]: out.append(f'{a}+{c}: {j} < {single[a]+single[c]}')
    h=len(K)+len(Z)
    print(f'V={V} K={K} Z={Z}: singles (2B weighted) {single}, sum {sum(single.values())}, target 2h(V-2-h) = {2*h*(V-2-h)}; coupled pairs: {out}', flush=True)
