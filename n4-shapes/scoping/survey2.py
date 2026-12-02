import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# survey: classes with >= 2 blocks of length >= 2 (isolated singletons allowed), by min distance between blocks (and singleton-block distance)
import collections
from survey import rows, blocks, cdist, dist_set
T=collections.defaultdict(lambda:[0,0,[]])
for V,h,U,mx in rows:
    if V%2==0: continue
    b=(V-3)//2
    if h>b+1: continue
    bl=blocks(U,V); big=[[(s+i)%V for i in range(L)] for s,L in bl if L>=2]; sing=[[s] for s,L in bl if L==1]
    if len(big)<2: continue
    dBB=min(dist_set(A,B,V) for i,A in enumerate(big) for B in big[i+1:])
    dSB=min((dist_set(z,B,V) for z in sing for B in big),default=99)
    key=(len(big), min(dBB,5), 'sing far' if dSB>=3 else 'sing near')
    f=h*b-h*(h-1)//2; t=T[key]; t[0]+=1
    if mx is None or mx<=f: t[1]+=1
    else: t[2].append((V,U,mx,f))
for k in sorted(T): c,ok,viol=T[k]; print(f'blocks {k[0]}, min block distance {k[1]}{"+" if k[1]==5 else ""}, singletons {k[2]}: classes {c}, law holds {ok}, fails {len(viol)}', viol[:3])
