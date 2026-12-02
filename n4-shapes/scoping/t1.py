import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
import random, sys
from hs import *
for V in (9,11,13,15):
    b=(V-3)//2; C=trigmap(V); chi=chis(C); assert all(chi.values())
    H=halfspace_sets(C,b+1,chi); rng=random.Random(1); d=Map(C).deg(rng)
    m=min(len(U) for U in H)
    byh={}
    for U in H: byh.setdefault(len(U),set()).add((gaps(U,V),proved(U,V)))
    print(f'V={V} b={b} deg={d} D={(V-1)*(V-3)//8} depth m={m}; half-space sets <= b+1: {len(H)}')
    for h in sorted(byh): print('   h',h,sorted(byh[h], key=str))
