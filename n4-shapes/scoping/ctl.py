import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
# controls for exh.py: restrict the "good" predicate and confirm the exhaustive check can find uncovered labelings
import sys, numpy as np, itertools
import cover, exh
V=int(sys.argv[1]); which=sys.argv[2]
orig=cover.bound_shape
def restricted(V_, Uc):
    U=frozenset(Uc); b=(V_-3)//2; h=len(U); f=h*b-h*(h-1)//2
    p=cover.proved(U,V_)
    if which=='Ponly':  return (f,'P') if p=='P' else (10**6,'x')
    if which=='noP':    return (f,p) if p in ('Q','G','h<=2') else (10**6,'x')
    if which=='Pprime': return (sum(cover.model.beta(V_,frozenset(U-{y}),y) for y in U)//2,"P'")
cover.bound_shape=restricted; exh.bound=lambda U,V_: restricted(V_, cover.canon(U,V_))
exh.run(cover.trigmap(V), True, tag=f'CONTROL good={which}')
