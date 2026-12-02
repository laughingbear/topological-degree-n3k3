import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # own folder (python3 -I)
import sys, cover, exh
V=int(sys.argv[1]); allowed=set(sys.argv[2].split(','))
D=(V-1)*(V-3)//8; b=(V-3)//2
def fn(U,V_):
    U=frozenset(U); h=len(U); f=h*b-h*(h-1)//2; p=cover.proved(U,V_)
    best=10**6
    if p and p in allowed: best=f
    if "Pp" in allowed: best=min(best, sum(cover.model.beta(V_,frozenset(U-{y}),y) for y in U)//2)
    return (best,'x')
import functools
cf=functools.lru_cache(None)(lambda Uc: fn(Uc,V))
exh.bound=lambda U,V_: cf(cover.canon(U,V_))
exh.run(cover.trigmap(V), True, tag=f'allowed={sorted(allowed)}')
