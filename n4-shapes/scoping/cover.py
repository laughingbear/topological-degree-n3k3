# Coverage: does a map have a half-space set U whose HAND-PROVED bound on |S(U)| (= |deg C|) is <= D(V)?
# proved bounds (odd V): f_b(h) for h<=2, sparse (Thm P), Thm Q shape, Thm G shape;  floor(sum_y beta(y,U-y)/2) for every U (Thm P').
import sys, functools, itertools, random
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','n4-adjacent-pairs','solver')]  # own folder; model.py of addendum 9
from hs import *
import model
def f(b,h): return h*b-h*(h-1)//2
@functools.lru_cache(maxsize=None)
def bound_shape(V, Uc):
    U=frozenset(Uc); b=(V-3)//2; h=len(U)
    pb=sum(model.beta(V, frozenset(U-{y}), y) for y in U)//2
    p=proved(U,V)
    return (min(pb, f(b,h)), p) if p else (pb, "P'")
def bound(U,V): return bound_shape(V, canon(U,V))
def coverage(C, chi=None):
    V=len(C); b=(V-3)//2; D=(V-1)*(V-3)//8
    H=halfspace_sets(C, b+1, chi)
    best=None
    for U in H:
        bd,src=bound(U,V)
        if best is None or bd<best[0]: best=(bd,src,canon(U,V))
    depth=min(len(U) for U in H)
    return dict(depth=depth, best=best, margin=D-best[0], nH=len(H), H=H)
if __name__=='__main__':
    for V in (9,11,13):
        b=(V-3)//2; D=(V-1)*(V-3)//8
        # P' alone per shape: which shapes of size b, b+1 have P' bound <= D ?
        for h in (b,b+1):
            ok=bad=0; worst=[]
            for t in sorted({canon(U,V) for U in itertools.combinations(range(V),h)}):
                bd,src=bound_shape(V,t)
                if bd<=D: ok+=1
                else: bad+=1; worst.append((t,bd))
            print(f'V={V} b={b} D={D} h={h}: shapes with proved bound <= D: {ok}; not: {bad}', worst[:6])
