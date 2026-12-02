import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # bundle folder (works with python3 -I)
# relaxation maximum of S(U) for U={-2,0,1,3}: (R) on all 5-sets + GP on all 6-sets, all orderings, both fans (lattice demand)
import sys, time
from enc4 import *
V=int(sys.argv[1]); b=(V-3)//2; U=tuple(sorted({(-2)%V,0,1,3})); dmax=12
e=build(V,U,dmax,R=True,G=True); t=time.time(); s=Cadical153(bootstrap_with=e.cl); A=list(e.sel.values())
for d in range(0,dmax+1):
    if s.solve(assumptions=[e.GU[d]]+A):
        print(f'V={V} b={b}: relaxation max of S = 4b-{d} = {4*b-d}  (depth law f = {4*b-6}; pattern-only = {4*b-5}) ({time.time()-t:.0f} s)',flush=True); break
