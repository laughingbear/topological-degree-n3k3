#!/usr/bin/env python3
"""Exact check of the family  C_i = round(10^9 * gamma(2 pi i / V)),  gamma(t) = (cos t, sin t, cos 3t, sin 3t)  (odd V):
all minors nonzero, degree (u-independent, 3 u), cut number -- integers only (exactA).   trigfam.py V1 V2 ..."""
import sys, math, random
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from exactA import degree, cuts_exact, all_minors_nonzero
import mpmath as mp
mp.mp.dps=40
def fam(V,p=1,q=3):
    return [[int(mp.nint(10**9*f)) for f in (mp.cos(2*mp.pi*p*i/V),mp.sin(2*mp.pi*p*i/V),mp.cos(2*mp.pi*q*i/V),mp.sin(2*mp.pi*q*i/V))] for i in range(V)]
if __name__=="__main__":
    for V in map(int,sys.argv[1:]):
        C=fam(V); assert all_minors_nonzero(C)
        ds={degree(C,u) for u in ([3,-7,11,5],[-13,2,9,-4],[1,17,-6,-19])}; assert len(ds)==1
        c,_=cuts_exact(C); D=ds.pop()
        print(f"V={V}: all minors nonzero, degree {D} (expected (V-3)/2 = {(V-3)//2}), cuts {c}, Conjecture O allows 3",flush=True)
