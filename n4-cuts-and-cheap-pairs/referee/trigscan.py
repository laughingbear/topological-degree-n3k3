#!/usr/bin/env python3
"""Scan of the cyclically symmetric polygons C_i = (cos(2 pi p i/V), sin(2 pi p i/V), cos(2 pi q i/V), sin(2 pi q i/V)),
1 <= p < q < V: floating-point degree and cut number; prints, for each V, the largest |degree| for each cut number.
(Anything reported in REPORT.md from here was re-checked with exact integers by finalize.py.)   trigscan.py VMIN VMAX"""
import sys, json, numpy as np
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__))); import fast
u=np.array([0.31,-0.72,1.13,0.54])
for V in range(int(sys.argv[1]),int(sys.argv[2])+1):
    best={}
    for p in range(1,V):
        for q in range(p+1,V):
            i=np.arange(V); C=np.stack([np.cos(2*np.pi*p*i/V),np.sin(2*np.pi*p*i/V),np.cos(2*np.pi*q*i/V),np.sin(2*np.pi*q*i/V)],1)
            if fast.minminor(C)<1e-9: continue
            D,m=fast.deg(C,u)
            if m<1e-9: continue
            c=fast.cuts(C)
            if c not in best or abs(D)>best[c][0]: best[c]=(abs(D),p,q)
    print(f"V={V}: cuts -> (max |deg|, p, q): {dict(sorted(best.items()))}",flush=True)
