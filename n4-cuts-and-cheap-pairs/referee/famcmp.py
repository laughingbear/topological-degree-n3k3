#!/usr/bin/env python3
"""Are the authors' O2 (V=13) and the referee's realised V=15 map combinatorially the trigonometric polygon inscribed in
gamma(t)=(cos t, sin t, cos 3t, sin 3t)?  Compare chirotopes up to mirror image and the dihedral relabellings."""
import sys, json, itertools
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from exactA import det4
from trigfam import fam
def chi(C): return {S:(1 if det4(*[C[s] for s in S])>0 else -1) for S in itertools.combinations(range(len(C)),4)}
def same(A,B):
    V=len(A); a=chi(A); out=[]
    for mirror in (1,-1):
        Bm=[[mirror*r[0]]+r[1:] for r in B]
        for rev in (1,-1):
            for sh in range(V):
                P=[Bm[(sh+rev*i)%V] for i in range(V)]
                if chi(P)==a: out.append((mirror,rev,sh))
    return out
M=json.load(open("/home/claude/bundle/review-2026-11-28-night/data/maps.json"))
r=same(M["O2_V13_cuts6_deg5"],fam(13)); print("O2 vs trig family V=13: identical chirotope under (mirror, reversal, shift):",r[:3],"..." if len(r)>3 else "", "| matches:",len(r))
N=json.load(open("runs/real_model_cut_15_6_6.json"))["C"]
r=same(N,fam(15)); print("referee's V=15 map vs trig family V=15:",r[:3],"| matches:",len(r))
