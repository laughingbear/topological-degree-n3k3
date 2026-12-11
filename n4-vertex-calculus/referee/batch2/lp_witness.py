"""LP witnesses: for every cell with minimal N (and the first few with minimal N_fix / N'), find a max-margin direction by LP,
re-verify its sign vector and recompute N, N_fix, N' directly from cone tests (no sign-vector lookup). usage: python3 lp_witness.py map.npy out.npz [maxcells]"""
import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from reflib import *
from scipy.optimize import linprog
fn, npz = sys.argv[1], sys.argv[2]; maxc = int(sys.argv[3]) if len(sys.argv)>3 else 300
C = unit(np.load(fn)); V=len(C); d = np.load(npz); cells=d['cells']; N=d['N']; Nf=d['Nfix']; Npr=d['Nprime']
from exact_enum import exact_ints, gencross
Z=exact_ints(C); T,_=triangles(V); Hf=np.array([[float(x) for x in gencross(Z[a],Z[b],Z[c])] for (a,b,c) in T]); Hn=Hf/np.linalg.norm(Hf,axis=1)[:,None]; pos = signs(C)>0; RS=RowStructure(V)
def witness(c):
    r = linprog(np.r_[np.zeros(4),-1.0], A_ub=np.c_[-(c[:,None]*Hn), np.ones(len(Hn))], b_ub=np.zeros(len(Hn)), bounds=[(-1,1)]*4+[(0,None)], method="highs")
    n = r.x[:4]/np.linalg.norm(r.x[:4]); return n, -r.fun
for name, arr in (("N",N),("N_fix",Nf),("N'",Npr)):
    idx = np.nonzero(arr==arr.min())[0]; sel = idx[:maxc]; ok=0; vals=[]; margins=[]; dirs=[]
    for i in sel:
        n, mg = witness(cells[i]); W = W_direct(C, n); a,b,cc = RS.counts(W[None], pos); vals.append((a[0],b[0],cc[0])); margins.append(mg); dirs.append(n)
        ok += (np.sign(n@Hn.T).astype(np.int8)==cells[i]).all() and {"N":a[0],"N_fix":b[0],"N'":cc[0]}[name]==arr.min()
    print(f"{fn.split('/')[-1]}: min {name} = {arr.min()} in {len(idx)} cells; LP witnesses checked for {len(sel)}: {ok} verified (sign vector + direct recomputation); "
          f"margins min/median {min(margins):.1e}/{np.median(margins):.1e}; first witnesses: {[np.round(x,5).tolist() for x in dirs[:3]]}; direct (N,N_fix,N') there: {vals[:3]}")
