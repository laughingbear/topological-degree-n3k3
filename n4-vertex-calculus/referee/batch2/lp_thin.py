import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_enum import enumerate_cells
from scipy.optimize import linprog
fn = sys.argv[1]; C = np.load(fn); C = C/np.linalg.norm(C, axis=1)[:, None]
res = enumerate_cells(C, log=lambda s: None); Hn = res['Hf']/np.linalg.norm(res['Hf'], axis=1)[:, None]
fails = []
for i, c in enumerate(res['cells']):
    r = linprog(np.zeros(4), A_ub=-(c[:, None]*Hn), b_ub=-np.ones(len(Hn))*1e-6, bounds=[(-1,1)]*4, method="highs")
    if r.status != 0: fails.append(i)
print("fail at 1e-6:", len(fails))
for i in fails:
    c = res['cells'][i]; best = None
    for d in (1e-8, 1e-10, 1e-12):
        r = linprog(np.zeros(4), A_ub=-(c[:, None]*Hn), b_ub=-np.ones(len(Hn))*d, bounds=[(-1,1)]*4, method="highs")
        if r.status == 0: best = d; break
    # maximise the margin: max t s.t. c*(n.H) >= t, |n|<=1 (box)
    r = linprog(np.r_[np.zeros(4), -1.0], A_ub=np.c_[-(c[:, None]*Hn), np.ones(len(Hn))], b_ub=np.zeros(len(Hn)), bounds=[(-1,1)]*4+[(0,None)], method="highs")
    print(f"  cell {i}: feasible at margin {best}; max margin (box |n_i|<=1) = {-r.fun:.2e}")
