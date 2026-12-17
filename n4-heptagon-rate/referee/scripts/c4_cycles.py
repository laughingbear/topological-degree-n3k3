# C4(b): for each explicit 3/2 cycle (c4/cycle_*.json), locate the 3/2 leaf containing its heptagon, check that every edge of
# the cycle is exactly tight for that leaf's potential (forced: the cycle sum is 0), and write single-leaf files for the
# project checker at P/Q = 3/2, 30/20 (phi x10, same rate: must be UNSAT) and 29/20 (phi x10: must be SAT).
import json, itertools, glob, sys
from fractions import Fraction
lexS = list(itertools.combinations(range(9), 4))
H7 = list(itertools.combinations(range(7), 4))
D = '/home/claude/review42/docs/p496work/runs/cert32/'
files = {f: [json.loads(l) for l in open(D + f)] for f in ['leaves_3_2_pp.jsonl', 'leaves_3_2_pm.jsonl']}
def in_cube(chi, cube):
    for l in cube:
        S = lexS[abs(l) - 1]
        if chi[','.join(map(str, S))] != (1 if l > 0 else -1): return False
    return True
def chi_t(chi, t):  # ordered tuple
    s = 1; t = list(t)
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s * chi[','.join(map(str, sorted(t)))]
out = []
for fn in sorted(glob.glob('/home/claude/review42/work/c4/cycle_*.json')):
    cy = json.load(open(fn)); chi = cy['chi']; k = cy['k']
    hits = [(f, i) for f, L in files.items() for i, x in enumerate(L[1:]) if in_cube(chi, x['cube'])]
    assert len(hits) == 1, hits
    f, i = hits[0]; hdr = files[f][0]; leaf = files[f][1 + i]
    FS = hdr['FSLIST'][leaf['fs']]; phi = {c: v for c, v in leaf['phi']}
    cls = [sum(1 << b for b, T in enumerate(FS) if chi_t(chi, tuple(T) + (7 + q,)) == 1) for q in range(k + 1)]
    assert cls[0] == cls[k]
    edges = [2 * cy['gains'][q] - 3 + phi.get(cls[q], 0) - phi.get(cls[q + 1], 0) for q in range(k)]
    tot29 = sum(20 * g - 29 for g in cy['gains'])
    print(f"{fn.split('/')[-1]}: H {cy['hmask']} in {f} leaf #{i} (depth {len(leaf['cube'])}, fs {leaf['fs']}); gains {cy['gains']};"
          f" phi along cycle {[phi.get(c, 0) for c in cls]}; edge values 2g-3+phiJ-phiK = {edges} (all 0 = tight);"
          f" cycle sum at 29/20: {tot29} > 0 => no potential at rate 29/20 for ANY quotient/cube containing H")
    for tag, P, Q, mul in (('r32', 3, 2, 1), ('r30_20', 30, 20, 10), ('r29_20', 29, 20, 10)):
        h = dict(hdr); h['P'], h['Q'] = P, Q
        lf = dict(leaf); lf['phi'] = [[c, v * mul] for c, v in leaf['phi']]
        with open(f"/home/claude/review42/work/c4/leaf_H{cy['hmask']}_{tag}.jsonl", 'w') as fo:
            fo.write(json.dumps(h) + '\n' + json.dumps(lf) + '\n')
