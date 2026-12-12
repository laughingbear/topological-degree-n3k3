"""P380: counting lemma for the augmenting-path rule.  From U0 (tau = 0, best mu): nu* = max number of face-disjoint paths
(<= MAXL shared facets) whose joint move alone saves >= 2; nu_comb = max face-disjoint combinatorial partner paths (ends B3 with the
path's port / W2/1 window; interior B2, W1/1, W2/2; <= 4 facets).  Tests U0 <= 2 nu*, U0 <= 2 nu_comb, joint application.
usage: python3 count380.py OUT.json SET=FILE[,..] [...] [--every SET=n] [--part i/n] [--maxl L]"""
import sys, os, json, itertools, collections, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import walk378 as W, census378 as C, greedy379 as Gr
I = W.I

def ftype(A, f):
    fa = A[f]
    return ('W%d/%d' % (len(fa['tile']), len(fa['sing']))) if fa['kind'] == 'W' else 'B%d' % fa['c']

def paths(g, maxl):
    """all simple face paths: list of (labels tuple, faces tuple) with faces f0..fm, label Qi shared by f_{i-1}, f_i"""
    out = []
    for f0 in g.A:
        stack = [((), (f0,))]
        while stack:
            labs, faces = stack.pop()
            if labs: out.append((labs, faces))
            if len(labs) >= maxl: continue
            f = faces[-1]
            for Q in g.fl[f]:
                if not isinstance(Q, frozenset) or Q in labs: continue
                for f2 in g.touch[Q]:
                    if f2 != f and f2 not in faces:
                        stack.append((labs + (Q,), faces + (f2,)))
    seen = set(); res = []
    for labs, faces in out:            # a path and its reverse are the same
        key = frozenset(labs)
        if key in seen: continue
        seen.add(key); res.append((labs, faces))
    return res

def max_disjoint(cands, faces_all):
    if not cands: return 0, []
    fi = {f: i for i, f in enumerate(faces_all)}
    M = lil_matrix((len(faces_all), len(cands)))
    for j, (labs, faces) in enumerate(cands):
        for f in faces: M[fi[f], j] = 1
    res = milp(-np.ones(len(cands)), constraints=LinearConstraint(M.tocsr(), 0, 1), integrality=np.ones(len(cands)), bounds=Bounds(0, 1))
    x = np.round(res.x).astype(int)
    return int(x.sum()), [cands[j] for j in range(len(cands)) if x[j]]

def comb_ok(g, labs, faces):
    if len(labs) > 4: return False
    A = g.A; ends = (faces[0], faces[-1])
    for f in ends:
        t = ftype(A, f)
        if not (t == 'B3' or t == 'W2/1'): return False
    for f in faces[1:-1]:
        if ftype(A, f) not in ('B2', 'W1/1', 'W2/2'): return False
    return True

def run_state(vec, N, tix, maxl):
    chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']; A = I.abstract(G)
    g = Gr.Game(A, k)
    lab0 = g.mu_opt({l: 0 for l in g.taus}); U0 = g.total(lab0)
    out = dict(k=k, U0=int(U0), opt=int(I.game_dp(A, k, W.BT, W.WT)))
    if U0 <= 0:
        return out
    base, _ = Gr.joint_total(g, lab0)
    P = paths(g, maxl); sav = []
    for labs, faces in P:
        l2 = dict(lab0)
        for Q in labs: l2[Q] = 1
        v, _ = Gr.joint_total(g, l2); sav.append(int(base - v))
    good = [p for p, s in zip(P, sav) if s >= 2]
    comb = [p for p in P if comb_ok(g, *p)]
    nu_s, sel_s = max_disjoint(good, list(A))
    nu_c, sel_c = max_disjoint(comb, list(A))
    def apply(sel):
        l2 = dict(lab0)
        for labs, faces in sel:
            for Q in labs: l2[Q] = 1
        v, _ = Gr.joint_total(g, l2); return int(v)
    out.update(npaths=len(P), nsave2=len(good), ncomb=len(comb), nu_s=nu_s, nu_c=nu_c, after_s=apply(sel_s), after_c=apply(sel_c),
               comb_saving=sorted(collections.Counter(s for p, s in zip(P, sav) if comb_ok(g, *p)).items()),
               save_types=sorted(collections.Counter((ftype(A, p[1][0]), ftype(A, p[1][-1])) for p in good).items())[:12],
               maxsave=max(sav) if sav else 0)
    return out

if __name__ == '__main__':
    args = sys.argv[1:]; outj = args[0]; every = {}; sets = []; part = (0, 1); maxl = 5; i = 1
    while i < len(args):
        if args[i] == '--every': nm, v = args[i + 1].split('='); every[nm] = int(v); i += 2
        elif args[i] == '--part': a, b = args[i + 1].split('/'); part = (int(a), int(b)); i += 2
        elif args[i] == '--maxl': maxl = int(args[i + 1]); i += 2
        else: nm, fs = args[i].split('=', 1); sets.append((nm, fs)); i += 1
    res = []; t0 = time.time(); TIX = {}
    for nm, fs in sets:
        for j, (kind, N, data, src, idx) in enumerate(C.load(fs, every.get(nm, 1))):
            if j % part[1] != part[0]: continue
            tix = TIX.setdefault(N, W.tix_of(N))
            vec = np.array(data, dtype=np.int8) if kind == 'chi' else W.chi_vec_from_coords(data, tix)
            if vec is None: continue
            r = run_state(vec, N, tix, maxl); r.update(set=nm, src=src, idx=idx); res.append(r)
    json.dump(dict(argv=['count380.py'] + args, elapsed=time.time() - t0, rows=res), open(outj, 'w'))
    print('done', len(res), '%.0f s' % (time.time() - t0))
