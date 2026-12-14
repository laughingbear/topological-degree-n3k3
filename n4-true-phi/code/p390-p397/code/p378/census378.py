"""P378 census: per state, the grid game split by face class at an exact optimal labelling (MILP, value cross-checked
with the referee's row DP), I_hex / I_bdry (X, Y, corner), boundary containment counts, LP.
usage: python3 census378.py OUT.json SET=FILE[,..] [SET=..] [--every SET=n] [--part i/n]"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import walk378 as W
I = W.I; L = W.L

def face_labels(fa, k):
    labs = [Q for Q in fa['ports'].values() if Q is not None]
    if fa['kind'] == 'W':
        s = fa['s']
        if s != 1: labs.append(('mu', s))
        if s != k - 1: labs.append(('mu', s + 1))
    return labs

def game_milp(A, k):
    labs = I.labels_of(A, k); lix = {l: i for i, l in enumerate(labs)}
    cols = []; cost = []; rowsA = []
    faces = list(A)
    fl = {f: face_labels(A[f], k) for f in faces}
    nvar = len(labs)
    zix = {}
    for f in faces:
        for bits in itertools.product((0, 1), repeat=len(fl[f])):
            lab = dict(zip(fl[f], bits))
            for l in labs:
                lab.setdefault(l, 0)
            zix[(f, bits)] = nvar; nvar += 1
            cost.append(float(I.face_cost(A[f], lab, W.BT, W.WT, k)))
    c = np.zeros(nvar); c[len(labs):] = cost
    nrow = len(faces) + sum(len(fl[f]) for f in faces)
    M = lil_matrix((nrow, nvar)); r = 0
    for f in faces:
        for bits in itertools.product((0, 1), repeat=len(fl[f])):
            M[r, zix[(f, bits)]] = 1
        r += 1
    for f in faces:
        for j, l in enumerate(fl[f]):
            for bits in itertools.product((0, 1), repeat=len(fl[f])):
                if bits[j]: M[r, zix[(f, bits)]] = 1
            M[r, lix[l]] = -1; r += 1
    lo = np.zeros(nrow); hi = np.zeros(nrow); lo[:len(faces)] = 1; hi[:len(faces)] = 1
    res = milp(c, constraints=LinearConstraint(M.tocsr(), lo, hi), integrality=np.ones(nvar), bounds=Bounds(0, 1))
    assert res.status == 0, res.message
    x = np.round(res.x).astype(int)
    lab = {l: int(x[lix[l]]) for l in labs}
    fc = {f: I.face_cost(A[f], lab, W.BT, W.WT, k) for f in faces}
    return sum(fc.values()), lab, fc

def classify(fa, k):
    if fa['kind'] == 'W':
        return 'W'
    c = fa['c']
    if c == 3:
        if not fa['ports']: return 'B3hex'
        if all(Q is None for Q in fa['ports'].values()): return 'B3bdry'
        return 'B3shared'
    return 'B%d' % c

def census_state(vec, N, tix, want_lp=True):
    chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']
    A = I.abstract(G)
    gdp = I.game_dp(A, k, W.BT, W.WT)
    gm, lab, fc = game_milp(A, k)
    assert gm == gdp, ('milp != dp', gm, gdp)
    ev = W.evaluate(vec, N, tix, False)
    bycls = collections.Counter(); ncls = collections.Counter()
    for f, fa in A.items():
        cl = classify(fa, k); bycls[cl] += fc[f]; ncls[cl] += 1
    # boundary containments: row-1 faces with an Xup port (g0 inside the antipodal column triangle), col-k faces with Ylo
    rowX = []; colY = []
    for f, fa in A.items():
        if fa['kind'] == 'W':
            s = fa['s']
            if s == 1 and 'Xup' in fa['ports']: rowX.append(('W', 1, fa['ports']['Xup'] is None))
            if s == k - 1 and 'Ylo' in fa['ports']: colY.append(('W', k - 1, fa['ports']['Ylo'] is None))
        else:
            s, t = fa['st']
            if s == 1 and 'Xup' in fa['ports']: rowX.append(('B', t, fa['ports']['Xup'] is None, fa['c']))
            if t == k and 'Ylo' in fa['ports']: colY.append(('B', s, fa['ports']['Ylo'] is None, fa['c']))
    wexc = [str(fc[f]) for f in sorted(A) if A[f]['kind'] == 'W']
    out = dict(N=N, k=k, game=str(gdp), Ihex=ev['Ihex'], IbX=ev['IbX'], IbY=ev['IbY'], IbXY=ev['IbXY'],
               cost_by_class={a: str(b) for a, b in bycls.items()}, n_by_class=dict(ncls), wexc=wexc,
               rowX=rowX, colY=colY, hexpos=ev['hexpos'], bpos=ev['bpos'])
    if want_lp:
        out['LP'] = I.parity_lp(G) if any(G['cyc'][f] for f in G['faces']) else 0.0
    return out

def load(spec, every):
    out = []
    for fn in spec.split(','):
        Dd = json.load(open(fn))
        if isinstance(Dd, dict) and 'kept' in Dd:
            out += [('chi', Dd['N'], r['chi'], os.path.basename(fn), i) for i, r in enumerate(Dd['kept'])]; continue
        if isinstance(Dd, dict) and 'reservoir' in Dd:
            out += [('chi', Dd['N'], r['vec'], os.path.basename(fn), i) for i, r in enumerate(Dd['reservoir'])]; continue
        if isinstance(Dd, dict): Dd = Dd.get('states', [])
        out += [('g', len(r['g']), r['g'], os.path.basename(fn), i) for i, r in enumerate(Dd)]
    return out[::every]

if __name__ == '__main__':
    args = sys.argv[1:]; outj = args[0]; every = {}; sets = []; part = (0, 1); i = 1
    while i < len(args):
        if args[i] == '--every': nm, v = args[i + 1].split('='); every[nm] = int(v); i += 2
        elif args[i] == '--part': a, b = args[i + 1].split('/'); part = (int(a), int(b)); i += 2
        else: nm, fs = args[i].split('=', 1); sets.append((nm, fs)); i += 1
    res = []; t0 = time.time(); TIX = {}
    for nm, fs in sets:
        for j, (kind, N, data, src, idx) in enumerate(load(fs, every.get(nm, 1))):
            if j % part[1] != part[0]: continue
            tix = TIX.setdefault(N, W.tix_of(N))
            vec = np.array(data, dtype=np.int8) if kind == 'chi' else W.chi_vec_from_coords(data, tix)
            if vec is None:
                res.append(dict(set=nm, src=src, idx=idx, skipped='near-degenerate')); continue
            r = census_state(vec, N, tix); r.update(set=nm, src=src, idx=idx); res.append(r)
    json.dump(dict(argv=['census378.py'] + args, elapsed=time.time() - t0, rows=res), open(outj, 'w'))
    print('done', len(res), 'states, %.0f s' % (time.time() - t0))
