"""helpers for the odd-gap search: own peeling gap and parity of the optimum (definitions as in item2_peel.py)"""
import os, sys, itertools
import numpy as np
import ownlib as O
PKG = os.environ.get('PKG14', '')
_T = {}
def tables():
    if 'bt' not in _T:
        _T['bt'], _T['wt'] = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
    return _T['bt'], _T['wt']
def row1_faces(k): return [('W', 1)] + [('B', (1, t)) for t in range(3, k + 1)]
def R1_of(S):
    bt, wt = tables(); k = S.k; fixed = {('mu', 2): 1}
    for t in range(3, k + 1):
        v = ('P', O.Xset(1, t))
        if v in S.vix: fixed[v] = 0
    return O.game(S, bt, wt, fixed, faces=row1_faces(k))
def parity_opt(S):
    bt, wt = tables()
    fs = sorted(S.faces, key=lambda f: (f[1], 0) if f[0] == 'W' else (f[1][0], f[1][1]))
    facs = []; prev = None
    for i, f in enumerate(fs):
        vl, arr, odd = S.factor(f, bt, wt, None, want_odd=True); cur = ('par', i)
        big = np.full((2,) * (len(vl) + 2), 10 ** 6, dtype=np.int64)
        for bits in itertools.product((0, 1), repeat=len(vl)):
            for pp in (0, 1): big[bits + (pp, pp ^ int(odd[bits]))] = arr[bits]
        facs.append((vl + [cur], big[..., 0, :]) if prev is None else (vl + [prev, cur], big)); prev = cur
    out = {}
    for par in (0, 1):
        sel = np.full((2,), 10 ** 6, dtype=np.int64); sel[par] = 0
        v = O.minplus_eliminate(facs + [([prev], sel)], None); out[par] = v if v < 10 ** 5 else None
    return out
def peel_quick(S, C):
    bt, wt = tables()
    g = O.game(S, bt, wt); Sp = O.State(np.ascontiguousarray(C[2:, 2:, 2:])); gp = O.game(Sp, bt, wt); R1 = R1_of(S)
    po = parity_opt(S)
    return dict(game=g, gP1=gp, R1=R1, gap1=gp + R1 - g, oddopt=(po[1] is not None and (po[0] is None or po[1] < po[0])))
