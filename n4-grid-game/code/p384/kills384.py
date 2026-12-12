"""P384 kill check: for every kill in the walk jsons: uncapped route (already recorded), exact game, full GP validity, LP, and a real
realisation attempt (hinge-loss); if realised, recompute U0, route and game from the exact signs of the coordinates.
usage: python3 kills384.py OUT.json LOG WALK.json [...]"""
import sys, os, json, itertools, collections, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route384 as R
W = R.W; I = R.I
outj, logf, walks = sys.argv[1], sys.argv[2], sys.argv[3:]
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
def realise(vec, N, tries=12, seed=0):
    from scipy.optimize import minimize
    tix = W.tix_of(N); TT = list(tix); T = np.array(TT); s = np.array(vec, dtype=float); r = np.random.default_rng(seed)
    def f(x):
        G = x.reshape(N, 3); nr = np.linalg.norm(G, axis=1)[:, None]; G = G / nr
        A_, B_, C_ = G[T[:, 0]], G[T[:, 1]], G[T[:, 2]]
        d = np.einsum('ij,ij->i', A_, np.cross(B_, C_)); m = 0.02 - s * d; act = m > 0
        gd = np.zeros_like(G); wgt = (-2 * s * m * act)[:, None]
        np.add.at(gd, T[:, 0], wgt * np.cross(B_, C_)); np.add.at(gd, T[:, 1], wgt * np.cross(C_, A_)); np.add.at(gd, T[:, 2], wgt * np.cross(A_, B_))
        gd = (gd - np.sum(gd * G, axis=1)[:, None] * G) / nr
        return np.sum(m[act] ** 2), gd.ravel()
    for t in range(tries):
        res = minimize(f, r.normal(size=N * 3), jac=True, method='L-BFGS-B', options=dict(maxiter=10000))
        G = res.x.reshape(N, 3); v = W.chi_vec_from_coords(G, tix)
        if v is not None and np.array_equal(v, np.array(vec, dtype=np.int8)): return G
    return None
tal = collections.Counter(); rows = []; seen = set()
for wf in walks:
    D = json.load(open(wf))
    for kr in D['kills']:
        vec = np.array(kr['vec'], dtype=np.int8); N = len(kr['g']) if kr['g'] else None
        N = D['N']; key = vec.tobytes()
        if key in seen: continue
        seen.add(key); tix = W.tix_of(N)
        e, g = R.route_eval(vec, N, tix, exhaustive=True, cap=10 ** 8)
        chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']; A = I.abstract(G)
        game = int(I.game_dp(A, k, W.BT, W.WT)); lp = I.parity_lp(G)
        gp = bool(W.gp_ok_all(vec, N, tix))
        row = dict(walk=os.path.basename(wf), N=N, U0=e['U0'], route=e['route'], ncand=e['ncand'], nfam=e['nfam'], capped=e['capped'],
                   game=game, LP=lp, k2=k * k, gp_all=gp)
        Gc = realise(vec, N, seed=len(rows))
        if Gc is not None:
            v2 = W.chi_vec_from_coords(Gc, tix)
            e2, _ = R.route_eval(v2, N, tix, exhaustive=True, cap=10 ** 8)
            row.update(realised=True, coords=Gc.tolist(), real_U0=e2['U0'], real_route=e2['route'])
            tal['realised'] += 1
            if e2['route'] > 0: tal['REAL state with route > 0'] += 1
        else:
            row['realised'] = False; tal['not realised'] += 1
        tal['distinct kills'] += 1; tal['gp valid'] += gp; tal['route > 0 (uncapped)'] += e['route'] > 0; tal['game <= 0'] += game <= 0
        tal['LP <= k^2'] += lp <= k * k + 1e-6
        rows.append(row)
        P(json.dumps({x: row[x] for x in ('walk', 'N', 'U0', 'route', 'ncand', 'nfam', 'capped', 'game', 'LP', 'k2', 'gp_all', 'realised')}))
for kk, v in sorted(tal.items()): P('%-32s %d' % (kk, v))
json.dump(dict(argv=sys.argv, tally=dict(tal), rows=rows), open(outj, 'w'))
