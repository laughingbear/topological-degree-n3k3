
# item4_real_configs.py -- real configurations (points of R^3 lifted to (x,1): (R) holds), V=27, three pairs with gaps 7:
# S(U) by one ordering, vectorised; random sampling + hill climbing on |S|; Theorem L says |S| <= 54.
import sys, os, itertools, time
import numpy as np
sys.path.insert(0, os.path.abspath('review_L/code'))
from lenc import *
LOG = open('review_L/logs/item4_real_configs.log', 'a')
def out(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
def plan(V, order):
    idx = []; sg = []
    for i, u in enumerate(order):
        N = set(order[:i])
        for j in slots_of(V, u):
            g, subs = slot_tuples(V, u, j)
            for t in [g] + subs: idx.append(t); sg.append((-1) ** len(set(t) & N))
    return np.array(idx).reshape(-1, 4, 4), np.array(sg).reshape(-1, 4)
def S_of(P, pl):
    idx, sg = pl; v = np.sign(np.linalg.det(P[idx])) * sg
    plus = (v[:, 0] > 0) & (v[:, 1:] < 0).all(1); minus = (v[:, 0] < 0) & (v[:, 1:] > 0).all(1)
    return int(plus.sum() - minus.sum())
def lift(X): return np.hstack([X, np.ones((len(X), 1))])
rng = np.random.default_rng(int(os.environ.get('SEED', 1)))
def starts(V, kind):
    if kind == 'gauss': return rng.standard_normal((V, 3))
    t = np.sort(rng.uniform(-1, 1, V)) if kind == 'moment' else np.linspace(0, 2 * np.pi, V, endpoint=False) + rng.normal(0, .02, V)
    if kind == 'moment': return np.stack([t, t ** 2, t ** 3], 1)
    if kind == 'trig': return np.stack([np.cos(t), np.sin(t), np.cos(2 * t)], 1)
    if kind == 'trig3': return np.stack([np.cos(t), np.sin(t), np.cos(3 * t)], 1)
def campaign(V, ys, bound, nrand, nclimb, steps, label):
    pairs = [(y, (y + 1) % V) for y in ys]; orders = list(pair_block_orderings(pairs)); pl = plan(V, orders[0]); pl2 = plan(V, orders[-1])
    t0 = time.time(); vals = []
    for kind in ('gauss', 'moment', 'trig', 'trig3'):
        for _ in range(nrand):
            P = lift(starts(V, kind)); s = S_of(P, pl); assert s == S_of(P, pl2); vals.append(s)
    out(f'{label}: {4*nrand} sampled real configurations (gaussian, moment curve, two trigonometric curves): S ranges {min(vals)}..{max(vals)}; first and last pair-block orderings agree on all; bound {bound}; values above bound: {sum(abs(v) > bound for v in vals)}')
    best = 0; nev = 0
    for c in range(nclimb):
        X = starts(V, ('gauss', 'moment', 'trig', 'trig3')[c % 4]); cur = abs(S_of(lift(X), pl)); sc = np.abs(X).mean()
        for st in range(steps):
            Y = X.copy(); k = rng.integers(1, 4); ii = rng.choice(V, k, replace=False); Y[ii] += rng.standard_normal((k, 3)) * sc * rng.choice((.02, .1, .5))
            v = abs(S_of(lift(Y), pl)); nev += 1
            if v >= cur: X, cur = Y, v
        P = lift(X); allsums = {S_of(P, plan(V, o)) for o in orders[::7]}; assert len(allsums) == 1 and abs(next(iter(allsums))) == cur
        best = max(best, cur)
    out(f'{label}: hill climbing on |S| ({nclimb} starts x {steps} steps, {nev} evaluations): largest |S| found = {best}; bound = {bound}; above bound: {best > bound}; every final configuration re-checked on 7 pair-block orderings (all equal)  [{time.time()-t0:.0f}s]')
campaign(27, (0, 9, 18), 54, 2000, 16, 4000, 'V=27 three pairs (0,1),(9,10),(18,19)')
campaign(19, (0, 9), 24, 2000, 12, 3000, 'V=19 two pairs (0,1),(9,10)')
# L6-type check with the lenc evaluator (independent of the vectorised one): all 48 pair-block orderings agree
V = 27; pairs = [(0, 1), (9, 10), (18, 19)]; n = 0
for kind in ('gauss', 'moment', 'trig'):
    for rep in range(3):
        P = lift(starts(V, kind)); cache = {}
        def chi(S, P=P, cache=cache):
            if S not in cache: cache[S] = int(np.sign(np.linalg.det(P[list(S)])))
            return cache[S]
        sums = {ordering_sum(chi, V, o) for o in pair_block_orderings(pairs)}; assert len(sums) == 1
        assert next(iter(sums)) == S_of(P, plan(V, next(pair_block_orderings(pairs)))); n += 1
out(f'L6-type check: {n} real configurations at V=27, all 48 pair-block ordering sums equal (plain evaluator) and equal to the vectorised value')
