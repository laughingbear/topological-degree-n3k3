"""P422 (b)-(d), own code: SAT encoding of uniform rank-3 chirotopes (3-term Grassmann-Pluecker) with crossing indicators.
usage (cwd p422/): python b422.py tables N        -> all crossing tables with U > B(n) (chi(012) = +), compared with P421's
                   python b422.py hard            -> N = 10: Lemma-G block check on every table; for hard tables all chirotopes + exact LP
Variables: x_t (t = sorted triple) true <=> chi(t) = +1; y_p (crossing pair p) true <=> the 4-set of p is positive."""
import sys, os, json, itertools, time, collections
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
sys.path.insert(0, 'p420')
def Bn(n): return sum((j - 1) // 2 for j in range(3, n + 1))
class Enc:
    def __init__(self, N):
        self.N = N; self.T = list(itertools.combinations(range(N), 3)); self.x = {t: i + 1 for i, t in enumerate(self.T)}; self.top = len(self.T)
        self.cl = []
        # chi of an unsorted triple as (var, sign)
        def chs(a, b, c):
            t = [a, b, c]; s = 1
            for i in range(3):
                for j in range(2 - i):
                    if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
            return self.x[tuple(t)], s
        for Y in itertools.combinations(range(N), 5):
            for xi in range(5):
                x0 = Y[xi]; y = [v for v in Y if v != x0]
                tr = [(chs(x0, y[0], y[1]), chs(x0, y[2], y[3]), 1), (chs(x0, y[0], y[2]), chs(x0, y[1], y[3]), -1), (chs(x0, y[0], y[3]), chs(x0, y[1], y[2]), 1)]
                vs = sorted({v for p, q, s in tr for v in (p[0], q[0])})
                for vals in itertools.product((1, -1), repeat=len(vs)):
                    V = dict(zip(vs, vals)); t = [s * V[p[0]] * p[1] * V[q[0]] * q[1] for p, q, s in tr]
                    if t[0] == t[1] == t[2]: self.cl.append([(-v if V[v] == 1 else v) for v in vs])
        self.cl.append([self.x[(0, 1, 2)]])
        self.pairs = [(i, j) for i in range(1, N) for j in range(i + 2, N)]; self.y = {}
        for (i, j) in self.pairs:
            a, b, c, d = i - 1, i, j - 1, j; self.top += 1; yv = self.top; self.y[(i, j)] = yv
            ent = [(self.x[(b, c, d)], 1), (self.x[(a, c, d)], -1), (self.x[(a, b, d)], 1), (self.x[(a, b, c)], -1)]
            for vals in itertools.product((1, -1), repeat=4):
                e = [vals[k] * ent[k][1] for k in range(4)]; pos = e[0] == e[1] == e[2] == e[3]
                base = [(-ent[k][0] if vals[k] == 1 else ent[k][0]) for k in range(4)]
                self.cl.append(base + [yv if pos else -yv])
    def mask(self, model):
        m = 0; S = set(v for v in model if v > 0)
        for (a, b, c), v in self.x.items():
            if v not in S: m |= 1 << (c * (c - 1) * (c - 2) // 6 + b * (b - 1) // 2 + a)
        return m
def tables(N, log):
    E = Enc(N); n = N - 1; B = Bn(n); ys = [E.y[p] for p in E.pairs]
    card = CardEnc.atleast(lits=ys, bound=B + 1, top_id=E.top, encoding=EncType.seqcounter)
    s = Solver(name='cadical153', bootstrap_with=E.cl + card.clauses); out = []; t0 = time.time()
    while s.solve():
        M = set(v for v in s.get_model() if v > 0); tab = tuple(1 if E.y[p] in M else 0 for p in E.pairs); out.append(tab)
        s.add_clause([(-E.y[p] if tab[k] else E.y[p]) for k, p in enumerate(E.pairs)])
    log('N = %d: %d crossing tables with U > %d (%.0f s; %d GP clauses + crossing clauses, solver cadical153, cardinality seqcounter)' % (N, len(out), B, time.time() - t0, len(E.cl)))
    return E, out
def max_blocks(N, tab, pairs):
    from scipy.optimize import milp, LinearConstraint, Bounds
    import numpy as np
    T = {p for p, v in zip(pairs, tab) if v}
    blocks = [((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)) for (i, j) in pairs if j >= i + 3 and {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} <= T]
    if not blocks: return 0
    P = sorted(T); ix = {p: k for k, p in enumerate(P)}; A = np.zeros((len(P), len(blocks)))
    for g, bl in enumerate(blocks):
        for p in bl: A[ix[p], g] = 1
    r = milp(-np.ones(len(blocks)), constraints=LinearConstraint(A, -np.inf, 1), integrality=np.ones(len(blocks)), bounds=Bounds(0, 1))
    return int(round(-r.fun))
if __name__ == '__main__':
    mode = sys.argv[1]; L = open('out/b422_%s.log' % '_'.join(sys.argv[1:]), 'w')
    def log(*a): s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
    log('# command: python b422.py ' + ' '.join(sys.argv[1:]) + '   (cwd p422/)')
    F = json.load(open('fable_sat_tables.json'))
    if mode == 'tables':
        N = int(sys.argv[2]); E, out = tables(N, log)
        fp = [tuple(p) for p in F['pairs%d' % N]]; assert fp == E.pairs, 'pair order differs'
        FT = {tuple(t) for t in F['tabs%d' % N]}; MT = set(out)
        log('(b) N = %d: own %d, P421 %d, equal as sets: %s (only own %d, only P421 %d)' % (N, len(MT), len(FT), MT == FT, len(MT - FT), len(FT - MT)))
        json.dump(sorted(out), open('out/b422_tables_N%d.json' % N, 'w'))
    if mode == 'hard':
        from lib420 import analyse
        N = 10; n = 9; B = Bn(n); E = Enc(N); tabs = [tuple(t) for t in json.load(open('out/b422_tables_N10.json'))]
        hard = []
        for t in tabs:
            need = -(-(sum(t) - B) // 2)
            if max_blocks(N, t, E.pairs) < need: hard.append(t)
        log('(c) N = 10: %d tables, %d hard (fewer than need crossing-disjoint full 2x2 blocks, j >= i + 3)' % (len(tabs), len(hard)))
        s = Solver(name='cadical153', bootstrap_with=E.cl); nchi = 0; worst = None; byU = collections.Counter(); t0 = time.time(); bad = 0; nopack = 0
        for t in hard:
            assum = [(E.y[p] if v else -E.y[p]) for p, v in zip(E.pairs, t)]; blocks = []
            while s.solve(assumptions=assum):
                M = s.get_model(); mask = E.mask(M); o = analyse(N, mask); nchi += 1; byU[(o['U'], str(o['lp']))] += 1
                assert o['U'] == sum(t)
                if worst is None or o['lp'] > worst[0]: worst = (o['lp'], hex(mask), o['U'])
                if o['lp'] > B: bad += 1; log('*** LP bound %s > %d on chi %s' % (o['lp'], B, hex(mask)))
                if o['packbound'] > B: nopack += 1; log('    packing short: chi %s U %d nu %d need %d LP %s' % (hex(mask), o['U'], o['nu'], o['need'], o['lp']))
                cl = [(-v if v > 0 else -v) * 0 for v in []]
                s.add_clause([-v for v in M if abs(v) <= len(E.T)])
            if nchi and nchi % 2000 < 40: log('  ... %d chirotopes, %.0f s' % (nchi, time.time() - t0))
        log('(d) N = 10 hard tables: %d chirotopes (chi(012) = +); max exact LP bound %s (chi %s, U %d); LP bound > 16 on %d; packing bound > 16 on %d; %.0f s' % (nchi, worst[0], worst[1], worst[2], bad, nopack, time.time() - t0))
        log('(U, LP bound) counts: ' + str(sorted(byU.items())))
