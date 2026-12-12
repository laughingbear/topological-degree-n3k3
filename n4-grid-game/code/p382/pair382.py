"""P382 (1): exact realisability table for consecutive window pairs.
Window W(s) occupies labels 0..5 of an 8-label block, W(s+1) labels 2..7.  A window key (tile, sing, ports) = crossing status of 8
four-subsets of its labels (WIN_H / WIN_PORT edges of rlib10: edge e on the face cycle iff T - e crosses).  SAT: a uniform rank-3
chirotope on 8 labels (all 3-term Grassmann-Pluecker relations, pivot form of chiro373.gp_ok_all) realising both keys.
All uniform rank-3 oriented matroids on <= 8 elements are realisable (Goodman-Pollack 1980), so SAT <=> occurs for 8 real vectors.
usage: python3 pair382.py TABLES_DIR OUT.json LOG [--census CENSUS_ROWS_SPEC]"""
import sys, os, json, itertools, time, collections
from fractions import Fraction as Fr
from pysat.solvers import Cadical153
HERE = os.path.dirname(os.path.abspath(__file__))

WIN_H = {(4, 5): 'Sl', (2, 5): 'a3', (2, 3): 'a4', (0, 5): 'b3', (0, 3): 'b4', (0, 1): 'Su'}
WIN_PORT = {(1, 2): 'Xup', (3, 4): 'Ylo'}

def perm_sign(a, b, c):
    s = 1
    if a > b: s = -s
    if a > c: s = -s
    if b > c: s = -s
    return s

class Enc:
    def __init__(self, N):
        self.N = N
        self.var = {t: i + 1 for i, t in enumerate(itertools.combinations(range(N), 3))}
        self.clauses = []
        self._gp()
    def lit(self, a, b, c):
        """literal that is TRUE iff chi(a,b,c) = +1 (a,b,c in any order)"""
        v = self.var[tuple(sorted((a, b, c)))]
        return v if perm_sign(a, b, c) > 0 else -v
    def _gp(self):
        N = self.N
        for s in range(N):
            rest = [u for u in range(N) if u != s]
            for a, b, c, d in itertools.combinations(rest, 4):
                lits = [self.lit(s, a, b), self.lit(s, c, d), self.lit(s, a, c), self.lit(s, b, d), self.lit(s, a, d), self.lit(s, b, c)]
                for bits in itertools.product((1, -1), repeat=6):
                    t1 = bits[0] * bits[1]; t2 = -bits[2] * bits[3]; t3 = bits[4] * bits[5]
                    if t1 == t2 == t3:      # forbidden assignment -> clause excluding it
                        self.clauses.append([(-l if x > 0 else l) for l, x in zip(lits, bits)])
    def crossing_lits(self, Q):
        a, b, c, d = sorted(Q)
        # s = (chi(bcd), -chi(acd), chi(abd), -chi(abc)) all equal
        return [self.lit(b, c, d), -self.lit(a, c, d), self.lit(a, b, d), -self.lit(a, b, c)]
    def cross_clauses(self, Q, want):
        y = self.crossing_lits(Q)
        if want:   # all equal
            return [[-y[i], y[j]] for i in range(4) for j in range(4) if i != j]
        return [list(y), [-x for x in y]]

def key_clauses(enc, labels, key):
    tile, sing, ports = key
    cl = []
    T = labels
    for (u, v), nm in WIN_H.items():
        Q = [T[x] for x in range(6) if x not in (u, v)]
        cl += enc.cross_clauses(Q, nm in tile or nm in sing)
    for (u, v), nm in WIN_PORT.items():
        Q = [T[x] for x in range(6) if x not in (u, v)]
        cl += enc.cross_clauses(Q, nm in ports)
    return cl

def base_keys(tables_dir):
    keys = set()
    for k, v in json.load(open(os.path.join(tables_dir, 'own_window_table.json'))):
        keys.add((frozenset(k[0]), frozenset(k[1]), frozenset(k[2])))
    return sorted(keys, key=lambda x: (sorted(x[0]), sorted(x[1]), sorted(x[2])))

def ks(key):
    return '|'.join(','.join(sorted(p)) for p in key)

if __name__ == '__main__':
    tables, outj, logf = sys.argv[1], sys.argv[2], sys.argv[3]
    log = open(logf, 'w')
    def P(*a):
        s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
    P('# command: python3 ' + ' '.join(sys.argv))
    t0 = time.time()
    keys = base_keys(tables); P('window base keys:', len(keys))
    # single keys realisable on 6 labels (sanity: all should be SAT)
    e6 = Enc(6); single = 0
    for K in keys:
        with Cadical153(bootstrap_with=e6.clauses + key_clauses(e6, list(range(6)), K)) as s:
            single += s.solve()
    P('single keys SAT on 6 labels:', single, 'of', len(keys))
    e8 = Enc(8); P('8-label encoding: %d vars, %d GP clauses' % (len(e8.var), len(e8.clauses)))
    res = {}; cnt = collections.Counter(); wit = {}
    with Cadical153(bootstrap_with=e8.clauses) as s:
        for K1 in keys:
            c1 = key_clauses(e8, list(range(0, 6)), K1)
            for K2 in keys:
                cons = (('Su' in K1[1]) == ('Sl' in K2[1]))
                c2 = key_clauses(e8, list(range(2, 8)), K2)
                # solve under assumptions: add as a fresh solver would be slow; use a selector variable
                sel = s.nof_vars() + 1 if s.nof_vars() else len(e8.var) + 1
                for c in c1 + c2:
                    s.add_clause(c + [-sel])
                ok = s.solve(assumptions=[sel])
                if ok:
                    m = s.get_model(); wit[(ks(K1), ks(K2))] = [1 if m[v - 1] > 0 else -1 for v in range(1, len(e8.var) + 1)]
                s.add_clause([-sel])      # retire this selector
                res[(ks(K1), ks(K2))] = bool(ok)
                cnt[('consistent' if cons else 'inconsistent', ok)] += 1
    P('pairs: consistent SAT %d, consistent UNSAT %d, inconsistent SAT %d, inconsistent UNSAT %d' % (
        cnt[('consistent', True)], cnt[('consistent', False)], cnt[('inconsistent', True)], cnt[('inconsistent', False)]))
    json.dump(dict(argv=sys.argv, keys=[ks(K) for K in keys], sat=[[a, b] for (a, b), v in res.items() if v],
                   witness={'%s || %s' % ab: w for ab, w in wit.items()}), open(outj, 'w'))
    P('elapsed %.0f s' % (time.time() - t0))
