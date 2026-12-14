"""P379: simple labelling rules for the grid game vs the exact optimum (referee row DP).
usage: python3 greedy379.py OUT.json SET=FILE[,..] [...] [--every SET=n] [--part i/n]"""
import sys, os, json, itertools, collections, time, random
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import walk378 as W, census378 as C
I = W.I

class Game:
    def __init__(self, A, k):
        self.A = A; self.k = k
        self.labs = I.labels_of(A, k)
        self.fl = {f: C.face_labels(A[f], k) for f in A}
        self.touch = collections.defaultdict(list)
        for f, ls in self.fl.items():
            for l in ls:
                self.touch[l].append(f)
        self.taus = [l for l in self.labs if isinstance(l, frozenset)]
        self.mus = [l for l in self.labs if isinstance(l, tuple)]
        self.wins = [f for f in A if A[f]['kind'] == 'W']
        self._cache = {}
    def fcost(self, f, lab):
        key = (f, tuple(lab.get(l, 0) for l in self.fl[f]))
        v = self._cache.get(key)
        if v is None:
            v = I.face_cost(self.A[f], lab, W.BT, W.WT, self.k); self._cache[key] = v
        return v
    def total(self, lab):
        return sum(self.fcost(f, lab) for f in self.A)
    def mu_opt(self, lab):
        best = None; bb = None
        for bits in itertools.product((0, 1), repeat=len(self.mus)):
            l2 = dict(lab); l2.update(zip(self.mus, bits))
            v = sum(self.fcost(f, l2) for f in self.wins)
            if best is None or v < best:
                best, bb = v, bits
        lab = dict(lab); lab.update(zip(self.mus, bb)); return lab
    def delta(self, lab, flips):
        faces = set(f for l in flips for f in self.touch[l])
        l2 = dict(lab)
        for l in flips: l2[l] = 1 - l2.get(l, 0)
        return sum(self.fcost(f, l2) - self.fcost(f, lab) for f in faces), l2
    def ls1(self, lab):
        improved = True
        while improved:
            improved = False
            for l in self.labs:
                d, l2 = self.delta(lab, [l])
                if d < 0:
                    lab = l2; improved = True
        return lab
    def best_path(self, lab, maxlen=6):
        """best augmenting path: tau 0 -> 1 on facets Q1..Qm joining faces f0..fm (all distinct)"""
        best = (0, None)
        for f0 in self.A:
            for Q1 in self.fl[f0]:
                if not isinstance(Q1, frozenset) or lab.get(Q1, 0):
                    continue
                stack = [([Q1], [f0])]
                while stack:
                    path, faces = stack.pop()
                    d, _ = self.delta(lab, path)
                    if d < best[0]:
                        best = (d, list(path))
                    if len(path) >= maxlen:
                        continue
                    Q = path[-1]
                    nxt = [f for f in self.touch[Q] if f not in faces]
                    for f in nxt:
                        for Q2 in self.fl[f]:
                            if isinstance(Q2, frozenset) and Q2 not in path and not lab.get(Q2, 0):
                                stack.append((path + [Q2], faces + [f]))
        return best
    def lsp(self, lab, maxlen=6):
        while True:
            lab = self.ls1(lab)
            lab = self.mu_opt(lab)
            d, p = self.best_path(lab, maxlen)
            if p is None:
                lab2 = self.ls1(lab)
                if self.total(lab2) < self.total(lab):
                    lab = lab2; continue
                return lab
            _, lab = self.delta(lab, p)


def _wmin(g, lab):
    best = None; bb = None
    for bits in itertools.product((0, 1), repeat=len(g.mus)):
        l2 = dict(lab); l2.update(zip(g.mus, bits))
        v = sum(g.fcost(f, l2) for f in g.wins)
        if best is None or v < best: best, bb = v, bits
    return best, bb

def joint_total(g, lab):
    v, bb = _wmin(g, lab)
    return v + sum(g.fcost(f, lab) for f in g.A if g.A[f]['kind'] == 'B'), bb

def best_path_joint(g, lab, maxlen=8):
    base, _ = joint_total(g, lab); best = (0, None)
    seen = set()
    for f0 in g.A:
        for Q1 in g.fl[f0]:
            if not isinstance(Q1, frozenset) or lab.get(Q1, 0):
                continue
            stack = [([Q1], [f0])]
            while stack:
                path, faces = stack.pop()
                key = frozenset(path)
                if key not in seen:
                    seen.add(key)
                    l2 = dict(lab)
                    for Q in path: l2[Q] = 1
                    v, _ = joint_total(g, l2)
                    if v - base < best[0]: best = (v - base, list(path))
                if len(path) >= maxlen: continue
                Q = path[-1]
                for f in [f for f in g.touch[Q] if f not in faces]:
                    for Q2 in g.fl[f]:
                        if isinstance(Q2, frozenset) and Q2 not in path and not lab.get(Q2, 0):
                            stack.append((path + [Q2], faces + [f]))
    return best

def lspm(g, lab, maxlen=8):
    lab = g.lsp(lab)
    while True:
        d, p = best_path_joint(g, lab, maxlen)
        if p is None:
            return lab
        for Q in p: lab[Q] = 1
        _, bb = joint_total(g, lab); lab.update(zip(g.mus, bb))
        lab = g.lsp(lab)

def run_state(vec, N, tix):
    chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; k = G['k']; A = I.abstract(G)
    opt = I.game_dp(A, k, W.BT, W.WT)
    g = Game(A, k)
    lab0 = g.mu_opt({l: 0 for l in g.taus}); u0 = g.total(lab0)
    lab1 = g.mu_opt({l: 1 for l in g.taus}); u1 = g.total(lab1)
    l1 = g.ls1(dict(lab0)); l1 = g.mu_opt(l1); l1 = g.ls1(l1); ls1 = g.total(l1)
    lp_ = g.lsp(dict(lab0)); lsp = g.total(lp_)
    ev = W.evaluate(vec, N, tix)
    return dict(k=k, opt=str(opt), U0=str(u0), U1=str(u1), LS1=str(ls1), LSP=str(lsp), nlab=len(g.labs),
                I=ev['Ihex'] + ev['IbX'] + ev['IbY'] + ev['IbXY'], ntau1_LSP=sum(lp_.get(l, 0) for l in g.taus))

if __name__ == '__main__':
    args = sys.argv[1:]; outj = args[0]; every = {}; sets = []; part = (0, 1); i = 1
    while i < len(args):
        if args[i] == '--every': nm, v = args[i + 1].split('='); every[nm] = int(v); i += 2
        elif args[i] == '--part': a, b = args[i + 1].split('/'); part = (int(a), int(b)); i += 2
        else: nm, fs = args[i].split('=', 1); sets.append((nm, fs)); i += 1
    res = []; t0 = time.time(); TIX = {}
    for nm, fs in sets:
        for j, (kind, N, data, src, idx) in enumerate(C.load(fs, every.get(nm, 1))):
            if j % part[1] != part[0]: continue
            tix = TIX.setdefault(N, W.tix_of(N))
            vec = np.array(data, dtype=np.int8) if kind == 'chi' else W.chi_vec_from_coords(data, tix)
            if vec is None: continue
            r = run_state(vec, N, tix); r.update(set=nm, src=src, idx=idx); res.append(r)
    json.dump(dict(argv=['greedy379.py'] + args, elapsed=time.time() - t0, rows=res), open(outj, 'w'))
    print('done', len(res), '%.0f s' % (time.time() - t0))
