"""P385 library: the grid game in blocks-and-runs form, connected repair structures, game_m.
Faces = blocks and window RUNS.  The window row is cut at singleton s (mu_s, joining W(s-1), W(s)) unless 'Su' is on the cycle of W(s-1)
AND 'Sl' is on the cycle of W(s) (window keys' 'sing').  cost(S) = sum_blocks BT + sum_runs min_mu sum_{s in run} W'_s - k, with
W'_s = W_s + sigma_l + sigma_u (batch-12 run lemma).  A structure = set of priced shared facets connected in the face graph (a facet is an
edge between its two faces; window ports attach to the run).  Delta(S) = cost(S) - U0 is additive over face-disjoint structures."""
import sys, os, itertools, collections
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p378'))
import walk378 as W, greedy379 as Gr
I = W.I
EXC_TILES = (frozenset({'a3', 'b4'}), frozenset({'a4', 'b3'}))

class Face:
    def __init__(self, vec, N, tix):
        chi = W.FastChi(N, vec, tix); G = I.build(chi); G['chi'] = chi; self.k = k = G['k']
        self.A = A = I.abstract(G); self.g = g = Gr.Game(A, k); self.vec = vec; self.N = N; self.tix = tix
        self.wf = {A[f]['s']: f for f in A if A[f]['kind'] == 'W'}
        self.blocks = [f for f in A if A[f]['kind'] == 'B']
        self.asym = 0; cuts = []
        for s in range(2, k):
            a = 'Su' in A[self.wf[s - 1]]['sing']; b = 'Sl' in A[self.wf[s]]['sing']
            self.asym += (a != b)
            if not (a and b): cuts.append(s)
        bounds = [1] + cuts + [k]
        self.runs = [list(range(bounds[i], bounds[i + 1])) for i in range(len(bounds) - 1)]   # windows s in [b_i, b_{i+1})
        self.run_of = {s: r for r, ss in enumerate(self.runs) for s in ss}
        self.node = {f: ('B', f) for f in self.blocks}
        for s, f in self.wf.items(): self.node[f] = ('R', self.run_of[s])
        self.taus = list(g.taus)
        self.ends = {}
        for Q in self.taus:
            fs = g.touch[Q]; assert len(fs) == 2, (Q, fs)
            n = tuple(self.node[f] for f in fs); assert n[0] != n[1]; self.ends[Q] = n
        self.nports = collections.defaultdict(list)
        for Q, (a, b) in self.ends.items(): self.nports[a].append(Q); self.nports[b].append(Q)
        self._rc = {}; self._bc = {}
        self.c0 = {n: self.ncost(n, frozenset()) for n in self.allnodes()}
        self.U0 = int(sum(self.c0.values()) - k)
    def allnodes(self):
        return [('B', f) for f in self.blocks] + [('R', r) for r in range(len(self.runs))]
    def ncost(self, n, P):
        if n[0] == 'B':
            key = (n[1], P); v = self._bc.get(key)
            if v is None:
                lab = {Q: 1 for Q in P}; v = self._bc[key] = self.g.fcost(n[1], lab)
            return v
        key = (n[1], P); v = self._rc.get(key)
        if v is not None: return v
        ss = self.runs[n[1]]; k = self.k; internal = [('mu', s) for s in ss[1:]]
        best = None
        for bits in itertools.product((0, 1), repeat=len(internal)):
            lab = {Q: 1 for Q in P}; lab.update(zip(internal, bits))
            tot = 0
            for s in ss:
                lab.setdefault(('mu', s), 0) if s != 1 else None
                if s + 1 <= k - 1: lab.setdefault(('mu', s + 1), 0)
                sl = 1 if s == 1 else lab[('mu', s)]; su = 1 if s == k - 1 else 1 - lab[('mu', s + 1)]
                tot += self.g.fcost(self.wf[s], lab) + sl + su
            best = tot if best is None else min(best, tot)
        self._rc[key] = best; return best
    def cost(self, S):
        S = set(S); tot = 0
        for n in self.allnodes():
            tot += self.ncost(n, frozenset(Q for Q in self.nports[n] if Q in S))
        return tot - self.k
    def delta(self, S):
        touched = collections.defaultdict(set)
        for Q in S:
            for n in self.ends[Q]: touched[n].add(Q)
        return sum(self.ncost(n, frozenset(P)) - self.c0[n] for n, P in touched.items()), touched
    def reviewed_cost(self, S):
        lab = {Q: (1 if Q in S else 0) for Q in self.taus}
        v, _ = Gr.joint_total(self.g, lab); return v
    def exc_both(self, touched):
        """exception-key windows with both ports priced inside the structure"""
        c = 0
        for n, P in touched.items():
            if n[0] != 'R': continue
            for s in self.runs[n[1]]:
                fa = self.A[self.wf[s]]
                if fa['tile'] in EXC_TILES and fa['sing'] == frozenset({'Sl', 'Su'}) and set(fa['ports']) == {'Xup', 'Ylo'}:
                    qs = [Q for Q in fa['ports'].values() if Q is not None]
                    if len(qs) == 2 and all(Q in P for Q in qs): c += 1
        return c
    def linegraph(self):
        idx = {Q: i for i, Q in enumerate(self.taus)}
        adj = [set() for _ in self.taus]
        for n, Qs in self.nports.items():
            for a in Qs:
                for b in Qs:
                    if a != b: adj[idx[a]].add(idx[b])
        return adj
    def structures(self, m, neg_only=True):
        """ESU enumeration of connected facet sets of size <= m; returns list of (frozenset of facet indices, delta, touched nodes)"""
        adj = self.linegraph(); out = []; taus = self.taus
        def rec(sub, ext, nb, v):
            S = [taus[i] for i in sub]; d, touched = self.delta(S)
            if d < 0 or not neg_only: out.append((frozenset(sub), int(d), frozenset(touched), self.exc_both(touched) if d < 0 else 0))
            if len(sub) == m: return
            ext = list(ext)
            while ext:
                w = ext.pop()
                new = [u for u in adj[w] if u > v and u not in sub and u not in nb]
                rec(sub | {w}, ext + new, nb | adj[w] | {w}, v)
        for v in range(len(taus)):
            rec(frozenset([v]), [u for u in adj[v] if u > v], adj[v] | {v}, v)
        return out
    def pack(self, structs, weight='delta', thr=None):
        """weight='delta': min sum delta over face-disjoint structures; weight='count': max number with delta <= thr"""
        if weight == 'count': structs = [s for s in structs if s[1] <= thr]
        if not structs: return 0, []
        nodes = sorted({n for s in structs for n in s[2]}); ni = {n: i for i, n in enumerate(nodes)}
        M = lil_matrix((len(nodes), len(structs)))
        for j, s in enumerate(structs):
            for n in s[2]: M[ni[n], j] = 1
        c = np.array([s[1] for s in structs], float) if weight == 'delta' else -np.ones(len(structs))
        res = milp(c, constraints=LinearConstraint(M.tocsr(), 0, 1), integrality=np.ones(len(structs)), bounds=Bounds(0, 1))
        assert res.status == 0, res.message
        x = np.round(res.x).astype(int); sel = [structs[j] for j in range(len(structs)) if x[j]]
        val = sum(s[1] for s in sel) if weight == 'delta' else len(sel)
        return int(val), sel
