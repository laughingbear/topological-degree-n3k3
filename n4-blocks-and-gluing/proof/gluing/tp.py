# tp.py with P138 switch: env RINF=1 keeps (R) only on 5-sets inside the fixed block (family T' of the Gluing Lemma). Otherwise unchanged.
# tp.py -- Fable 5.2, 2026-12-03 (new chat). General transfer-relaxation encoder: any U, one ordering, fan side +1.
# Conventions as in tchain.py (E3 bundle): slot j of fan u: g=(u-1,u,j,j+1), h=(u+1,u,j,j+1), r0=(u-1,u,u+1,j), r1=(u-1,u,u+1,j+1),
# value +1 iff g>0,h<0,r0>0,r1<0 in chi^N, -1 iff all reversed; N = the points of the ordering before u.
import itertools, sys, json, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def tsign(T):
    s = 1
    for a in range(len(T)):
        for b in range(a+1, len(T)):
            if T[a] > T[b]: s = -s
    return s
class Enc:
    def __init__(self, V, order):
        self.V = V; self.order = tuple(order); self.U = set(order); self.b = (V-3)//2
        self.vid = {}; self.nv = 0; self.cl = []; self.d5 = set(); self.d6 = set(); self.slots = {}
        self.N = {u: self.order[:i] for i, u in enumerate(self.order)}
        import os as _os                                       # P138: family T' -- (R) only on 5-sets inside the fixed block F of this order
        self.RINF = _os.environ.get('RINF') == '1'
        if self.RINF: self.FIX = set(fixed(V, order))
    def new(self): self.nv += 1; return self.nv
    def var(self, S):
        S = tuple(sorted(S)); assert len(set(S)) == 4
        if S not in self.vid: self.vid[S] = self.new()
        return self.vid[S]
    def lit(self, T, N=()): return tsign(T) * (-1)**len(set(T) & set(N)) * self.var(T)
    def add_R(self, Q):
        if self.RINF and not set(Q) <= self.FIX: return
        Q = tuple(sorted(Q)); L = [(-1)**i * self.lit(Q[:i]+Q[i+1:]) for i in range(5)]; self.cl += [L, [-x for x in L]]
    def add_GP(self, six, pair):
        s = tuple(sorted(pair)); a, b, c, d = sorted(k for k in six if k not in s)
        X = [self.lit(s+p) for p in ((a,b),(c,d),(a,c),(b,d),(a,d),(b,c))]
        for v in itertools.product((1,-1), repeat=6):
            if v[0]*v[1] == -v[2]*v[3] == v[4]*v[5]: self.cl.append([-vi*x for vi, x in zip(v, X)])
    def relations(self, P, meetU=True, gp=True):
        P = sorted(set(P))
        for Q in itertools.combinations(P, 5):
            if Q in self.d5 or (meetU and not set(Q) & self.U): continue
            self.d5.add(Q); self.add_R(Q)
        if not gp: return
        for six in itertools.combinations(P, 6):
            if six in self.d6: continue
            self.d6.add(six)
            for pr in itertools.combinations(six, 2):
                if not meetU or set(pr) & self.U: self.add_GP(six, pr)
    def slot(self, u, j):
        V = self.V; key = (u, j % V)
        if key in self.slots: return self.slots[key]
        m_ = lambda x: x % V; N = self.N[u]
        T4 = ((m_(u-1),u,m_(j),m_(j+1)), (m_(u+1),u,m_(j),m_(j+1)), (m_(u-1),u,m_(u+1),m_(j)), (m_(u-1),u,m_(u+1),m_(j+1)))
        g, h, r0, r1 = [self.lit(T, N) for T in T4]; p, m = self.new(), self.new(); A = [g, -h, r0, -r1]
        self.cl += [[-p, a] for a in A] + [[p]+[-a for a in A]] + [[-m, -a] for a in A] + [[m]+A]
        self.slots[key] = (p, m); return p, m
    def terms(self): return [(u, (u+i) % self.V) for u in self.order for i in range(2, self.V-2)]
def fixed(V, order):
    F = set()
    for u in order: F |= {(u-1) % V, u, (u+1) % V}
    return sorted(F)
def build(V, order, fam):
    E = Enc(V, order); F = fixed(V, order)
    if fam == 'transfer':
        for j in range(V): E.relations(set(F) | {j, (j+1) % V})
    elif fam == 'full': E.relations(range(V), meetU=False)
    elif fam == 'fullU': E.relations(range(V))
    elif fam == 'Ronly': E.relations(range(V), meetU=False, gp=False)
    else: raise ValueError(fam)
    for (u, j) in E.terms(): E.slot(u, j)
    return E
def decide(E, K, name='cadical195'):
    L = []
    for (u, j) in E.terms(): p, m = E.slot(u, j); L += [p, -m]
    c = CardEnc.atleast(lits=L, bound=K + len(L)//2, top_id=E.nv, encoding=EncType.seqcounter)
    with Solver(name=name, bootstrap_with=E.cl + c.clauses) as S: return S.solve()
def maximum(V, order, fam, start=None, name='cadical195'):
    E = build(V, order, fam); K = start if start is not None else len(order)*E.b
    while not decide(E, K, name): K -= 1
    return K, len(E.d5), sum(1 for _ in E.d6), len(E.cl)
if __name__ == '__main__':
    out = sys.argv[1]
    for spec in sys.argv[2:]:
        V, order, fam = spec.split(':'); V = int(V); order = tuple(int(x) for x in order.split(','))
        t0 = time.time(); K, n5, n6, ncl = maximum(V, order, fam)
        r = dict(V=V, order=order, fam=fam, max=K, b=(V-3)//2, nR=n5, nsix=n6, nclauses=ncl, sec=round(time.time()-t0, 1))
        print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r)+'\n')
