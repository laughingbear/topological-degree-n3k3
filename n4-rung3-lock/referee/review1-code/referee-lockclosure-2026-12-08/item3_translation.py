# Item 3: translation invariance. Transition relation of the step (T_13, T_22, T_3, T_23) on the interface, built with the own
# encoder at (J = 9, V = 16) and at (J = 12, V = 20), and with the PACKAGE encoder at (J = 9, V = 16), compared on a sample of
# states (closure states of several anchor vectors + random states).  Interface coordinates are identified by relabelling
# T + {9} -> T + {12} (order-preserving), anchors unchanged.
import sys, os, pickle, random, time
sys.path.insert(0, '/home/claude/review/my')
sys.path.insert(0, '/home/claude/review/zip/lock-closure-review')
from ref_f6 import *
from pysat.solvers import Cadical153
import p287g_closure_lib as PK   # the package's column_clauses / iface / ANCH, imported without running its phases

PKL = '/home/claude/review/zip/lock-closure-review'


class Step:
    def __init__(self, J, V, builder):
        self.J, self.V = J, V
        self.ch = Chirotope(V); self.eps = moment_eps(V)
        if builder == 'own':
            self.inst = {w: word_instance(self.ch, w, J, self.eps)[0] for w in ('13', '22', '3', '23')}
            self.src, self.mid, self.dst = iface(self.ch, J), iface(self.ch, J + 1), iface(self.ch, J + 2)
            self.anch = anchors(self.ch)
        else:   # package encoder, only valid at J = 9, V = 16
            assert (J, V) == (9, 16)
            self.inst = {w: PK.column_clauses(w, 9) for w in ('13', '22', '3', '23')}
            self.src, self.mid, self.dst = PK.iface(9), PK.iface(10), PK.iface(11)
            self.anch = PK.ANCH

    def succ(self, w, a, st):
        dst = self.mid if w == '3' else self.dst
        assume = [v if b else -v for v, b in zip(self.anch, a)] + [v if b else -v for v, b in zip(self.src, st)]
        out = set()
        with Cadical153(bootstrap_with=self.inst[w]) as so:
            while so.solve(assumptions=assume):
                m = set(so.get_model()); d = tuple(1 if v in m else 0 for v in dst); out.add(d)
                so.add_clause([-v if v in m else v for v in dst])
        return out


S9 = Step(9, 16, 'own'); S12 = Step(12, 20, 'own'); P9 = Step(9, 16, 'pkg')
random.seed(287)
sample = []
anchs = [(1, 0, 0, 0, 1, 0), (0, 0, 0, 0, 1, 1), (0, 1, 0, 1, 1, 0), (1, 1, 1, 1, 1, 1), (0, 0, 1, 1, 0, 1), (1, 1, 0, 0, 0, 0)]
for a in anchs:
    C = sorted(pickle.load(open(os.path.join(PKL, f'p287g_closure_{"".join(map(str, a))}.pkl'), 'rb')))
    sample += [(a, st) for st in random.sample(C, 40)]
for _ in range(60):   # random (anchor, state) pairs, mostly dead
    sample.append((tuple(random.randint(0, 1) for _ in range(6)), tuple(random.randint(0, 1) for _ in range(18))))
print(f"sample: {len(sample)} (anchor, state) pairs ({6 * 40} from closures of 6 anchor vectors, 60 random)", flush=True)
t0 = time.time(); mism = 0; nsucc = {w: 0 for w in ('13', '22', '3', '23')}; alive = 0
for k, (a, st) in enumerate(sample):
    tot = 0
    for w in ('13', '22', '3', '23'):
        r9, r12, p9 = S9.succ(w, a, st), S12.succ(w, a, st), P9.succ(w, a, st)
        if not (r9 == r12 == p9):
            mism += 1; print("MISMATCH", a, st, w, len(r9), len(r12), len(p9))
        nsucc[w] += len(r9); tot += len(r9)
    alive += tot > 0
    if (k + 1) % 50 == 0: print(f"  {k + 1}/{len(sample)} [{time.time() - t0:.0f}s]", flush=True)
print(f"pairs with mismatching successor sets (own J=9/V=16 vs own J=12/V=20 vs package J=9/V=16): {mism}")
print(f"states with at least one successor: {alive}/{len(sample)}; successor counts summed: {nsucc}")
