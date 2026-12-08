# Item 2 (part): recount the start states of "23" (columns 9,10 -> interface 11) over all anchor vectors with the own encoder.
import sys, pickle, time
sys.path.insert(0, '/home/claude/review/my')
from ref_f6 import *
from pysat.solvers import Cadical153
V, J = 16, 9
ch = Chirotope(V); eps = moment_eps(V)
cl, _, _ = word_instance(ch, '23', J, eps)
coords = anchors(ch) + iface(ch, J + 2)
t0 = time.time(); out = set()
with Cadical153(bootstrap_with=cl) as so:
    while so.solve():
        m = set(so.get_model()); st = tuple(1 if v in m else 0 for v in coords); out.add(st)
        so.add_clause([-v if v in m else v for v in coords])
by = {}
for st in out: by.setdefault(st[:6], set()).add(st[6:])
print(f"own encoder: start states after 23: {len(out)} over {len(by)} anchor vectors; per vector min {min(map(len, by.values()))} max {max(map(len, by.values()))} [{time.time()-t0:.0f}s]")
ref = pickle.load(open('/home/claude/review/zip/lock-closure-review/p287g_start.pkl', 'rb'))
print("identical to package p287g_start.pkl (anchor by anchor, as state sets):", set(ref) == set(by) and all(ref[a] == by[a] for a in by))
pickle.dump(by, open('/home/claude/review/my/own_start.pkl', 'wb'))
