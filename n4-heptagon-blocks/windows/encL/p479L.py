# P479 encoding L ("local", span D): heptagon 0..6, column points c_0..c_K (labels 7..7+K). 3-term GP relations are imposed on every
# 6-subset whose column points have index span (max - min) <= D (D >= K: all GP relations = p320's relaxation). Variables only for the
# 4-subsets that occur. Every real configuration satisfies all GP relations, hence these; and the relation family is hereditary under
# order-preserving restriction to a sub-window (span is translation invariant), so window subadditivity holds for L_D as for L.
# GP via p320's cached XNOR products; sinks exactly as p320 (P <-> chi(G)=+ & all 4 in-place 0-substitutions -, N symmetric).
# Objective: --T (sum >= T, totalizer) or --word (exact per-column gains, totalizer both ways). Streams DIMACS to --cnf.
# usage: p479L.py K D --cnf F (--T T | --word w1,..,wK)
import sys, itertools, time, argparse, os
from pysat.card import CardEnc, EncType
ap = argparse.ArgumentParser(); ap.add_argument('K', type=int); ap.add_argument('D', type=int)
ap.add_argument('--T', type=int, default=None); ap.add_argument('--word', default=None); ap.add_argument('--cnf', required=True)
ap.add_argument('--map', default=None)
a = ap.parse_args(); K, D = a.K, a.D; H = list(range(7)); C = list(range(7, 8 + K))
var = {}; nv = [0]
def v4(S):
    if S not in var: nv[0] += 1; var[S] = nv[0]
    return var[S]
class Sink:
    def __init__(s, fn): s.f = open(fn, 'w'); s.n = 0
    def append(s, c): s.f.write(' '.join(map(str, c)) + ' 0\n'); s.n += 1
    def extend(s, cs): [s.append(c) for c in cs]
cl = Sink(a.cnf + '.body')
def lit(t):
    inv = sum(1 for x in range(4) for y in range(x+1, 4) if t[x] > t[y]); v = v4(tuple(sorted(t))); return v if inv % 2 == 0 else -v
# sinks first (so the cell variables of chi are numbered early; irrelevant for soundness)
PN = []
cells = []
for q in range(K):
    J, Kp = 7 + q, 8 + q
    for i in range(1, 6):
        G = (i, i+1, J, Kp); cells.append((q, G))
for q, G in cells: lit(G); [lit(G[:x] + (0,) + G[x+1:]) for x in range(4)]
prod = {}
def new(): nv[0] += 1; return nv[0]
def eq(x, y):
    key = (min(x, y), max(x, y))
    if key not in prod:
        e = new(); prod[key] = e; cl.extend([[-e, -x, y], [-e, x, -y], [e, x, y], [e, -x, -y]])
    return prod[key]
pts = H + C; nrel = 0
for six in itertools.combinations(pts, 6):
    cs = [x for x in six if x >= 7]
    if cs and max(cs) - min(cs) > D: continue
    for sig in itertools.combinations(six, 2):
        p, q, r, s = [x for x in six if x not in sig]
        e1 = eq(lit(sig+(p, q)), lit(sig+(r, s))); e2 = eq(lit(sig+(p, r)), lit(sig+(q, s))); e3 = eq(lit(sig+(p, s)), lit(sig+(q, r)))
        cl.append([-e1, e2, -e3]); cl.append([e1, -e2, e3]); nrel += 1
rows = [[] for _ in range(K)]
for q, G in cells:
    g = lit(G); subs = [lit(G[:x] + (0,) + G[x+1:]) for x in range(4)]
    P = new(); N = new()
    cl.append([-P, g]); [cl.append([-P, -s]) for s in subs]; cl.append([P, -g] + subs)
    cl.append([-N, -g]); [cl.append([-N, s]) for s in subs]; cl.append([N, g] + [-s for s in subs])
    rows[q].append((P, N))
def card(lits, bound, kind):
    enc = (CardEnc.atleast if kind == 'ge' else CardEnc.atmost)(lits, bound=bound, top_id=nv[0], encoding=EncType.totalizer)
    nv[0] = max(nv[0], enc.nv); cl.extend(enc.clauses)
def wl(c0, c1): return [P for c in range(c0, c1) for (P, N) in rows[c]] + [-N for c in range(c0, c1) for (P, N) in rows[c]]
if a.word:
    w = [int(x) for x in a.word.split(',')]; assert len(w) == K
    for c, g in enumerate(w): L = wl(c, c+1); card(L, g + 5, 'ge'); card(L, g + 5, 'le')
else: card(wl(0, K), a.T + 5*K, 'ge')
cl.f.close()
with open(a.cnf + '.hdr', 'w') as fh: fh.write(f"p cnf {nv[0]} {cl.n}\n")
os.system(f"cat {a.cnf}.hdr {a.cnf}.body > {a.cnf}; rm {a.cnf}.hdr {a.cnf}.body")
if a.map:
    import json; json.dump({'var': {','.join(map(str, k)): v for k, v in var.items()}, 'rows': rows}, open(a.map, 'w'))
print(f"K={K} D={D} {'word '+a.word if a.word else 'T>='+str(a.T)}: wrote {a.cnf} vars {nv[0]} clauses {cl.n} GP-relations {nrel}", flush=True)
