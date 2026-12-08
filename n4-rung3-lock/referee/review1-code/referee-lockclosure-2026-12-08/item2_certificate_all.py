# Item 2: certificate check with the referee's own encoder, for the anchor vectors given on the command line (or all).
#   python3 item2_certificate.py PKLDIR anchor1 anchor2 ...   (anchor as 6 bits, e.g. 100010; 'all' = all 64)
# For each anchor a: recompute start states of "23" (own encoder, own enumeration) and check start ⊆ C;
#   T_13(C) ⊆ C, T_22(C) ⊆ C, T_3(C) = ∅, T_23(C) = ∅   (C = saved closure pickle of the package).
import sys, os, pickle, time, json
sys.path.insert(0, '/home/claude/review/my')
from ref_f6 import *
from pysat.solvers import Cadical153, Glucose4

PKL = sys.argv[1]
V = 16
J = 9
ch = Chirotope(V)
eps = moment_eps(V)
SRC, MID, DST = iface(ch, J), iface(ch, J + 1), iface(ch, J + 2)
ANCH = anchors(ch)


def inst(word):
    cl, _, _ = word_instance(ch, word, J, eps)
    return cl


def enumerate_proj(cl, coords, assume, cap=10 ** 6):
    """all projections on coords of models of cl under the assumptions."""
    out = set()
    with Cadical153(bootstrap_with=cl) as so:
        while so.solve(assumptions=assume):
            m = set(so.get_model())
            st = tuple(1 if v in m else 0 for v in coords)
            out.add(st)
            so.add_clause([-v if v in m else v for v in coords])
            if len(out) >= cap:
                raise RuntimeError('cap')
    return out


def successors(cl, src, dst, a_lits, states, label, t0):
    """fresh solver per source state; all distinct projections on dst by blocking clauses."""
    out = set()
    for k, st in enumerate(states):
        assume = a_lits + [v if b else -v for v, b in zip(src, st)]
        with Cadical153(bootstrap_with=cl) as so:
            while so.solve(assumptions=assume):
                m = set(so.get_model())
                d = tuple(1 if v in m else 0 for v in dst)
                out.add(d)
                so.add_clause([-v if v in m else v for v in dst])
        if (k + 1) % 2000 == 0:
            print(f"      {label}: {k + 1}/{len(states)} sources, {len(out)} successors [{time.time() - t0:.0f}s]", flush=True)
    return out


def abits(a):
    return [v if b else -v for v, b in zip(ANCH, a)]


cl23, cl13, cl22, cl3 = inst('23'), inst('13'), inst('22'), inst('3')
print(f"instances built: 23:{len(cl23)} 13:{len(cl13)} 22:{len(cl22)} 3:{len(cl3)} clauses; interface {len(SRC)} coords", flush=True)

which = sys.argv[2:]
if which == ['all']:
    which = [''.join(map(str, a)) for a in itertools.product((0, 1), repeat=6)]
results = {}
done8 = json.load(open('/home/claude/review/my/item2_cert_100010.json'))
t0 = time.time()
for s in which:
    if s in done8: continue
    a = tuple(int(x) for x in s)
    C = pickle.load(open(os.path.join(PKL, f'p287g_closure_{s}.pkl'), 'rb'))
    C = set(C)
    start = enumerate_proj(cl23, DST, abits(a))
    r = dict(closure=len(C), start=len(start), start_in=start <= C)
    s13 = successors(cl13, SRC, DST, abits(a), C, 'T13', t0)
    s22 = successors(cl22, SRC, DST, abits(a), C, 'T22', t0)
    k3 = successors(cl3, SRC, MID, abits(a), C, 'T3', t0)
    k23 = successors(cl23, SRC, DST, abits(a), C, 'T23', t0)
    r.update(T13_succ=len(s13), T13_closed=s13 <= C, T22_succ=len(s22), T22_closed=s22 <= C, T3=len(k3), T23=len(k23))
    r['certificate'] = r['start_in'] and r['T13_closed'] and r['T22_closed'] and not k3 and not k23
    results[s] = r
    print(f"anchor {s}: {r}  [{time.time() - t0:.0f}s]", flush=True)
    json.dump(results, open(f'/home/claude/review/my/item2_cert_{sys.argv[2]}.json', 'w'), indent=1)
print("ALL CERTIFICATES OK:", all(r['certificate'] for r in results.values()), f"({len(results)} anchors)")
