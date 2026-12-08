# P287: explicit closure probe for the rung-3 lock on the six-view-shape system (P271 method).
# Interface at column j: chi(T, j) for the distinct triples T of the six shapes, chi(0,6,7,j); anchor signs chi(A) constant.
# Steps are translation-invariant (eps = +1 on staircase cells), so one fixed column pair J=9 (K=10) serves every column.
# Run: python3 p287g_closure.py phase   (phase: start | step | close)
import sys, os, itertools, time, json, pickle
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p230_single_vertex as P
from p226_cyclic_colouring import cyclic_facets, orient
from p229_edge_king import chi_factory
from p241_243 import rel_clauses
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Minisat22

R = 6
SHAPES = [(0,1,2,3),(0,2,3,4),(0,3,4,5),(0,4,5,6),(0,1,3,5),(0,1,5,6)]
TRIPLES = sorted(set(q for A in SHAPES for q in itertools.combinations(A, 3)))
V = 16
eps = orient(cyclic_facets(V)); var, chi = chi_factory(range(V)); NV = len(var)

def iface(j): return [chi(T + (j,)) for T in TRIPLES] + [chi((0, 6, 7, j))]
ANCH = [chi(A) for A in SHAPES]

def column_clauses(word, J):
    """relations of the six shapes + sink defs + gain constraints for columns J..J+len(word)-1"""
    cl = []; top = NV + 10
    for t, ch in enumerate(word):
        c = J + t
        for A in SHAPES:
            S = tuple(sorted(A + (c, c + 1)))
            for sig in itertools.combinations(S, 2): cl += rel_clauses(chi, sig, tuple(y for y in S if y not in sig))
        cells = [(i, c) for i in range(1, R + 1)]
        lits, top = P.sink_vars(cells, chi, eps, top, cl)
        if ch != 'x':
            enc = CardEnc.atleast(lits=lits, bound=int(ch) + len(cells), top_id=top, encoding=EncType.seqcounter); cl += enc.clauses; top = max(top, enc.nv)
    return cl

def enumerate_states(cl, coords, assume=(), cap=10**6):
    so = Cadical153(bootstrap_with=cl); out = set()
    while so.solve(assumptions=list(assume)):
        m = set(so.get_model()); st = tuple(1 if l in m else 0 for l in coords); out.add(st)
        so.add_clause([-l if l in m else l for l in coords])
        if len(out) >= cap: break
    so.delete(); return out

def succ_set(cl, src_coords, dst_coords, anchor, states, t0, label):
    """successors of each state (over src_coords) under the instance cl, projected on dst_coords"""
    out = set(); n = 0
    for st in states:
        assume = [l if b else -l for l, b in zip(ANCH, anchor)] + [l if b else -l for l, b in zip(src_coords, st)]
        so = Minisat22(bootstrap_with=cl); k = 0
        while so.solve(assumptions=assume):
            m = set(so.get_model()); d = tuple(1 if l in m else 0 for l in dst_coords); out.add(d); k += 1
            so.add_clause([-l if l in m else l for l in dst_coords])
        so.delete(); n += 1
        if n % 200 == 0: print(f"    {label}: {n}/{len(states)} sources, {len(out)} successors so far [{time.time()-t0:.0f}s]", flush=True)
    return out

phase = sys.argv[1]; t0 = time.time()
print(f"interface: {len(TRIPLES)} triples + 1 bit = {len(iface(9))} coords; {len(ANCH)} anchor signs", flush=True)
if phase == 'start':
    cl = column_clauses('23', 9)                       # columns 9, 10 -> interface at 11
    coords = ANCH + iface(11)
    S = enumerate_states(cl, coords, cap=200000)
    by = defaultdict(set)
    for st in S: by[st[:len(ANCH)]].add(st[len(ANCH):])
    print(f"states after 23: {len(S)} total over {len(by)} anchor vectors [{time.time()-t0:.0f}s]")
    for a, s in sorted(by.items(), key=lambda kv: -len(kv[1])): print(f"  anchor {a}: {len(s)} states")
    pickle.dump(dict(by), open('p287g_start.pkl', 'wb'))
elif phase in ('step', 'close'):
    by = pickle.load(open('p287g_start.pkl', 'rb'))
    cl13 = column_clauses('13', 9); cl22 = column_clauses('22', 9)     # columns 9,10: interface 9 -> 11
    cl3 = column_clauses('3', 9); cl23 = column_clauses('23', 9)
    src, dst = iface(9), iface(11)
    order = sorted(by, key=lambda a: (len(by[a]) if (len(sys.argv) > 3 and sys.argv[3] == 'small') else -len(by[a])))
    which = order[:int(sys.argv[2])] if len(sys.argv) > 2 else order
    results = {}
    for a in which:
        if os.path.exists(f'p287g_closure_{"".join(map(str,a))}.pkl'): continue
        cur = set(by[a]); frontier = set(cur); rounds = 0
        print(f"anchor {a}: start {len(cur)} states", flush=True)
        while frontier:
            new = set()
            for B, c in (('13', cl13), ('22', cl22)):
                s = succ_set(c, src, dst, a, frontier, t0, f"T_{B}")
                new |= s - cur
            rounds += 1
            print(f"  round {rounds}: frontier {len(frontier)} -> {len(new)} new, closure {len(cur | new)} [{time.time()-t0:.0f}s]", flush=True)
            cur |= new; frontier = new
            if phase == 'step' or len(cur) > 60000: break
        kill3 = succ_set(cl3, src, iface(10), a, cur, t0, "T_3"); kill23 = succ_set(cl23, src, dst, a, cur, t0, "T_23")
        print(f"  anchor {a}: closure {len(cur)} ({'complete' if not frontier else 'INCOMPLETE'}); T_3 successors {len(kill3)}, T_23 successors {len(kill23)}  [{time.time()-t0:.0f}s]", flush=True)
        results[str(a)] = dict(closure=len(cur), complete=not frontier, rounds=rounds, T3=len(kill3), T23=len(kill23))
        pickle.dump(cur, open(f'p287g_closure_{"".join(map(str,a))}.pkl', 'wb'))
        json.dump(results, open(f'p287g_{phase}_{int(time.time())}.json', 'w'), indent=1)
if phase == 'verify':
    by = pickle.load(open('p287g_start.pkl', 'rb'))
    cl13 = column_clauses('13', 9); cl22 = column_clauses('22', 9); cl3 = column_clauses('3', 9); cl23 = column_clauses('23', 9)
    src, dst = iface(9), iface(11); out = {}
    done = json.load(open('p287g_VERIFY.json')) if os.path.exists('p287g_VERIFY.json') else {}
    for a in sorted(by, key=lambda a: len(by[a])):
        if str(a) in done: continue
        C = pickle.load(open(f'p287g_closure_{"".join(map(str,a))}.pkl', 'rb'))
        ok_start = by[a] <= C
        s13 = succ_set(cl13, src, dst, a, C, t0, "V13"); s22 = succ_set(cl22, src, dst, a, C, t0, "V22")
        k3 = succ_set(cl3, src, iface(10), a, C, t0, "V3"); k23 = succ_set(cl23, src, dst, a, C, t0, "V23")
        v = dict(closure=len(C), start_in=ok_start, T13_closed=s13 <= C, T22_closed=s22 <= C, T3=len(k3), T23=len(k23))
        v['certificate'] = ok_start and v['T13_closed'] and v['T22_closed'] and not k3 and not k23
        done[str(a)] = v; json.dump(done, open('p287g_VERIFY.json', 'w'), indent=1)
        print(f"anchor {a}: {v}  [{time.time()-t0:.0f}s]", flush=True)
if phase == 'mirror':
    # mirror family 3 B~^t 3 2 / 3 2 B~^t 3 2 (B~ in {31, 22}): invariant on the LEFT interface, steps go leftwards.
    done = json.load(open('p287g_MIRROR.json')) if os.path.exists('p287g_MIRROR.json') else {}
    cls = column_clauses('32', 9); coords = ANCH + iface(9)
    if not os.path.exists('p287g_mstart.pkl'):
        S = enumerate_states(cls, coords, cap=300000); by = defaultdict(set)
        for st in S: by[st[:len(ANCH)]].add(st[len(ANCH):])
        pickle.dump(dict(by), open('p287g_mstart.pkl', 'wb')); print(f"mirror start states after 32: {len(S)} over {len(by)} anchors [{time.time()-t0:.0f}s]", flush=True)
    by = pickle.load(open('p287g_mstart.pkl', 'rb'))
    cl31 = column_clauses('31', 9); cl22 = column_clauses('22', 9); cl3 = column_clauses('3', 10); cl32 = column_clauses('32', 9)
    src = iface(11); dst = iface(9)
    for a in sorted(by, key=lambda a: len(by[a])):
        if str(a) in done: continue
        cur = set(by[a]); frontier = set(cur); rounds = 0
        while frontier:
            new = set()
            for B, c in (('31', cl31), ('22', cl22)): new |= succ_set(c, src, dst, a, frontier, t0, f"M_{B}") - cur
            rounds += 1; cur |= new; frontier = new
            if len(cur) > 100000: break
        s31 = succ_set(cl31, src, dst, a, cur, t0, "MV31"); s22 = succ_set(cl22, src, dst, a, cur, t0, "MV22")
        k3 = succ_set(cl3, src, iface(10), a, cur, t0, "MV3"); k32 = succ_set(cl32, src, dst, a, cur, t0, "MV32")
        v = dict(closure=len(cur), rounds=rounds, complete=not frontier, T31_closed=s31 <= cur, T22_closed=s22 <= cur, T3=len(k3), T32=len(k32))
        v['certificate'] = v['complete'] and v['T31_closed'] and v['T22_closed'] and not k3 and not k32
        done[str(a)] = v; json.dump(done, open('p287g_MIRROR.json', 'w'), indent=1)
        pickle.dump(cur, open(f'p287g_mclosure_{"".join(map(str,a))}.pkl', 'wb'))
        print(f"mirror anchor {a}: {v}  [{time.time()-t0:.0f}s]", flush=True)
