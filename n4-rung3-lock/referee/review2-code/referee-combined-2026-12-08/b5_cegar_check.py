# Referee B5: the package's window CEGAR (p296_lib.py) is run as shipped, and its NO POTENTIAL certificates are CHECKED with the
# referee's own encoder: every edge (source pattern, target pattern, gain) of the returned chain must be a real window of the
# stated relation system (SAT with ref_enc), consecutive edges must be glued on the pattern, and replaying the chain from the
# free-start value E >= 0 must force a register above its bound.
#   python3 b5_cegar_check.py /path/to/B-computations/code  case [tlimit]
#   case: r2-7 | r2-core | r3-S9 | r3-S9-FRonly | r3-33 | r3-A (37 signs)
import sys, os, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc
pkg, case = sys.argv[1], sys.argv[2]; tlimit = int(sys.argv[3]) if len(sys.argv) > 3 else 600
sys.path.insert(1, pkg); import p296_lib as L
J, K = L.J, L.K; t0 = time.time()
if case.startswith("r2"):
    j, R = 2, 4; win = L.window2(); anchor = [0, 1, 2, 3, 4]; extra6 = []
    S = L.names_to_sets(['012J', '023J', '034J', '045J', '0234', '234J'] + (['024J'] if case == "r2-7" else []))
else:
    j, R = 3, 6; shapes = case != "r3-S9-FRonly"; win = L.window3(shapes=shapes); anchor = list(range(7))
    extra6 = [(0, 1, 6, 7, J, K), (0, 5, 6, 7, J, K)] if shapes else []
    if case.startswith("r3-S9"): S = L.names_to_sets(['012J', '023J', '034J', '045J', '056J', '067J', '0456', '456J', '046J'])
    elif case == "r3-33":
        S9 = L.names_to_sets(['012J', '023J', '034J', '045J', '056J', '067J', '0456', '456J', '046J'])
        S = S9 + [x for x in itertools.combinations([0, 1, 4, 5, 6, 7, J], 4) if (0 in x or J in x) and tuple(x) not in S9]
    else: S = [tuple(x) for x in itertools.combinations([0, 2, 3, 4, 5, 6, J], 4)] + L.names_to_sets(['012J', '067J'])
print(f"case {case}: rung {j}, {len(S)} signs", flush=True)
res = L.cegar(win, S, j, tlimit=tlimit, maxpat=200000, maxit=400)
print(f"  package result: {res['status']} after {res['it']} rounds, {res['edges']} sampled windows, {len(res['lab'])} patterns  [{time.time()-t0:.0f}s]", flush=True)
if res['status'] == "VALID":
    import collections
    names = {(-3, 0): 'A', (-1, 0): 'B', (1, 0): 'C', (1, 2): 'D'}
    print("  labels over sampled patterns:", dict(collections.Counter(names.get((max(o, -3) if o > -50 else -3, e), (o, e)) for o, e in map(tuple, res['lab'].values()))),
          " raw:", dict(collections.Counter(map(tuple, res['lab'].values()))))
if res['status'] == "NO POTENTIAL":
    path = res['path']; c = j + 1; bound = (j - 1, 2 * (j - 1))
    glued = all(path[i][1] == path[i + 1][0] for i in range(len(path) - 1))
    # which register does the chain end in?  try both starts (E >= 0 at the first pattern is the only free-start fact)
    lo = 0; comp = 1                                    # comp 1 = E, 0 = O
    trace = []
    for (ps, pt, w) in path:
        lo = (lo if comp == 1 else lo) + 2 * w - c; comp = 1 - comp
        if comp == 1: lo = max(lo, 0)
        trace.append(lo)
    over = lo > bound[comp]
    # realisability of each edge with the referee's encoder
    St = [tuple(K if v == J else v for v in s) for s in S]; real = []
    for (ps, pt, w) in path:
        e = Enc()
        for six in itertools.combinations(anchor + [J, K], 6): e.gp6(six)
        for six in extra6: e.gp6(six)
        # cells (i, i+1, J, K): ref_enc.cell uses (i, i+1, c, c+1); here K = J + 1, so column c = J
        Lc = e.column(R, J); e.atleast(Lc, w + R)
        for s, b in zip(S, ps): e.cl.append([e.chi(s) if b else -e.chi(s)])
        for s, b in zip(St, pt): e.cl.append([e.chi(s) if b else -e.chi(s)])
        r, m = e.solve(); real.append(bool(r) and e.true_gain(m, R, J) >= w)
    print(f"  certificate chain: {len(path)} windows, gains {[w for _, _, w in path]}; glued on the pattern: {glued}; "
          f"every window realisable in the referee's encoder: {all(real)}; replay from E >= 0 forces {'O' if comp == 0 else 'E'} >= {lo} "
          f"(bound {bound[comp]}): {'EXCEEDED - certificate valid' if (over and glued and all(real)) else 'NOT a valid certificate as returned'}", flush=True)
