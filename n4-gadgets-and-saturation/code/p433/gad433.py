"""gad433.py (P433, T4): minimal TABLE-ONLY gadgets on a window type.
  python gad433.py RUNS maxsize cap_seconds OUT      e.g. RUNS = 7  or 3,4  or 2,2,3
Window: labels 0..M-1 split into runs of consecutive labels; arcs = consecutive labels inside a run; pairs = two disjoint arcs
(non-adjacent).  A set E of pairs is
  'never'  if no chirotope on the window has all of E crossing;
  a GADGET if every chirotope with all of E crossing has  max_Q sum_E iota*eta < |E|  (eta = iota on E infeasible);
  dead     if some chirotope has all of E crossing and eta = iota on E feasible (exact point).
Method: candidates by increasing size (supersets of a gadget or of a 'never' set and subsets of a dead set are skipped).  SAT loop with
selector variables z_p: a not-free certificate on 6-sets W using the pairs E_W gives the clause  not(pattern on W) or not(all z_p,
p in E_W), valid for every candidate containing E_W.  For each minimal gadget: the exact minimum of |E| - Phi_E over ALL chirotopes
with E crossing (complete enumeration, exact LP each)."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.environ.get('REF21', '/mnt/user-data/uploads/math-lab/referee-batch21/code'))
import p433lib as L
from enc21 import build, mask_of
from pysat.solvers import Solver
runs = tuple(int(x) for x in sys.argv[1].split(',')); maxsize, cap, OUT = int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
M = sum(runs); arcs = L.runs_arcs(runs); PR = L.arc_pairs(arcs); np_ = len(PR); t0 = time.time()
base, tv, _, nv = build(M); cl = list(base); top = nv
def lit(a, b, c): return tv[(a, b, c)]
yv = []; zv = []
for S, name in PR:
    a, b, c, d = S; top += 1; y = top; yv.append(y)
    Ls = [lit(b, c, d), lit(a, c, d), lit(a, b, d), lit(a, b, c)]; par = [1, -1, 1, -1]
    for vals in itertools.product((1, -1), repeat=4):
        lam = [par[k] * vals[k] for k in range(4)]
        cl.append([-Ls[k] if vals[k] == 1 else Ls[k] for k in range(4)] + [y if len(set(lam)) == 1 else -y])
for _ in PR: top += 1; zv.append(top)
s = Solver(name='cadical153', bootstrap_with=cl)
idx = {S: k for k, (S, name) in enumerate(PR)}
gadgets = []; never = []; dead = []; stats = dict(candidates=0, sat_calls=0, skipped=0)
def chi_of(mdl): return L.Chi(M, mask_of(mdl, tv), arcs=arcs)
complete = True
for size in range(1, min(maxsize, np_) + 1):
    for E in itertools.combinations(range(np_), size):
        Es = frozenset(E)
        if any(g <= Es for g, _ in gadgets) or any(x <= Es for x in never) or any(Es <= d for d in dead): stats['skipped'] += 1; continue
        if time.time() - t0 > cap: complete = False; break
        stats['candidates'] += 1
        ass_y = [yv[p] for p in E]
        stats['sat_calls'] += 1
        if not s.solve(assumptions=ass_y + [-z for z in zv]): never.append(Es); continue
        ass = ass_y + [zv[p] for p in E] + [-zv[p] for p in range(np_) if p not in Es]
        isg = True
        while True:
            stats['sat_calls'] += 1
            if not s.solve(assumptions=ass): break
            ch = chi_of(s.get_model()); fixed = {PR[p][0]: ch.iota[PR[p][0]] for p in E}
            r = L.free_test(ch, fixed)
            if r[0] == 'free':
                Fz = set(E)
                for p in range(np_):
                    if p not in Fz and PR[p][0] in ch.iota:
                        f2 = {PR[q][0]: ch.iota[PR[q][0]] for q in Fz | {p}}
                        if L.free_test(ch, f2)[0] == 'free': Fz.add(p)
                dead.append(frozenset(Fz)); isg = False; break
            assert r[0] == 'notfree', 'undecided'
            W = r[1]; trip = sorted({t for T in W for t in itertools.combinations(T, 3)})
            EW = [p for p in E if any(set(PR[p][0]) <= set(T) for T in W)]
            s.add_clause([(-tv[t] if ch.ch[t] == 1 else tv[t]) for t in trip] + [-zv[p] for p in EW])
        if isg: gadgets.append((Es, None))
    if not complete: break
# exact minimum saving of each minimal gadget
out = []
for Es, _ in gadgets:
    E = sorted(Es); s2 = Solver(name='cadical153', bootstrap_with=cl + [[yv[p]] for p in E]); cnt = 0; mn = None; hist = {}
    while s2.solve():
        mdl = s2.get_model(); ch = chi_of(mdl); cnt += 1
        v = L.lp_exact(ch, {PR[p][0]: ch.iota[PR[p][0]] for p in E}); assert v['val'] is not None
        sv = len(E) - v['val']; hist[str(sv)] = hist.get(str(sv), 0) + 1
        if mn is None or sv < mn: mn = sv
        s2.add_clause([(-tv[t] if mdl[tv[t] - 1] > 0 else tv[t]) for t in tv])
        if cnt >= 200000: break
    s2.delete()
    out.append(dict(pairs=[list(PR[p][1]) for p in E], sets=[list(PR[p][0]) for p in E], chirotopes=cnt, min_saving=str(mn), saving_hist=hist))
res = dict(runs=list(runs), labels=M, pairs=[list(n_) for _, n_ in PR], maxsize=maxsize, complete=complete, stats=stats, never=len(never), dead=len(dead),
           minimal_gadgets=out, sec=round(time.time() - t0, 1))
json.dump(res, open(OUT, 'w')); print(json.dumps(res), flush=True)
