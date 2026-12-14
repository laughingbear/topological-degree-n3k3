"""fb433.py (P433): exact enumeration of FREE chirotopes under table constraints, with class blocking.
  python fb433.py --N 10 --aL 8 --aR 8 --nogadget --mode class --sym --cap 3600 --out logs/fb_N10
Constraints (all optional): a_L >= aL, a_R >= aR (two-vertex end bands), Umin <= U <= Umax, no full block / R6 gadget,
  --minor e FILEMASK : the two-vertex end minor at the OTHER side is kept free and the minor gamma_e (labels with the two end
                       vertices of end e removed) equals the given mask (hex).
Every SAT model (chi(012) = +) is tested for 'free' (p433lib.free_test):
  not free -> exact certificate on a set W of 6-sets; class mode blocks every chirotope agreeing on all triples inside W
              (with --sym also every translate / mirror image / global negation of that pattern, which are not free either);
  free     -> exactly checked rational point; recorded, blocked alone;
  undecided-> recorded, blocked alone.
single mode blocks one chirotope at a time (for the controls) and also runs the full exact LP on each."""
import sys, os, json, time, argparse, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.environ.get('REF21', '/mnt/user-data/uploads/math-lab/referee-batch21/code'))
import p433lib as L
from enc21 import build, mask_of
from gadgets21 import blocks, r6
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
ap = argparse.ArgumentParser()
ap.add_argument('--N', type=int, required=True); ap.add_argument('--aL', type=int, default=0); ap.add_argument('--aR', type=int, default=0)
ap.add_argument('--Umin', type=int, default=0); ap.add_argument('--Umax', type=int, default=-1)
ap.add_argument('--nogadget', action='store_true'); ap.add_argument('--mode', default='class'); ap.add_argument('--sym', action='store_true')
ap.add_argument('--cap', type=float, default=3600); ap.add_argument('--out', required=True)
ap.add_argument('--minor', nargs=2, default=None)
ap.add_argument('--arcs', default=''); ap.add_argument('--arcmin', type=int, default=0)
ap.add_argument('--indE', type=int, default=0, help='free => U <= B on every interval window with at most this many labels ((E_LP) proved there)')
ap.add_argument('--indFB', type=int, default=0, help='(FB) assumed on every interval window with at most this many labels (proved by earlier complete runs)')
a = ap.parse_args()
N = a.N; n = N - 1
base, tv, yv, nv = build(N); P = sorted(yv)
cl = list(base); top = nv
def card(lits, lo=None, hi=None):
    global top
    if lo is not None and lo > 0:
        c = CardEnc.atleast(lits=lits, bound=lo, top_id=top, encoding=EncType.seqcounter); top = max(top, c.nv); cl.extend(c.clauses)
    if hi is not None and hi >= 0:
        c = CardEnc.atmost(lits=lits, bound=hi, top_id=top, encoding=EncType.seqcounter); top = max(top, c.nv); cl.extend(c.clauses)
card([yv[p] for p in P if p[0] <= 2], lo=a.aL); card([yv[p] for p in P if p[1] >= n - 1], lo=a.aR)
card([yv[p] for p in P], lo=a.Umin, hi=a.Umax if a.Umax >= 0 else None)
from pysat.card import ITotalizer
def inside(p, lo, hi): return lo <= p[0] - 1 and p[1] <= hi
for Mw in range(6, min(a.indE, N - 1) + 1):
    for lo in range(0, N - Mw + 1):
        hi = lo + Mw - 1; card([yv[p] for p in P if inside(p, lo, hi)], hi=L.B(Mw - 1))
for Mw in range(8, min(a.indFB, N - 1) + 1):
    for lo in range(0, N - Mw + 1):
        hi = lo + Mw - 1; bL = [yv[p] for p in P if inside(p, lo, hi) and p[0] <= lo + 2]; bR = [yv[p] for p in P if inside(p, lo, hi) and p[1] >= hi - 1]
        outs = []
        for b in (bL, bR):
            if len(b) < Mw - 2: outs = None; break
            t = ITotalizer(lits=b, ubound=Mw - 2, top_id=top); top = max(top, t.top_id); cl.extend(t.cnf.clauses); outs.append(t.rhs[Mw - 3])
        if outs: cl.append([-outs[0], -outs[1]])
if a.arcs:
    AS = {int(x) for x in a.arcs.split(',')}; card([yv[p] for p in P if p[0] in AS or p[1] in AS], lo=a.arcmin)
if a.nogadget: cl += [[-yv[p] for p in g] for g in blocks(N) + r6(N)]
if a.minor:
    e, mh = a.minor; mm = int(mh, 16); keep = list(range(2, N)) if e == 'L' else list(range(0, N - 2))
    sgn = 1
    if e == 'L' and (mm & 1) == 0:
        pass
    for x, y, z in itertools.combinations(range(N - 2), 3):
        bit = (mm >> L.tbit(x, y, z)) & 1; t = (keep[x], keep[y], keep[z])
        cl.append([-tv[t] if bit else tv[t]])
s = Solver(name='cadical153', bootstrap_with=cl)
t0 = time.time(); cnt = dict(models=0, notfree_prop=0, notfree_lp=0, free=0, undecided=0, clauses=0)
frees = []; und = []; wsz = {}; wlab = {}; byU = {}
WF = open(a.out + '_wit.jsonl', 'w'); complete = False
def variants(W, ch):
    """clauses blocking the pattern on the triples inside W, and (with --sym) its translates, mirror images and negations"""
    trip = sorted({t for T in W for t in itertools.combinations(T, 3)})
    pat = [(t, ch.ch[t]) for t in trip]
    out = [[(-tv[t] if v == 1 else tv[t]) for t, v in pat]]
    if not a.sym: return out
    V = sorted({x for t in trip for x in t}); seen = {tuple(sorted(out[0]))}
    for mir in (0, 1):
        for neg in (1, -1):
            mp = (lambda x: n - x) if mir else (lambda x: x)
            lo = min(mp(x) for x in V); hi = max(mp(x) for x in V)
            for d in range(-lo, n - hi + 1):
                c = []
                for t, v in pat:
                    t2 = tuple(sorted(mp(x) + d for x in t)); v2 = v * neg * (-1 if mir else 1)
                    c.append(-tv[t2] if v2 == 1 else tv[t2])
                k = tuple(sorted(c))
                if k not in seen: seen.add(k); out.append(c)
    return out
while True:
    if time.time() - t0 > a.cap: break
    if not s.solve(): complete = True; break
    mdl = s.get_model(); m = mask_of(mdl, tv); ch = L.Chi(N, m); cnt['models'] += 1
    byU[ch.U] = byU.get(ch.U, 0) + 1
    exact = [(-tv[t] if mdl[tv[t] - 1] > 0 else tv[t]) for t in tv]
    r = L.free_test(ch)
    if a.mode == 'single':
        v = L.lp_exact(ch); assert v['val'] is not None
        assert (v['val'] == ch.U) == (r[0] == 'free'), (hex(m), r[0], str(v['val']))
    if r[0] == 'notfree':
        W = r[1]; cnt['notfree_' + r[2]] += 1; wsz[len(W)] = wsz.get(len(W), 0) + 1
        V = sorted(set().union(*map(set, W))); wlab[len(V)] = wlab.get(len(V), 0) + 1
        WF.write(json.dumps(dict(m=hex(m), U=ch.U, kind=r[2], W=sorted(W), V=V)) + '\n')
        if a.mode == 'class':
            for c in variants(W, ch): s.add_clause(c); cnt['clauses'] += 1
        else: s.add_clause(exact)
    else:
        if r[0] == 'free': cnt['free'] += 1; frees.append(dict(m=hex(m), U=ch.U, aL=len(ch.band('L')), aR=len(ch.band('R')), deg=[sum(1 for p in ch.pair if i in p) for i in range(1, N)]))
        else: cnt['undecided'] += 1; und.append(hex(m))
        s.add_clause(exact)
    if cnt['models'] % 2000 == 0: print('progress', json.dumps(cnt), round(time.time() - t0), flush=True)
WF.close()
res = dict(args=vars(a), complete=complete, counts=cnt, models_by_U=dict(sorted(byU.items())), witness_6sets_hist=dict(sorted(wsz.items())),
           witness_labels_hist=dict(sorted(wlab.items())), free=frees, undecided=und, sec=round(time.time() - t0, 1))
json.dump(res, open(a.out + '.json', 'w'))
print(json.dumps({k: v for k, v in res.items() if k != 'free'} | {'free_count': len(frees), 'free_first': frees[:12]}), flush=True)
