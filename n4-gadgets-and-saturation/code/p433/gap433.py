"""gap433.py (P433, T2c, the E4 gap test): all gadget-free chirotopes on N labels with U = B(n) exactly (chi(012) = +).
Question: is 0 < U - Phi < 1 possible?  (A table with a block or R6 gadget saves >= 2, so only gadget-free tables matter.)
  python gap433.py N cap_seconds OUT
Per SAT model: free (exact point) -> recorded; else a witness W (6-sets); the LP restricted to the cells of W gives an exact local
saving s_W (valid for every chirotope agreeing on the triples inside W); s_W >= 1 -> the class (and its translates / mirror images /
negations) is blocked.  Otherwise the full exact LP: saving >= 1 -> blocked alone (or by its dual's cells when they prove >= 1);
0 < saving < 1 -> a GAP chirotope, recorded with its exact Phi."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.environ.get('REF21', '/mnt/user-data/uploads/math-lab/referee-batch21/code'))
import p433lib as L
from enc21 import build, mask_of
from gadgets21 import blocks, r6
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
N, cap, OUT = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]; n = N - 1; Bn = L.B(n)
base, tv, yv, nv = build(N); P = sorted(yv)
ce = CardEnc.equals(lits=[yv[p] for p in P], bound=Bn, top_id=nv, encoding=EncType.seqcounter)
s = Solver(name='cadical153', bootstrap_with=base + ce.clauses + [[-yv[p] for p in g] for g in blocks(N) + r6(N)])
def variants(W, ch):
    trip = sorted({t for T in W for t in itertools.combinations(T, 3)}); pat = [(t, ch.ch[t]) for t in trip]
    out = []; seen = set(); V = sorted({x for t in trip for x in t})
    for mir in (0, 1):
        for neg in (1, -1):
            mp = (lambda x: n - x) if mir else (lambda x: x)
            lo = min(mp(x) for x in V); hi = max(mp(x) for x in V)
            for d in range(-lo, n - hi + 1):
                c = []
                for t, v in pat:
                    t2 = tuple(sorted(mp(x) + d for x in t)); v2 = v * neg * (-1 if mir else 1); c.append(-tv[t2] if v2 == 1 else tv[t2])
                k = tuple(sorted(c))
                if k not in seen: seen.add(k); out.append(c)
    return out
cnt = dict(models=0, free=0, class_ge1=0, single_ge1=0, gap=0, undecided=0); gaps = []; frees = []; t0 = time.time(); complete = False; minsav = None
while True:
    if time.time() - t0 > cap: break
    if not s.solve(): complete = True; break
    mdl = s.get_model(); m = mask_of(mdl, tv); ch = L.Chi(N, m); assert ch.U == Bn; cnt['models'] += 1
    exact = [(-tv[t] if mdl[tv[t] - 1] > 0 else tv[t]) for t in tv]
    r = L.free_test(ch)
    if r[0] == 'free': cnt['free'] += 1; frees.append(hex(m)); s.add_clause(exact); continue
    done = False
    if r[0] == 'notfree':
        W = r[1]; obj = {S: v for S, v in ch.iota.items() if any(set(S) <= set(T) for T in W)}
        v = L.lp_exact(ch, obj, only=W)
        if v['val'] is not None and len(obj) - v['val'] >= 1:
            for c in variants(W, ch): s.add_clause(c)
            cnt['class_ge1'] += 1; done = True
    if not done:
        v = L.lp_exact(ch)
        if v['val'] is None: cnt['undecided'] += 1; s.add_clause(exact); continue
        sav = ch.U - v['val']
        if 0 < sav < 1:
            cnt['gap'] += 1; gaps.append(dict(m=hex(m), phi=str(v['val'])))
            if minsav is None or sav < minsav: minsav = sav
            s.add_clause(exact)
        else:
            assert sav >= 1
            ls, W2 = L.local_saving(ch, dict(ch.iota), v['y'], v['rows'])
            if ls >= 1:
                for c in variants(W2, ch): s.add_clause(c)
                cnt['class_ge1'] += 1
            else: s.add_clause(exact); cnt['single_ge1'] += 1
    if cnt['models'] % 1000 == 0: print('progress', json.dumps(cnt), round(time.time() - t0), flush=True)
res = dict(N=N, B=Bn, complete=complete, counts=cnt, free=frees, gap_examples=gaps[:20], min_gap_saving=(str(minsav) if minsav is not None else None), sec=round(time.time() - t0, 1))
json.dump(dict(res, gaps=gaps), open(OUT + '.json', 'w')); print(json.dumps(res), flush=True)
