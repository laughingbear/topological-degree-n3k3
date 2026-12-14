"""cmax433.py (P433, NOTE 6): the statement C_max at the LEFT end,  Phi(gamma) + l_L(gamma) <= B(n) + n - 2,  by level enumeration on
K = U + a_L (each left-band pair counted twice).  A model with Phi + a_L <= tau is blocked with its class exactly as in lev433 (local saving
>= K - tau, so Phi + l_L <= Phi + a_L <= tau on the whole class at this and lower levels); otherwise l_L is computed exactly: Phi + l_L <= tau
-> blocked alone, else VIOLATION.   python cmax433.py N 0 cap OUT.   Below: the lev433 text it was derived from.
lev433.py (P433): level enumeration with LOCAL LP certificates and translate / mirror / negation class blocking.
Claim tested: Phi(gamma) <= tau for every chirotope on N labels with U > tau, where tau = B(n) + off  (off = 0: (E_LP); off = -1:
'rigidity', Phi <= B(n) - 1 off the saturated family).   python lev433.py N off cap_seconds OUT
Levels u = Umax, Umax-1, .., tau+1 (sum y = u exactly).  Per SAT model: exact LP (value Phi, dual y).  Phi > tau -> VIOLATION (recorded,
blocked alone).  Else a set W of 6-sets is chosen (cells of the dual, heaviest first, shortest prefix by bisection) such that the LP
restricted to the cells of W has exact local saving s_W = #(crossing sets inside W) - max >= u - tau.  Every chirotope agreeing on all
triples inside W then has Phi <= U - s_W; so at this and every lower level the pattern (and its translates, mirror images, negations)
is blocked.  All clauses are kept for the lower levels (s_W >= u - tau >= u' - tau).  A level is finished when its formula is UNSAT."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.environ.get('REF21', '/mnt/user-data/uploads/math-lab/referee-batch21/code'))
import p433lib as L
from enc21 import build, mask_of
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
N, off, cap, OUT = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]; n = N - 1; tau = L.B(n) + n - 2 + off
base, tv, yv, nv = build(N); P = sorted(yv); ylits = [yv[p] for p in P] + [yv[p] for p in P if p[0] <= 2]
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
def local(ch, W, need):
    obj = {S: v for S, v in ch.iota.items() if any(set(S) <= set(T) for T in W)}
    v = L.lp_exact(ch, obj, only=W)
    return v['val'] is not None and len(obj) - v['val'] >= need
learned = []; t0 = time.time(); viol = []; levels = []; complete = True; und = 0
u = len(ylits)
while u > tau:
    ce = CardEnc.equals(lits=ylits, bound=u, top_id=nv, encoding=EncType.seqcounter)
    s = Solver(name='cadical153', bootstrap_with=base + ce.clauses + learned); lv = dict(u=u, models=0, clauses=0, viol=0, wsum=0); tl = time.time()
    while s.solve():
        if time.time() - t0 > cap: complete = False; break
        mdl = s.get_model(); m = mask_of(mdl, tv); ch = L.Chi(N, m); bL = ch.band('L'); assert ch.U + len(bL) == u; lv['models'] += 1
        exact = [(-tv[t] if mdl[tv[t] - 1] > 0 else tv[t]) for t in tv]
        v = L.lp_exact(ch)
        if v['val'] is None: und += 1; s.add_clause(exact); continue
        if v['val'] + len(bL) > tau:
            lL = L.lp_exact(ch, {ch.pair[p]: ch.iota[ch.pair[p]] for p in bL})['val']; assert lL is not None
            if v['val'] + lL > tau: viol.append(dict(m=hex(m), U=ch.U, aL=len(bL), lL=str(lL), phi=str(v['val']))); lv['viol'] += 1
            else: lv['ell'] = lv.get('ell', 0) + 1
            s.add_clause(exact); continue
        need = u - tau; wt = {}
        for r, yy in v['y'].items(): T = v['rows'][r][0]; wt[T] = wt.get(T, 0) + abs(yy)
        cells = sorted(wt, key=lambda T: -wt[T]); lo, hi = 1, len(cells)
        if not local(ch, cells, need): s.add_clause(exact); lv['clauses'] += 1; learned.append(exact); continue
        while lo < hi:
            mid = (lo + hi) // 2
            if local(ch, cells[:mid], need): hi = mid
            else: lo = mid + 1
        W = cells[:lo]; lv['wsum'] += len(W)
        for c in variants(W, ch): s.add_clause(c); learned.append(c); lv['clauses'] += 1
    s.delete(); lv['sec'] = round(time.time() - tl, 1); levels.append(lv)
    if lv['models']: print(json.dumps(lv), flush=True)
    if not complete: break
    u -= 1
res = dict(N=N, tau=tau, off=off, complete=complete, models=sum(l['models'] for l in levels), clauses=len(learned), violations=len(viol), viol=viol[:50], undecided=und,
           levels=[l for l in levels if l['models']], sec=round(time.time() - t0, 1))
json.dump(res, open(OUT + '.json', 'w')); print(json.dumps({k: v for k, v in res.items() if k != 'levels'}), flush=True)
