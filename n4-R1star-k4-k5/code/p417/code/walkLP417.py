
"""P417 PH4(b) (POST-HOC): chirotope walk scored by the LP relaxation.  OBJ = S: LP max of A + Z minus 2(n-2); OBJ = X: LP max of X minus B(n);
OBJ = R: LP max of min(A, Z) minus (n-2); OBJ = V: LP max of min_l D2_l minus (n-2) (max-min by an extra variable t).
When ||c||_1 <= bound no LP is solved (score = ||c||_1 - bound <= 0).  An LP value > bound + 1e-6 is a violation candidate of (S_LP)/(E_LP):
the primal point is then rounded to rationals and checked EXACTLY (all 4-term rows, bounds, objective) before it is reported.
usage: python walkLP417.py OBJ N seconds seed STARTS.json LOGPREFIX [stale]"""
import sys, os, json, random, itertools, time
from fractions import Fraction as Fr
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
from core17 import Chi, crossing, all_cells
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
OBJ, N, wall, seed, STARTS, LOGP = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
STALE = int(sys.argv[7]) if len(sys.argv) > 7 else 300
out = open(LOGP + '.log', 'a'); fst = open(LOGP + '.states.jsonl', 'a')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
n = N - 1; rng = random.Random(seed); BOUND = 2 * (n - 2) if OBJ == 'S' else (n - 2 if OBJ in 'RV' else sum((j - 1) // 2 for j in range(3, n + 1)))
TR = list(itertools.combinations(range(N), 3)); TI = {t: q for q, t in enumerate(TR)}
def tri(a, b, c):
    t = [a, b, c]; s = 1
    for i in range(3):
        for j in range(2 - i):
            if t[j] > t[j + 1]: t[j], t[j + 1] = t[j + 1], t[j]; s = -s
    return TI[tuple(t)], s
REL = []
for x in range(N):
    oth = [y for y in range(N) if y != x]
    for y1, y2, y3, y4 in itertools.combinations(oth, 4):
        REL.append(((tri(x, y1, y2), tri(x, y3, y4), 1), (tri(x, y1, y3), tri(x, y2, y4), -1), (tri(x, y1, y4), tri(x, y2, y3), 1)))
BYT = [[] for _ in TR]
for r, rel in enumerate(REL):
    for (p, q, s) in rel: BYT[p[0]].append(r); BYT[q[0]].append(r)
def rel_ok(chi, r):
    vals = set()
    for (p, q, s) in REL[r]: vals.add(s * p[1] * chi[p[0]] * q[1] * chi[q[0]])
    return len(vals) == 2
def full_ok(chi): return all(rel_ok(chi, r) for r in range(len(REL)))
def cs(chi): return ''.join('+' if x > 0 else '-' for x in chi)
QUADS = {m: list(itertools.combinations(range(m), 4)) for m in range(4, 16)}
nlp = 0
def evaluate(chi, want_point=False):
    global nlp
    C = Chi(N, {t: int(chi[q]) for q, t in enumerate(TR)}); H, _ = crossing(C)
    full = list(range(N)); FL = None
    def form(vs):
        Hm, _ = crossing(C, vs); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        return {S: v for S, v in D.items() if v}
    if OBJ == 'X': obj = dict(H)
    elif OBJ == 'S':
        obj = dict(form(full[2:]))
        for S, v in form(full[:-2]).items(): obj[S] = obj.get(S, 0) + v
        obj = {S: v for S, v in obj.items() if v}
    else:
        FL = [form(full[:l] + full[l + 2:]) for l in ((0, n - 1) if OBJ == 'R' else range(n))]; obj = None
    l1 = sum(abs(v) for v in obj.values()) if obj is not None else min(sum(abs(v) for v in D.values()) for D in FL)
    if l1 <= BOUND and not want_point: return (float(l1 - BOUND), len(H)), None
    pos = sorted(C.positive()); ix = {S: q for q, S in enumerate(pos)}; ri = []; ci = []; da = []; r = 0; rows = []
    try: cells = all_cells(C)
    except AssertionError: return None, None
    for T, cyc in cells.items():
        idx = [ix[S] for S in cyc]
        for quad in QUADS.get(len(cyc), []):
            for sg in (1, -1):
                for qq, v in zip(quad, (1, -1, 1, -1)): ri.append(r); ci.append(idx[qq]); da.append(sg * v)
                rows.append((sg, tuple(cyc[qq] for qq in quad))); r += 1
    if r == 0: return (float(l1 - BOUND), len(H)), None
    if FL is None:
        c = np.zeros(len(pos))
        for S, v in obj.items(): c[ix[S]] = -v
        A = csr_matrix((da, (ri, ci)), shape=(r, len(pos))); b = np.full(r, 2.0); bnds = [(-1, 1)] * len(pos)
    else:
        nP = len(pos); r0 = r
        for D in FL:                                   # t - F_l . eta <= 0
            ri.append(r); ci.append(nP); da.append(1)
            for S, v in D.items(): ri.append(r); ci.append(ix[S]); da.append(-v)
            r += 1
        c = np.zeros(nP + 1); c[nP] = -1
        A = csr_matrix((da, (ri, ci)), shape=(r, nP + 1)); b = np.r_[np.full(r0, 2.0), np.zeros(r - r0)]; bnds = [(-1, 1)] * nP + [(-100, 100)]
    res = linprog(c, A_ub=A, b_ub=b, bounds=bnds, method='highs'); nlp += 1
    if res.status != 0: return None, None
    val = -res.fun - BOUND
    if abs(val - round(val)) < 1e-7: val = float(round(val))
    return (val, len(H)), (res.x[:len(pos)], pos, rows, obj if FL is None else FL)
def exact_point(info):
    """round the primal point to rationals and verify feasibility and the objective exactly"""
    x, pos, rows, obj = info
    for den in (2, 3, 4, 6, 12, 60):
        xq = {S: Fr(float(v)).limit_denominator(den) for S, v in zip(pos, x)}
        if all(-1 <= v <= 1 for v in xq.values()) and all(sg * (xq[q[0]] - xq[q[1]] + xq[q[2]] - xq[q[3]]) <= 2 for sg, q in rows):
            if isinstance(obj, dict): return sum(v * xq[S] for S, v in obj.items()), den, xq
            return min(sum(v * xq[S] for S, v in D.items()) for D in obj), den, xq
    return None, None, None
def prefix(s0):
    SN = next(m for m in range(3, 40) if m * (m - 1) * (m - 2) // 6 == len(s0))     # number of labels of the stored start
    return ''.join(c for c, t in zip(s0, itertools.combinations(range(SN), 3)) if max(t) < N)
starts = json.load(open(STARTS)); rng.shuffle(starts)
P('# cmd: ' + ' '.join(sys.argv)); P('# walkLP417 obj %s: N %d, bound %d, %d starts, wall %.0f s, seed %d, stale %d' % (OBJ, N, BOUND, len(starts), wall, seed, STALE))
t0 = time.time(); evals = 0; nmut = nreo = 0; best = None; restart = 0; hist = {}; nviol = 0; neq = 0; nfrac = 0
while time.time() - t0 < wall:
    st = starts[restart % len(starts)]; name = st['name']; chi = [1 if c == '+' else -1 for c in prefix(st['chi'])]; restart += 1
    cur, info = evaluate(chi); evals += 1; stale = 0
    if cur is None: continue
    while time.time() - t0 < wall and stale < STALE:
        c2 = list(chi)
        if rng.random() < 0.15:
            e = rng.randrange(N)
            for q, t in enumerate(TR):
                if e in t: c2[q] = -c2[q]
            kind = 'reo'
        else:
            q = rng.randrange(len(TR)); c2[q] = -c2[q]
            if not all(rel_ok(c2, r) for r in BYT[q]): stale += 1; continue
            kind = 'mut'
        sc, info2 = evaluate(c2); evals += 1
        if sc is None: stale += 1; continue
        key = round(sc[0], 3); hist[key] = hist.get(key, 0) + 1; nfrac += abs(sc[0] - round(sc[0])) > 1e-6
        if sc >= cur:
            stale = 0 if sc > cur else stale + 1
            chi, cur, info = c2, sc, info2
            if kind == 'mut': nmut += 1
            else: nreo += 1
            if cur[0] >= -1e-9: neq += 1; fst.write(json.dumps(dict(chi=cs(chi), score=cur, start=name, step=evals)) + '\n'); fst.flush()
        else: stale += 1
        if cur[0] > 1e-6:
            nviol += 1; assert full_ok(chi)
            if info is None: _, info = evaluate(chi, True)
            ex, den, xq = exact_point(info)
            P('!!! LP VIOLATION CANDIDATE obj %s N %d: LP - bound = %.6f, U %d (start %s); full GP check passed; exact rational primal point: objective %s (denominator <= %s); chi = %s'
              % (OBJ, N, cur[0], cur[1], name, ex, den, cs(chi)))
            if OBJ in 'RV':
                import bblib417
                P('    integer rule on this chirotope (bb417 mode %s at t = %d): %s' % ('E' if OBJ == 'R' else 'D', n - 1, bblib417.bb(N, cs(chi), 'E' if OBJ == 'R' else 'D', n - 1)[0]))
            if xq: P('    point: %s' % ' '.join('%s:%s' % (''.join(map(str, S)), v) for S, v in sorted(xq.items())))
            break
    if best is None or cur > best[0]: best = (cur, name, cs(chi))
    if restart % 20 == 0 or cur[0] > 1e-6:
        P('restart %d (%s): end score %s | evals %d (LPs %d), accepted %d mut + %d reo, %.0f s | best so far %s' % (restart, name, cur, evals, nlp, nmut, nreo, time.time() - t0, best[0]))
if best is not None:
    P('# done obj %s N %d seed %d: %d restarts, %d evaluations (%d LPs solved, %d fractional LP values), accepted %d mutations + %d reorientations, violation candidates %d, accepted states with score >= 0: %d; histogram of LP - bound (top) %s; best %s from %s'
      % (OBJ, N, seed, restart, evals, nlp, nfrac, nmut, nreo, nviol, neq, dict(sorted(hist.items())[-8:]), best[0], best[1]))
    P('# best chirotope (triples in lex order): %s' % best[2])
