
"""P417 task 2: chirotope walk at k = 4 (N = 10), realisable or not.  Moves as in the referee's item9_chiro.py (mutation kept only if
every 3-term GP relation through the flipped triple holds; reorientation of one element with prob. 0.15).
score a: (M2 - (n-2), -#l attaining the min, U), M2 = max over edge-rule eta of min_l D2_l (referee milp17.max_min_linear)
score b: (Phi_edge - 16, U)
Every MILP answer is rechecked with integers (cells, forms, value); a step whose status is not optimal or whose recheck fails is
discarded and counted.  usage: python walk417.py MODE seconds seed STARTS.json LOGPREFIX [stale]"""
import sys, os, json, random, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'ref17'))
from core17 import *
from milp17 import max_min_linear
MODE, wall, seed, STARTS, LOGP = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
STALE = int(sys.argv[6]) if len(sys.argv) > 6 else 300
out = open(LOGP + '.log', 'a'); fst = open(LOGP + '.states.jsonl', 'a')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
N = 10; k = 4; n = N - 1; rng = random.Random(seed)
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
def forms(C, H):
    full = list(range(N)); Fs = []
    for l in range(N - 1):
        Hm, _ = crossing(C, full[:l] + full[l + 2:]); D = dict(H)
        for S, io in Hm.items(): D[S] = D.get(S, 0) - io
        Fs.append({S: v for S, v in D.items() if v != 0})
    return Fs
bad = dict(status=0, recheck=0, cells=0)
def evaluate(chi):
    C = Chi(N, {t: int(chi[q]) for q, t in enumerate(TR)}); pos = C.positive(); H, _ = crossing(C)
    try: cells = list(all_cells(C).values())
    except AssertionError: bad['cells'] += 1; return None
    if MODE == 'a':
        F2 = forms(C, H)
        if not pos: return (-(n - 2), -len(F2), 0), [0] * len(F2)
        v, eta, st, db = max_min_linear(sorted(pos), cells, F2, tlim=60)
        if eta is None or st != 0: bad['status'] += 1; return None
        vals = [sum(c * eta[S] for S, c in D.items()) for D in F2]; m = min(vals)
        if any(changes([eta[S] for S in c]) > 2 for c in cells) or abs(v - m) > 1e-6: bad['recheck'] += 1; return None
        return (m - (n - 2), -sum(1 for x in vals if x == m), len(H)), vals
    if not H: return (-16, 0), 0
    v, eta, st, db = max_min_linear(sorted(pos), cells, [], objective=H, tlim=60)
    if eta is None or st != 0: bad['status'] += 1; return None
    X = sum(H[S] * eta[S] for S in H)
    if any(changes([eta[S] for S in c]) > 2 for c in cells) or abs(v - X) > 1e-6: bad['recheck'] += 1; return None
    return (X - 16, len(H)), X
starts = json.load(open(STARTS)); pri = [s for s in starts if s['pri']]; rest = [s for s in starts if not s['pri']]
rng.shuffle(rest)
if seed % 2 == 0: pri = pri[::-1]
starts = pri + rest
P('# cmd: ' + ' '.join(sys.argv)); P('# walk417 mode %s: N %d, %d starts (%d priority), wall %.0f s, seed %d, stale %d' % (MODE, N, len(starts), len(pri), wall, seed, STALE))
t0 = time.time(); evals = 0; nmut = nreo = 0; best = None; restart = 0; hist = {}; nviol = 0; neq = 0
while time.time() - t0 < wall:
    s = starts[restart % len(starts)]; name = s['name']; chi = [1 if c == '+' else -1 for c in s['chi']]; restart += 1
    assert full_ok(chi)
    ev = evaluate(chi)
    if ev is None: P('start %s could not be evaluated' % name); continue
    cur, info = ev; stale = 0; evals += 1; hist[cur[0]] = hist.get(cur[0], 0) + 1
    P('start %s: score %s info %s' % (name, cur, info))
    if cur[0] >= 0: fst.write(json.dumps(dict(chi=cs(chi), score=cur, info=info, start=name, step=evals)) + '\n'); fst.flush()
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
        ev = evaluate(c2); evals += 1
        if ev is None: stale += 1; continue
        sc, info2 = ev; hist[sc[0]] = hist.get(sc[0], 0) + 1
        if sc >= cur:
            stale = 0 if sc > cur else stale + 1
            chi, cur, info = c2, sc, info2
            if kind == 'mut': nmut += 1
            else: nreo += 1
            if cur[0] >= 0:
                neq += 1; fst.write(json.dumps(dict(chi=cs(chi), score=cur, info=info, start=name, step=evals)) + '\n'); fst.flush()
        else: stale += 1
        if cur[0] > 0:
            nviol += 1; assert full_ok(chi)
            P('!!! VIOLATION CANDIDATE mode %s: score %s info %s (start %s); full GP check passed; chi = %s' % (MODE, cur, info, name, cs(chi)))
            break
    if best is None or cur > best[0]: best = (cur, name, cs(chi), info)
    P('restart %d (%s): end score %s | evals %d, accepted %d mut + %d reo, discarded %s, %.0f s | best so far %s' % (restart, name, cur, evals, nmut, nreo, bad, time.time() - t0, best[0]))
P('# done mode %s seed %d: %d restarts, %d evaluations, accepted %d mutations + %d reorientations, discarded %s, violation candidates %d, accepted states with score >= 0: %d; histogram of first score component %s; best %s from %s info %s'
  % (MODE, seed, restart, evals, nmut, nreo, bad, nviol, neq, dict(sorted(hist.items())), best[0], best[1], best[3]))
P('# best chirotope (triples in lex order): %s' % best[2])
