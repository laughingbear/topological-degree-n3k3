
"""P417 PH1(iii) (POST-HOC): chirotope walk scored by an exact bb417 quantity (integers, no MILP).
score: (Q - (n-2), U) with Q = ME (mode E: max_eta min(D2_0, D2_{n-1})) or M2 (mode D) ; moves as in walk417.py.
usage: python walkE417.py MODE(E|D) N seconds seed STARTS.json LOGPREFIX [stale]   (starts are N = 10 strings; first N labels are used)"""
import sys, os, json, random, itertools, time, subprocess
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
import bblib417
MODE, N, wall, seed, STARTS, LOGP = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
STALE = int(sys.argv[7]) if len(sys.argv) > 7 else 300
out = open(LOGP + '.log', 'a'); fst = open(LOGP + '.states.jsonl', 'a')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
n = N - 1; rng = random.Random(seed)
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
EXE = os.path.join(MY, 'bb417')
def raw(s, t):
    r = subprocess.run([EXE, MODE, str(t), '50000000'], input='%d\n%s\n' % (N, s), capture_output=True, text=True); return r.stdout[:3]
def U_of(chi):
    u = 0
    for i in range(1, N):
        for j in range(i + 2, N):
            a, b, c, d = i - 1, i, j - 1, j
            v = (chi[TI[(b, c, d)]], -chi[TI[(a, c, d)]], chi[TI[(a, b, d)]], -chi[TI[(a, b, c)]])
            u += (v[0] == v[1] == v[2] == v[3])
    return u
ncap = 0
def evaluate(chi):
    global ncap
    s = cs(chi); t = n - 1; a = raw(s, t)
    if a == 'CAP': ncap += 1; return None
    if a == 'YES':
        while True:
            b = raw(s, t + 1)
            if b != 'YES': break
            t += 1
    else:
        while True:
            t -= 1; b = raw(s, t)
            if b == 'CAP': ncap += 1; return None
            if b == 'YES' or t < -n: break
    return (t - (n - 2), U_of(chi))
def prefix(s10): return ''.join(c for c, t in zip(s10, itertools.combinations(range(10), 3)) if max(t) < N)
starts = json.load(open(STARTS)); rng.shuffle(starts)
P('# cmd: ' + ' '.join(sys.argv)); P('# walkE417 mode %s: N %d, %d starts, wall %.0f s, seed %d, stale %d' % (MODE, N, len(starts), wall, seed, STALE))
t0 = time.time(); evals = 0; nmut = nreo = 0; best = None; restart = 0; hist = {}; nviol = 0; neq = 0
while time.time() - t0 < wall:
    st = starts[restart % len(starts)]; name = st['name']; chi = [1 if c == '+' else -1 for c in prefix(st['chi'])]; restart += 1
    cur = evaluate(chi); evals += 1; stale = 0
    if cur is None: continue
    hist[cur[0]] = hist.get(cur[0], 0) + 1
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
        sc = evaluate(c2); evals += 1
        if sc is None: stale += 1; continue
        hist[sc[0]] = hist.get(sc[0], 0) + 1
        if sc >= cur:
            stale = 0 if sc > cur else stale + 1
            chi, cur = c2, sc
            if kind == 'mut': nmut += 1
            else: nreo += 1
            if cur[0] >= 0: neq += 1; fst.write(json.dumps(dict(chi=cs(chi), score=cur, start=name, step=evals)) + '\n'); fst.flush()
        else: stale += 1
        if cur[0] > 0:
            nviol += 1; assert full_ok(chi)
            a, eta, nodes = bblib417.bb(N, cs(chi), MODE, n - 1)      # witness verified in Python on every cell
            P('!!! VIOLATION mode %s N %d: score %s (start %s); full GP check passed; verified witness: %s; chi = %s' % (MODE, N, cur, name, a, cs(chi)))
            P('    eta = %s' % ' '.join('%s:%s' % (''.join(map(str, S)), '+' if v > 0 else '-') for S, v in sorted(eta.items())))
            break
    if best is None or cur > best[0]: best = (cur, name, cs(chi))
    if restart % 20 == 0 or cur[0] > 0:
        P('restart %d (%s): end score %s | evals %d, accepted %d mut + %d reo, capped %d, %.0f s | best so far %s' % (restart, name, cur, evals, nmut, nreo, ncap, time.time() - t0, best[0]))
P('# done mode %s N %d seed %d: %d restarts, %d evaluations, accepted %d mutations + %d reorientations, capped %d, violations %d, accepted states with score >= 0: %d; histogram of Q - (n-2) %s; best %s from %s'
  % (MODE, N, seed, restart, evals, nmut, nreo, ncap, nviol, neq, dict(sorted(hist.items())), best[0], best[1]))
P('# best chirotope (triples in lex order): %s' % best[2])
