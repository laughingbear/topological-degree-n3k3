"""P383: exact transfer automaton on the window chain, all chain lengths, over key chains whose consecutive pairs are in the P382 SAT
table.  Four parallel DPs: scenario 0 = no prices, 1 = P1 (priced ports A on one window), 2 = P2 (priced ports B on a later window),
3 = P1 + P2.  State after a window = (key, phase, 4 vectors over the outgoing bit, normalised by min of scenario 0).
sigma_l = incoming bit (1 at the chain start), sigma_u = 1 - outgoing bit (1 at the chain end); Xup of W(1) and Ylo of W(k-1) are not
priceable.  Every terminal outcome (d1, d2, d12) = (F1 - F0, F2 - F0, F3 - F0) is recorded with a witness key chain.
usage: python3 auto383.py TABLES_DIR PAIRTABLE.json OUT.json LOG [--nosat]"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
tabdir, ptf, outj, logf = sys.argv[1:5]; NOSAT = '--nosat' in sys.argv
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
WT = {}
for k, v in json.load(open(os.path.join(tabdir, 'own_window_table.json'))):
    fv = Fr(v); assert fv.denominator == 1
    WT[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), k[4], k[5])] = int(fv)
def ks(K): return '|'.join(','.join(sorted(p)) for p in K)
KEYS = sorted(set((t, s, p) for (t, s, p, pr, a, b) in WT), key=ks)
KI = {K: i for i, K in enumerate(KEYS)}
SATP = set((a, b) for a, b in json.load(open(ptf))['sat'])
NEXT = {i: [j for j, K2 in enumerate(KEYS) if (('Su' in K[1]) == ('Sl' in K2[1]) if NOSAT else (ks(K), ks(K2)) in SATP)] for i, K in enumerate(KEYS)}
P('keys %d, allowed consecutive pairs %d' % (len(KEYS), sum(len(v) for v in NEXT.values())))
def subsets(K, first=False, last=False):
    ports = [p for p in sorted(KEYS[K][2]) if not (first and p == 'Xup') and not (last and p == 'Ylo')]
    out = []
    for r in (1, 2):
        out += [frozenset(c) for c in itertools.combinations(ports, r)]
    return out
def wv(K, pr, sl, su):
    t, s, p = KEYS[K]; return WT[(t, s, p, pr, sl, su)]
E = frozenset()
# roles: ('U',), ('P1', A), ('P2', B)
def scen_pr(role, s):
    if role[0] == 'P1' and s in (1, 3): return role[1]
    if role[0] == 'P2' and s in (2, 3): return role[1]
    return E
INF = 10 ** 9
def step(vecs, K, role, first=False, last=False):
    """vecs: tuple of 4 (v0, v1) over incoming bit (None at chain start).  Returns 4 vectors over outgoing bit, or 4 scalars if last."""
    out = []
    for s in range(4):
        pr = scen_pr(role, s)
        if last:
            if first: out.append(wv(K, pr, 1, 1)); continue
            out.append(min(vecs[s][b] + wv(K, pr, b, 1) for b in (0, 1)))
        else:
            if first:
                out.append(tuple(wv(K, pr, 1, 1 - bo) for bo in (0, 1)))
            else:
                out.append(tuple(min(vecs[s][b] + wv(K, pr, b, 1 - bo) for b in (0, 1)) for bo in (0, 1)))
    return out
def normal(vecs):
    m = min(vecs[0]); return tuple(tuple(x - m for x in v) for v in vecs)
def roles_for(phase, K, first, last):
    """yield (role, new_phase); phase = (0,) | (1, gap, |A|) | (2, dist class, |A|, |B|)"""
    if phase[0] == 0:
        yield ('U',), phase
        for A in subsets(K, first, last): yield ('P1', A), (1, 0, len(A))
    elif phase[0] == 1:
        g = phase[1]
        yield ('U',), (1, min(g + 1, 2), phase[2])
        for B in subsets(K, first, last): yield ('P2', B), (2, min(g + 1, 3), phase[2], len(B))      # distance d = g + 1, capped at 3
    else:
        yield ('U',), phase
t0 = time.time()
parent = {}; frontier = []
for K in range(len(KEYS)):
    for role, ph in roles_for((0,), K, True, False):
        vecs = normal(step(None, K, role, first=True))
        st = (K, ph, vecs)
        if st not in parent:
            parent[st] = (None, K, role); frontier.append(st)
outcomes = {}           # (phase descriptor, |A|, |B|, d1, d2, d12) -> witness (state, final key, role)
def record(st, Kf, role, vals):
    ph = st[1] if role[0] == 'U' else None
    # final phase after the last window
    pass
it = 0
while frontier:
    it += 1; newf = []
    for st in frontier:
        K, ph, vecs = st
        for K2 in NEXT[K]:
            # terminal: K2 is the last window
            for role, ph2 in roles_for(ph, K2, False, True):
                F = step(vecs, K2, role, last=True)
                d1, d2, d12 = F[1] - F[0], F[2] - F[0], F[3] - F[0]
                if ph2[0] == 0: continue
                # sizes of A and B along the chain are kept in the witness; summary key uses phase
                key = (ph2[0], ph2[1] if ph2[0] == 2 else None, ph2[2], ph2[3] if ph2[0] == 2 else 0, d1, d2, d12)
                if key not in outcomes: outcomes[key] = (st, K2, role)
            # non-terminal
            for role, ph2 in roles_for(ph, K2, False, False):
                v2 = normal(step(vecs, K2, role))
                st2 = (K2, ph2, v2)
                if st2 not in parent:
                    parent[st2] = (st, K2, role); newf.append(st2)
    frontier = newf
    P('layer %d: new states %d, total %d, outcomes %d (%.0fs)' % (it, len(newf), len(parent), len(outcomes), time.time() - t0))
def chain_of(st):
    out = []
    while st is not None:
        p, K, role = parent[st]; out.append((K, role)); st = p
    return out[::-1]
def fmt(role): return role[0] if role[0] == 'U' else role[0] + ':' + ','.join(sorted(role[1]))
summ = collections.Counter(); rows = []
for key, (st, Kf, role) in sorted(outcomes.items(), key=str):
    ch = chain_of(st) + [(Kf, role)]
    rows.append(dict(phase=key[0], dist=key[1], nA=key[2], nB=key[3], d1=key[4], d2=key[5], d12=key[6], chain=[[ks(KEYS[K]), fmt(r)] for K, r in ch]))
P('--- single priced window: achievable d1 by |A|')
for n in (1, 2): P('  |A| = %d: d1 in %s' % (n, sorted(set(r['d1'] for r in rows if r['phase'] == 1 and r['nA'] == n))))
P('--- two priced windows, by distance class and (|A|, |B|): outcome classes (d1, d2, d12)')
viol = []
for dcl in (1, 2, 3):
    for na in (1, 2):
        for nb in (1, 2):
            rs = [r for r in rows if r['phase'] == 2 and r['dist'] == dcl and r['nA'] == na and r['nB'] == nb]
            nonadd = [r for r in rs if r['d12'] != r['d1'] + r['d2']]
            P('  dist %s |A|=%d |B|=%d: classes %d, non-additive %d: %s' % ('>=3' if dcl == 3 else dcl, na, nb, len(rs), len(nonadd),
              sorted((r['d1'], r['d2'], r['d12']) for r in nonadd)))
            if dcl >= 2: viol += nonadd
ends = [r for r in rows if r['phase'] == 2 and r['nA'] == 1 and r['nB'] == 1 and r['d1'] == -1 and r['d2'] == -1]
P('two single-port window ends with d1 = d2 = -1: d12 values by distance:', sorted(set((r['dist'], r['d12']) for r in ends)))
P('NON-ADDITIVE outcome classes at distance >= 2: %d' % len(viol))
json.dump(dict(argv=sys.argv, nstates=len(parent), rows=rows), open(outj, 'w'))
P('elapsed %.0f s' % (time.time() - t0))
