"""Item 8 (OWN): Lemma 2+ spot checks.  (i) on census#2657 / #2660 the optimum of P needs mu_2 = 0: game(P | mu_2 = 1) > game(P);
(ii) exact boundary form min_{x,m} R1(x,m) + Gamma(P'; x, m) == game(P) on a sample of k = 9, 10 coordinate states.
usage: python3 item8_check.py PKG LOG"""
import sys, os, json, glob, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, ownlib as O
PKG, LOGF = sys.argv[1], sys.argv[2]; F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n'); F.flush()
log('# command: python3 item8_check.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
def row1(k): return [('W', 1)] + [('B', (1, t)) for t in range(3, k + 1)]
def R1x(S, xd, m):
    fixed = {('mu', 2): m}
    for t in range(3, S.k + 1):
        v = ('P', O.Xset(1, t))
        if v in S.vix: fixed[v] = xd.get(t, 0)
    return O.game(S, bt, wt, fixed, faces=row1(S.k))
def Gamma(Sp, xd, m):
    force = {(('W', 1) if t == 3 else ('B', (1, t - 1)), 'Xup') for t, b in xd.items() if b}
    return O.game(Sp, bt, wt, None, force=force, slfix={1: m})
def plus(C):
    S = O.State(C); Sp = O.State(np.ascontiguousarray(C[2:, 2:, 2:]))
    xs = [t for t in range(3, S.k + 1) if ('P', O.Xset(1, t)) in S.vix]
    best = {0: None, 1: None}
    for m in (0, 1):
        for bits in itertools.product((0, 1), repeat=len(xs)):
            xd = dict(zip(xs, bits)); v = R1x(S, xd, m) + Gamma(Sp, xd, m)
            best[m] = v if best[m] is None else min(best[m], v)
    return O.game(S, bt, wt), best, len(xs), S
cen = json.load(open(os.path.join(PKG, 'data/census385_states.json')))['kept']
for i in (2657, 2660):
    r = cen[i]; C = O.chi_from_vec(json.loads(r['chi']) if isinstance(r['chi'], str) else r['chi'], int(r['N']))
    g, best, nx, S = plus(C)
    log('census#%d k=%d: game %d; game with mu_2 fixed 1: %d; with mu_2 fixed 0: %d; boundary form m=0: %s, m=1 (authors): %s; #x %d'
        % (i, S.k, g, O.game(S, bt, wt, {('mu', 2): 1}), O.game(S, bt, wt, {('mu', 2): 0}), best[0], best[1], nx))
tal = collections.Counter()
files = sorted(glob.glob(os.path.join(PKG, 'out/p393/w393_*.json'))) + sorted(glob.glob(os.path.join(PKG, 'out/p392/w392_N20_*.json')))
seen = set()
for f in files:
    d = json.load(open(f))
    for x in (d.get('best') or [])[:6]:
        C = O.chi_from_coords(x['g'])
        if C is None or C.tobytes() in seen: continue
        seen.add(C.tobytes()); g, best, nx, S = plus(C)
        tal[('k=%d' % S.k, 'states')] += 1; tal[('k=%d' % S.k, 'exact form == game')] += min(best.values()) == g
        tal[('k=%d' % S.k, 'mu2=1 form == game')] += best[1] == g
for k in sorted(tal): log(k, tal[k])
