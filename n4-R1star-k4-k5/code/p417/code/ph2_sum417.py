
"""P417 PH2(b) (POST-HOC): the S-rule A + Z <= 2(n-2), mode S of bb417 (same driver as ph1_end417.py with the mode and budget changed).
Original docstring: the end rule R-end.  ME = max over edge-rule eta of min(D2_0, D2_{n-1}), exact by bb417 mode E.
usage: python ph1_end417.py STARTS.json LOG nrandom seed"""
import sys, os, json, random, itertools, collections
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY); sys.path.insert(0, os.path.join(MY, '..', 'ref17'))
import bblib417
from core17 import Chi, thmC_G, random_G
STARTS, LOGP, NR, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
out = open(LOGP, 'w')
def P(*a): s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
P('# cmd: ' + ' '.join(sys.argv))
def cs_of_G(G):
    C = Chi.from_G(G); return ''.join('+' if C.tab[t] > 0 else '-' for t in itertools.combinations(range(len(G)), 3))
def prefix(s10, N):
    return ''.join(c for c, t in zip(s10, itertools.combinations(range(10), 3)) if max(t) < N)
def ME(N, s):
    """exact ME: largest t with YES in mode E (and M2 for comparison when asked)"""
    n = N - 1; t = 2 * (n - 2) + 1
    a, eta, nodes = bblib417.bb(N, s, 'S', t)
    assert a != 'CAP'
    if a == 'YES':
        while bblib417.bb(N, s, 'S', t + 1)[0] == 'YES': t += 1
        return t, eta
    while t > -40:
        t -= 1
        if bblib417.bb(N, s, 'S', t)[0] == 'YES': return t, None
    return t, None
sets = collections.OrderedDict()
for k in (3, 4):
    G = thmC_G(k)
    for N in range(8, len(G) + 1): sets.setdefault(('thmC', N), []).append(('thmC k%d prefix N%d' % (k, N), cs_of_G(G[:N])))
S = json.load(open(STARTS))
for x in S:
    for N in (8, 9, 10): sets.setdefault(('starts', N), []).append(('%s[:%d]' % (x['name'], N), prefix(x['chi'], N)))
rng = random.Random(SEED)
for N in (8, 9, 10):
    for q in range(NR): sets.setdefault(('random', N), []).append(('rand N%d #%d' % (N, q), cs_of_G(random_G(N, rng))))
nfail = 0
for (fam, N), items in sets.items():
    h = collections.Counter()
    for name, s in items:
        v, eta = ME(N, s); h[v - 2 * (N - 3)] += 1
        if v > 2 * (N - 3):
            nfail += 1; P('S-rule FAILURE: %s N %d: max (A+Z) = %d > 2(n-2) = %d; chi = %s' % (name, N, v, 2 * (N - 3), s))
    P('%s N %d (%d chirotopes): histogram of max(A+Z) - 2(n-2): %s' % (fam, N, len(items), dict(sorted(h.items()))))
P('# S-rule failures in all: %d' % nfail)
