"""P404 verification of game-2 hits: exact signs, reviewed DP, referee's own exact game (two orders), reversal (both eps), U0,
isolated B3, min normalised |det|, a decimal-rounded copy (3, 4 decimals) with the same checks, and a certs json for lp_cert.py.
usage: python p404/verify404.py HIT.json... -> p404/out/verify404.log, p404/out/p404_certs.json"""
import sys, os, json, itertools
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
sys.path.insert(0, os.path.join(ROOT, 'p394')); import common394 as C
W = C.W; I = C.I; WK = C.WK
REF = os.path.join(ROOT, 'referee-batch14', 'referee-batch14-2026-12-11'); sys.path.insert(0, REF); import ownlib as O, endlaws as E
PKG = os.path.join(ROOT, 'p400', 'batch14-review-2026-12-11')
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
F = open('p404/out/verify404.log', 'a')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n'); F.flush()
log('# command: python p404/verify404.py ' + ' '.join(sys.argv[1:]))
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def check(gq, label):
    N = len(gq); k = (N - 2) // 2
    v = WK.exact_signs(gq, C.tix(N))
    if v is None: log('  %s: a zero determinant' % label); return None
    chi = W.FastChi(N, v, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G); gr = int(I.game_dp(A, k, W.BT, W.WT))
    Co = O.chi_from_coords(gq); S = O.State(Co)
    g1 = int(O.game(S, bt, wt)); g2 = int(O.game(S, bt, wt, order='col')); u0 = int(O.U0(S, bt, wt))
    rev = [int(O.game(O.State(O.reverse_chi(Co, e)), bt, wt)) for e in (1, -1)]
    revr = int(I.game_dp(I.abstract(I.build(W.FastChi(N, WK.exact_signs(gq[::-1], C.tix(N)), C.tix(N)))), k, W.BT, W.WT))
    laws = E.laws(S, bt, wt)
    gf = [[float(x) for x in p] for p in gq]; nrm = [np.array(p) / np.linalg.norm(p) for p in gf]
    mind = min(abs(det3(*[nrm[i] for i in t])) for t in itertools.combinations(range(N), 3))
    nc = {}
    for f, a in A.items():
        if a['kind'] == 'B': nc[a['c']] = nc.get(a['c'], 0) + 1
    log('  %s: N %d k %d | game reviewed DP %d | own row %d col %d | reversed own eps+1 %d eps-1 %d, reversed reviewed %d | U0 %d (Lemma 1: %d) | n_c %s'
        % (label, N, k, gr, g1, g2, rev[0], rev[1], revr, u0, laws['U0_lemma1'], dict(sorted(nc.items()))))
    log('     isolated B3: %s  (L_iso) slack %d  min normalised |det| %.3g' % (laws['iso'], laws['Liso'], mind))
    return dict(N=N, k=k, game_reviewed=gr, own=[g1, g2], reversed=rev + [revr], U0=u0, iso=laws['iso'], min_abs_det=mind, nc=nc)
certs = []
for hf in sys.argv[1:]:
    d = json.load(open(hf))
    for hi, h in enumerate(d['hits']):
        gq = [[Fr(x) for x in p] for p in h['g']]
        log('hit %s #%d (search: float %s, exact reviewed %s, own %s)' % (os.path.basename(hf), hi, h['game_float'], h['game_exact_reviewed'], h['own']))
        r = check(gq, 'exact Fraction(float)')
        out = dict(src=os.path.basename(hf), hit=hi, exact=r, g=[[str(x) for x in p] for p in gq])
        for dec in (3, 4):
            gd = [[Fr(str(round(float(x), dec))) for x in p] for p in gq]
            rd = check(gd, '%d-decimal copy' % dec)
            if rd and rd['game_reviewed'] == r['game_reviewed']:
                out['dec%d' % dec] = dict(r=rd, g=[[str(x) for x in p] for p in gd])
        certs.append(out)
# certs file for the referee's lp_cert.py: best (smallest) exact-equivalent representation
cj = []
for c in certs:
    g = c['dec3']['g'] if 'dec3' in c else (c['dec4']['g'] if 'dec4' in c else c['g'])
    cj.append(dict(N=c['exact']['N'], k=c['exact']['k'], g=g, game=c['exact']['game_reviewed'], src=c['src'], hit=c['hit']))
json.dump(dict(certs=cj), open('p404/out/p404_certs.json', 'w')); json.dump(certs, open('p404/out/verify404.json', 'w'))
log('wrote p404/out/p404_certs.json (%d certs) and verify404.json' % len(cj))
