"""P404 (b)+(c): anatomy of the six game-1 paths, port-free blocks, the no-go mutation, and the exact peeling decomposition of K6.
usage: python p404/anat404.py OUT.json LOG"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..')
sys.path.insert(0, os.path.join(ROOT, 'p394')); import common394 as C
W = C.W; I = C.I; WK = C.WK
REF = os.path.join(ROOT, 'referee-batch14', 'referee-batch14-2026-12-11'); sys.path.insert(0, REF); import ownlib as O, endlaws as E
PKG = os.path.join(ROOT, 'p400', 'batch14-review-2026-12-11')
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
OUTJ, LOGF = sys.argv[1], sys.argv[2]; F = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); F.write(s + '\n'); F.flush()
log('# command: python p404/anat404.py ' + ' '.join(sys.argv[1:]))

def paths():
    d = json.load(open(os.path.join(ROOT, 'p398', 'out', 'kill398_k6.json'))); yield 'K6', [[Fr(x) for x in p] for p in d['g']]
    d = json.load(open(os.path.join(REF, 'certificates', 'kill_k9_game1_3dec.json'))); yield 'K9c0', [[Fr(x) for x in p] for p in d['certs'][0]['g']]
    d = json.load(open(os.path.join(ROOT, 'p403', 'out', 'p401_certs.json')))
    for c in d['certs']: yield 'P401_' + c['src'].split('_')[2].split('.')[0], [[Fr(x) for x in p] for p in c['g']]

def project_A(g):
    N = len(g); v = WK.exact_signs(g, C.tix(N)); chi = W.FastChi(N, v, C.tix(N)); G = I.build(chi); G['chi'] = chi; A = I.abstract(G)
    return G, A, int(I.game_dp(A, G['k'], W.BT, W.WT))

res = {}
for name, g in paths():
    N = len(g); k = (N - 2) // 2
    Co = O.chi_from_coords(g); S = O.State(Co); gown = int(O.game(S, bt, wt)); u0 = int(O.U0(S, bt, wt)); laws = E.laws(S, bt, wt)
    G, A, grev = project_A(g)
    # block census: type c, ports on cycle, shared ports
    rows = []; nc = collections.Counter(); portfree = []
    for f in sorted(A, key=str):
        a = A[f]
        if a['kind'] != 'B': continue
        c = a['c']; oncyc = sorted(a['ports']); shared = sorted(p for p, Q in a['ports'].items() if Q is not None)
        nc[c] += 1; rows.append((a['st'], c, oncyc, shared))
        if not oncyc and c in (2, 4): portfree.append((a['st'], c))
    # port-free blocks of any type, and isolated B3
    pf_all = [(a['st'], a['c']) for f, a in A.items() if a['kind'] == 'B' and not a['ports']]
    log('== %s: N %d k %d  game reviewed %d own %d  U0 %d  Lemma-1 U0 %d  n_c %s' % (name, N, k, grev, gown, u0, laws['U0_lemma1'], dict(sorted(nc.items()))))
    log('   isolated B3 (no shared port): %s   (L_iso) slack %d' % (laws['iso'], laws['Liso']))
    log('   blocks with NO port on the cycle, by (st, c): %s' % pf_all)
    log('   mutable (port-free B2/B4): %d' % len(portfree))
    # mutation on the project's abstract data: port-free B2/B4 -> B3, one at a time, then pairs
    mut = []
    key_of = {A[f]['st']: f for f in A if A[f]['kind'] == 'B'}
    for m in range(1, min(3, len(portfree)) + 1):
        for combo in itertools.combinations(portfree, m):
            A2 = {f: dict(a) for f, a in A.items()}
            for st, c in combo: A2[key_of[st]]['c'] = 3
            gm = int(I.game_dp(A2, k, W.BT, W.WT)); mut.append((list(combo), gm))
    for combo, gm in mut: log('   mutate %s -> game %d' % (combo, gm))
    res[name] = dict(N=N, k=k, game=grev, own=gown, U0=u0, nc=dict(nc), iso=laws['iso'], Liso=laws['Liso'], portfree_all=pf_all, mutations=mut,
                     blocks=[(st, c, oc, sh) for st, c, oc, sh in rows])
    if name == 'K6':
        for st, c, oc, sh in rows: log('   B%s c=%d ports on cycle %s shared %s' % (st, c, oc, sh))
        for f in sorted(A, key=str):
            a = A[f]
            if a['kind'] == 'W': log('   W(%s) tile %s sing %s ports %s' % (a['s'], sorted(a['tile']), sorted(a['sing']), {p: (Q is not None) for p, Q in a['ports'].items()}))
        runs, es = E.runs_and_e(S, bt, wt); log('   runs %s  e_R %s' % (runs, es))
        # exact peeling decomposition at the g0 end (referee's exact form), both ends via reversal
        def row1_faces(k): return [('W', 1)] + [('B', (1, t)) for t in range(3, k + 1)]
        def decomp(gq, label):
            Cq = O.chi_from_coords(gq); Sq = O.State(Cq); kq = Sq.k
            Cp = O.chi_from_coords(gq[2:]); Sp = O.State(Cp)
            gP = int(O.game(Sq, bt, wt)); gPp = int(O.game(Sp, bt, wt)); u0p = int(O.U0(Sp, bt, wt))
            xs = [t for t in range(3, kq + 1) if ('P', O.Xset(1, t)) in Sq.vix]
            def R1(xd, m):
                fixed = {('mu', 2): m}
                for t in range(3, kq + 1):
                    v = ('P', O.Xset(1, t))
                    if v in Sq.vix: fixed[v] = xd.get(t, 0)
                return int(O.game(Sq, bt, wt, fixed, faces=row1_faces(kq)))
            def Gam(xd, m):
                force = set()
                for t, b in xd.items():
                    if b: force.add((('W', 1) if t == 3 else ('B', (1, t - 1)), 'Xup'))
                return int(O.game(Sp, bt, wt, None, force=force, slfix={1: m}))
            tab = []
            for m in (0, 1):
                for bits in itertools.product((0, 1), repeat=len(xs)):
                    xd = dict(zip(xs, bits)); r1 = R1(xd, m); ga = Gam(xd, m); tab.append((m, bits, r1, ga, r1 + ga))
            best = min(t[4] for t in tab)
            log('   [%s] game(P) %d  game(P\') %d  U0(P\') %d  shared X(1,t): %s  min over (mu2,x) of R1+Gamma = %d' % (label, gP, gPp, u0p, xs, best))
            for m, bits, r1, ga, tot in tab: log('      mu2=%d x=%s  R1 %+d  Gamma %+d  total %+d%s' % (m, bits, r1, ga, tot, '  <-- optimal' if tot == best else ''))
            return dict(gameP=gP, gamePp=gPp, U0p=u0p, xs=xs, table=[(m, list(b), r1, ga, tot) for m, b, r1, ga, tot in tab])
        res[name]['peel_g0_end'] = decomp(g, 'g0 end')
        res[name]['peel_far_end_via_reversal'] = decomp(g[::-1], 'far end (reversed path, eps=+1)')
json.dump(res, open(OUTJ, 'w'), default=str)
log('wrote', OUTJ)
