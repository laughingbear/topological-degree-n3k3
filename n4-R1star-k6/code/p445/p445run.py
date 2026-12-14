"""p445run.py (P445): recheck older real-height verdicts with the corrected checker p445real.real_check2.
T0: batch-25 witnesses (must be FOUND) and P439 (V1) N = 10 stored path (P439 said not real, exact Gordan).
R1: P439 (SUB) sub-tables, 200 realisations (P439 used float heights_lp only).
R3: S-rule chirotopes left undecided by the batch-25 referee: 30 new realisations each."""
import sys, os, json, time, itertools, pickle
BASE = '/home/claude/p445/x'
for d in ('p439', 'p439_inputs/referee-batch17-code', 'p439_inputs/referee-batch23-code'): sys.path.insert(0, os.path.join(BASE, d))
import numpy as np
from fractions import Fraction as Fr
from p439lib import *
from p445real import real_check2, verify
from realise17 import realisable
from core17 import parse_g
OUT = os.path.join(BASE, 'out445'); os.makedirs(OUT, exist_ok=True)
LOG = open(os.path.join(OUT, 'p445.log'), 'a')
def P(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
RZ = '/tmp/rbz'

def realiser(chi, N):
    T = list(itertools.combinations(range(N), 3)); A_, B_, C_ = (np.array(x) for x in zip(*T)); tg = np.array([chi[t] for t in T], float)
    def realise(rng, iters=4000):
        X = rng.normal(size=(N, 3))
        for it in range(iters):
            X /= np.linalg.norm(X, axis=1, keepdims=True)
            Xa, Xb, Xc = X[A_], X[B_], X[C_]; det = np.einsum('ij,ij->i', Xa, np.cross(Xb, Xc))
            vv = tg * det < 0.02
            if not vv.any(): break
            g = np.zeros_like(X); w = tg[vv][:, None]
            np.add.at(g, A_[vv], w * np.cross(Xb[vv], Xc[vv])); np.add.at(g, B_[vv], w * np.cross(Xc[vv], Xa[vv])); np.add.at(g, C_[vv], w * np.cross(Xa[vv], Xb[vv]))
            X = X + 0.05 * g
        G = [tuple(Fr(int(round(x * 10 ** 4))) for x in r) for r in X]
        try: return G if chi_from_G(G) == chi else None
        except AssertionError: return None
    return realise

def AZ(chi, N):
    full = X_form(chi, range(N)); A = sub_form(full, X_form(chi, range(2, N))); Z = sub_form(full, X_form(chi, range(0, N - 2)))
    return full, A, Z

def S_check(chi, N, G):
    n = N - 1; full, A, Z = AZ(chi, N); J = Inst(N, chi); J.ge(add_form(A, Z), 2 * (n - 2) + 1)
    r = real_check2(G, J, sorted(set(A) | set(Z)), cap=2000)
    if r['found']: r['AZ'] = evalf(add_form(A, Z), r['found'][0])
    return r

mode = sys.argv[1]
t0 = time.time()
if mode == 'T0':
    W = json.load(open(RZ + '/out/S_rule_real_counterexamples.json'))
    for w in W:
        N = w['N']; chi = chi_from_mask(N, int(w['mask'], 16)); G = [tuple(Fr(int(x)) for x in g) for g in w['G']]
        assert chi_from_G(G) == chi
        r = S_check(chi, N, G)
        P('T0 witness', w['mask'][:14], 'N', N, '-> found' if r['found'] else '-> NOT found', 'A+Z', r.get('AZ'), 'patterns', r['n'], 'no', r['no'], 'unknown', r['unknown'])
    # (V1) N = 10 on the stored path
    d = json.load(open(BASE + '/p439_inputs/p412/out/del412_climbfromD2_p408_s4142.json'))[-1]; G = parse_g(d['g']); N = len(G)
    N_, chi, Ds, cn = pickle.load(open(BASE + '/p439/v1_V1_N10.pkl', 'rb'))
    assert chi_from_G(G) == chi
    used = sorted(set().union(*[set(D) for D in Ds])); I = Inst(N, chi)
    for D in Ds: I.ge(D, cn + 1)
    r = real_check2(G, I, used, cap=5000)
    P('T0 (V1) N=10 stored path: patterns', r['n'], 'complete', r['complete'], 'found', bool(r['found']), 'Gordan no', r['no'], 'unknown', r['unknown'])
elif mode == 'SUB':
    sub = json.load(open(BASE + '/p439_inputs/p428/out/k4_sub_failures.json'))
    N = 8; chi = chi_from_mask(N, int(sub[0][0], 16)); n = 7
    cmap = {(S[1], S[3]): S for S in X_form(chi, range(N))}
    rz = realiser(chi, N); rng = np.random.default_rng(445); Gs = []; tr = 0
    while len(Gs) < 200 and tr < 5000:
        tr += 1; G = rz(rng)
        if G: Gs.append(G)
    P('SUB: chirotope', sub[0][0], 'realisations', len(Gs), 'tries', tr)
    res = []
    for e in sub:
        f = {cmap[tuple(p)]: 1 for p in e[3]}
        v, _ = Inst(N, chi).maximise(f)
        rec = dict(Tprime=e[3], phi_OM=v, budget=B(n))
        if v > B(n):
            found = 0; no = 0; unk = 0; ex = None
            for G in Gs:
                J = Inst(N, chi); J.ge(f, B(n) + 1)
                r = real_check2(G, J, sorted(f), cap=2000)
                if r['found']:
                    found += 1
                    if ex is None: ex = dict(G=[[str(x) for x in g] for g in G], h=[str(x) for x in r['found'][1]], value=evalf(f, r['found'][0]))
                no += r['no']; unk += r['unknown']
            rec.update(real_found_on=found, of=len(Gs), gordan_no=no, unknown=unk, example=ex)
        res.append(rec); P('SUB', e[3], 'Phi_OM', v, 'budget', B(n), '| real above budget on', rec.get('real_found_on'), 'of', rec.get('of'))
    json.dump(res, open(OUT + '/sub445.json', 'w'), indent=1)
elif mode == 'S39':
    recs = [json.loads(l) for l in open(RZ + '/out/stageR_own.jsonl')]
    allm = [l.split() for l in open(RZ + '/out/S_hit_list.txt') if l.strip()]
    found = set()
    for r in recs:
        for q in r.get('per', []):
            if q.get('real'): found.add(r['mask'])
    und = [(int(x[0]), x[1]) for x in allm if x[1] not in found]
    P('S39: hit list', len(allm), 'with a real witness in stageR_own.jsonl', len(found), 'undecided', len(und))
    out = []
    for N, mk in und:
        chi = chi_from_mask(N, int(mk, 16)); rz = realiser(chi, N); rng = np.random.default_rng(int(mk[-6:], 16)); Gs = []; tr = 0
        while len(Gs) < 30 and tr < 3000:
            tr += 1; G = rz(rng)
            if G: Gs.append(G)
        fnd = None; no = 0; unk = 0
        for G in Gs:
            r = S_check(chi, N, G); no += r['no']; unk += r['unknown']
            if r['found']: fnd = dict(G=[[str(x) for x in g] for g in G], h=[str(x) for x in r['found'][1]], AZ=r['AZ']); break
        out.append(dict(N=N, mask=mk, realisations=len(Gs), found=fnd, gordan_no=no, unknown=unk))
        P('S39', N, mk[:16], 'realisations', len(Gs), '->', 'REAL A+Z=%s' % fnd['AZ'] if fnd else 'none', '| Gordan no', no, 'unknown', unk)
    json.dump(out, open(OUT + '/s39_445.json', 'w'), indent=1)
    P('S39 summary: real now', sum(1 for o in out if o['found']), 'of', len(out))
P('# done', mode, round(time.time() - t0), 's')
