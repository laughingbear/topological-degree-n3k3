
"""P417 PH4(a),(c) (POST-HOC): LP relaxation with EXACT dual certificates.
For an objective c (dict 4-set -> integer) and the system  a_r . eta <= 2 (4-term cell inequalities), -1 <= eta <= 1:
any y >= 0 gives  c . eta <= 2 sum(y) + || c - A^T y ||_1  (weak duality).  y = the HiGHS dual rounded to rationals (denominator <= 64);
the bound is then evaluated in Fractions, so it is exact and does not trust the solver.
usage: python lp417b.py N RECORDFILE... --log LOG     (records 'chi=<hex mask> ...')
       python lp417b.py starts STARTS.json --log LOG [--detail PREFIX]"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
MY = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, MY)
from lp417 import *
def certify(C, obj, sysm, maxden=64):
    pos, ix, rows, A = sysm; l1 = sum(abs(v) for v in obj.values())
    if not pos or A.shape[0] == 0: return float(l1), Fr(l1), []
    val, res, _ = lpmax(C, obj, sysm)
    y = -res.ineqlin.marginals; yq = [Fr(float(v)).limit_denominator(maxden) if v > 1e-9 else Fr(0) for v in y]
    resid = [Fr(0)] * len(pos)
    for S, v in obj.items(): resid[ix[S]] += v
    used = []
    for r, yr in enumerate(yq):
        if yr:
            T, quad = rows[r // 2]; sg = 1 if r % 2 == 0 else -1; used.append((yr, sg, T, quad))
            for S, v in zip(quad, (1, -1, 1, -1)): resid[ix[S]] -= yr * sg * v
    return val, 2 * sum(yq) + sum(abs(x) for x in resid), used
def objs(C):
    H, _ = crossing(C); Fs = forms2(C, H); D = dict(Fs[0])
    for S, v in Fs[-1].items(): D[S] = D.get(S, 0) + v
    return H, {S: v for S, v in D.items() if v}
def run_set(label, N, strings, P, detail=None):
    bS = 2 * (N - 3); bX = Bn(N - 1); st = collections.Counter(); wS = wX = None; hS = collections.Counter(); hX = collections.Counter()
    for name, s in strings:
        C = chi_from_str(N, s); H, D = objs(C); sysm = None
        for key, obj, bd in (('S', D, bS), ('X', H, bX)):
            l1 = sum(abs(v) for v in obj.values())
            if l1 <= bd: st[key + '_trivial'] += 1; ex = Fr(l1); lpv = float(l1); used = []
            else:
                if sysm is None: sysm = lp_system(C)
                lpv, ex, used = certify(C, obj, sysm); st[key + '_lp'] += 1
                st[key + '_cert_equals_lp'] += abs(float(ex) - lpv) < 1e-7
            (hS if key == 'S' else hX)[str(ex - bd)] += 1
            if key == 'S' and (wS is None or ex - bd > wS[0]): wS = (ex - bd, name, lpv)
            if key == 'X' and (wX is None or ex - bd > wX[0]): wX = (ex - bd, name, lpv)
            if ex > bd: P('   EXCESS %s: %s N %d: exact certified bound %s > %d (LP float %.6f), U %d' % (key, name, N, ex, bd, lpv, len(H)))
            if detail and name.startswith(detail):
                P('   %s objective %s: U %d, LP float %.6f, exact certified bound %s (budget %d); certificate rows (y, sign, cell, the 4 members p,q,r,s with p - q + r - s):' % (name, key, len(H), lpv, ex, bd))
                for yr, sg, T, quad in used:
                    P('      y = %s  %s  cell %s : %s' % (yr, '+' if sg > 0 else '-', ''.join(map(str, T)), ' '.join((('c' if S in H else 'n') + ''.join(map(str, S))) for S in quad)))
    key = lambda kv: Fr(kv[0])
    P('%s N %d (%d chirotopes): %s' % (label, N, len(strings), dict(st)))
    P('   (A+Z): max exact certified bound - 2(n-2) = %s at %s ; top of histogram %s' % (wS[0], wS[1], dict(sorted(hS.items(), key=key)[-5:])))
    P('   X    : max exact certified bound - B(n)   = %s at %s ; top of histogram %s' % (wX[0], wX[1], dict(sorted(hX.items(), key=key)[-5:])))
if __name__ == '__main__':
    a = sys.argv[1:]; LOGP = a[a.index('--log') + 1]; detail = a[a.index('--detail') + 1] if '--detail' in a else None
    out = open(LOGP, 'w')
    def P(*x): s = ' '.join(map(str, x)); print(s, flush=True); out.write(s + '\n'); out.flush()
    P('# cmd: ' + ' '.join(sys.argv))
    if a[0] == 'starts':
        S = json.load(open(a[1])); run_set('starts', 10, [(x['name'], x['chi']) for x in S], P, detail)
        G = thmC_G(5)
        for N in range(6, 13):
            C = Chi.from_G(G[:N]); run_set('thmC k=5 prefix', N, [('thmC5[:%d]' % N, ''.join('+' if C.tab[t] > 0 else '-' for t in itertools.combinations(range(N), 3)))], P)
    else:
        N = int(a[0]); seen = set(); strings = []
        for f in a[1:a.index('--log')]:
            for l in open(f):
                h = l.split()[0][4:]
                if h not in seen: seen.add(h); strings.append(('chi=' + h, tab_from_mask(N, int(h, 16))))
        run_set('records ' + ','.join(os.path.basename(f) for f in a[1:a.index('--log')]), N, strings, P)
