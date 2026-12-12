"""Readable dump of F* certificates for hand study.  Facets: H-facets as pairs (i,j) with iota sign; non-H facets as n{complement labels}.
Each relation: face type (W a = window {a-1..a+4}; E a,b = end block), weight, and the 4 facets in cyclic order with alternating signs.
Usage: readable.py N out.txt certfile [max_count] [prefer_nonH]"""
import sys, os, json, collections
from fractions import Fraction as Fr
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p356'))
from fliplib import Setting
N = int(sys.argv[1]); S = Setting(N); k2 = S.k ** 2
C = json.load(open(sys.argv[3])); mx = int(sys.argv[4]) if len(sys.argv) > 4 else len(C); pref = len(sys.argv) > 5
def nm(F):
    if F in S.H: return '(%d,%d)' % S.H[F]
    return 'n' + ''.join(str(v) for v in range(N) if not F >> v & 1)
def usesn(c): return any(c['facets'][t] not in S.H for r in c['relations'] for t in r['q'])
if pref: C = sorted(C, key=lambda c: (not usesn(c), c['U']))
C = sorted(C[:mx], key=lambda c: (c['U'], c['cost']))
lines = [f'# F* certificates, N = {N} (V = {N+1}), k^2 = {k2}. Facet names: (i,j) = crossing pair / H-facet; nXXXX = non-H facet with complement XXXX.',
         '# Each relation q = (F1,F2,F3,F4) in cyclic order around the face; it asserts |eta1 - eta2 + eta3 - eta4| <= 2; "s=-1" means the signs are flipped.',
         '# cost = 2*sum(mu) + sum|residual|; residual = iota on H-facets minus the relations.', '']
for i, c in enumerate(C):
    A = S.analyse(set(c['facets'])); io = A['iota']
    cross = ' '.join(('+' if io[F] > 0 else '-') + nm(F) for F in sorted(io, key=lambda F: S.H[F]))
    lines.append(f"## {i+1}. U = {c['U']}, cost = {c['cost']}  (src {c.get('src','')})")
    lines.append('   crossing pairs with iota: ' + cross)
    res = collections.defaultdict(Fr)
    for F in io: res[F] = Fr(io[F])
    for r in c['relations']:
        a, b = r['a'], r['b']; typ = f'W{a}' if b == a + 3 else f'E({a},{b})'; mu = Fr(r['mu'])
        terms = []
        for p, t in enumerate(r['q']):
            F = c['facets'][t]; sg = r['s'] * (-1) ** p; terms.append(('+' if sg > 0 else '-') + nm(F)); res[F] -= mu * sg
        lines.append(f"   rel {typ:8s} mu={str(mu):4s}  " + ' '.join(terms))
    rr = ' '.join(f'{str(v)}*{nm(F)}' for F, v in res.items() if v != 0)
    lines.append('   residual: ' + (rr if rr else '0')); lines.append('')
open(sys.argv[2], 'w').write('\n'.join(lines))
print(sys.argv[2], len(C), 'certificates')
