"""Solve the F* LP on Z_k and save the facets and a rounded primal eta (fractions) for the exact checker.  Usage: zprimal.py N fam"""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p359'))
import famlib
from famlib import Setting, phi_fam, FAMS
N = int(sys.argv[1]); famname = sys.argv[2] if len(sys.argv) > 2 else 'W4 + B4 end gap>=5'; famlib.NN[0] = N
S = Setting(N); order = []
for m in range(N // 2): order += [2 * m + 1, 2 * m]
A = S.analyse(S.cyclic(order))
val, Q, meta, du, res = phi_fam(S, A, FAMS[famname], want_dual=True)
eta = [str(Fr(x).limit_denominator(12)) for x in res.x]
json.dump(dict(N=N, family=famname, lp=val, facets=A['facets'], eta=eta), open(f'out/Zprimal_N{N}.json', 'w'))
print(N, famname, 'LP', round(val, 6), 'denominators', sorted({Fr(e).denominator for e in eta}))
