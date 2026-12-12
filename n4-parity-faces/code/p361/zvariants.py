import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p359'))
import famlib
from famlib import Setting, phi_fam
for N in (12, 14, 16, 18, 20):
    famlib.NN[0] = N; S = Setting(N); k = S.k; o = []
    for m in range(N // 2): o += [2 * m + 1, 2 * m]
    A = S.analyse(S.cyclic(o))
    fams = {'F* (W4+E4 gap>=5)': lambda g, r, a, b: r == 4 and (g == 3 or ((a == 1 or b == N - 2) and g >= 5)),
            'W46 + E46 all gaps': lambda g, r, a, b: g == 3 or a == 1 or b == N - 2,
            'W46 + E46 + gap-4 blocks': lambda g, r, a, b: g <= 4 or a == 1 or b == N - 2,
            'W4 + B4 gap>=5 (F5)': lambda g, r, a, b: r == 4 and (g == 3 or g >= 5),
            'W4 + B4 gap 5,6 only': lambda g, r, a, b: r == 4 and (g == 3 or g in (5, 6))}
    print(N, 'k^2', k * k, {nm: round(phi_fam(S, A, f), 3) for nm, f in fams.items()}, flush=True)
