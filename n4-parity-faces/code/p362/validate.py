"""Control: f5lib.phi (primal, no sphere) == famlib.phi_fam on the Gale sphere, families F5 and F*, on Z_k (k = 3..7) and random/stored real paths."""
import sys, os, json, time, itertools, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_); sys.path.insert(0, os.path.join(H_, '..', 'p359')); sys.path.insert(0, os.path.join(H_, '..', 'p357'))
import f5lib, famlib
from famlib import Setting, phi_fam, FAMS
from mutlib import unit
def sphere_val(g, fam):
    N = len(g); famlib.NN[0] = N; S = Setting(N); fac = set()
    for Q in itertools.combinations(range(N), 4):
        if f5lib.crossing(g, Q): fac.add(S.ALL ^ sum(1 << x for x in Q))
    if not fac: return 0.0
    return phi_fam(S, S.analyse(fac), FAMS[fam])
t0 = time.time(); bad = 0; n = 0
for N in (8, 10, 12, 14):
    g = f5lib.zk(N)
    for mode, fam in (('F5', 'W4 + B4 gap>=5'), ('Fstar', 'W4 + B4 end gap>=5')):
        a, b = f5lib.phi(g, mode), sphere_val(g, fam); n += 1; bad += abs(a - b) > 1e-6
        print('Z', N, mode, round(a, 4), round(b, 4), flush=True)
rng = np.random.default_rng(3621)
for f in ['../p360/out/states_N10_real_thmC_s3603.json', '../p360/out/states_N12_real_random_s3614.json']:
    D = json.load(open(f))
    for d in D[:60]:
        g = np.array(d['g'])
        for mode, fam in (('F5', 'W4 + B4 gap>=5'), ('Fstar', 'W4 + B4 end gap>=5')):
            a, b = f5lib.phi(g, mode), sphere_val(g, fam); n += 1; bad += abs(a - b) > 1e-6
for _ in range(80):
    N = int(rng.choice([8, 10, 12])); g = unit(rng.standard_normal((N, 3)))
    a, b = f5lib.phi(g, 'F5'), sphere_val(g, 'W4 + B4 gap>=5'); n += 1; bad += abs(a - b) > 1e-6
print('comparisons', n, 'mismatches', bad, round(time.time() - t0, 1), 's')
