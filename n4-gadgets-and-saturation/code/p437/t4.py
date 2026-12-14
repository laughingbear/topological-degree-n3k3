
"""t4.py -- P437 PH3 (post-hoc): P428's four (D-end) counterexamples, N = 12.  usage: python3 t4.py
gamma_L = labels 2..n (two left labels removed), gamma_R = labels 0..n-2.  (D-end): Phi(gamma) - Phi(gamma_e) <= n - 2 at some end."""
import sys, os, re, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R, t3
HERE = os.path.dirname(os.path.abspath(__file__))
masks = sorted(set(re.findall(r'"mask": "(0x[0-9a-f]+)"', open(HERE + '/data/p431a.log').read())))
N = 12; n = 11; okLP = okOM = 0
for h in masks:
    ch = R.mask_to_chi(N, int(h, 16)); assert R.gp_ok(N, ch)
    subs = {'full': list(range(N)), 'L': list(range(2, N)), 'R': list(range(N - 2))}
    lp = {}; om = {}; U = {}
    for k, L in subs.items():
        c = R.restrict_chi(ch, L); C = R.Chiro(len(L), c); r = R.lp(C); assert r['exact']
        lp[k] = r['val']; om[k], U[k] = t3.phi_om(len(L), c)
    dl = {e: lp['full'] - lp[e] for e in 'LR'}; do = {e: om['full'] - om[e] for e in 'LR'}
    a = min(dl.values()) <= n - 2; b = min(do.values()) <= n - 2; okLP += a; okOM += b
    print(json.dumps({'mask': h[:16], 'U': U, 'Phi_LP': {k: str(v) for k, v in lp.items()}, 'Phi_OM': om,
                      'LP drop L,R': [str(dl['L']), str(dl['R'])], 'OM drop L,R': [do['L'], do['R']], 'budget': n - 2,
                      'D-end LP': a, 'D-end OM': b}), flush=True)
print('PH3 instances', len(masks), '| (D-end) holds at LP level on', okLP, '| at OM level on', okOM)
