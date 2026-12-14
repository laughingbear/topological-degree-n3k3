"""anat69.py (P442): lifting-level anatomy of chirotopes given as masks (default: the 69 LP-level C_max violators at N = 9).
For each: exact Phi, l_L, l_R of g, of g_R (labels 0..N-3) and of g_L (labels 2..N-1); kappa; the step bound; (CL) value.
usage: python3 anat69.py MASKS_JSON N OUT.jsonl      (MASKS_JSON: list of {'m': hex} or of hex strings)"""
import sys, json
from collections import Counter
from p442lib import *
ms = json.load(open(sys.argv[1])); N = int(sys.argv[2]); out = sys.argv[3]; n = N - 1; C = Counter()
for v in ms:
    mk = v['m'] if isinstance(v, dict) else v
    chi = chi_from_mask(N, int(mk, 16)); assert gp_ok_all(chi, N)
    q = quantities(N, chi); qR = quantities(N - 2, minor(chi, range(N - 2))); qL = quantities(N - 2, minor(chi, range(2, N)))
    k = q['kappa']; xL = q['lL'] - (n - 2); xR = q['lR'] - (n - 2)
    rec = dict(mask=mk, U=q['U'], aL=q['aL'], aR=q['aR'], phi=q['phi'], lL=q['lL'], lR=q['lR'], c=q['c'], corner=q['corner'], xL=xL, xR=xR,
               R=dict(U=qR['U'], phi=qR['phi'], lL=qR['lL'], lR=qR['lR']), L=dict(U=qL['U'], phi=qL['phi'], lL=qL['lL'], lR=qL['lR']),
               stepR=qR['phi'] + q['lR'], stepL=qL['phi'] + q['lL'], CL_L=qR['phi'] + qR['lL'] + q['lR'] + k, tau=tau(n), B=B(n),
               margin=max(q['phi'] - B(n), q['phi'] + max(q['lL'], q['lR']) - tau(n)))
    jlog(out, rec)
    key = (rec['U'], rec['aL'], rec['aR'], rec['phi'], rec['lL'], rec['lR'], rec['c'], 'gR:', qR['U'], qR['phi'], qR['lL'], qR['lR'], 'gL:', qL['U'], qL['phi'], qL['lL'], qL['lR'],
           'stepR', rec['stepR'], 'stepL', rec['stepL'], 'CL', rec['CL_L'], 'margin', rec['margin'])
    C[key] += 1
print('N', N, 'B', B(n), 'tau', tau(n), 'tau(n-2)', tau(n - 2), 'B(n-2)', B(n - 2))
print('columns: U aL aR Phi lL lR c | gR: U Phi lL lR | gL: U Phi lL lR | step bounds | CL value | C_max margin  -> count')
for k, c in sorted(C.items(), key=lambda z: -z[1]): print(k, '->', c)
