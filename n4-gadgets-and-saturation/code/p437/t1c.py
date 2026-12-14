
"""t1c.py -- P437 T1c (registered): all vertex pairs on the (V-del) failures (the 69 C_max N=9 masks). usage: python3 t1c.py out.jsonl"""
import sys, json, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.loads(open(HERE + '/data/freecmax22_N9.log').read().strip().splitlines()[0])
from collections import Counter
tot = Counter(); fails = 0
with open(sys.argv[1], 'w') as f:
    for e in d['free_list']:
        N = 9; n = 8; mask = int(e['m'], 16); ch = R.mask_to_chi(N, mask); C = R.Chiro(N, ch); r = R.lp(C); assert r['exact']; phi = r['val']
        bud = R.Bn(n) - R.Bn(n - 2); rows = []
        for m1, m2 in itertools.combinations(range(N), 2):
            cm = R.restrict_chi(ch, [x for x in range(N) if x not in (m1, m2)]); r2 = R.lp(R.Chiro(N - 2, cm)); assert r2['exact']
            rows.append((m1, m2, str(phi - r2['val'])))
        from fractions import Fraction as Fr
        ok = [(a, b) for a, b, dd in rows if Fr(dd) <= bud]
        kind = 'none' if not ok else ('end pairs (01 or 78) among them' if ((0, 1) in ok or (7, 8) in ok) else 'only other pairs')
        tot[kind] += 1; fails += (not ok)
        f.write(json.dumps({'mask': hex(mask), 'Phi': str(phi), 'budget2': bud, 'ok_pairs': ok, 'min_drop': str(min(Fr(dd) for _, _, dd in rows))}) + '\n')
print('T1c instances', sum(tot.values()), 'pair budget', bud, 'failures (no pair within budget)', fails, dict(tot))
