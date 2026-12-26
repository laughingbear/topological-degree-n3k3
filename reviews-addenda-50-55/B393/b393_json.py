# B393: my build from the texts compared with the authors' stored configurations (data files only, no program of theirs).
from fractions import Fraction as F
import json, glob, os, re
from b393_rules import BUILD
fr = lambda p: F(int(p[0]), int(p[1]))
base = '/home/claude/blitz-D-2026-12-26/step5/cp-bottom-build/'
eq = 0; ne = []
for f in sorted(glob.glob(base + '*.json')):
    nm = os.path.basename(f); m = re.match(r'(bottom|three|four)_(\d+)\.json', nm)
    if not m: continue
    d = json.load(open(f)); cs, mem = BUILD[m.group(1)](int(m.group(2)))
    mine_names = [c[0][0] + str(c[0][1]) for c in cs]
    ok = mine_names == d['names']
    ok = ok and [(c[1], c[2]) for c in cs] == [(fr(z[0]), fr(z[1])) for z in d['z']]
    ok = ok and [c[3] for c in cs] == [fr(x) for x in d['s']] and [c[4] for c in cs] == [fr(x) for x in d['d']]
    idx = {c[0]: i for i, c in enumerate(cs)}
    ok = ok and [[idx[t] for t in tri] for tri, th in mem] == d['members'] and [th for tri, th in mem] == [fr(x) for x in d['times']]
    if ok: eq += 1
    else: ne.append(nm)
print('stored configurations equal to my build (corners, order, s, d, members, their order, times):', eq, 'of', eq + len(ne), 'different:', ne)
