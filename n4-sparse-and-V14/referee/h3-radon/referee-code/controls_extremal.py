# Controls on the configurations AT the bound f_b(h) found by annealing / growing (out/extremal.json); same test as controls.py
import sys, json, collections
sys.argv = ['controls.py', '/home/claude/pkg/review-h3-radon-2026-11-30/code', '0']
import controls
from myref import lift
st = collections.Counter(); lines = []
for e in json.load(open('out/extremal.json')):
    if e['absdeg'] != e['f']: continue
    L = lift([tuple(p) for p in e['P']]) if 'P' in e else [tuple(v) for v in e['L']]
    controls.control(f'at the bound ({e.get("src", "annealed")})', L, tuple(e['U']), st, lines)
print()
for k, v in sorted(st.items()): print(v, k)
