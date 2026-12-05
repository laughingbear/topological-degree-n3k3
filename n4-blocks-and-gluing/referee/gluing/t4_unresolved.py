# t4_unresolved.py -- how the merge step should treat UNRESOLVED phi: evaluate every stored unresolved phi against the cubes of the cases (no SAT).
# Usage: python3 t4_unresolved.py part_file.json ...   (all files of ONE level)
import sys, json
cases = []; unres = []; lv = set()
for fn in sys.argv[1:]:
    d = json.load(open(fn)); lv.add(d['LEVEL'])
    cases += [{tuple(f): s for f, s in c['cube']} for c in d['cases']]; unres += [{tuple(f): s for f, s in p} for p in d.get('unresolved', [])]
assert len(lv) == 1, 'files of different levels'
open_ = [p for p in unres if not any(all(p[f] == s for f, s in c.items()) for c in cases)]
print(json.dumps({'level': lv.pop(), 'cases': len(cases), 'unresolved': len(unres), 'unresolved_inside_some_cube': len(unres) - len(open_), 'unresolved_still_open': len(open_)}))
