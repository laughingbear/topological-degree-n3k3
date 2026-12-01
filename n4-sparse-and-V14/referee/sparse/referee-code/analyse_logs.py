# Referee's check of the bundle's logs against the table and the "Readings" of CLAIMS.md section 5.  usage: analyse_logs.py LOGDIR
import re, sys, glob, os
L = sys.argv[1]; data = {}; last = {}
for f in glob.glob(os.path.join(L, 'p_*_*.txt')):
    V, h = map(int, re.findall(r'p_(\d+)_(\d+)', f)[0]); data[(V, h)] = {}
    for l in open(f):
        m = re.match(r'\s+V=\d+ h=\d+ U=\(([\d, ]+)\): max sum = h\*b - (\w+)', l)
        if m: data[(V, h)][tuple(int(x) for x in m.group(1).replace(' ', '').split(',') if x)] = None if m.group(2) == 'None' else int(m.group(2))
        elif l.startswith('V='): last[(V, h)] = re.sub(r'; \d+ s\s*$', '', l.strip())
summ = [re.sub(r'\s+$', '', l) for l in open(os.path.join(L, 'SURVEY-summary.txt'))] if os.path.exists(os.path.join(L, 'SURVEY-summary.txt')) else []
print('summary lines:', len(summ), '| p-logs:', len(data), '| summary lines that are a prefix of the matching log last line:',
      sum(any(v.startswith(s) for v in last.values()) for s in summ))
table = {7: [2,3,3,3], 8: [2,4,4,5,5], 9: [3,5,6,7,7,7], 10: [3,6,7,9,9,9], 11: [4,7,9,11,11,12], 12: [4,8,10,13,13,15], 13: [5,9,12,15,16,17],
         14: [5,10,13,17,18,20], 15: [6,11,15,19,21], 16: [6,12,16,21,23]}
def adj(U, V): return any((u + 1) % V in U for u in U)
bad = 0
for V, row in table.items():
    b = (V - 3) // 2
    for h, val in enumerate(row, 1):
        d = data.get((V, h))
        if d is None: print('  no log for', V, h); bad += 1; continue
        mx = max(h * b - D for D in d.values() if D is not None)
        if mx != val: print('  TABLE MISMATCH', V, h, 'table', val, 'log', mx); bad += 1
print('table entries not supported by the logs:', bad)
none = [(V, h, U) for (V, h), d in sorted(data.items()) for U, D in d.items() if D is None]
print('unresolved types (deficit > dmax, value only bounded above by h*b - dmax - 1):', len(none))
for V, h, U in none:
    b = (V - 3) // 2; dmax = h * (h - 1) // 2 + 2; print(f'   V={V} h={h} U={U}: log proves only max sum <= {h*b - dmax - 1}')
tot = tight = viol = 0; low = []
for (V, h), d in sorted(data.items()):
    b = (V - 3) // 2
    for U, D in d.items():
        if adj(U, V): continue
        tot += 1
        if D is None: low.append((V, h, U, None)); continue
        val = h * b - D; bd = h * (V - 2 - h) // 2; viol += val > bd; tight += val == bd
        if val < bd: low.append((V, h, U, val, bd))
print(f'sparse types: {tot}, above bound: {viol}, equal: {tight}, lower: {len(low)}'); print('   lower:', low)
print('odd V: types above f_b(h), with/without an adjacent pair')
for (V, h), d in sorted(data.items()):
    if V % 2 == 0: continue
    b = (V - 3) // 2; f = h * b - h * (h - 1) // 2
    ex = [(U, h * b - D - f) for U, D in d.items() if D is not None and h * b - D > f]
    mx = max(h * b - D for D in d.values() if D is not None)
    print(f'   V={V} h={h}{" (h>V/2)" if 2*h > V else ""}: max-f = {mx - f}; types above f: {len(ex)} of {len(d)}; of these sparse: {sum(not adj(U, V) for U, _ in ex)}; max excess {max([e for _, e in ex], default=0)}'
          + (f'; types: {[U for U, _ in ex]}' if 0 < len(ex) <= 3 else ''))
print('side results:')
for V in range(7, 17):
    b = (V - 3) // 2; a = data.get((V, 2), {}).get((0, 1), 'nolog'); c = data.get((V, 3), {}).get((0, 1, 2), 'nolog')
    sa = 'unresolved' if a is None else a if a == 'nolog' else 2 * b - a; sc = 'unresolved (<= %d)' % (3 * b - 6) if c is None else c if c == 'nolog' else 3 * b - c
    print(f'   V={V}: adjacent pair: {sa} (claimed 2b-2 = {2*b-2} at odd V); three consecutive: {sc} (claimed {2*b-1 if V % 2 else 2*b})')
