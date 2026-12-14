
"""sum1.py -- summary of t1 outputs.  usage: python3 sum1.py out1.jsonl [out2.jsonl ...]"""
import sys, json
from fractions import Fraction as Fr
from collections import Counter
for fn in sys.argv[1:]:
    recs = [json.loads(l) for l in open(fn)]
    print('==', fn, 'instances', len(recs))
    und = 0; vdel_fail = []; vloc_fail = []; endok = Counter(); who = Counter(); marg = Counter(); lmarg = Counter(); tags = Counter()
    for r in recs:
        N = r['N']; n = N - 1; b = r['budget']; tags[r['tag']] += 1
        if r['Phi'] == 'None' or any(x['drop'] is None for x in r['rows']): und += 1; continue
        drops = {x['m']: Fr(x['drop']) for x in r['rows']}
        ok = sorted(m for m, d in drops.items() if d <= b)
        mm = min(drops.values()) - b; marg[(r['tag'], str(mm))] += 1
        if not ok: vdel_fail.append(r['mask'])
        kind = 'none' if not ok else ('ends only' if set(ok) <= {0, n} else ('middle only' if not (set(ok) & {0, n}) else 'ends and middle'))
        who[(r['tag'], kind)] += 1
        endok[(r['tag'], bool(set(ok) & {0, n}))] += 1
        if 'delta' in r['rows'][0]:
            if any(x['delta'] is None for x in r['rows']): und += 1; continue
            dl = {x['m']: Fr(x['delta']) for x in r['rows']}
            assert all(dl[m] >= drops[m] for m in dl), ('delta < drop', r['mask'])
            lm = min(dl.values()) - b; lmarg[(r['tag'], str(lm))] += 1
            if lm > 0: vloc_fail.append(r['mask'])
    print(' tags', dict(tags)); print(' undecided', und)
    print(' (V-del) failures', len(vdel_fail), vdel_fail[:5])
    print(' which vertices reach the budget', {str(k): v for k, v in sorted(who.items())})
    print(' some END vertex reaches budget', {str(k): v for k, v in sorted(endok.items())})
    print(' min_m drop - budget', {str(k): v for k, v in sorted(marg.items())})
    if lmarg:
        print(' (V-loc) failures', len(vloc_fail), vloc_fail[:5])
        print(' min_m delta - budget', {str(k): v for k, v in sorted(lmarg.items())})
