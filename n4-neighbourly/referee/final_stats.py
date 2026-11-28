"""Totals over all referee SAT runs (every recorded answer)."""
import json, glob, os
from collections import Counter
tot = Counter(); per = {}; linkdiff = 0; asym = 0
for f in sorted(glob.glob('/home/claude/referee/out_sweep_*.jsonl')):
    c = Counter(); n = 0
    for l in open(f):
        r = json.loads(l); n += 1
        for key in ('link', 'nolink', 'neg'):
            for d, a in r.get(key, {}).items():
                c[a] += 1
        for d, a in r['link'].items():
            if r['nolink'][d].split('(')[0] != a.split('(')[0]:
                linkdiff += 1
        for d, a in r.get('neg', {}).items():
            p = r['link'].get(str(-int(d)))
            if p is not None and p.split('(')[0] != a.split('(')[0]:
                asym += 1
    per[os.path.basename(f)] = {'spheres': n, 'answers': dict(c)}
    tot += c
    print(os.path.basename(f), n, dict(c))
print('TOTAL answers', dict(tot), 'sum', sum(tot.values()))
print('queries whose answer differs with / without the link bound:', linkdiff)
print('queries where d and -d got different answers:', asym)
rp = {}
for f in sorted(glob.glob('/home/claude/referee/out_rup_*.json')):
    R = json.load(open(f))
    rp[os.path.basename(f)] = {'n': len(R), 'unsat_proof_ok': sum(1 for r in R if r['answer'] == 'unsat' and r['proof_ok']),
                               'trivial': sum(1 for r in R if r.get('trivial')), 'not_proved': sum(1 for r in R if not (r['answer'] == 'unsat' and r['proof_ok'])),
                               'lemmas_min_med_max': (lambda x: (x[0], x[len(x) // 2], x[-1]))(sorted(r['lemmas_checked'] for r in R)),
                               'degrees': dict(Counter(r['d'] for r in R))}
    print(os.path.basename(f), rp[os.path.basename(f)])
json.dump({'per_file': per, 'total': dict(tot), 'link_vs_nolink_differences': linkdiff, 'sign_asymmetries': asym, 'rup': rp},
          open('/home/claude/referee/out_final_stats.json', 'w'), indent=1)
