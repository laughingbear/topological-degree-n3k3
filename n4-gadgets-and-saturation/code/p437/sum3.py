
"""sum3.py -- summary of PH1/PH2. usage: python3 sum3.py logs/ph1.jsonl [logs/ph2.jsonl]"""
import sys, json
from collections import Counter
c = Counter(); dis = 0
for l in open(sys.argv[1]):
    r = json.loads(l); v = set(r['sat'].values()); dis += (len(v) != 1)
    key = r['tag'] + (' N=%d' % r['N'] if r['tag'] != 'Cmax9' else '')
    c[(key, 'SAT' if v == {True} else ('UNSAT' if v == {False} else 'DISAGREE'))] += 1
    if r['tag'] == 'p435': print(' p435', r['N'], r['mask'][:14], 'U', r['U'], r['sat'])
print('PH1 all-iota lifting exists?', {str(k): n for k, n in sorted(c.items())}, 'solver disagreements', dis)
if len(sys.argv) > 2:
    c = Counter(); vd = Counter(); mm = Counter()
    for l in open(sys.argv[2]):
        r = json.loads(l); c[(r['U'], r['PhiOM'])] += 1
        best = max(p for _, _, p in r['minors']); mm[best] += 1
        vd[r['PhiOM'] - best <= 3] += 1
    print('PH2 (U, Phi_OM) counts', {str(k): n for k, n in c.items()})
    print('PH2 max over m of Phi_OM(minor)', dict(mm), '| OM-level (V-del) holds (drop <= 3)', dict(vd))
