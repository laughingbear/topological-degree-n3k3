"""P422 (a): P420's N = 9 chirotope dumps (own DFS extender) against P421's tabs9 (SAT).  usage: python a422.py   (cwd p422/)"""
import sys, json, collections, itertools
sys.path.insert(0, 'p420'); from lib420 import Chi, structure
L = open('out/a422.log', 'w')
def log(*a): s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n')
log('# command: python a422.py   (cwd p422/)')
F = json.load(open('fable_sat_tables.json')); pairs = [tuple(p) for p in F['pairs9']]
T9 = {tuple(t) for t in F['tabs9']}
log('P421 tabs9: %d tables (U > 12); by U: %s' % (len(T9), sorted(collections.Counter(sum(t) for t in T9).items())))
def table(mask):
    ch = Chi(9, mask); N = 9; tab = []
    for i, j in pairs:
        a, b, c, d = i - 1, i, j - 1, j
        v = (ch.s(b, c, d), -ch.s(a, c, d), ch.s(a, b, d), -ch.s(a, b, c)); tab.append(1 if v[0] == v[1] == v[2] == v[3] else 0)
    return tuple(tab)
mine15 = collections.Counter(); minesh = collections.Counter()
for f, C in (('p420/out/n9T15_part0.dump', mine15), ('p420/out/n9T15_part1.dump', mine15), ('p420/out/n9share50_part0.dump', minesh)):
    for line in open(f):
        m, u = line.split(); t = table(int(m[4:], 16)); assert sum(t) == int(u[2:]); C[t] += 1
log('P420 exhaustive U >= 15: %d chirotopes, %d distinct tables' % (sum(mine15.values()), len(mine15)))
log('P420 share U >= 13: %d chirotopes, %d distinct tables' % (sum(minesh.values()), len(minesh)))
F15 = {t for t in T9 if sum(t) >= 15}
log('P421 tables with U >= 15: %d' % len(F15))
log('(a1) P420 U >= 15 tables == P421 U >= 15 tables: %s  (only P420: %d, only P421: %d)' % (set(mine15) == F15, len(set(mine15) - F15), len(F15 - set(mine15))))
log('(a2) every share table in tabs9: %s (outside: %d)' % (set(minesh) <= T9, len(set(minesh) - T9)))
