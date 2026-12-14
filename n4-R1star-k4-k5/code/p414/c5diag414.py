"""P414 control c5 diagnostic: which way does the one c5 mismatch go?  usage: python p414/c5diag414.py   (cwd work/)"""
import sys, os, random, itertools
import numpy as np
from fractions import Fraction as Fr
W = os.getcwd(); s = open('p414/om414.py').read().split('out = []\ndef run')[0]
sys.argv = ['p414/om414.py', 'c5diag', 'c5diag']; ns = {'__file__': os.path.join(W, 'p414', 'om414.py')}; exec(compile(s, 'om414', 'exec'), ns)
log = ns['log']; log('# (functions of om414 loaded by) python p414/c5diag414.py   (cwd work/)')
rng = np.random.default_rng(414); rr = random.Random(414); done = 0
while done < 50:
    G = [tuple(Fr(int(x)) for x in rng.integers(-30, 31, 3)) for _ in range(5)]
    try: circ, D, tabs = ns['setup'](G)
    except AssertionError: continue
    seen = set()
    for _ in range(2000):
        h = [Fr(rr.randint(-10 ** 6, 10 ** 6)) for _ in range(5)]; seen.add(tuple(ns['sig'](D, Q, h) for Q in tabs[0][0]))
    if seen != tabs[0][1]:
        extra_seen = seen - tabs[0][1]; extra_tab = tabs[0][1] - seen
        log('set %d: G = %s' % (done, [tuple(int(x) for x in g) for g in G]))
        log('  seen under random h but NOT in the exact table: %s' % sorted(extra_seen))
        log('  in the exact table but not seen in 2,000 h: %s' % sorted(extra_tab))
        # exact witness for each table pattern: solve for h on the 2-dim span (LP-free): try h = combinations of dependency rows
        r2 = random.Random(1); more = set()
        for _ in range(200000):
            h = [Fr(r2.randint(-10 ** 9, 10 ** 9)) for _ in range(5)]; more.add(tuple(ns['sig'](D, Q, h) for Q in tabs[0][0]))
        log('  with 200,000 more random h: seen %d patterns; table %d; seen - table %s; table - seen %s'
            % (len(more | seen), len(tabs[0][1]), sorted((more | seen) - tabs[0][1]), sorted(tabs[0][1] - (more | seen))))
    done += 1
log('done')
