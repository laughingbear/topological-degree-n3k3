"""P420 control (prereg 19:46): lib420 on P419's 28,985 N = 8 dumps.  usage: python p420/ctl420.py   (cwd work/)"""
import sys, os, collections, time
sys.path.insert(0, 'p420'); from lib420 import *
L = open('p420/out/ctl420.log', 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p420/ctl420.py   (cwd work/)')
dist = collections.Counter(); worst = None; fail = 0; tight = 0; below = 0; n = 0; t0 = time.time(); nuh = collections.Counter()
for r in range(4):
    for line in open('p419/out/n8_part%d.dump' % r):
        mask = int(line.split()[0][4:], 16); o = analyse(8, mask); n += 1
        dist[(o['U'], str(o['lp']))] += 1
        if o['packbound'] > 9: fail += 1
        if o['nu'] == o['need']: tight += 1
        if o['packbound'] < o['lp']: below += 1
        nuh[o['nu']] += 1
log('N = 8 dumps: %d chirotopes, %.0f s' % (n, time.time() - t0))
log('(U, exact LP bound) counts: ' + str(sorted(dist.items())))
log('referee (batch 18 section 2c): (10, 6) 27,986; (10, 7) 4; (10, 8) 7; (11, 6) 125; (11, 13/2) 112; (11, 7) 586; (12, 6) 164; (13, 7) 1')
log('packing: bound U - 2 nu > 9 on %d; nu = need on %d; packing bound below LP bound on %d (must be 0); nu histogram %s' % (fail, tight, below, sorted(nuh.items())))
