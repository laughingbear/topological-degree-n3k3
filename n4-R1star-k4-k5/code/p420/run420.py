"""P420 part A analysis: exact LP bound and gadget packing on the N = 9 dumps (U >= 13).  usage: python p420/run420.py PART   (cwd work/)"""
import sys, os, collections, time, json
sys.path.insert(0, 'p420'); from lib420 import *
R = sys.argv[1]; L = open('p420/out/run420_part%s.log' % R, 'w'); V = open('p420/out/run420_part%s_flags.jsonl' % R, 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p420/run420.py %s   (cwd work/)' % R)
B = 12; n = 0; t0 = time.time(); dist = collections.Counter(); worstLP = None; worstP = None; lpfail = pfail = 0; tight = 0; below = 0
for line in open('p420/out/n9_part%s.dump' % R):
    mask = int(line.split()[0][4:], 16); o = analyse(9, mask); n += 1
    dist[(o['U'], str(o['lp']))] += 1
    if worstLP is None or o['lp'] > worstLP[0]: worstLP = (o['lp'], hex(mask), o['U'])
    if worstP is None or o['packbound'] > worstP[0]: worstP = (o['packbound'], hex(mask), o['U'], o['nu'])
    if o['lp'] > B: lpfail += 1; V.write(json.dumps(dict(kind='LP_EXCESS', chi=hex(mask), U=o['U'], lp=str(o['lp']))) + '\n'); V.flush()
    if o['packbound'] > B: pfail += 1; V.write(json.dumps(dict(kind='PACK_FAIL', chi=hex(mask), U=o['U'], nu=o['nu'], need=o['need'], lp=str(o['lp']))) + '\n'); V.flush()
    if o['nu'] == o['need']: tight += 1
    if o['packbound'] < o['lp']: below += 1
    if n % 5000 == 0: log('  %d done, %.0f s, max LP %s, max packing bound %s, LP excess %d, packing failures %d' % (n, time.time() - t0, worstLP[0], worstP[0], lpfail, pfail))
log('N = 9 part %s: %d chirotopes with U >= 13, %.0f s' % (R, n, time.time() - t0))
log('max exact LP bound %s (chi %s, U %d); LP bound > 12 on %d' % worstLP[:3] + (lpfail,) if False else 'max exact LP bound %s (chi %s, U %d); LP bound > 12 on %d' % (worstLP[0], worstLP[1], worstLP[2], lpfail))
log('max packing bound U - 2 nu = %s (chi %s, U %d, nu %d); packing bound > 12 on %d; nu = need on %d; packing bound below LP on %d (must be 0)' % (worstP[0], worstP[1], worstP[2], worstP[3], pfail, tight, below))
log('(U, LP bound) counts: ' + str(sorted(dist.items(), key=lambda t: (t[0][0], Fr(t[0][1])))))
