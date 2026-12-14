"""P420: exact LP bound and maximum gadget packing on one N = 9 dump.  usage: python p420/ana420.py DUMP TAG   (cwd work/)"""
import sys, os, collections, time, json
sys.path.insert(0, 'p420'); from lib420 import *
D, TAG = sys.argv[1], sys.argv[2]; L = open('p420/out/ana420_%s.log' % TAG, 'w'); V = open('p420/out/ana420_%s_flags.jsonl' % TAG, 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); L.write(s + '\n'); L.flush()
log('# command: python p420/ana420.py %s %s   (cwd work/)' % (D, TAG))
B = 12; n = 0; t0 = time.time(); dist = collections.Counter(); pk = collections.Counter(); wl = None; wp = None; lpf = pf = below = 0
for line in open(D):
    mask = int(line.split()[0][4:], 16); o = analyse(9, mask); n += 1
    dist[(o['U'], str(o['lp']))] += 1; pk[(o['U'], o['nu'] - o['need'])] += 1
    if wl is None or o['lp'] > wl[0]: wl = (o['lp'], hex(mask), o['U'])
    if wp is None or o['packbound'] > wp[0]: wp = (o['packbound'], hex(mask), o['U'], o['nu'])
    if o['lp'] > B: lpf += 1; V.write(json.dumps(dict(kind='LP_EXCESS', chi=hex(mask), U=o['U'], lp=str(o['lp']))) + '\n'); V.flush()
    if o['packbound'] > B: pf += 1; V.write(json.dumps(dict(kind='PACK_FAIL', chi=hex(mask), U=o['U'], nu=o['nu'], need=o['need'], lp=str(o['lp']))) + '\n'); V.flush()
    if o['packbound'] < o['lp']: below += 1
    if n % 5000 == 0: log('  %d done, %.0f s' % (n, time.time() - t0))
log('%s: %d chirotopes, %.0f s' % (TAG, n, time.time() - t0))
if n:
    log('max exact LP bound %s (chi %s, U %d); LP bound > 12 on %d' % (wl[0], wl[1], wl[2], lpf))
    log('max packing bound %s (chi %s, U %d, nu %d); packing bound > 12 on %d; packing bound below LP bound on %d (must be 0)' % (wp[0], wp[1], wp[2], wp[3], pf, below))
    log('(U, LP bound) counts: ' + str(sorted(dist.items(), key=lambda t: (t[0][0], Fr(t[0][1])))))
    log('(U, nu - need) counts: ' + str(sorted(pk.items())))
