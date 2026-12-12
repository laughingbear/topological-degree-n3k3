"""P385 kills: the 16 distinct P384 kill states (walk w384_abs_N14_s41) through the census analysis, m up to 8; plus the block-table
parity check (change from the empty priced set vs number of priced ports, over the whole reviewed block table).
usage: python3 kills385.py WALK.json OUT.json LOG"""
import sys, os, json, time, random, collections
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import face385 as F, census385 as CC
W = F.W; I = F.I
wf, outj, logf = sys.argv[1:4]
log = open(logf, 'w'); log.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
par = collections.Counter(); odd = []
for (c, P, pr), v in W.BT.items():
    d = v - W.BT[(c, P, frozenset())]
    ok = (d - len(pr)) % 2 == 0; par[(c, ok)] += 1
    if not ok: odd.append((c, sorted(P), sorted(pr), str(d)))
log.write('block table entries by (c, change == #priced mod 2): %s\n' % sorted(par.items()))
log.write('parity exceptions: %s\n' % odd)
wk = json.load(open(wf)); seen = set(); kills = []
for x in wk['kills']:
    t = tuple(x['vec'])
    if t not in seen: seen.add(t); kills.append(x)
N = wk['N']; tix = W.tix_of(N); rng = random.Random(385); res = []
for x in kills:
    fc = F.Face(np.array(x['vec'], dtype=np.int8), N, tix)
    game = int(I.game_dp(fc.A, fc.k, W.BT, W.WT))
    r = CC.analyse(fc, game, rng, 20); res.append(r)
    log.write(json.dumps({k: r[k] for k in ('k', 'U0', 'game', 'ntaus', 'runs', 'ok_empty', 'ok_opt', 'ok_rand', 'game_full', 'best',
                                             'junctions', 'nneg', 'odd', 'm_le0', 'm_eq', 'game_m', 'nu2_m')}) + '\n')
tal = collections.Counter()
for r in res:
    tal['states'] += 1; tal['m_le0=%s' % r['m_le0']] += 1; tal['U0 <= 2 nu2_4'] += r['U0'] <= 2 * r['nu2_m'][4]
    tal['U0 <= 2 nu2_8'] += r['U0'] <= 2 * r['nu2_m'][8]; tal['game_full == game'] += r['game_full'] == r['game']
log.write(json.dumps(dict(sorted(tal.items()))) + '\n'); log.close()
json.dump(dict(argv=sys.argv, rows=res), open(outj, 'w')); print(dict(tal))
