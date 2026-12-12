"""P385 summary: aggregate the census parts, the kill family and the walks.  usage: python3 summary385.py OUT.log"""
import sys, os, json, glob, collections
out = sys.argv[1]; L = open(out, 'w'); L.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out')
rows = []
for p in sorted(glob.glob(os.path.join(D, 'census385_part*.json'))): rows += json.load(open(p))['rows']
t = collections.Counter()
for r in rows:
    t['states'] += 1
    for k in ('ok_empty', 'ok_opt', 'ok_rand'): t[k] += r[k]
    t['asym > 0'] += r['asym'] > 0; t['capped'] += r['capped']
    t['exact game reproduced (full enumeration, uncapped)'] += (not r['capped']) and r['game_full'] == r['game']
    t['capped: game_6 == game'] += r['capped'] and r['game_m']['6'] == r['game']
L.write('(1) exactness: %s\n' % json.dumps(dict(t)))
pos = [r for r in rows if r['U0'] > 0]
L.write('(2) U0 > 0: %d states; U0 distribution %s\n' % (len(pos), sorted(collections.Counter(r['U0'] for r in pos).items())))
L.write('    m_le0 (least m with game_m <= 0): %s\n' % sorted(collections.Counter(r['m_le0'] for r in pos).items()))
L.write('    m_eq (least m with game_m = game), U0 > 0: %s; all states: %s\n' % (sorted(collections.Counter(r['m_eq'] for r in pos).items()),
        sorted(collections.Counter(str(r['m_eq']) for r in rows).items())))
for m in range(1, 9):
    L.write('    m=%d: game_m <= 0 on %d/%d, U0 <= 2 nu2_m on %d/%d\n' % (m, sum(r['game_m'][str(m)] <= 0 for r in pos), len(pos),
            sum(r['U0'] <= 2 * r['nu2_m'][str(m)] for r in pos), len(pos)))
bs = collections.Counter(); jn = collections.Counter(); sj = 0
for r in pos:
    for sz, d in r['best']: bs[(sz, d)] += 1
    if r['junctions']: sj += 1
    for a, c in r['junctions']: jn[(a, c)] += 1
L.write('    best family components (size, Delta): %s\n' % sorted(bs.items()))
L.write('    states whose best family has a junction (face with >= 3 priced ports): %d; junctions %s\n' % (sj, sorted(jn.items())))
L.write('    largest U0 needing m = 4: %s\n' % sorted(collections.Counter((r['U0'], r['m_le0']) for r in pos).items()))
kz = json.load(open(os.path.join(D, 'kills385.json')))['rows']
L.write('(kills) %d states: m_le0 %s, U0 <= 2 nu2_4 on %d, best %s, junctions %s\n' % (len(kz), sorted(collections.Counter(r['m_le0'] for r in kz).items()),
        sum(r['U0'] <= 2 * r['nu2_m']['4'] for r in kz), sorted(collections.Counter(str(r['best']) for r in kz).items()),
        sorted(collections.Counter(str(r['junctions']) for r in kz).items())))
for wf in sorted(glob.glob(os.path.join(D, 'w385_*.json'))):
    w = json.load(open(wf))
    L.write('(walk) %s: steps %d, evaluated U0 > 0 %d, best (game_4, U0) %s, kills game_4 > 0: %d, game > 0: %d\n' % (os.path.basename(wf),
            w['steps'], w['nU0pos'], w['best_g4_U0'], w['nkills'], w['ngamepos']))
    for k in w['kills'][:10]:
        L.write('      kill: U0 %d game_4 %d game %d (dp %d) k %d ntaus %d game_m %s best %s junctions %s gp %s\n' % (k['U0'], k['g4'], k['game'],
                k['game_dp'], k['k'], k['ntaus'], k['game_m'], k['best'], k['junctions'], k['gp_all']))
    hist = collections.Counter()
    for key, v in w['hist'].items():
        u0, g4 = map(int, key.split(','))
        if u0 > 0: hist[(u0, g4)] += v
    L.write('      (U0, game_4) for U0 > 0: %s\n' % sorted(hist.items()))
L.close(); print(open(out).read())
