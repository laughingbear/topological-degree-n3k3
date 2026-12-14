"""P396 summary. usage: python3 sum396.py OUT.log ROWGAME.json[,..] ENDS394.json[,..]"""
import sys, json, collections
logf, files, efiles = sys.argv[1], sys.argv[2].split(','), sys.argv[3].split(',')
L = open(logf, 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python3 sum396.py ' + ' '.join(sys.argv[1:]))
rows = [r for f in files for r in json.load(open(f))['rows']]
liso = {r['name']: r['Liso'] for f in efiles for r in json.load(open(f))['rows']}
for g in ('census', 'kill', 'bound', 'ref'):
    R = [r for r in rows if r['group'] == g]
    if not R: continue
    log('== %s: %d states' % (g, len(R)))
    log('  checks: two-way G_row agreement fails %d; G_row < game %d; G_col < game %d' % (
        sum(not r['ok'] for r in R), sum(r['Grow'] < r['game'] for r in R), sum(r['Gcol'] < r['game'] for r in R)))
    log('  (a) G_row > 0: %d (max %d); (b) G_col > 0: %d (max %d); (c) min > 0: %d' % (
        sum(r['Grow'] > 0 for r in R), max(r['Grow'] for r in R), sum(r['Gcol'] > 0 for r in R), max(r['Gcol'] for r in R),
        sum(min(r['Grow'], r['Gcol']) > 0 for r in R)))
    log('  (d) G_row - game: %s' % sorted(collections.Counter(r['Grow'] - r['game'] for r in R).items()))
    log('      G_col - game: %s' % sorted(collections.Counter(r['Gcol'] - r['game'] for r in R).items()))
    log('      min - game:   %s' % sorted(collections.Counter(min(r['Grow'], r['Gcol']) - r['game'] for r in R).items()))
    for lab, S in (('game = 0', [r for r in R if r['game'] == 0]), ('(L_iso)-tight', [r for r in R if liso.get(r['name']) == '0' or liso.get(r['name']) == 0])):
        if S: log('  (e) %s states %d: G_row = game %d, G_col = game %d, either %d' % (lab, len(S), sum(r['Grow'] == r['game'] for r in S),
                                                                                 sum(r['Gcol'] == r['game'] for r in S), sum(min(r['Grow'], r['Gcol']) == r['game'] for r in S)))
    log('  (f) largest row chain R_s %d; largest column chain C_t %d' % (max(max(r['Rs']) for r in R), max(max(r['Cs']) for r in R)))
    for r in [r for r in R if min(r['Grow'], r['Gcol']) > 0][:3]:
        log('  BOTH >0: %s k=%d game=%d G_row=%d G_col=%d Rs=%s Cs=%s' % (r['name'], r['k'], r['game'], r['Grow'], r['Gcol'], r['Rs'], r['Cs']))
L.close()
