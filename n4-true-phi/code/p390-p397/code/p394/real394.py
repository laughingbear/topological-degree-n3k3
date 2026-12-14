"""P394-P396: restrict the census counts to states that come from coordinates (batch-13 referee's census_real_idx.json).
usage: python3 real394.py CENSUS_REAL_IDX.json OUT.log"""
import sys, json
from fractions import Fraction as Fr
real = set(json.load(open(sys.argv[1]))['idx']); L = open(sys.argv[2], 'w')
def log(s): L.write(s + '\n'); print(s)
log('# command: python3 real394.py ' + ' '.join(sys.argv[1:]))
def rows(stem): return [r for p in range(2) for r in json.load(open('p394/out/%s_part%d.json' % (stem, p)))['rows'] if r['group'] == 'census']
ix = lambda r: int(r['name'].split('#')[1])
en, pe, rg = rows('ends394'), rows('peel395'), rows('rowgame396')
log('real census states: %d (of %d)' % (sum(ix(r) in real for r in en), len(en)))
for law in ('D_row', 'D_col', 'X_row', 'X_col', 'L_row', 'L_col'):
    R = [r for r in en if law in r and ix(r) in real]
    log('%-6s real: tested %d fail %d tight %d' % (law, len(R), sum(Fr(r[law]) < 0 for r in R), sum(Fr(r[law]) == 0 for r in R)))
log('(L_iso)-tight real: %d' % sum(1 for r in en if r['Liso'] == 0 and ix(r) in real))
log('first D_row failures (real): %s' % [r['name'] for r in en if Fr(r['D_row']) < 0 and ix(r) in real][:5])
R = [r for r in pe if ix(r) in real]
log('P395 real: %d states; min(R1,Rk) > 0 on %d; gP1+R1 > 0 on %d; gPk+Rk > 0 on %d; both > 0 on %d' % (len(R),
    sum(min(r['R1'], r['Rk']) > 0 for r in R), sum(r['gP1'] + r['R1'] > 0 for r in R), sum(r['gPk'] + r['Rk'] > 0 for r in R),
    sum(min(r['gP1'] + r['R1'], r['gPk'] + r['Rk']) > 0 for r in R)))
R = [r for r in rg if ix(r) in real]
bad = [r for r in R if min(r['Grow'], r['Gcol']) > 0]
log('P396 real: %d states; G_row > 0 on %d; G_col > 0 on %d; both > 0 on %d; first: %s' % (len(R), sum(r['Grow'] > 0 for r in R),
    sum(r['Gcol'] > 0 for r in R), len(bad), [(r['name'], r['k'], r['game'], r['Grow'], r['Gcol']) for r in bad[:3]]))
L.close()
