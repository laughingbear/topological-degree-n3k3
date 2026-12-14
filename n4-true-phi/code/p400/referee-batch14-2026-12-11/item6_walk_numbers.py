"""Item 6: walk numbers straight from the shipped json outputs (P391, P391b, P392, P393), for comparison with the records.
usage: python3 item6_walk_numbers.py PKG LOG"""
import sys, os, json, glob, collections
PKG, LOGF = sys.argv[1], sys.argv[2]; F = open(LOGF, 'w')
def log(s): print(s); F.write(s + '\n')
log('# command: python3 item6_walk_numbers.py ' + ' '.join(sys.argv[1:]))
tot = collections.Counter()
for pat in ('out/p391/w391_*.json', 'out/p391/w391b_*.json', 'out/p392/w392_*.json', 'out/p393/w393_*.json'):
    for f in sorted(glob.glob(os.path.join(PKG, pat))):
        d = json.load(open(f)); b = os.path.basename(f)
        hg = {int(k): v for k, v in d.get('hist_game', {}).items()}; hu = {int(k): v for k, v in d.get('hist_U0', {}).items()}
        eg = sorted(int(k) for k in d.get('ext_game', {}))
        modes = d.get('modes', {}); fam = b.split('_')[0]
        tot[(fam, d['N'], 'steps')] += d['steps']
        for m, v in modes.items(): tot[(fam, d['N'], 'mode ' + m)] += v
        tot[(fam, d['N'], 'hist game=0')] += hg.get(0, 0); tot[(fam, d['N'], 'hist U0>0')] += sum(v for k, v in hu.items() if k > 0)
        dg = d.get('distinct_game0'); du = d.get('distinct_U0pos')
        log('%-22s N=%d steps %6d maxU0 %3s maxgame %3s kills %s modes %s hist[game=0] %d hist[U0>0] %d ext_game range [%s, %s] (n=%d) distinct game0 %s U0pos %s'
            % (b, d['N'], d['steps'], d.get('maxU0'), d.get('maxgame'), d.get('nkills'), modes, hg.get(0, 0), sum(v for k, v in hu.items() if k > 0),
               eg[0] if eg else None, eg[-1] if eg else None, sum(d.get('ext_game', {}).values()),
               (len(dg) if isinstance(dg, (list, dict)) else dg), (len(du) if isinstance(du, (list, dict)) else du)))
for k in sorted(tot, key=str): log('TOTAL %-40s %d' % (str(k), tot[k]))
