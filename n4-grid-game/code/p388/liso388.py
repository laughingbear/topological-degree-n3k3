"""P388 (0): (L_iso) n3iso <= n1 + 2 n0 - sum e_R + 2  (i.e. b + sum e_R <= 2, b = n3iso - n1 - 2 n0) on every row of a P387 pattern file.
usage: python3 liso388.py PAT.json LOG"""
import sys, json, collections
pf, logf = sys.argv[1:3]
L = open(logf, 'w'); L.write('# command: python3 ' + ' '.join(sys.argv) + '\n')
rows = json.load(open(pf))['rows']; t = collections.Counter(); sl = collections.defaultdict(collections.Counter); worst = {}
for r in rows:
    s = 2 - r['eR'] - r['b']; src = r['src']
    t[(src, 'rows')] += 1; t[(src, 'L_iso holds')] += s >= 0; sl[src][s] += 1
    if src not in worst or s < worst[src][0]: worst[src] = (s, r['k'], r['n3iso'], r['n'], r['eR'], r['U0'])
for src in sorted(sl):
    L.write('%s: rows %d, L_iso holds %d; slack distribution (lowest 6) %s; tightest (slack, k, n3iso, n_c, sum e_R, U0) %s\n' % (src,
            t[(src, 'rows')], t[(src, 'L_iso holds')], sorted(sl[src].items())[:6], worst[src]))
L.close(); print(open(logf).read())
