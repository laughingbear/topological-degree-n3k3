"""P366: summarise z0.py output.  usage: python3 z0_analyse.py Z0.json"""
import sys, json, collections
res = json.load(open(sys.argv[1]))
byV = collections.defaultdict(list)
for r in res:
    byV[r['V']].append(r)
def ex(r):
    k = r['k']
    eb = sum(b['v'] - 2 for b in r['blocks'])
    ed = r['Wd'] - (3 * k - 2)
    return eb, ed
for V in sorted(byV):
    R = byV[V]; k = R[0]['k']; K = k * k
    d = collections.Counter(round(r['Z0'] - K, 3) for r in R)
    mism = sum(1 for r in R if 'par' in r['file'] and 'cleanpar' not in r['file'] and abs(r['par'] - r['stored_v']) > 1e-6)
    print('V=%d k^2=%d states=%d  parLP<=k^2: %d  Z0<=k^2: %d  (Z0-k^2) dist %s  par/stored mismatches %d' % (
        V, K, len(R), sum(r['par'] <= K + 1e-9 for r in R), sum(r['Z0'] <= K + 1e-9 for r in R), dict(sorted(d.items())), mism))
    gap = collections.Counter(round(r['Z0'] - r['par'], 3) for r in R)
    print('   Z0 - parLP dist', dict(sorted(gap.items())))
    eds = collections.Counter(ex(r)[1] for r in R)
    print('   diagonal excess Wd-(3k-2) dist', dict(sorted(eds.items())))
    # block value vs crossings
    vc = collections.Counter((b['c'], b['v'], b['gfree']) for r in R for b in r['blocks'])
    print('   block (crossings, local max, gridfree):', dict(sorted(vc.items())))
    # rows / columns: excess sums
    row1 = collections.Counter(); colk = collections.Counter(); inter = collections.Counter()
    for r in R:
        row1[sum(b['v'] - 2 for b in r['blocks'] if b['s'] == 1)] += 1
        colk[sum(b['v'] - 2 for b in r['blocks'] if b['t'] == k and b['s'] != 1)] += 1
        inter[sum(b['v'] - 2 for b in r['blocks'] if b['s'] != 1 and b['t'] != k)] += 1
    print('   row-1 block excess', dict(sorted(row1.items())))
    print('   col-k block excess (s>1)', dict(sorted(colk.items())))
    print('   interior block excess', dict(sorted(inter.items())))
