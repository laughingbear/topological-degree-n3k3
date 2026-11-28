"""Compare the referee's sweeps with the claims and with ours_results/ (comparison only)."""
import sys, json, itertools
sys.path.insert(0, '/home/claude/referee')
from lib import *
from collections import Counter, defaultdict

def rd(job, solver='cadical153', suf=''):
    return [json.loads(l) for l in open('/home/claude/referee/out_sweep_%s_%s%s.jsonl' % (job, solver, suf))]

def summary(r, key='link'):
    a = {int(d): x for d, x in r[key].items()}
    sat = sorted(d for d in a if a[d] == 'sat')
    other = sorted(d for d in a if a[d] not in ('sat', 'unsat', 'unsat(trivial)'))
    return sat, other

rep = {}
which = sys.argv[1:]
if 'neigh' in which:
    for V in (6, 7, 8, 9, 10):
        R = rd('neigh%d' % V)
        mx = Counter(); mxn = Counter(); interval = True; unknown = 0; symm = True; linkdiff = 0
        for r in R:
            sat, oth = summary(r); satn, othn = summary(r, 'nolink')
            unknown += len(oth) + len(othn)
            mx[max(sat)] += 1; mxn[max(satn)] += 1
            interval &= (sat == list(range(0, max(sat) + 1))) and (satn == list(range(0, max(satn) + 1)))
            neg = {int(d): x for d, x in r['neg'].items()}
            symm &= all((neg[-d] == 'sat') == (d in sat) for d in range(1, r['T'] + 2))
            linkdiff += (max(sat) != max(satn))
        print('V=%d neighbourly: %d spheres; largest SAT degree (link): %s ; (no link): %s ; SAT set is an interval from 0: %s ; non-sat/unsat answers: %d ; d<->-d symmetric: %s ; spheres where the link bound changes the max: %d' % (
            V, len(R), dict(sorted(mx.items())), dict(sorted(mxn.items())), interval, unknown, symm, linkdiff))
        rep['neigh%d' % V] = {'n': len(R), 'max_link': dict(mx), 'max_nolink': dict(mxn), 'interval': interval, 'unknown': unknown, 'symmetric': symm}
        if V == 10:
            d8 = [r['i'] for r in R if max(summary(r)[0]) >= 8]; d8n = [r['i'] for r in R if max(summary(r, 'nolink')[0]) >= 8]
            d9 = [r['i'] for r in R if any(d >= 9 for d in summary(r)[0])]; d9n = [r['i'] for r in R if any(d >= 9 for d in summary(r, 'nolink')[0])]
            print('  degree >= 8 SAT on indices (link):', d8, ' (no link):', d8n, '; degree >= 9 SAT (link):', d9, '(no link):', d9n)
            rep['neigh10']['deg8_idx'] = d8; rep['neigh10']['deg8_idx_nolink'] = d8n; rep['neigh10']['deg>=9'] = d9 + d9n
            ours = load('ours_results/neighbourly10_maxdeg.json')
            diff = 0; notasked = Counter()
            for r in R:
                o = ours[r['i']]['st']; assert ours[r['i']]['idx'] == r['i']
                for d in ('9', '8', '7'):
                    if d in o:
                        diff += (o[d] != r['link'][d])
                    else:
                        notasked[d] += 1
            print('  comparison with ours_results/neighbourly10_maxdeg.json: differing answers %d ; queries they did not ask: %s ; their statuses: %s' % (
                diff, dict(notasked), Counter(x for o in ours for x in o['st'].values())))
            rep['neigh10']['diff_vs_ours'] = diff
if 'upto9' in which:
    R = rd('upto9')
    ours = load('ours_results/maxdeg_upto9.json'); strict = load('ours_results/maxdeg_upto9_strict.json')
    byE = defaultdict(lambda: defaultdict(int)); byEn = defaultdict(lambda: defaultdict(int)); diff = 0; interval = True; unknown = 0; ldiff = []
    beta = defaultdict(list); overall = defaultdict(int); overalln = defaultdict(int)
    for r, o, s in zip(R, ours, strict):
        V = r['V']; assert o['V'] == V and '%d:%d' % (V, o['i']) == r['i'] and o['E'] == r['E']
        sat, oth = summary(r); satn, othn = summary(r, 'nolink'); unknown += len(oth) + len(othn)
        interval &= sat == list(range(max(sat) + 1)) and satn == list(range(max(satn) + 1))
        m = max(sat); mn = max(satn)
        diff += (m != o['deg']) + (m != s['deg'])
        if m != mn: ldiff.append((r['i'], r['E'], m, mn))
        byE[V][r['E']] = max(byE[V][r['E']], m); byEn[V][r['E']] = max(byEn[V][r['E']], mn)
        overall[V] = max(overall[V], m); overalln[V] = max(overalln[V], mn)
        from fractions import Fraction
        beta[V].append(Fraction(4 * m - (r['E'] - 6), V - 4) if V > 4 else None)
    print('A1: %d spheres; differences from ours_results (first run + strict): %d ; SAT sets intervals: %s ; unknown answers: %d' % (len(R), diff, interval, unknown))
    for V in (5, 6, 7, 8, 9):
        print('  V=%d  E: max SAT degree (link) %s' % (V, dict(sorted(byE[V].items()))))
        print('        E: max SAT degree (no link) %s' % (dict(sorted(byEn[V].items()))))
    print('  overall maxima V=5..9 (link):', [overall[V] for V in range(5, 10)], '(no link):', [overalln[V] for V in range(5, 10)])
    print('  spheres where dropping the link bound raises the largest SAT degree:', len(ldiff), ldiff[:12])
    print('  A2: max beta (from largest SAT degree) V=6..9:', [str(max(beta[V])) for V in range(6, 10)], '=', [float(max(beta[V])) for V in range(6, 10)])
    rep['upto9'] = {'diff': diff, 'byE': {V: dict(byE[V]) for V in byE}, 'overall': dict(overall), 'overall_nolink': dict(overalln), 'linkdiff': ldiff,
                    'beta_max': {V: str(max(beta[V])) for V in range(6, 10)}}
if 'a3' in which:
    R = rd('a3')
    print('A3: spheres with E<=31:', len(R), Counter(r['E'] for r in R), '; largest SAT degree (link):', Counter(max(summary(r)[0]) for r in R),
          '(no link):', Counter(max(summary(r, 'nolink')[0]) for r in R), '; any d>=7 SAT (link):', any(d >= 7 for r in R for d in summary(r)[0]),
          '(no link):', any(d >= 7 for r in R for d in summary(r, 'nolink')[0]))
    rep['a3'] = {'n': len(R), 'max_link': Counter(max(summary(r)[0]) for r in R), 'max_nolink': Counter(max(summary(r, 'nolink')[0]) for r in R)}
    R = rd('sat8')
    rows = [(r['i'], r['E'], max(summary(r)[0]), max(summary(r, 'nolink')[0])) for r in R]
    print('sat8 (39 indices + 101272): (index, E, max SAT link, max SAT nolink):', rows)
    ob = {x[0]: x for x in load('ours_results/beta10.json')}
    print('  E distribution of the 39:', sorted(Counter(r['E'] for r in R if r['i'] in set(load('data/sat8_idx.json'))).items()),
          '; all have degree 8 SAT:', all(r[2] >= 8 for r in rows if r[0] in set(load('data/sat8_idx.json'))),
          '; degree>=9 SAT at:', [r for r in rows if r[2] >= 9], '; 101272 in sat8 list:', 101272 in load('data/sat8_idx.json'))
    rep['sat8'] = rows
if 'sample' in which:
    R = rd('sample10', suf='_dlo6')
    s8 = set(load('data/sat8_idx.json'))
    c = Counter(max([6] + [d for d in summary(r)[0]]) for r in R)
    bad = [r['i'] for r in R if max([0] + summary(r)[0]) >= 8 and r['i'] not in s8]
    miss = [r['i'] for r in R if r['i'] in s8 and max([0] + summary(r)[0]) < 8]
    viol = [(r['i'], r['E'], max(summary(r)[0])) for r in R if summary(r)[0] and 4 * max(summary(r)[0]) > r['E'] - 4]
    print('sample of spheres10:', len(R), 'largest SAT degree (>=6 means "6 or less" at 6):', dict(sorted(c.items())), '; degree>=8 SAT outside sat8_idx:', bad,
          '; sat8 members in sample without degree 8:', miss, '; beta>1/3 candidates:', viol, '; sample hits sat8:', len([r for r in R if r['i'] in s8]))
    rep['sample'] = {'n': len(R), 'dist': dict(c), 'bad': bad, 'viol': viol}
json.dump(rep, open('/home/claude/referee/out_analysis_%s.json' % '_'.join(which), 'w'), indent=1, default=str)
