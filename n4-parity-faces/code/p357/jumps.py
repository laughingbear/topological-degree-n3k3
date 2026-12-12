"""Classify mutation events (single triple only) by the triple's shape and tabulate the jumps of Phi_LP, Phi_face and U."""
import sys, os, json, glob, collections
H = os.path.dirname(os.path.abspath(__file__))
for V in (9, 11):
    tab = collections.defaultdict(collections.Counter); multi = 0
    for f in glob.glob(os.path.join(H, 'out', f'V{V}_*.json')):
        for s in json.load(open(f)):
            for e in s['events']:
                if len(e['triples']) != 1: multi += 1; continue
                a, b, c = sorted(e['triples'][0]); cons = (b == a + 1) + (c == b + 1)
                kind = ['no consecutive pair', 'one consecutive pair', 'three consecutive'][cons]
                tab[kind][('dLP', e['dphi'])] += 1; tab[kind][('dU', e['dU'])] += 1
                if 'dface' in e: tab[kind][('dface', e['dface'])] += 1
    print('V', V, '(events with 2+ simultaneous triples skipped:', multi, ')')
    for kind, c in tab.items():
        for q in ('dU', 'dLP', 'dface'):
            print('   ', kind.ljust(22), q.ljust(6), dict(sorted((k[1], v) for k, v in c.items() if k[0] == q)))
