"""Joint (dU, dPhi_face) per triple shape (events with Phi_face recorded)."""
import os, json, glob, collections
H = os.path.dirname(os.path.abspath(__file__))
for V in (9, 11):
    tab = collections.defaultdict(collections.Counter)
    for f in glob.glob(os.path.join(H, 'out', f'V{V}_*.json')):
        for s in json.load(open(f)):
            for e in s['events']:
                if 'dface' not in e or len(e['triples']) != 1: continue
                a, b, c = sorted(e['triples'][0]); cons = (b == a + 1) + (c == b + 1)
                tab[cons][(e['dU'], e['dface'])] += 1
    for cons, c in sorted(tab.items()): print('V', V, 'consecutive pairs in triple:', cons, ' (dU, dPhi_face):', dict(sorted(c.items())))
