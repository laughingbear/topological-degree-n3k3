import json, glob, random, os
from r70 import *
from dbl import doubled
def stored():
    out = []
    for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'n4-skip-planes-23-168', 'referee', 'scripts70', '*best*.json')) + glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'n4-skip-planes-23-168', 'referee', 'scripts69', '*best*.json'))):
        try: d = json.load(open(f)); out.append((f.split('/')[-1], [tuple(p) for p in d['P']]))
        except Exception: pass
    return out
def collection(rng, nrand=8):
    L = []
    for V in range(6, 21):
        for _ in range(nrand): L.append((f'rand{V}', randP(V, rng)))
    for V in range(7, 24, 2): L.append((f'rec{V}', rec(V, rng)))
    for V in range(8, 23, 2): L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
    for V in range(7, 22):
        for (al, be) in ((2, 1), (3, 1), (3, 2), ((V-1)//2, 1)):
            L.append((f'screw{V}_{al}_{be}', screw(V, al, be, rng)))
    for n in (7, 9, 11):
        for m in (1, 3, n//2, n):
            L.append((f'dbl{n}_{m}', doubled(n, m, rng, rng.choice([1e-3, 1e-2, 3e-2]), rng.choice(['rand', 'next']))))
    L += stored()
    return L
