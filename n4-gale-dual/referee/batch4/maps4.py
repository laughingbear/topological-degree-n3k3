"""Loader for the package maps (data only; np.load with allow_pickle=False)."""
import os, json, numpy as np
from ref4lib import unit, thmC
PKG = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'batch4-review-2026-12-10', 'code')

def package_maps(include_thmC=True, include_p350=True):
    maps = []
    base = os.path.join(PKG, 'p347')
    d = np.load(os.path.join(base, 'start_maps.npz'), allow_pickle=False)
    for k in d.keys():
        maps.append((k, unit(d[k])))
    for fn in ['start_maps_selected.json', 'start_maps_V15_V17.json']:
        J = json.load(open(os.path.join(base, fn)))
        for key, lst in J.items():
            a = np.array(lst, float)
            if a.ndim == 3:
                for i, m in enumerate(a): maps.append((f'{fn}:{key}:{i}', unit(m)))
            else:
                maps.append((f'{fn}:{key}', unit(a)))
    for sub in ['run1', 'run2']:
        dd = os.path.join(base, sub)
        for fn in sorted(os.listdir(dd)):
            if fn.endswith('.npy'):
                maps.append((f'{sub}/{fn}', unit(np.load(os.path.join(dd, fn), allow_pickle=False))))
    if include_thmC:
        for V in [7, 9, 11, 13, 15, 17]:
            maps.append((f'thmC{V}', thmC(V)))
    if include_p350:
        for V, sd in [(9, 3509), (11, 35011), (13, 35013)]:
            fn = os.path.join(PKG, 'p351', f'p350redo_V{V}_s{sd}.npy')
            maps.append((f'p350redo_V{V}', unit(np.load(fn, allow_pickle=False))))
    return maps

if __name__ == '__main__':
    for n, C in package_maps():
        print(n, C.shape)
