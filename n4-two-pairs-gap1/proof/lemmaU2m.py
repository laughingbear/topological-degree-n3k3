# lemmaU2m.py -- P119. Gap-1 two pairs: FIX <= 2 (7-point model) and ARC <= 2m for every even m >= 4 (row-bit chain, no cube); control 2m - 1 must fail.
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chaingen as G
out = {}
for V, sol in ((21, 'cadical195'), (25, 'glucose4')):
    sh = G.Shape(V, (0, 1, 3, 4)); T = G.tables(sh, list(sh.ROWS), solver=sol)
    out[str(V)] = {'solver': sol, 'F7_max': G.fix_max(sh, sol), 'U_2m': G.all_lengths(T, 4, lambda n: 2 * n, 4),
                   'CONTROL_2m_minus1_must_fail': G.all_lengths(T, 4, lambda n: 2 * n - 1, 4)['ok']}
json.dump(out, open(sys.argv[1], 'w'), indent=1); print(json.dumps(out))
