# lemmas7.py -- P116. Gap-1 two pairs U = (0,1,3,4): Lemma F7 (FIX <= 2 on the 7-point model) and Lemma U7 (ARC <= 3m/2 + 2, every even m >= 4)
# by the generic chain; controls: U7 with target - 1 must fail; chain bounds at m = 4, 6, 8 must be >= the exact arc maxima 8, 11, 14 (soundness).
# Usage: python3 -I lemmas7.py out.json V [extra bits as i,j,k;...]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chaingen as G
out, V = sys.argv[1], int(sys.argv[2]); sh = G.Shape(V, (0, 1, 3, 4)); t0 = time.time(); R = {'V': V, 'F': sh.F, 'arc_len': len(sh.arc)}
assert sh.F == sorted([V-1, 0, 1, 2, 3, 4, 5]) and sh.fix_edges == [V-1, 0, 1, 2, 3, 4] and sh.arc_edges[0] == 5 and sh.arc_edges[-1] == V-2
nfix = sum(len(sh.edge_slots(e)) for e in sh.fix_edges); narc = sum(len(sh.edge_slots(e)) for e in sh.arc_edges); assert nfix + narc == 4*(V-4)
R['nFIX'], R['nARC'] = nfix, narc
R['F7_max'] = G.fix_max(sh)
bits = list(sh.ROWS)
if len(sys.argv) > 3: bits += [tuple(int(x) % V for x in t.split(',')) for t in sys.argv[3].split(';')]
R['bits'] = bits
T = G.tables(sh, bits)
tgt = lambda n: 3 * n // 2 + 2
R['U7'] = G.all_lengths(T, 4, tgt, 3)
R['CONTROL_U7_minus1_must_fail'] = G.all_lengths(T, 4, lambda n: 3 * n // 2 + 1, 3)
R['chain_bounds_m4_6_8'] = [G.bound(T, n) for n in (4, 6, 8)]; R['exact_arc_max_m4_6_8'] = [8, 11, 14]
R['sound'] = all(c >= e for c, e in zip(R['chain_bounds_m4_6_8'], R['exact_arc_max_m4_6_8']))
R['sec'] = round(time.time() - t0, 1); json.dump(R, open(out, 'w'), indent=1, default=str); print(json.dumps(R, default=str)[:900])
