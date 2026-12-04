# lemmas.py -- P111 (2026-12-04, Opus 5.5). Gap-2 two pairs U = (0,1,4,5): Lemma F (FIX <= 3), Lemma U (ARC <= 2m, all odd m >= 3),
# Lemma C (FIX >= 3  =>  ARC <= 2m-1); arc = m = V-8 free points (odd m >= 3), by the max-plus chain of chain4.py (z = 4). Usage: python3 -I lemmas.py out.json V [bits]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chain4 as C
V = int(sys.argv[2]); z = 4; bits = C.ROWS4; out = {}
t0 = time.time(); M = C.fix_model(V, z); out['F_max'] = M.maxweight([]); M.close(); out['F_sec'] = round(time.time()-t0, 1)
for name, fixmin, short in (('U', None, 0), ('C', 3, 1), ('C2', 3, 2), ('CONTROL_level2_must_fail', 2, 1), ('CONTROL_U_minus1_must_fail', None, 1)):
    t0 = time.time(); T = C.arc_tables(V, z, 2, bits, fixmin=fixmin)
    r = C.all_lengths(T, 'odd', short, n0=3); r = {k: v for k, v in r.items() if k in ('ok', 'k0', 'n_k0', 'bounds', 'fail_n', 'bound')}
    r['sec'] = round(time.time()-t0, 1); out[name] = r; print(name, json.dumps(r), flush=True)
out.update(V=V, z=z, bits=[list(b) for b in bits]); json.dump(out, open(sys.argv[1], 'w'), indent=1); print('F_max', out['F_max'])
