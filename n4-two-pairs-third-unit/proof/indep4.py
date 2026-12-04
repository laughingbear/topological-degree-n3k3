
# indep4.py -- Fable 5.2, 2026-12-03. Order-type independence + second solver: recompute every table of a class certificate
# (a) fully at (V,z) = (27,13), third step of the arc, with Glucose 4; (b) the end vectors on the shortest instance of the arc
# (arc with exactly `start` points, the other arc 2 or 3 points). All must equal the certificate's tables. Also Lemma U tables and max FIX.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chain4 as c4

def jload(p):
    import gzip
    if not os.path.exists(p) and os.path.exists(p + '.gz'): p = p + '.gz'
    return json.load(gzip.open(p, 'rt') if p.endswith('.gz') else open(p))

def main(cert, out):
    t0 = time.time(); C = jload(cert); st = {1: C['starts'][0], 2: C['starts'][1]}; V, z = 27, 13; bad = []; n_ok = 0
    M = c4.fix_model(V, z, 'glucose4'); assert M.maxweight([]) == 3; M.close()
    U0 = {a: c4.arc_tables(21, 10, a, c4.ROWS4) for a in (1, 2)}
    for a in (1, 2): assert c4.arc_tables(V, z, a, c4.ROWS4, [], c4.arc_points(V, z, a)[2], 'glucose4') == U0[a], 'U'
    for i, c in enumerate(C['cases']):
        a = c['arc']; bits = [tuple(b) for b in c['bits']]; cube = [(tuple(f), s) for f, s in c['cube']]; T = c['tables']
        T2 = c4.arc_tables(V, z, a, bits, cube, c4.arc_points(V, z, a)[2], 'glucose4')
        s = st[a]; o = 2 if s % 2 else 3; Vs = s + o + 8; zs = s + 4 if a == 1 else o + 4
        pts = c4.arc_points(Vs, zs, a); ed = c4.arc_edges(Vs, zs, a); assert len(pts) == s
        Ls = c4.end_vector(Vs, zs, pts[0], ed[0], bits, cube, 'glucose4'); Rs = c4.end_vector(Vs, zs, pts[-1], ed[-1], bits, cube, 'glucose4')
        if T2 == T and Ls == T['L'] and Rs == T['R']: n_ok += 1
        else: bad.append(i); print('MISMATCH case', i, T2 == T, Ls == T['L'], Rs == T['R'], flush=True)
        if i % 20 == 0: print(i, 'ok', n_ok, round(time.time()-t0, 1), flush=True)
    json.dump({'starts': C['starts'], 'cases': len(C['cases']), 'equal': n_ok, 'mismatch': bad, 'seconds': round(time.time()-t0, 1)}, open(out, 'w'))
    print('INDEP DONE', C['starts'], 'cases', len(C['cases']), 'equal', n_ok, 'mismatch', len(bad), round(time.time()-t0, 1), flush=True)
if __name__ == '__main__': main(sys.argv[1], sys.argv[2])
