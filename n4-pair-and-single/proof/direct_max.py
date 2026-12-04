
# direct_max.py -- Fable 5.2, 2026-12-03.  Consistency data (not part of the proof): exact maxima on the FULL transfer instance with NO
# assumption on any fan (tchain encoder, CaDiCaL, totalizers): S, the three pieces, the pair, and max pair at fixed d = b - w_t.
# Run: python3 -I direct_max.py out.jsonl [Vmax=27] [profile up to V=19]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tri
def row(V, t, profile):
    b = (V - 3) // 2; t0 = time.time(); E = tri.full(V, t); sl, P = tri.pieces(V, t); O = tri.Opt(E); n, m = t - 4, V - t - 3
    allS = P['FIX'] + P['ARC1'] + P['ARC2']; pair = [s for s in allS if s[0] != t]; tf = [s for s in allS if s[0] == t]
    cls = 'even' if (t % 2 == 0 and 6 <= t <= V - 5) else ('odd' if (t % 2 == 1 and 5 <= t <= V - 4) else 'unclaimed')
    pred = {'even': 3 * b - 5, 'odd': 3 * b - 4}.get(cls); mx = O.maximum(allS, hi=3 * b)
    r = {'V': V, 't': t, 'b': b, 'n': n, 'm': m, 'class': cls, 'max_S': mx, '3b - max_S': 3 * b - mx, 'theorem_bound': pred, 'equal': None if pred is None else mx == pred,
         'max_FIX': O.maximum(P['FIX']), 'max_ARC1': O.maximum(P['ARC1']), 'max_ARC2': O.maximum(P['ARC2']), 'tgt(n)': (3 * n + 1) // 2, 'tgt(m)': (3 * m + 1) // 2,
         'max_pair - 2b': O.maximum(pair, hi=2 * b) - 2 * b}
    if profile:
        r['max_pair - 2b at d'] = {}
        for d in range(0, 8):
            a = O.ge(tf, b - d); a2 = O.le(tf, b - d)
            if a is None or a2 is None: continue
            x = O.maximum(pair, a + a2, hi=2 * b); r['max_pair - 2b at d'][str(d)] = None if x is None else x - 2 * b
    r['sec'] = round(time.time() - t0, 1); O.S.delete(); return r
if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); Vmax = int(sys.argv[2]) if len(sys.argv) > 2 else 27; Vprof = int(sys.argv[3]) if len(sys.argv) > 3 else 19
    for V in range(9, Vmax + 1, 2):
        rows = [row(V, t, V <= Vprof) for t in range(4, V - 2)]
        for r in rows: out.write(json.dumps(r) + '\n')
        out.flush(); cl = [r for r in rows if r['class'] != 'unclaimed']
        print('V', V, '| claimed cases', len(cl), '| all equal to the theorem bound:', all(r['equal'] for r in cl), '| unclaimed (t = 4, V-3): 3b - max =', [r['3b - max_S'] for r in rows if r['class'] == 'unclaimed'], flush=True)
