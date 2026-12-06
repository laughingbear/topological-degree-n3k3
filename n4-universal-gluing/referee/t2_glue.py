# t2_glue.py -- numerical attack on Lemma UG with the referee's own encoder (refenc.py).
# For a shape given as pieces (U ordered piece by piece, internal orders as written):
#   max_T(U)         = exact max of S_U over chi in T(U)
#   tw_i             = exact max over chi in T(U) of piece i's slot sum (twist = all points before u in U's order)   [the sharp test]
#   gmax_i           = exact max over chi in G(A_i) of S_{A_i} (A_i alone, its internal order)
# Lemma UG predicts tw_i <= gmax_i for every i and max_T(U) <= sum_i gmax_i. Any violation refutes it.
# Usage: python3 -I t2_glue.py OUT.jsonl V "0,1,2|3,4,5" ["0,2|1,3" ...]
import sys, json, time
sys.path.insert(0, '/home/claude/ref')
import refenc
out, V = sys.argv[1], int(sys.argv[2])
for spec in sys.argv[3:]:
    t0 = time.time()
    pieces = [tuple(int(x) % V for x in p.split(',')) for p in spec.split('|')]
    U = tuple(x for p in pieces for x in p); assert len(set(U)) == len(U)
    E, slots = refenc.build(V, U, 'T')
    allslots = [slots[k] for k in slots]
    mT, _ = refenc.maximise(E, allslots)
    detail = []
    for A in pieces:
        tw, _ = refenc.maximise(E, [slots[(u, j)] for (u, j) in slots if u in A])
        EG, sG = refenc.build(V, A, 'G')
        g, _ = refenc.maximise(EG, [sG[k] for k in sG])
        detail.append({'piece': A, 'twisted_max_in_T(U)': tw, 'max_G(piece)': g, 'ok': tw <= g})
    bound = sum(d['max_G(piece)'] for d in detail)
    r = {'V': V, 'pieces': pieces, 'max_T(U)': mT, 'UG_bound': bound, 'pieces': detail, 'ok': all(d['ok'] for d in detail) and mT <= bound,
         'b': (V - 3) // 2, 'nR': E.nR, 'nGP': E.nGP, 'sec': round(time.time() - t0, 1)}
    print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
