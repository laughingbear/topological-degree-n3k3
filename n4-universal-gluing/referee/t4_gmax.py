# t4_gmax.py -- exact maxima of S_U over the family G(U) (GP only) and T(U) with the referee's encoder; direct attack on G2..G5
# (a maximum above the theorem's bound at any V would refute it). Usage: python3 -I t4_gmax.py OUT.jsonl fam V:U [V:U ...]   fam in T,G
import sys, json, time
sys.path.insert(0, '/home/claude/ref'); import refenc
out, fam = sys.argv[1], sys.argv[2]
bound = {1: lambda b: b, 2: lambda b: 2 * b - 2, 3: lambda b: 2 * b - 1, 4: lambda b: 3 * b - 4, 5: lambda b: 3 * b - 3}
for spec in sys.argv[3:]:
    V, Us = spec.split(':'); V = int(V); U = tuple(int(x) % V for x in Us.split(','))
    t0 = time.time(); E, slots = refenc.build(V, U, fam); b = (V - 3) // 2
    K, model = refenc.maximise(E, [slots[k] for k in slots])
    r = {'V': V, 'U': U, 'fam': fam, 'max': K, 'b': b, 'nGP': E.nGP, 'nR': E.nR, 'nvars': E.n, 'nclauses': len(E.cl), 'sec': round(time.time() - t0, 1)}
    k = len(U)
    if fam == 'G' and k in bound and all((U[i + 1] - U[i]) % V == 1 for i in range(k - 1)):
        r['claimed_bound'] = bound[k](b); r['within_bound'] = K <= r['claimed_bound']; r['sharp'] = K == r['claimed_bound']
    print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
