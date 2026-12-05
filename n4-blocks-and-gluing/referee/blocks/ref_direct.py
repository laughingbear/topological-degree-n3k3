# ref_direct.py -- direct attack on the STATEMENTS (attack points 2, 6, 7): real transfer instances built with my own encoder.
# For each odd V: ask S >= target + 1 (any SAT = counterexample, model saved) and S >= target (SAT = sharp, witness re-evaluated in pure Python
# against every relation predicate and the slot value function, no solver trust needed for SAT answers).
# Usage: python3 -I ref_direct.py NAME backend OUT.jsonl V1 V2 ...     [env XCHECK=1: also compare the maximum with the bundle's tp.maximum]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_core as C
name, backend, out = sys.argv[1:4]; Vs = [int(x) for x in sys.argv[4:]]
U = {'B3': (0, 1, 2), 'B4': (0, 1, 2, 3)}[name]
def target(V): return V - 5 if name == 'B3' else (3 * (V - 6) - 1) // 2
def law(V): b = (V - 3) // 2; h = len(U); return h * b - h * (h - 1) // 2
def verify_model(I, mdl, slots):
    val = lambda v: 1 if mdl[v] else -1
    assert all(pred(tuple(val(v) * s for v, s in terms)) for terms, pred in I.preds)
    return sum(C.Inst.slot_value(tuple(val(v) * s for v, s in terms)) for (_, _, terms) in slots)
for V in Vs:
    t0 = time.time(); I = C.transfer(V, U); slots = [I.slot(u, j) for (u, j) in I.all_slots()]; W = C.Weight(I, slots)
    S = C.Sat(I.clauses, I.n, backend); T = target(V); b = (V - 3) // 2
    assert T == law(V) - (b - 1) and len(slots) == len(U) * (V - 4)
    t1 = time.time(); above = S.solve(W.ge(T + 1)); t2 = time.time(); at = S.solve(W.ge(T)); t3 = time.time()
    rec = {'name': name, 'V': V, 'b': b, 'law': law(V), 'target': T, 'backend': backend, 'nvars': I.n, 'nclauses': len(I.clauses), 'n5': len(I.done5), 'n6': len(I.done6),
           'S>=target+1': 'SAT' if above is not None else 'UNSAT', 'S>=target': 'SAT' if at is not None else 'UNSAT',
           'sec_build': round(t1 - t0, 1), 'sec_above': round(t2 - t1, 1), 'sec_at': round(t3 - t2, 1)}
    if at is not None: rec['witness_value_recomputed'] = verify_model(I, at, slots)
    if above is not None:
        rec['COUNTEREXAMPLE_value'] = verify_model(I, above, slots)
        json.dump({'V': V, 'U': U, 'chi': {','.join(map(str, k)): (1 if above[v] else -1) for k, v in I.ids.items()}}, open(f'logs/COUNTEREXAMPLE_{name}_V{V}.json', 'w'))
    if os.environ.get('XCHECK') == '1':
        sys.path.insert(0, os.environ['BUNDLE_CODE']); import tp
        rec['tp_maximum_transfer'] = tp.maximum(V, U, 'transfer')[0]
    print(json.dumps(rec), flush=True); open(out, 'a').write(json.dumps(rec) + '\n')
