# t7_shift.py -- shift invariance (Lemma 17.4) for the family G: the map x -> x+t on Z_V, in sorted-label variables var(S) -> sigma(S)*var(S+t)
# with sigma(S) = (-1)^{#(ordered pairs of S whose cyclic order is reversed by the relabelling)} (= -1 iff exactly one or three... computed
# directly as the permutation sign between the shifted tuple and its sorted order), carries the GP clause set of G(A) to that of G(A+t) and the
# slot literal tuples (g, h, r0, r1 with twist) of A to those of A+t. Checked as EQUALITY of clause sets / literal tuples for several A, t, V.
# Then the maxima: max_G S_A for rotated runs equals the value at 0 (own encoder, small V).
import sys, json, itertools
sys.path.insert(0, '/home/claude/ref'); import refenc
def rel_clauses(V, A):
    E = refenc.RefEnc(V); U = [x % V for x in A]; F = refenc.fixed_block(V, U)
    for j in range(V): E.window_relations(F | {j, (j + 1) % V}, set(U), with_R=False)
    inv = {v: k for k, v in E.vid.items()}
    cls = set(frozenset((inv[abs(l)], 1 if l > 0 else -1) for l in c) for c in E.cl)
    slots = {}
    for i, u in enumerate(U):
        for j in E.fan_slots(u):
            lits = E.slot_lits(u, j, set(U[:i])); slots[(u, j)] = tuple((inv[abs(l)], 1 if l > 0 else -1) for l in lits)
    return cls, slots
def shift_lit(S, s, t, V):
    """image of the literal (sorted S, sign s) under x -> x+t: the ordered tuple S+t has sign perm_sign relative to its sorted version."""
    T = [(x + t) % V for x in S]; return (tuple(sorted(T)), s * refenc.perm_sign(T))
out = {}
for V, A, t in [(13, (0, 1, 2), 1), (13, (0, 1, 2), 12), (13, (0, 1, 2), 5), (15, (0, 1, 2, 3), 13), (15, (0, 1, 2, 3, 4), 11), (11, (0, 1), 10), (13, (0, 1, 2), 11)]:
    c0, s0 = rel_clauses(V, A); c1, s1 = rel_clauses(V, tuple((a + t) % V for a in A))
    c0s = set(frozenset(shift_lit(S, s, t, V) for S, s in c) for c in c0)
    s0s = {((u + t) % V, (j + t) % V): tuple(shift_lit(S, s, t, V) for S, s in lits) for (u, j), lits in s0.items()}
    r = {'relations_equal': c0s == c1, 'slot_literals_equal': s0s == s1, 'nGP_clauses': len(c0)}
    out[f'V{V} A{A} t{t}'] = r; print(V, A, t, r, flush=True)
# maxima of rotated runs
mx = {}
for V, A in [(11, (0, 1, 2)), (11, (0, 1, 2, 3)), (13, (0, 1, 2, 3, 4)), (11, (0, 1))]:
    vals = {}
    for t in (0, 3, V - 2, V - 1):
        B = tuple((a + t) % V for a in A); E, slots = refenc.build(V, B, 'G'); vals[t] = refenc.maximise(E, [slots[k] for k in slots])[0]
    mx[f'V{V} A{A}'] = vals; print('max_G rotated', V, A, vals, flush=True)
out['maxima_rotated'] = mx
json.dump(out, open('/home/claude/ref/logs/t7_shift.json', 'w'), indent=1)
