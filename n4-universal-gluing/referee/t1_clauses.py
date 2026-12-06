# t1_clauses.py -- checks on the CODE's clause sets (tp.py of the package) against the referee's independent encoder (refenc.py):
#  A. for several shapes and V: the relation clause sets of tp.py (family T, NOR unset) and of refenc (fam T) are IDENTICAL as sets of
#     clauses over the sorted-4-set variables; same with NOR=1 vs refenc fam G.
#  B. NOR=1 drops every (R) and nothing else: clauses(T) - clauses(G) are exactly the 2*#R5 five-literal clauses; GP and slot clauses unchanged.
#  C. step (iii): the relation clause set of G(A_i) (A_i alone) is a SUBSET of the relation clause set of T(U) for pieces A_i of U
#     (touching, interleaved, wrapping pieces).
#  D. step (iv): the GP clause set of G(A) is mapped to ITSELF by the reorientation of ANY single point d (var -> -var on 4-sets containing d),
#     for every d in Z_V; and the (R) clause set is NOT (so the distance hypothesis of Lemma 17.5 really came from (R)).
#  E. twist split (ii): on 3000 random chi, slot values of u in U's order equal slot values of u in A_i's order evaluated on chi^{D_i}.
import sys, os, random, itertools, json, importlib
sys.path.insert(0, '/home/claude/ref')
import refenc
PK = '/home/claude/ug-pkg/ug-review-2026-12-04/code'
sys.path.insert(0, PK)
import tp

def tp_relation_clauses(V, order, nor):
    tp.DROP = set(range(100000)) if nor else set()
    E = tp.Enc(V, order); F = tp.fixed(V, order)
    for j in range(V): E.relations(set(F) | {j, (j + 1) % V})
    inv = {v: k for k, v in E.vid.items()}
    cls = set()
    for c in E.cl:
        cls.add(frozenset((inv[abs(l)], 1 if l > 0 else -1) for l in c))
    return cls, E

def ref_relation_clauses(V, order, fam):
    E = refenc.RefEnc(V); U = [x % V for x in order]; F = refenc.fixed_block(V, U)
    for j in range(V): E.window_relations(F | {j, (j + 1) % V}, set(U), with_R=(fam == 'T'))
    inv = {v: k for k, v in E.vid.items()}
    return set(frozenset((inv[abs(l)], 1 if l > 0 else -1) for l in c) for c in E.cl), E

out = {}
shapes = [(9, (0, 1, 2)), (11, (0, 1, 2, 3)), (11, (0, 1, 2, 4, 5)), (13, (12, 0, 1, 3, 4)), (11, (0, 2, 4, 1, 3)), (13, (0, 1, 2, 3, 4))]
# A + B
A = {}
for V, U in shapes:
    cT, ET = tp_relation_clauses(V, U, False); cG, EG = tp_relation_clauses(V, U, True)
    rT, _ = ref_relation_clauses(V, U, 'T'); rG, _ = ref_relation_clauses(V, U, 'G')
    diff = cT - cG
    A[f'V{V} U{U}'] = dict(tpT_eq_refT=(cT == rT), tpG_eq_refG=(cG == rG), nT=len(cT), nG=len(cG), G_subset_T=cG <= cT,
                            dropped=len(diff), dropped_all_len5=all(len(c) == 5 for c in diff), n_R5_sets=len(ET.d5), expected_dropped=2 * len(ET.d5),
                            tpG_has_no_len5=all(len(c) != 5 for c in cG))
    print('A/B', V, U, A[f'V{V} U{U}'], flush=True)
out['A_B'] = A
# C: G(A_i) subset of T(U)
C = {}
tests = [(11, [(0, 1, 2), (3, 4, 5)]), (11, [(0, 1), (2, 3), (4, 5)]), (13, [(0, 2, 4), (1, 3)]), (13, [(12, 0, 1), (2, 3, 4)]), (13, [(0, 1, 2, 3), (4, 5, 6)]),
         (13, [(0, 1, 2), (4, 5, 6)]), (11, [(2, 1, 0), (3, 4, 5)]), (13, [(0,), (1, 2, 3), (5,)])]
for V, pieces in tests:
    U = tuple(x for p in pieces for x in p)
    cT, _ = tp_relation_clauses(V, U, False)
    res = []
    for A_ in pieces:
        cG, _ = tp_relation_clauses(V, A_, True); res.append(cG <= cT)
    C[f'V{V} {pieces}'] = res; print('C', V, pieces, res, flush=True)
out['C'] = C
# D: reorientation invariance of the GP clause set of G(A); non-invariance of (R)
def reorient(cls, d):
    return set(frozenset((S, s if d not in S else -s) for S, s in c) for c in cls)
D = {}
for V, A_ in [(9, (0, 1, 2)), (11, (0, 1, 2, 3)), (13, (0, 1, 2, 3, 4)), (11, (0, 1)), (13, (12, 0, 1))]:
    cG, _ = tp_relation_clauses(V, A_, True); cT, _ = tp_relation_clauses(V, A_, False); cR = cT - cG
    gp_inv = all(reorient(cG, d) == cG for d in range(V))
    r_inv = [d for d in range(V) if reorient(cR, d) == cR]
    # also arbitrary subsets D (random 200)
    rng = random.Random(1); ok = True
    for _ in range(50):
        Ds = [d for d in range(V) if rng.random() < 0.5]
        c2 = cG
        for d in Ds: c2 = reorient(c2, d)
        ok &= (c2 == cG)
    D[f'V{V} A{A_}'] = dict(GP_invariant_every_single_point=gp_inv, GP_invariant_50_random_sets=ok, R_invariant_points=r_inv)
    print('D', V, A_, D[f'V{V} A{A_}'], flush=True)
out['D'] = D
# E: twist split on random chi -- evaluate slots directly (no solver): slot_U(u,j)(chi) == slot_{A_i}(u,j)(chi^{D_i})
def eval_slot(V, u, j, N, chi):
    def val(T):
        T = [x % V for x in T]; s = refenc.perm_sign(T) * (-1) ** len(set(T) & set(N)); return s * chi[tuple(sorted(T))]
    g = val((u - 1, u, j, j + 1)); h = val((u + 1, u, j, j + 1)); r0 = val((u - 1, u, u + 1, j)); r1 = val((u - 1, u, u + 1, j + 1))
    if g > 0 and h < 0 and r0 > 0 and r1 < 0: return 1
    if g < 0 and h > 0 and r0 < 0 and r1 > 0: return -1
    return 0
rng = random.Random(7); Eok = True; nE = 0
for V, pieces in tests:
    U = [x for p in pieces for x in p]
    for _ in range(3000 // len(tests)):
        chi = {S: rng.choice((1, -1)) for S in itertools.combinations(range(V), 4)}
        pos = 0
        for A_ in pieces:
            Dset = set(U[:pos]); chiD = {S: ((-1) ** len(set(S) & Dset)) * v for S, v in chi.items()}
            for i, u in enumerate(A_):
                NU = set(U[:pos + i]); NA = set(A_[:i])
                for j in range(2, V - 2):
                    jj = (u + j) % V
                    a = eval_slot(V, u, jj, NU, chi); b = eval_slot(V, u, jj, NA, chiD); nE += 1
                    if a != b: Eok = False
            pos += len(A_)
out['E'] = dict(twist_split_exact=Eok, comparisons=nE); print('E', out['E'])
json.dump(out, open('/home/claude/ref/logs/t1_clauses.json', 'w'), indent=1)
