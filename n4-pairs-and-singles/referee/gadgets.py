"""Referee's independent formulation of the L* gadgets SS and SA and of Lemma F, with three exact backends.

A *term list* describes a gadget as a sum, over states (orderings), of
   slot terms  (y, j, N)                : value +1 / -1 / 0 by Lemma M in chi^N
   phi terms   (sign, bracket tuple, N) : sign * [bracket > 0 in chi^N]   (phi in units of 1/2 -> we scale everything by 2)
We maximise  2 * (sum over states)  over ALL sign functions (pattern level), as an integer.
Per-ordering average = max / (2 * number of states).

Backends: (1) HiGHS MILP (scipy.optimize.milp), (2) OR-tools CP-SAT, (3) exact brute force (SS directly; SA split on the
two brackets shared by the z-part and the P-part).  None of them uses the bundle's code.
"""
import itertools, numpy as np
from lemmam import perm_sign

def win(piece, V):
    return sorted({(c + d) % V for c in piece for d in range(-2, 3)}, key=lambda v: (v - piece[0]) % V)

def lit(T, N, V):
    """(sorted 4-set, sign) such that bracket [T] in chi^N = sign * chi(sorted set)"""
    T = tuple(t % V for t in T)
    s = perm_sign(T) * (-1) ** len(set(T) & set(N))
    return tuple(sorted(T)), s

def slot_lits(y, j, N, V):
    """four literals (S, s) whose conjunction 'chi(S) == s' makes the slot +1; all reversed makes it -1"""
    p = lit((y - 1, y, j, j + 1), N, V)
    q = lit((y, y + 1, j, j + 1), N, V)
    t1 = lit((y - 1, y, j + 1, y + 1), N, V)
    t0 = lit((y - 1, y, j, y + 1), N, V)
    return [p, q, t1, (t0[0], -t0[1])]

def region_edges(z, other_win, V):
    ow = sorted(other_win, key=lambda v: (v - z) % V)       # along z's fan direction
    return [ow[i] for i in range(len(ow) - 1)], ow[0], ow[-1]

def single_row_terms(z, other_win, N, V):
    """z's slots with edge inside other_win, plus phi(exit) - phi(entry); phi(v) = 1/2 [r_v > 0], r_v = [z-1, z, z+1, v]"""
    edges, entry, exit_ = region_edges(z, other_win, V)
    slots = [(z, j, N) for j in edges]
    phis = [(+1, lit((z - 1, z, z + 1, exit_), N, V)), (-1, lit((z - 1, z, z + 1, entry), N, V))]
    return slots, phis

def pair_row_terms(P, other_win, Nbase, first, V):
    """slots of both fans of P with edge inside other_win, internal order: P[first] listed first"""
    u0, u1 = P[first], P[1 - first]
    ow = set(other_win); slots = []
    for u, N in ((u0, Nbase), (u1, tuple(sorted(Nbase + (u0,))))):
        for d in range(2, V - 2):
            j = (u + d) % V
            if j in ow and (j + 1) % V in ow:
                slots.append((u, j, N))
    return slots

def gadget_SS(V, z, z2):
    states = []
    for zfirst in (True, False):
        N1 = () if zfirst else (z2,); N2 = (z,) if zfirst else ()
        s1, p1 = single_row_terms(z, win((z2,), V), N1, V)
        s2, p2 = single_row_terms(z2, win((z,), V), N2, V)
        states.append((s1 + s2, p1 + p2))
    return states

def gadget_SA(V, z, P, parts=('z', 'P')):
    states = []
    for zfirst in (True, False):
        Nz = () if zfirst else tuple(sorted(P)); NP = (z,) if zfirst else ()
        for first in (0, 1):
            slots, phis = [], []
            if 'z' in parts:
                s, p = single_row_terms(z, win(P, V), Nz, V); slots += s; phis += p
            if 'P' in parts:
                slots += pair_row_terms(P, win((z,), V), NP, first, V)
            states.append((slots, phis))
    return states

def lemmaF_terms(V, z, j, N, reversed_phi=False):
    """slot (z, j) + phi(j+1) - phi(j): claim <= 1/2"""
    sgn = -1 if reversed_phi else 1
    return [([(z, j, N)], [(+sgn, lit((z - 1, z, z + 1, j + 1), N, V)), (-sgn, lit((z - 1, z, z + 1, j), N, V))])]

# ---------- flatten ----------
def flatten(states, V):
    """-> (list of 4-sets, list of slot literal-quadruples, list of (coef, S, s)), objective scaled by 2"""
    sets = {}
    def idx(S):
        if S not in sets: sets[S] = len(sets)
        return sets[S]
    slots = []; phis = []
    for sl, ph in states:
        for (y, j, N) in sl:
            slots.append([(idx(S), s) for (S, s) in slot_lits(y, j, N, V)])
        for (c, (S, s)) in ph:
            phis.append((c, idx(S), s))
    return list(sets), slots, phis

# ---------- backend 1: HiGHS MILP ----------
def max_milp(states, V):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sets, slots, phis = flatten(states, V)
    nx = len(sets); ns = len(slots)
    # variables: x_0..x_{nx-1} (bracket positive), then sp_k, sm_k for each slot
    nv = nx + 2 * ns
    c = np.zeros(nv)
    rows = []; lo = []; hi = []
    def litexpr(i, s):   # [chi(S) == s] as (coef on x_i, const)
        return (1.0, 0.0) if s > 0 else (-1.0, 1.0)
    for k, quad in enumerate(slots):
        sp = nx + 2 * k; sm = sp + 1
        c[sp] += 2.0; c[sm] -= 2.0                        # objective scaled by 2
        # sp <= [lit] for each of the 4 lits ; sm >= sum[-lit] - 3  (sm forced to 1 when all reversed)
        for (i, s) in quad:
            a, b = litexpr(i, s)
            r = np.zeros(nv); r[sp] = 1; r[i] = -a; rows.append(r); lo.append(-np.inf); hi.append(b)       # sp - a x <= b
        # sm >= sum_t [lit_t reversed] - 3 = sum_t (a_t x + b_t) - 3   ->   sm - sum a_t x >= sum b_t - 3
        r = np.zeros(nv); r[sm] = 1; const = 0.0
        for (i, s) in quad:
            a, b = litexpr(i, -s); r[i] = -a; const += b
        rows.append(r); lo.append(const - 3); hi.append(np.inf)
    for (coef, i, s) in phis:
        a, b = litexpr(i, s); c[i] += coef * a             # objective (scaled by 2): coef * [lit]  -> 2 * coef/2... phi=1/2[lit], x2 -> coef*[lit]
    const_obj = sum(coef * litexpr(i, s)[1] for (coef, i, s) in phis)
    A = np.array(rows)
    res = milp(-c, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(nv), bounds=Bounds(0, 1))
    assert res.status == 0, res.message
    return int(round(-res.fun + const_obj))

# ---------- backend 2: CP-SAT ----------
def max_cpsat(states, V, workers=2):
    from ortools.sat.python import cp_model
    sets, slots, phis = flatten(states, V)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f'x{i}') for i in range(len(sets))]
    obj = []
    def L(i, s): return x[i] if s > 0 else x[i].Not()
    for k, quad in enumerate(slots):
        sp = m.NewBoolVar(f'p{k}'); sm = m.NewBoolVar(f'm{k}')
        m.AddBoolAnd([L(i, s) for (i, s) in quad]).OnlyEnforceIf(sp)
        m.AddBoolOr([L(i, s) for (i, s) in quad]).OnlyEnforceIf(sm.Not())      # sm = 1 if all reversed
        obj += [2 * sp, -2 * sm]
    for (coef, i, s) in phis:
        obj.append(coef * L(i, s))
    m.Maximize(sum(obj))
    sol = cp_model.CpSolver(); sol.parameters.num_workers = workers
    st = sol.Solve(m); assert st == cp_model.OPTIMAL
    return int(round(sol.ObjectiveValue()))

# ---------- backend 3: brute force ----------
def eval_all(states, V, var_sets=None):
    """vectorised evaluation of 2*(sum over states) for ALL assignments of the involved 4-sets (<= ~24 of them)"""
    sets, slots, phis = flatten(states, V)
    n = len(sets); assert n <= 26, n
    N = 1 << n
    bits = np.arange(N, dtype=np.int64)
    def xs(i): return ((bits >> i) & 1).astype(np.int8)       # 1 = positive
    def litv(i, s): return xs(i) if s > 0 else 1 - xs(i)
    tot = np.zeros(N, dtype=np.int16)
    for quad in slots:
        pos = np.ones(N, dtype=np.int8); neg = np.ones(N, dtype=np.int8)
        for (i, s) in quad:
            pos &= litv(i, s); neg &= litv(i, -s)
        tot += 2 * (pos.astype(np.int16) - neg.astype(np.int16))
    for (coef, i, s) in phis:
        tot += coef * litv(i, s).astype(np.int16)
    return sets, tot

def max_brute_SS(V, z, z2):
    sets, tot = eval_all(gadget_SS(V, z, z2), V)
    return int(tot.max()), len(sets)

def max_brute_SA(V, z, P):
    """exact: max over the shared brackets of (max z-part + max P-part)"""
    stz = gadget_SA(V, z, P, parts=('z',)); stP = gadget_SA(V, z, P, parts=('P',))
    setsz, totz = eval_all(stz, V); setsP, totP = eval_all(stP, V)
    shared = [S for S in setsz if S in setsP]
    iz = [setsz.index(S) for S in shared]; iP = [setsP.index(S) for S in shared]
    bz = np.arange(len(totz)); bP = np.arange(len(totP))
    best = -10**9
    for assign in itertools.product((0, 1), repeat=len(shared)):
        mz = np.ones(len(totz), bool); mP = np.ones(len(totP), bool)
        for a, i, k in zip(assign, iz, iP):
            mz &= ((bz >> i) & 1) == a; mP &= ((bP >> k) & 1) == a
        best = max(best, int(totz[mz].max()) + int(totP[mP].max()))
    return best, len(setsz), len(setsP), shared

if __name__ == '__main__':
    import time
    V = 21
    print('--- Lemma F (every slot, both twists, V=13; also reversed potential) ---')
    worst = -9; worst_rev = -9
    for Vf in (13,):
        for z in (0, 5, Vf - 1):
            for d in range(2, Vf - 2):
                for N in ((), ((z + 7) % Vf,)):
                    st = lemmaF_terms(Vf, z, (z + d) % Vf, N); _, tot = eval_all(st, Vf); worst = max(worst, int(tot.max()))
                    st = lemmaF_terms(Vf, z, (z + d) % Vf, N, True); _, tot = eval_all(st, Vf); worst_rev = max(worst_rev, int(tot.max()))
    print(f'max of 2*(slot + phi(j+1) - phi(j)) over all patterns = {worst} (claim: 1);  reversed potential: {worst_rev}')
    print('--- SS(0,10), V=21 ---')
    st = gadget_SS(V, 0, 10)
    t = time.time(); b, n = max_brute_SS(V, 0, 10); print(f'brute force over {n} brackets: max 2*sum = {b} -> per ordering {b/4}  ({time.time()-t:.1f}s)')
    t = time.time(); print('MILP:', max_milp(st, V), f'({time.time()-t:.1f}s)')
    t = time.time(); print('CP-SAT:', max_cpsat(st, V), f'({time.time()-t:.1f}s)')
    print('--- SA(0,(9,10)), V=21 ---')
    st = gadget_SA(V, 0, (9, 10))
    t = time.time(); b, nz, nP, sh = max_brute_SA(V, 0, (9, 10)); print(f'brute force: z-part {nz} brackets, P-part {nP}, shared {sh}: max 2*sum = {b} -> per ordering {b/8}  ({time.time()-t:.1f}s)')
    t = time.time(); print('MILP:', max_milp(st, V), f'({time.time()-t:.1f}s)')
    t = time.time(); print('CP-SAT:', max_cpsat(st, V), f'({time.time()-t:.1f}s)')
    for parts in (('z',), ('P',)):
        st = gadget_SA(V, 0, (9, 10), parts); print(f'  SA part {parts}: MILP {max_milp(st, V)} -> per ordering {max_milp(st, V)/8}')
