# P247/P248 (2026-12-07): the rung-2 column chain (max-plus). See prereg11.txt P247 for the definition.
# Abstract labels: 0,1,2,3,4,5 real anchor vertices (5 = row-4 vertex), J = 10 (column j), K = 11 (j+1); sorted order 0<..<5<J<K.
# Run: python p247_chain.py            (builds the chain, prints Value(V) for V = 10..16 and Value(n) for n = 0..40)
import sys, os, itertools, time, json, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p229_edge_king import chi_factory, gp_clauses
from pysat.solvers import Cadical153

J, K = 10, 11
A6 = (0, 1, 2, 3, 4, J)            # state points
A7 = (0, 1, 2, 3, 4, J, K)         # transition points
S6 = (0, 1, 2, 3, 4, 5)            # start state points (real vertex 5 plays J)
S7 = (0, 1, 2, 3, 4, 5, 6)         # start transition (6 plays K)

def sink_value(chi, G):
    """signed sink of facet G (sorted tuple) at vertex 0, eps = +1: chi(G) if all four 0-substitutions have chi = -chi(G), else 0."""
    g = chi(G)
    return g if all(chi(G[:a] + (0,) + G[a + 1:]) == -g for a in range(4)) else 0

def enumerate_6(pts):
    var, chi = chi_factory(pts); out = []
    with Cadical153(bootstrap_with=gp_clauses(pts, chi)) as so:
        while so.solve():
            m = so.get_model(); key = tuple(1 if m[v - 1] > 0 else -1 for S, v in sorted(var.items()))
            out.append(key); so.add_clause([-m[v - 1] for v in var.values()])
    return out, var

def build(verbose=True):
    t0 = time.time()
    states, var6 = enumerate_6(A6); idx = {s: i for i, s in enumerate(states)}; keys6 = sorted(var6)
    if verbose: print(f"P247: {len(states)} six-point chirotopes  [{time.time()-t0:.0f}s]", flush=True)
    var7, chi7 = chi_factory(A7); gp7 = gp_clauses(A7, chi7); keys7 = sorted(var7)
    old = [S for S in keys7 if K not in S]; new = [S for S in keys7 if K in S]
    # restriction of a 7-point model to {0..4,K} relabelled K -> J
    def restrict_K(val):
        return tuple(val[tuple(sorted((K if x == J else x) for x in S))] for S in keys6)
    cellsJK = [(i, i + 1, J, K) for i in (1, 2, 3)]
    M = {}                                  # (s, beta, s', beta') -> max weight
    nE = 0
    for s, key in enumerate(states):
        ass = [var7[S] if v > 0 else -var7[S] for S, v in zip(keys6, key)]
        with Cadical153(bootstrap_with=gp7) as so:
            while so.solve(assumptions=ass):
                m = so.get_model(); val = {S: (1 if m[var7[S] - 1] > 0 else -1) for S in keys7}
                chi = lambda t: val[tuple(sorted(t))] * (1 if _even(t) else -1)
                w123 = sum(sink_value(chi, G) for G in cellsJK)
                s2 = idx[restrict_K(val)]; c04JK = val[(0, 4, J, K)]; nE += 1
                for beta in (1, -1):
                    for beta2 in (1, -1):
                        w = w123 + (1 if (c04JK == 1 and beta == 1 and beta2 == -1) else 0)
                        k = (s, beta, s2, beta2)
                        if M.get(k, -99) < w: M[k] = w
                so.add_clause([-m[var7[S] - 1] for S in new])
        if verbose and (s + 1) % 500 == 0: print(f"  ... state {s+1}/{len(states)}, {nE} extensions so far  [{time.time()-t0:.0f}s]", flush=True)
    if verbose: print(f"P247: transitions: {nE} seven-point chirotopes, {len(M)} state-to-state entries  [{time.time()-t0:.0f}s]", flush=True)
    # start: tau_5 on {0..5}; cells (1,3), (1,4), (2,4) from tau_5; column 5 via extension by 6 (cells (1,5), (2,5), (3,5)); beta_6 = chi(0,4,5,6)
    var_s7, chi_s7 = chi_factory(S7); gp_s7 = gp_clauses(S7, chi_s7); keys_s7 = sorted(var_s7)
    keys_s6 = sorted(itertools.combinations(S6, 4)); new_s = [S for S in keys_s7 if 6 in S]
    starts6, _ = enumerate_6(S6)
    start = {}
    for key in starts6:
        ass = [var_s7[S] if v > 0 else -var_s7[S] for S, v in zip(keys_s6, key)]
        with Cadical153(bootstrap_with=gp_s7) as so:
            while so.solve(assumptions=ass):
                m = so.get_model(); val = {S: (1 if m[var_s7[S] - 1] > 0 else -1) for S in keys_s7}
                chi = lambda t: val[tuple(sorted(t))] * (1 if _even(t) else -1)
                w = sum(sink_value(chi, G) for G in [(1, 2, 3, 4), (1, 2, 4, 5), (2, 3, 4, 5), (1, 2, 5, 6), (2, 3, 5, 6), (3, 4, 5, 6)])
                s2 = idx[tuple(val[tuple(sorted((6 if x == J else x) for x in S))] for S in keys6)]; beta2 = val[(0, 4, 5, 6)]
                if start.get((s2, beta2), -99) < w: start[(s2, beta2)] = w
                so.add_clause([-m[var_s7[S] - 1] for S in new_s])
    if verbose: print(f"P247: start vector: {len(start)} reachable states after column 5, max {max(start.values())}  [{time.time()-t0:.0f}s]", flush=True)
    pickle.dump(dict(states=states, M=M, start=start), open("p247_chain.pkl", "wb"))
    return states, M, start

def _even(t):
    inv = sum(1 for a in range(len(t)) for b in range(a + 1, len(t)) if t[a] > t[b]); return inv % 2 == 0

def values(M, start, nmax):
    adj = {}
    for (s, b, s2, b2), w in M.items(): adj.setdefault((s, b), []).append(((s2, b2), w))
    v = dict(start); out = [max(v.values())]
    for n in range(1, nmax + 1):
        nv = {}
        for st, val in v.items():
            for st2, w in adj.get(st, ()):
                if nv.get(st2, -99) < val + w: nv[st2] = val + w
        v = nv; out.append(max(v.values()))
    return out

if __name__ == "__main__":
    states, M, start = build()
    vals = values(M, start, 40)
    print("P247: Value(V) for V = 10, 12, 14, 16 (n = V - 7 transitions):", [vals[V - 7] for V in (10, 12, 14, 16)], "law:", [6, 9, 12, 15], flush=True)
    print("P248: Value(n), n = 0..40:", vals, flush=True)
    pred = [(3 * n + 3) // 2 for n in range(41)]
    print("P248: floor((3n+3)/2):     ", pred, flush=True)
    print("P248: differences Value(n) - pred:", [a - b for a, b in zip(vals, pred)], flush=True)
    json.dump(dict(values=vals, pred=pred), open("p248_values.json", "w"))
