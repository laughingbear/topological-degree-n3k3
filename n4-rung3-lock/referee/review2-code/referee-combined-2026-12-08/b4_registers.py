# Referee B4, part 2 (P295): registers, joint table, seven-sign potential, minimality — on the chain rebuilt by b4_chain.py.
# Everything here is recomputed with the referee's own code; the potential is CHECKED EDGE BY EDGE, not trusted from a fixpoint.
# Run: python3 b4_registers.py   (after b4_chain.py; ~1 min)
import itertools, collections, os, sys, time
import numpy as np
t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
Z = np.load(os.path.join(here, "b4_chain.npz")); TAU, src, dst, w = Z["TAU"], Z["src"], Z["dst"], Z["w"].astype(np.int64)
NS = 2 * len(TAU); d = 2 * w - 3; NEG = -10 ** 6; J = 10
S6 = list(itertools.combinations((0, 1, 2, 3, 4, J), 4))
names = [''.join('J' if x == J else str(x) for x in S) for S in S6] + ['045J']        # 16 state signs; the last is beta
F = np.zeros((NS, 16), np.int8); F[:, :15] = np.repeat(TAU, 2, axis=0); F[:, 15] = np.tile([1, -1], len(TAU))
indeg = np.bincount(dst, minlength=NS); outdeg = np.bincount(src, minlength=NS)
print(f"states {NS}, entries {len(src)}; in-degree {indeg.min()}..{indeg.max()}, out-degree {outdeg.min()}..{outdeg.max()}")

def push(v, a, b, add):
    out = np.full(NS, NEG, np.int64); np.maximum.at(out, b, v[a] + add); return out

# ---- 1. free-start maxima = L_2(k) ----
f = np.zeros(NS, np.int64); vals = []
for k in range(1, 31): f = push(f, src, dst, w); vals.append(int(f.max()))
L2 = [2 * ((k + 2) // 2) + (k - 1) // 2 for k in range(1, 31)]
print("1. free-start chain maxima k = 1..30:", vals); print("   equal to L_2(k) for k = 1..30:", vals == L2)

# ---- 2. registers: explicit path maxima (lengths 1..60) AND least fixpoint; they must agree ----
def registers(a, b, N=60):
    g = np.zeros(NS, np.int64); O = np.full(NS, NEG, np.int64); E = np.zeros(NS, np.int64)   # E includes the empty window (0)
    for n in range(1, N + 1):
        g = push(g, a, b, d)                              # max doubled excess of an n-step path ending (starting) at the state
        if n % 2: O = np.maximum(O, g)
        else: E = np.maximum(E, g)
    return O, E
def fix(a, b):
    O = np.full(NS, NEG, np.int64); E = np.zeros(NS, np.int64); it = 0
    while True:
        O2 = np.maximum(O, push(E, a, b, d)); E2 = np.maximum(E, push(O, a, b, d)); it += 1
        if (O2 == O).all() and (E2 == E).all(): return O, E, it
        O, E = O2, E2
        assert O.max() <= 50 and E.max() <= 50
Of, Ef = registers(src, dst); Ob, Eb = registers(dst, src)
Of2, Ef2, itf = fix(src, dst); Ob2, Eb2, itb = fix(dst, src)
print(f"2. registers by paths of length <= 60 == least fixpoint: forward {bool((Of == Of2).all() and (Ef == Ef2).all())} ({itf} sweeps),"
      f" backward {bool((Ob == Ob2).all() and (Eb == Eb2).all())} ({itb} sweeps)")
print("   forward  (O,E) counts:", dict(sorted(collections.Counter(zip(Of.tolist(), Ef.tolist())).items())))
print("   backward (O,E) counts:", dict(sorted(collections.Counter(zip(Ob.tolist(), Eb.tolist())).items())))
print("   law O <= 1, E <= 2 at every state:", bool(Of.max() <= 1 and Ef.max() <= 2))
lab = {(-3, 0): 'A', (-1, 0): 'B', (1, 0): 'C', (1, 2): 'D'}
joint = collections.Counter((lab[(a, b)], lab[(c, e)]) for a, b, c, e in zip(Of.tolist(), Ef.tolist(), Ob.tolist(), Eb.tolist()))
print("3. joint (forward, backward) table:")
for x in 'ABCD': print("     ", x, [joint.get((x, y), 0) for y in 'ABCD'])
# which combinations does the law allow?  a window through the state = forward window ending there + backward window starting there
# (the state sits between two columns): odd total = O_f + E_b or E_f + O_b <= 1; even total = O_f + O_b or E_f + E_b <= 2.
V_ = {'A': (-3, 0), 'B': (-1, 0), 'C': (1, 0), 'D': (1, 2)}
allowed = {(x, y) for x in 'ABCD' for y in 'ABCD'
           if max(V_[x][0] + V_[y][1], V_[x][1] + V_[y][0]) <= 1 and max(V_[x][0] + V_[y][0], V_[x][1] + V_[y][1]) <= 2}
print("   law-allowed combinations not realised:", sorted(allowed - set(joint)), "; realised but not allowed:", sorted(set(joint) - allowed))
fwd_fn = collections.defaultdict(set)
for a, b, c, e in zip(Of.tolist(), Ef.tolist(), Ob.tolist(), Eb.tolist()): fwd_fn[(a, b)].add((c, e))
print("   backward pair a function of the forward pair:", all(len(v) == 1 for v in fwd_fn.values()))

# ---- 4. profile classes ----
def profiles(a, b, N=12):
    g = np.zeros(NS, np.int64); cols = [g - g.max()]
    for n in range(N): g = push(g, a, b, w); cols.append(g - g.max())
    return np.stack(cols, 1)
for nm_, (a, b), reg in (("forward", (src, dst), (Of, Ef)), ("backward", (dst, src), (Ob, Eb))):
    P = profiles(a, b); u, inv = np.unique(P, axis=0, return_inverse=True); inv = inv.ravel()
    per = collections.defaultdict(set)
    for c_, o_, e_ in zip(inv.tolist(), reg[0].tolist(), reg[1].tolist()): per[c_].add((o_, e_))
    print(f"4. {nm_} profile classes (n = 0..12): {len(u)}; each inside one register fibre: {all(len(v) == 1 for v in per.values())}")

# ---- 5. least potential on a sign set, with an explicit refutation chain when there is none ----
def pattern(cols):
    k = np.zeros(NS, np.int64)
    for i, c in enumerate(cols): k |= ((F[:, c] > 0).astype(np.int64) << i)
    u, inv = np.unique(k, return_inverse=True); return u, inv.ravel()
def least_potential(cols, want_witness=False):
    """least (O,E) on S-patterns with E >= 0 and O(t) >= E(s)+d, E(t) >= O(s)+d on every entry; None if it exceeds O<=1, E<=2."""
    u, inv = pattern(cols); a, b = inv[src], inv[dst]; n = len(u)
    O = np.full(n, NEG, np.int64); E = np.zeros(n, np.int64)
    for it in range(10000):
        O2 = O.copy(); E2 = E.copy(); np.maximum.at(O2, b, E[a] + d); np.maximum.at(E2, b, O[a] + d)
        if O2.max() > 1 or E2.max() > 2: return None
        if (O2 == O).all() and (E2 == E).all(): return u, inv, O, E
        O, E = O2, E2
    raise RuntimeError("no convergence")
def check_potential(inv, O, E):
    """direct check of the definition on every entry of the chain (no fixpoint involved)."""
    a, b = inv[src], inv[dst]
    return bool((O <= 1).all() and (E >= 0).all() and (E <= 2).all() and (O[b] >= E[a] + d).all() and (E[b] >= O[a] + d).all())
c7 = [names.index(x) for x in ['012J', '023J', '034J', '045J', '0234', '234J', '024J']]
core = c7[:6]
u7, inv7 = pattern(c7)
# candidate labelling built WITHOUT a quotient fixpoint: per pattern, the maximum of the state registers over the fibre
O7 = np.full(len(u7), NEG, np.int64); E7 = np.zeros(len(u7), np.int64); np.maximum.at(O7, inv7, Of); np.maximum.at(E7, inv7, Ef)
print(f"5. seven signs {[names[c] for c in c7]}: {len(u7)} patterns realised")
print("   labelling 'fibre maximum of the forward registers' is a valid potential on all", len(src), "entries:", check_potential(inv7, O7, E7))
res = least_potential(c7)
print("   least quotient potential exists:", res is not None, "; equals the fibre-maximum labelling:",
      res is not None and bool((res[2] == O7).all() and (res[3] == E7).all()))
OL, EL = res[2], res[3]
print("   least quotient potential checked directly on all", len(src), "entries (O <= 1, 0 <= E <= 2, both inequalities):", check_potential(inv7, OL, EL))
print("   its label counts over the 128 patterns:", dict(sorted(collections.Counter(lab[(a, b)] for a, b in zip(OL.tolist(), EL.tolist())).items())))
slack = min(int((OL[inv7[dst]] - EL[inv7[src]] - d).min()), int((EL[inv7[dst]] - OL[inv7[src]] - d).min()))
print("   minimum slack over all entries (0 = tight somewhere):", slack)
print("   full chirotope on {0,2,3,4,J} + chi(012J) + chi(045J) == the seven-sign set:",
      sorted(names[c] for c in c7) == sorted([''.join('J' if x == J else str(x) for x in S) for S in itertools.combinations((0, 2, 3, 4, J), 4)] + ['012J', '045J']))

# ---- 6. six-sign core: no potential, with an explicit, replayable refutation ----
print("6. six-sign core", [names[c] for c in core], ": least potential exists:", least_potential(core) is not None)
def refutation(cols):
    """a chain of real entries e_1..e_m, consecutive ones glued on the S-pattern, along which the forced lower bound
       (start: E >= 0) exceeds O <= 1 or E <= 2.  Found by label-correcting with predecessors; then replayed independently."""
    u, inv = pattern(cols); a, b = inv[src], inv[dst]; n = len(u)
    val = np.full((n, 2), NEG, np.int64); val[:, 1] = 0; pred = {}
    while True:
        changed = False
        for comp_from, comp_to in ((1, 0), (0, 1)):
            cand = val[a, comp_from] + d
            order = np.argsort(cand, kind='stable'); best = np.full(n, NEG, np.int64); arg = np.full(n, -1, np.int64)
            best[b[order]] = cand[order]; arg[b[order]] = order                # last write wins = the maximum
            upd = np.nonzero(best > val[:, comp_to])[0]
            for p in upd.tolist():
                val[p, comp_to] = best[p]; pred[(p, comp_to)] = (int(arg[p]), comp_from); changed = True
                if best[p] > (1, 2)[comp_to]:
                    chain = []; node = (p, comp_to)
                    while node in pred and len(chain) < 500:
                        e, cf = pred[node]; chain.append(e); node = (int(a[e]), cf)
                        if cf == 1 and val[node[0], 1] == 0 and node not in pred: break
                    return chain[::-1], (a, b)
        if not changed: return None, (a, b)
chain, (a, b) = refutation(core)
# independent replay: start with E >= 0 at the first pattern, alternate registers
comp = 1; lo = 0; okglue = all(b[chain[i]] == a[chain[i + 1]] for i in range(len(chain) - 1))
for e in chain: lo += int(d[e]); comp = 1 - comp
print(f"   refutation chain: {len(chain)} real transitions, glued on the six-sign pattern: {okglue}; gains {[int(w[e]) for e in chain]};"
      f" forced {'O' if comp == 0 else 'E'} >= {lo} > {(1, 2)[comp]}: {lo > (1, 2)[comp]}")
print("   consecutive transitions of the chain agree as full states (would be a real path):",
      [bool(dst[chain[i]] == src[chain[i + 1]]) for i in range(len(chain) - 1)])

# ---- 7. interval test ----
def greatest(parity):
    Ou = np.ones(NS, np.int64); Eu = np.full(NS, 2, np.int64)
    while True:
        lowO = np.full(NS, 10 ** 6, np.int64); lowE = np.full(NS, 10 ** 6, np.int64)
        np.minimum.at(lowE, src, Ou[dst] - d)          # E(s) <= O(t) - d
        np.minimum.at(lowO, src, Eu[dst] - d)          # O(s) <= E(t) - d
        Eu2 = np.minimum(Eu, lowE); Ou2 = np.minimum(Ou, lowO)
        if parity: Eu2 = Eu2 - (Eu2 % 2); Ou2 = Ou2 - ((Ou2 - 1) % 2)
        if (Eu2 == Eu).all() and (Ou2 == Ou).all(): return Ou, Eu
        Ou, Eu = Ou2, Eu2
packed = np.zeros(NS, np.int64)
for c in range(16): packed |= ((F[:, c] > 0).astype(np.int64) << c)
for parity in (True, False):
    Ou, Eu = greatest(parity)
    okg = bool((Eu >= 0).all() and (O_ok := (Ou[dst] >= Eu[src] + d)).all() and (Eu[dst] >= Ou[src] + d).all())
    print(f"7. greatest labelling ({'O odd, E even' if parity else 'no parity normalisation'}): valid potential: {okg};"
          f" (O,E) counts {dict(sorted(collections.Counter(zip(Ou.tolist(), Eu.tolist())).items()))};"
          f" least <= greatest everywhere: {bool((Of <= Ou).all() and (Ef <= Eu).all())}")
    for r in range(0, 8):
        hits = []
        for cols in itertools.combinations(range(16), r):
            key = packed & sum(1 << c for c in cols); u, inv = np.unique(key, return_inverse=True); inv = inv.ravel()
            loO = np.full(len(u), NEG); loE = np.full(len(u), NEG); hiO = np.full(len(u), 10 ** 6); hiE = np.full(len(u), 10 ** 6)
            np.maximum.at(loO, inv, Of); np.maximum.at(loE, inv, Ef); np.minimum.at(hiO, inv, Ou); np.minimum.at(hiE, inv, Eu)
            if (loO <= hiO).all() and (loE <= hiE).all(): hits.append(cols)
        if r <= 6:
            print(f"   interval test |S| = {r}: {len(hits)} sets pass", [[names[c] for c in h] for h in hits][:2])
        else:
            pot = [h for h in hits if least_potential(h) is not None]
            print(f"   interval test |S| = 7: {len(hits)} sets pass; of these with a potential: {len(pot)}:", [[names[c] for c in h] for h in pot])

# ---- 8. which signs are indispensable; which 7-sets work; do <= 7 signs determine the forward registers ----
full = list(range(16))
print("8. full 16-sign state carries a potential:", least_potential(full) is not None)
need = [names[c] for c in full if least_potential([x for x in full if x != c]) is None]
print("   signs whose removal from the full state destroys every potential (so every valid set contains them):", need)
print("   core + one more sign, valid ones:", [names[c] for c in full if c not in core and least_potential(core + [c]) is not None])
reg = Of * 10 + Ef; mn = None
for r in range(1, 17):
    for cols in itertools.combinations(range(16), r):
        key = packed & sum(1 << c for c in cols); u, inv = np.unique(key, return_inverse=True); inv = inv.ravel()
        hi = np.full(len(u), -10 ** 9); lo_ = np.full(len(u), 10 ** 9); np.maximum.at(hi, inv, reg); np.minimum.at(lo_, inv, reg)
        if (hi == lo_).all(): mn = (r, [names[c] for c in cols]); break
    if mn: break
print("   smallest sign set that DETERMINES the forward register pair:", mn, f" [{time.time()-t0:.0f}s]")
