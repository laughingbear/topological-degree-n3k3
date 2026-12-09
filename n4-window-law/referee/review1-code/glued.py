"""Referee's own implementation of the S-glued window test (Part C2), written from the description in README C2 / p297 header:
k one-column windows c_0..c_{k-1} of rows 1..R, each satisfying the relations of F_R + the two special sets for its own column pair;
consecutive windows share ONLY the signs of S (4-sets on {0..R+1, J}, J = the junction column vertex); every other sign of a
window is private to it (anchor signs not in S: one private copy per window; junction signs not in S: one copy on each side).
glued_max(R, k, S) = exact maximum of the total gain over such chains, by SAT with increasing bound.
Soundness of 'violation => no potential on S': a potential (O,E) on S-patterns with O(tau) >= E(sigma)+2w-(j+1), E(tau) >= max(0,
O(sigma)+2w-(j+1)), O <= j-1, E <= 2(j-1) for every real window (sigma, tau, w) bounds every S-glued chain by the law L_j(k):
the chain is a path in the same edge set, so a chain above the law contradicts the existence of such a potential.
"""
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(__file__))
from myprop import psign, cell_tuples
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

J = 10  # junction placeholder in the names of S

def names_to_sets(ns):
    return [tuple(J if ch == 'J' else int(ch) for ch in n) for n in ns]

def law(j, k):
    return j * ((k + 2) // 2) + (k - 1) // 2

def window_relations(R, c, shapes=True):
    rows = list(range(R + 1))
    sixes = set()
    for n in (4, 5, 6):
        for rs in itertools.combinations(rows, n):
            for cs in itertools.combinations((c, c + 1), 6 - n):
                sixes.add(tuple(sorted(rs + cs)))
    if shapes:
        sixes.add(tuple(sorted((0, 1, R, R + 1, c, c + 1)))); sixes.add(tuple(sorted((0, R - 1, R, R + 1, c, c + 1))))
    rels = set()
    for six in sixes:
        for sig in itertools.combinations(six, 2):
            rels.add((sig, tuple(x for x in six if x not in sig)))
    return sorted(rels)

def build(R, k, S, bound, shapes=True):
    j = R // 2; c0 = R + 2
    Sset = set(tuple(sorted(s)) for s in S)
    pool = IDPool()
    def owner(T, c):
        """variable key of the sign of sorted 4-set T as seen from window c (column pair (c, c+1))"""
        has_c, has_c1 = c in T, (c + 1) in T
        if has_c and has_c1:
            return (T, ('win', c))
        if has_c:
            canon = tuple(sorted(J if x == c else x for x in T))
            return (T, None) if canon in Sset else (T, ('right-of-junction', c))
        if has_c1:
            canon = tuple(sorted(J if x == c + 1 else x for x in T))
            return (T, None) if canon in Sset else (T, ('left-of-junction', c + 1))
        return (T, None) if T in Sset else (T, ('anchor', c))
    cnf = []
    glits = []
    for w in range(k):
        c = c0 + w
        def lit(t, s=1):
            T = tuple(sorted(t)); return pool.id(owner(T, c)) * psign(t) * s
        for sig, rest in window_relations(R, c, shapes):
            a, b, cc, d = rest
            Tm = [((sig + (a, b)), (sig + (cc, d)), 1), ((sig + (a, cc)), (sig + (b, d)), -1), ((sig + (a, d)), (sig + (b, cc)), 1)]
            for e in (1, -1):
                for sa in (1, -1):
                    for sb in (1, -1):
                        for sc in (1, -1):
                            cl = []
                            for (x, y, kk), s in zip(Tm, (sa, sb, sc)):
                                cl.append(-lit(x, s)); cl.append(-lit(y, e * kk * s))
                            cnf.append(cl)
        for r in range(1, R + 1):
            G, subs = cell_tuples(R, r, w)
            p = pool.id(('p', w, r)); m = pool.id(('m', w, r))
            conj = [lit(G, 1)] + [lit(x, -1) for x in subs]
            for l in conj: cnf.append([-p, l])
            cnf.append([p] + [-l for l in conj])
            conj2 = [lit(G, -1)] + [lit(x, 1) for x in subs]
            for l in conj2: cnf.append([-m, l])
            cnf.append([m] + [-l for l in conj2])
            glits += [p, -m]
    card = CardEnc.atleast(lits=glits, bound=bound + R * k, vpool=pool, encoding=EncType.seqcounter)
    cnf += card.clauses
    return cnf

def glued_max(R, k, S, kmax_extra=6, shapes=True):
    j = R // 2; Lk = law(j, k); best = None
    for bound in range(Lk, Lk + kmax_extra + 1):
        cnf = build(R, k, S, bound, shapes)
        with Cadical153(bootstrap_with=cnf) as so:
            sat = so.solve()
        if sat:
            best = bound
        else:
            if best is None:
                best = f"<{bound}"
            break
    return Lk, best

CORE13 = names_to_sets(['0123', '012J', '016J', '017J', '023J', '034J', '045J', '0567', '056J', '067J', '123J', '456J', '567J'])
S23a = CORE13 + names_to_sets(['0234', '0236', '0245', '0246', '026J', '0345', '0456', '046J', '234J', '345J'])
A37 = [tuple(s) for s in itertools.combinations(sorted([0, 2, 3, 4, 5, 6, J]), 4)] + [(0, 1, 2, J), (0, 6, 7, J)]
FULL6 = [tuple(s) for s in itertools.combinations(list(range(8)) + [J], 4)]

if __name__ == "__main__":
    what = sys.argv[1]
    R = 6
    if what == 'onesign':
        # (ii) indispensability: S = all 126 state signs minus one, at k = 3 and k = 5, for the 13 core signs
        for s in CORE13:
            t = time.time()
            res = {}
            for k in (3, 5):
                Lk, best = glued_max(R, k, [x for x in FULL6 if x != s])
                res[k] = (Lk, best)
            nm = ''.join('J' if v == J else str(v) for v in s)
            print(f"one-sign test, S = all but {nm}: k=3 law {res[3][0]} glued max {res[3][1]}; k=5 law {res[5][0]} glued max {res[5][1]}  [{time.time()-t:.0f}s]", flush=True)
    elif what == 'full':
        for k in (3, 5):
            print("full state (126 signs) glued, k =", k, glued_max(R, k, FULL6))
    elif what == 'sets':
        for nm, S in (("core13", CORE13), ("A37", A37), ("S23a", S23a)):
            for k in (3, 5, 7):
                t = time.time(); print(f"{nm} (|S|={len(S)}) k={k}: (law, glued max) = {glued_max(R, k, S)} [{time.time()-t:.0f}s]", flush=True)
    elif what == 'rung2':
        S7 = names_to_sets(['012J', '023J', '034J', '045J', '0234', '234J', '024J'])
        for k in (3, 5, 7):
            print("rung 2 control (no special sets), 7-set, k =", k, glued_max(4, k, S7, shapes=False))
