# add: every triple T inside U, from every base N:  Phi(N+T) - Phi(N) >= pattern deficit of T (survey value; a "lemma to prove")
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import itertools, sys, collections
from phi import minphi
from gtab import types, load, canon
def run(V, h, k=3, show=8):
    b = (V - 3) // 2; sv = load(V, h); need = h * (h - 1) // 2; c = collections.Counter(); gaps = []
    small = {}
    for kk in range(3, k + 1):
        d = load(V, kk)
        for T, val in d.items(): small[T] = val
    small[canon((0, 1, 2), V)] = b + 1
    for U in types(V, h):
        def extra(add, idx):
            for kk in range(3, k + 1):
                for T in itertools.combinations(U, kk):
                    dl = small.get(canon(T, V))
                    if dl is None: continue
                    rest = [z for z in U if z not in T]
                    for r in range(len(rest) + 1):
                        for cc in itertools.combinations(rest, r):
                            N = frozenset(cc); add([(N | set(T), 1), (N, -1)], dl)
        m, _ = minphi(V, U, extra=extra); d = sv.get(U); c['classes'] += 1; c['lemmas give depth law'] += m >= need
        if d is not None:
            c['survey says depth law'] += d >= need; c['lemma bound = survey'] += m == d; c['ERROR'] += m > d
            if m < need <= d: gaps.append((U, m))
    print(f'V={V} h={h} need {need}, with all sub-{k}-set bounds: {dict(c)}; still missing: {gaps[:show]}{" ..." if len(gaps) > show else ""}', flush=True)
if __name__ == "__main__":
    for V in (11, 13, 15):
        run(V, 4); run(V, 5); run(V, 5, k=4)
