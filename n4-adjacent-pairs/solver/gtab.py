import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import itertools, re, sys, collections, os
from model import beta
from functools import lru_cache
def canon(U, V):
    best = None
    for r in range(V):
        for sgn in (1, -1):
            W = tuple(sorted((sgn * (u - r)) % V for u in U))
            if best is None or W < best: best = W
    return best
def types(V, h): return sorted({canon(U, V) for U in itertools.combinations(range(V), h) if 0 in U})
def G2(V, U):   # twice the one-fan bound: sum_y beta(y, U - y)
    return sum(beta(V, {(x - y) % V for x in U if x != y}) for y in U)
def load(V,h):
    out={}
    try:
        for l in open(os.path.join(os.environ.get('SURVEY', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'logs', 'survey')), f'p_{V}_{h}.txt')):
            m=re.match(r'\s+V=\d+ h=\d+ U=\(([\d, ]+)\): max sum = h\*b - (\w+)',l)
            if m: out[tuple(int(x) for x in m.group(1).replace(' ','').split(',') if x)]=None if m.group(2)=='None' else int(m.group(2))
    except FileNotFoundError: pass
    return out
if __name__ == "__main__":
    for V in range(7, 17):
        b = (V - 3) // 2
        for h in range(2, min(b + 1, 6) + 1):
            sv = load(V, h); f = h * b - h * (h - 1) // 2; c = collections.Counter(); ex = []
            for U in types(V, h):
                G = G2(V, U) // 2; g = None if sv.get(U) is None else h * b - sv[U]
                sparse = all((U[(i + 1) % h] - U[i]) % V != 1 for i in range(h))
                c['classes'] += 1; c['G<=f'] += G <= f
                if g is not None:
                    c['g<=f'] += g <= f; c['G==g'] += G == g; c['G<g !!'] += G < g
                    if g > f: ex.append((U, g - f, G - f))
            print(f'V={V} b={b} h={h} f={f}: {dict(c)}' + (f' | classes with survey g > f (U, g-f, G-f): {ex[:8]}{" ..." if len(ex)>8 else ""}' if V % 2 and ex else ''), flush=True)
