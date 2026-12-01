# Even V, h = V/2: maps whose half-space set is the SPARSE set U = {0,2,4,...} (first coordinate > 0 exactly on U)
# with |deg C| > f_b(h).  So at even V the term floor(h/2) of the Corollary cannot be removed completely (CLAIMS section 4, bullet 3).
import sys, random, itertools
sys.argv = [sys.argv[0], 'NONE', sys.argv[1], sys.argv[2], '0', '-1', sys.argv[3]]
import climb
from topdeg import *
sys.path.insert(0, sys.argv[6]); import real as B
for V in (6, 8, 10):
    b = (V - 3) // 2; h = V // 2; U = sum(1 << i for i in range(0, V, 2)); f = h * b - h * (h - 1) // 2
    best, C = climb.climb(V, lambda M: (abs(M.deg()),), climb.TT, keep_sign=U, target=f)
    assert all(det4(*[C[i] for i in S]) != 0 for S in itertools.combinations(range(V), 4))
    assert all((C[i][0] > 0) == (i % 2 == 0) for i in range(V))
    ds = set()
    for _ in range(4):
        u = rand_u(climb.rng); ds.add(Map(C, u).deg()); ds.add(B.degs(C, u, B.facets(V))[0])
    assert len(ds) == 1 and Map(C, rand_u(climb.rng)).deg(U) == 0
    print(f'V={V} b={b} h={h}: U = even vertices is a half-space set (l = first coordinate); deg C = {ds.pop()}; f_b(h) = {f}; Corollary bound = {h*(V-2-h)//2}')
    print('   C =', C)
