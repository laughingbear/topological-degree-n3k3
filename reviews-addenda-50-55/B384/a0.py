# B384: side check (not asked): the m members through A_0 have common heights at the T3 coordinates
from r1 import *
for m, M in [(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(12,0),(6,4)]:
    q, A, B, C = rays(m, M)
    col = [(A(0), B(k), C(k)) for k in range(1, m+1)]
    print('m', m, 'M', M, 'column A_0:', m, 'members, common heights:', not no_heights(col), flush=True)
