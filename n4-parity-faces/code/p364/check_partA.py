"""P364 Part A cross-check (exact integers, no libraries): on Z_k, the full face cycle of every window T(2s-1, 2s+2)
is the hexagon 01,03,23,25,45,14 (t-indices, t_u = a-1+u), and of every block T(2s-1, 2t), t >= s+2, the 4-cycle
(a+1,b+1),(a,b+1),(a,b),(a+1,b) [edges 13,23,24,14 in labels a-1,a+1,b-1,b+1 removed]; iota signs alternate as claimed in the proof."""
import itertools, sys
def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def zk(N):
    p = [l+1 if l % 2 == 0 else l-1 for l in range(N)]
    return [tuple((-1)**l * x for x in (1-(p[l]+1)**2, 2*(p[l]+1), 1+(p[l]+1)**2)) for l in range(N)]
def sgn(x): return (x > 0) - (x < 0)
def crossing(g, Q):
    a, b, c, d = (g[x] for x in Q)
    s = [sgn(det3(b, c, d)), -sgn(det3(a, c, d)), sgn(det3(a, b, d)), -sgn(det3(a, b, c))]
    assert 0 not in s
    return len(set(s)) == 1
def iota(g, i, j): return -sgn(det3(g[i], g[j-1], g[j]))
def cycle(g, T):
    E = [frozenset((u, v)) for u, v in itertools.combinations(T, 2) if crossing(g, tuple(x for x in T if x not in (u, v)))]
    return set(E)
bad = 0
for k in range(3, int(sys.argv[1]) + 1):
    N = 2*k+2; g = zk(N)
    for s in range(1, k):
        a = 2*s-1; T = list(range(a-1, a+5)); t = lambda u: a-1+u
        exp = {frozenset((t(x), t(y))) for x, y in [(0,1),(0,3),(2,3),(2,5),(4,5),(1,4)]}
        if cycle(g, T) != exp: bad += 1; print('window cycle mismatch', k, s)
        io = [iota(g, a+1, a+4), iota(g, a, a+4), iota(g, a, a+3), iota(g, a, a+2)]  # order 03,23,25,45
        if not all(io[r] == -io[r+1] for r in range(3)): bad += 1; print('window iota', k, s, io)
        if io != [-1, 1, -1, 1]: print('note: window iota pattern', k, s, io)
    for s in range(1, k+1):
        for tt in range(s+2, k+1):
            a, b = 2*s-1, 2*tt; T = [a-1, a, a+1, b-1, b, b+1]
            exp = {frozenset(x) for x in [(a-1, b-1), (b-1, a+1), (a+1, b+1), (b+1, a-1)]}
            if cycle(g, T) != exp: bad += 1; print('block cycle mismatch', k, s, tt)
            io = [iota(g, a+1, b+1), iota(g, a, b+1), iota(g, a, b), iota(g, a+1, b)]
            if not all(io[r] == -io[r+1] for r in range(3)): bad += 1; print('block iota', k, s, tt, io)
    # crossing pattern Z1 and the partition
    for i in range(1, N):
        for j in range(i+2, N):
            c = crossing(g, (i-1, i, j-1, j)); exp = not (i % 2 == 0 and j == i+2)
            if c != exp: bad += 1; print('Z1 mismatch', k, i, j)
print('k up to', sys.argv[1], 'failures', bad)
