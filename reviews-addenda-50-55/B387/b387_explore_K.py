# B387 exploration for check 5: the bridge of the LINE PICTURE (limit D -> infinity) as a function of (theta, K), also for K < 0.
from fractions import Fraction as F
W = F(16**5)
def hull_bridge(A, th, K, jlo=1, jhi=None):
    jhi = jhi or A + 5
    pts = [(-F(1, 16**a), F(1, 256**a) * (1 + K) + th * F(1, 4**a), ('L', a)) for a in range(1, A + 1)]
    pts += [(F(2, 16**j), F(1, 256**j) * (1 + W * K) - th * F(1, 4**j), ('R', j)) for j in range(jhi, jlo - 1, -1)]
    pts.sort()
    h = []
    for p in pts:
        while len(h) >= 2 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1]) - (h[-1][1]-h[-2][1])*(p[0]-h[-2][0]) <= 0: h.pop()
        h.append(p)
    names = [p[2] for p in h]
    for u, v in zip(names, names[1:]):
        if u[0] == 'L' and v[0] == 'R': return u[1], v[1], names
    return None, None, names
if __name__ == '__main__':
    A = 12
    for sgn in (1, -1):
        print('theta sign', sgn, ' rows: K ; columns: theta = sgn*64^-t, t = 0..%d ; entry = bridge (a,j)' % A)
        Ks = [F(0), F(1, 16**5), F(1, 64), F(1), F(64), F(64**3), F(64**6), -F(1, 2*16**5), -F(2, 16**5), -F(64, 16**5), -F(1, 2), -F(2), -F(64), -F(64**3), -F(64**6)]
        for K in Ks:
            row = []
            for t in range(0, A + 1):
                a, j, names = hull_bridge(A, sgn * F(1, 64**t), K)
                row.append('%s,%s' % (a, j) if a else ' -- ')
            print('  K=%10.3g: ' % float(K) + ' '.join('%5s' % r for r in row))
