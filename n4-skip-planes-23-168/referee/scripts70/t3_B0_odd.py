# B==0 corollary (V even, band polygons), bonus lk(ev,-od)=0; GUESS 7 (odd record formula); Q hemisphere status.
import sys, random, math
from r70 import *
from band import band
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
cnt = 0; agg = {}
for i in range(N):
    V = rng.choice([8, 10, 12, 14, 16, 18, 20])
    P = band(V, rng, rng.choice([0.7, 1, 1.5]), rng.choice([0, 2, 3]), 0.3)
    try: R = lemmaS(P)
    except Degenerate: continue
    if sum(R['B']): continue
    cnt += 1
    key = (R['x2'], R['mpar'], R['mx'], R['sigma'], R['tau'], R['xev'], R['xod'], R['hemi_ev'], R['hemi_od'])
    agg[key] = agg.get(key, 0) + 1
    agg.setdefault('maxx', 0); agg['maxx'] = max(agg['maxx'], abs(R['x']))
print('B==0 even band polygons:', cnt)
for k, v in agg.items(): print('  (x2,mpar,mx,sigma,tau,xev,xod,hemi_ev,hemi_od)' if k != 'maxx' else '  max|x|', k, v)
print('GUESS 7: p_j = ((-1)^j e^{i j pi/V}, (-1)^j e^{3 i j pi/V})')
Sc = 10**6
for V in range(7, 24, 2):
    P = [tuple(int(round(Sc*f)) + rng.randint(-30, 30) for f in ((-1)**j*math.cos(j*math.pi/V), (-1)**j*math.sin(j*math.pi/V), (-1)**j*math.cos(3*j*math.pi/V), (-1)**j*math.sin(3*j*math.pi/V))) for j in range(V)]
    try:
        A, B = AB_counts(P); x = X(P); Rr = lemmaS(P)
    except Degenerate: print(V, 'degenerate'); continue
    Q = altQ(P); hq = hemisphere(Q)[0] is not None
    # also the "doubled" 2V-gon c(j pi/V), j<2V: central symmetry
    print(f'  V={V} sumB={sum(B)} sumA={sum(A)} x={x} x2={Rr["x2"]} x(G2)={Rr["x_G2"]} msum={Rr["msum"]} Q=alt(P) in open hemisphere: {hq}')
    # compare with torus record
    Pr = rec(V, rng); Ar, Br = AB_counts(Pr); print(f'        torus rec: sumB={sum(Br)} x={X(Pr)}  Q_rec hemisphere: {hemisphere(altQ(Pr))[0] is not None}')
