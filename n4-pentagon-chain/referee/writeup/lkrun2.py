exec(open('ref26_lk_check.py').read().split("# --- calibration")[0])
import numpy as np, sys

def my_crossing_lk(PA, PB, rng):
    for attempt in range(50):
        Rm = np.linalg.qr(rng.normal(size=(3,3)))[0]
        if np.linalg.det(Rm) < 0: Rm[:,2] *= -1
        QA = PA @ Rm; QB = PB @ Rm
        a1 = QA; da = np.roll(QA,-1,0) - QA; b1 = QB; db = np.roll(QB,-1,0) - QB
        tot = 0.0; degen = False
        for lo in range(0, len(a1), 400):
            A1 = a1[lo:lo+400,None,:2]; DA = da[lo:lo+400,None,:2]
            B1 = b1[None,:,:2]; DB = db[None,:,:2]
            den = DA[...,0]*DB[...,1] - DA[...,1]*DB[...,0]
            R = B1 - A1
            with np.errstate(divide='ignore', invalid='ignore'):
                s = (R[...,0]*DB[...,1] - R[...,1]*DB[...,0]) / den
                t = (R[...,0]*DA[...,1] - R[...,1]*DA[...,0]) / den
            hit = (np.abs(den) > 1e-14) & (s>1e-9) & (s<1-1e-9) & (t>1e-9) & (t<1-1e-9)
            borderline = (np.abs(den) > 1e-14) & (np.minimum(np.abs(s),np.abs(s-1)) < 1e-9) & (t>-0.01) & (t<1.01)
            if borderline.any(): degen = True; break
            ii, jj = np.nonzero(hit)
            if len(ii):
                za = QA[lo+ii,2] + s[ii,jj]*da[lo+ii,2]
                zb = QB[jj,2] + t[ii,jj]*db[jj,2]
                tot += (np.sign(za - zb) * np.sign(den[ii,jj])).sum()
        if not degen: return tot/2
    raise RuntimeError('no generic direction found')

def pick_pole(ALL, rng, tries=400):
    best, bp = -1, None
    for _ in range(tries):
        p = unit(rng.normal(size=4)); d = np.abs(1-ALL@p).min()
        if d > best: best, bp = d, p
    return bp, best

def my_lk_final(A, B, rng, nsegs=(360, 487)):
    vals = []
    for nseg in nsegs:
        PA4 = geo_polyline(A, nseg); PB4 = geo_polyline(B, nseg)
        ALL = np.concatenate([PA4, PB4])
        for _ in range(2):
            pole, marg = pick_pole(ALL, rng)
            M = np.column_stack([pole, np.eye(4)[:, :3]])
            if abs(np.linalg.det(M)) < 1e-6: M = np.column_stack([pole, np.eye(4)[:, 1:]])
            Q, _ = np.linalg.qr(M)
            if Q[:, 0] @ pole < 0: Q[:, 0] = -Q[:, 0]
            if np.linalg.det(Q) < 0: Q[:, 3] = -Q[:, 3]
            E = Q[:, 1:]
            def st(X): return (X @ E) / (1 - X @ pole)[:, None]
            vals.append(my_crossing_lk(st(PA4), st(PB4), rng))
    return vals

rng2 = np.random.default_rng(314159)
t8 = np.linspace(0,2*np.pi,8,endpoint=False)
A_h = np.column_stack([np.cos(t8),np.sin(t8),0*t8,0*t8]); B_h = np.column_stack([0*t8,0*t8,np.cos(t8),np.sin(t8)])
print('Hopf (expect same +-1 all four):', my_lk_final(A_h, B_h, rng2), flush=True)

import os; os.chdir('/home/claude/pkg/n4-pentagon-chain/referee')
ALLOK = True
for n,tag,bnd in ((8,'lk8',lambda m:2*m),(5,'lk5',lambda m:m)):
    for m in range(3,9):
        X = np.load(f'best_{tag}_m{m}.npy'); A,B = unit(X[:n]), unit(X[n:])
        S = sink_sum(A,B)
        vals = my_lk_final(A, -B, rng2)
        consistent = max(vals)-min(vals) < 1e-9
        lk = vals[0]
        ok = consistent and abs(lk)==abs(S) and abs(lk) <= bnd(m)
        ALLOK &= ok
        print(f'{tag}_m{m}: S={S:>3}  my lk(A,-B)={vals}  consistent={consistent}  |lk|=|S|:{abs(lk)==abs(S)}  <=bound({bnd(m)}):{abs(lk)<=bnd(m)}', flush=True)
print('ALL OK:', ALLOK)
