# Lemma 1 / self identities / (I),(II),(III) / type counts on random polygons
import random, sys
from core import *; from selfq import *
rng = random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
VS = eval(sys.argv[3]) if len(sys.argv)>3 else [5,6,7,8,9,10,11,12,13]
N = int(sys.argv[2]) if len(sys.argv)>2 else 100
sgn=set(); stats=dict(maxIII=-1e9, maxIIIc=-1e9, maxII=-1e9, maxIa=-1e9, maxIb=-1e9, Terr=[0]*5, cntex=0, adj=-1e9)
done=0
while done < N:
    V = rng.choice(VS)
    P=[rand_vec(rng,1000) for _ in range(V)]
    try: R = analyse(P, rng)
    except Degenerate: continue
    done+=1
    x,y,z,wt,Sp,Sm = R['x'],R['y'],R['z'],R['wt'],R['Sp'],R['Sm']
    # self identities (up to a global orientation sign sigma of the lunes)
    for sigma in (1,-1):
        if sigma*Sm == z - 2*R['lG1aG'] and sigma*Sp == 2*y - z: sgn.add(sigma); break
    else: print("IDENTITY FAIL", V, R); sys.exit(1)
    assert R['lG1aG']==x
    # circle identity: sum lk(Gt1,C_j) = lk(Gt1,G)+lk(Gt1,aG)-lk(Gt1,Gt)
    assert R['circ'] == R['lGtG']+R['lGtaG']-wt, ('circ', R['circ'], R['lGtG'],R['lGtaG'],wt)
    # count bounds
    assert all(c <= a+4 for c,a in zip(R['cnt1'],R['A'])), ('cnt',R['cnt1'],R['A'])
    assert all(c <= 2*b+8 for c,b in zip(R['cntt'],R['B'])), ('cntt',R['cntt'],R['B'])
    assert all(a+b==V-4 for a,b in zip(R['A'],R['B']))
    a,b = R['a'],R['b']; N0=V*(V-3)//2
    stats['maxIa']=max(stats['maxIa'], abs(2*x-2*y)-a)
    stats['maxIb']=max(stats['maxIb'], abs(2*x-z)-a)
    stats['maxII']=max(stats['maxII'], abs(2*z-wt)-2*b)   # should be <= O(V)
    stats['adj']=max(stats['adj'], abs(R['lGtG']+R['lGtaG']-2*z))
    stats['maxIII']=max(stats['maxIII'], abs(x)+abs(y)+2*abs(z)+abs(wt)/2-N0)
    T=R['T']; g=lambda k:T.get(k,0)
    errs=[g('11')-x/2, g('33')-x/2, g('13')-y, g('mix')+2*z, g('ee')-wt/2]
    for k,e in enumerate(errs): stats['Terr'][k]=max(stats['Terr'][k],abs(e)/V)
    assert sum(R['Tcnt'].values())==N0
print("tests", done, "lune orientation sign(s)", sgn)
print(stats)
