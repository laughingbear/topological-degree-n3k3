import sys,math; sys.path.insert(0,'/home/claude/review90/prev/rev89')
import core89
for V in (5,7,8,10,12,13,16,17,24):
    S=10**6
    G=[tuple(round(S*f(e*2*math.pi*j/V)) for e,f in ((1,math.cos),(1,math.sin),(2,math.cos),(2,math.sin))) for j in range(1,V+1)]
    out=[V]
    for f in (core89.x_,core89.x2_,core89.sigma_):
        if f is not core89.x_ and V%2: continue
        try: out.append(f(G))
        except core89.Deg as e: out.append('Deg')
    print('rounded M_V (exact integers, core89): V,x,x2,sigma =',out,flush=True)
