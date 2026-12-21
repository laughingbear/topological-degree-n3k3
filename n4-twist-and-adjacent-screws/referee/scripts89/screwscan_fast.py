import sys,math,random; sys.path.insert(0,'/home/claude/review89/rev')
from fast import quant, minors_ok
r=random.Random(4)
def screw(V,a,b,M=3500,eps=6):
    return [tuple(int(round(M*c))+r.randint(-eps,eps) for c in (math.cos(2*math.pi*a*j/V),math.sin(2*math.pi*a*j/V),math.cos(2*math.pi*b*j/V),math.sin(2*math.pi*b*j/V))) for j in range(1,V+1)]
for V in range(8,31,2):
    best={}
    for a in range(1,V):
        for b in range(1,V):
            if a==b: continue
            for trial in range(3):
                G=screw(V,a,b)
                if not minors_ok(G): continue
                q=quant(G)
                if q is None: continue
                x,x2,xs,x2s,sg=q
                for al in (1,1.5,2):
                    v=max(abs(x+al*x2s),abs(xs+al*x2))
                    if al not in best or v>best[al][0]: best[al]=(v,(a,b),q)
                break
    print(V,'V^2/4',V*V/4,' '.join('alpha=%g: %g ratio %.4f at %s q=%s'%(al,best[al][0],best[al][0]/V/V,best[al][1],best[al][2]) for al in sorted(best)),flush=True)
