# types of ONE tetrahedron abcd = 0123 with exactly p,q beyond. key: sides ab bc cd da (0 ring, 1 negative seen from inside, 2 positive), ac, bd (which of the two faces sees it negative), faces f0..f3 (0 glued, 1 fan, 2 fan + hidden face in the surface)
import sys, itertools as it
from my import *
rows=[tuple(map(int,l.split()[1:])) for l in open('/home/claude/gap1/B220/work/table.txt')]; bad=set(rows)
def key(i):  # base 3,2 decoding is read off the first columns of the list: check below
    pass
def faces(conv):
    o=[(0,1,2),(2,3,0),(1,2,3),(3,0,1)]            # f0,f1 contain ac; f2,f3 contain bd
    if conv==0: return o
    if conv==1: return [o[0],o[1],o[3],o[2]]
    return [(0,1,2),(1,2,3),(2,3,0),(3,0,1)]       # f0,f2 contain ac; f1,f3 contain bd
def run(k,conv):
    m=Model(4); m.node(0,1,2,3); F=faces(conv); p,q=m.p,m.q; V=m.V
    def seen(x,y,w): return m.lam((p,q,x,y,w),w)       # sign of p q x y seen from w
    for (x,y),e in zip([(0,1),(1,2),(2,3),(3,0)],k[:4]):
        w=next(z for z in range(4) if z not in(x,y))
        if e==0: m.ring(x,y)
        else: m.F.append([seen(x,y,w)*(-1 if e==1 else 1)])
    for (x,y),e in(((0,2),k[4]),((1,3),k[5])):
        two=[f for f in F if x in f and y in f]
        t=two[e]; w=next(z for z in t if z not in(x,y)); m.F.append([-seen(x,y,w)])
    for f,e in zip(F,k[6:]):
        if e: m.tri('q' if {0,2}<=set(f) else 'p',f,'*',e==2)
    return m.solve()
if __name__=='__main__':
    import random
    ks=rows[:]; print('listed',len(ks))
    for conv in(0,1,2):
        s=random.Random(3).sample(ks,60); print('face order',conv,'impossible among 60 random listed',sum(run(k,conv) is False for k in s),flush=True)
