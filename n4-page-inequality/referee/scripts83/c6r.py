"""C6 exactness: refine each pencil cell by the spheres where two crossings swap their A-order (v_{k+1},c,c' dependent)
or B-order (v_k,c,c' dependent); the threshold minimum is then constant on each refined cell."""
import sys, json, time, functools; sys.path.insert(0,'/home/claude/review83/rev')
from mylib import *
from c6 import best_on_page
def refined_pages(H,k):
    n=len(H); V=lambda i:H[i%n]; vk,vk1=V(k),V(k+1)
    for (ia,ib) in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        if D4(vk,vk1,E[ia],E[ib])!=0: break
    Ea,Eb=E[ia],E[ib]
    def dirs_of(y):   # page directions (both) of the sphere through h_k and y
        ga=D4(vk,Ea,vk1,y); gb=D4(vk,Eb,vk1,y)
        if (ga,gb)==(0,0): return []
        return [(gb,-ga),(-gb,ga)]
    dirs=[]
    for l in range(n):
        if l in (k,(k+1)%n): continue
        dirs+=dirs_of(V(l))
    nadj=[l for l in range(n) if l not in ((k-1)%n,k,(k+1)%n)]
    extra=0
    for l in nadj:
        for l2 in nadj:
            if l2==l: continue
            for piv in (vk,vk1):
                r_=D4(piv,V(l2),V(l2+1),V(l+1)); s_=-D4(piv,V(l2),V(l2+1),V(l))
                c=tuple(r_*x+s_*y for x,y in zip(V(l),V(l+1)))
                dd=dirs_of(c); dirs+=dd; extra+=len(dd)
    # dedupe by direction
    def norm(u):
        import math
        g=math.gcd(abs(u[0]),abs(u[1])) or 1; return (u[0]//g,u[1]//g)
    dirs=list(set(norm(u) for u in dirs))
    dirs.sort(key=functools.cmp_to_key(lambda u,v:-1 if ang_lt(u,v) else (1 if ang_lt(v,u) else 0)))
    ws=[]
    for i in range(len(dirs)):
        u,v=dirs[i],dirs[(i+1)%len(dirs)]
        s,t=u[0]+v[0],u[1]+v[1]
        if u[0]*v[1]-u[1]*v[0]<=0: raise Degenerate
        ws.append(tuple(s*x+t*y for x,y in zip(Ea,Eb)))
    return ws
if __name__=='__main__':
    for f in sys.argv[1:]:
        H=[tuple(p) for p in json.load(open(f))['H']]
        x=xH(H)
        if x<0: H=[(-p[0],p[1],p[2],p[3]) for p in H]; x=-x
        n=len(H); t=time.time(); tot=0; ncell=0
        for k in range(n):
            ws=refined_pages(H,k); ncell+=len(ws)
            tot+=min(best_on_page(H,k,w) for w in ws)
        print(f.split('/')[-1],'x',x,'exact 2*Lambda (refined cells)',2*x-tot,'Lambda',(2*x-tot)/2,'cells',ncell,'t=%.0fs'%(time.time()-t),flush=True)
