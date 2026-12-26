# free charts (members may have the fifth coordinate of their functional + or -), nine hubs, full order rule in each chart
from chk import *
import gc
def rule(m,a,b,x,slot):
    c=m.new(('chart',a,b,x));out=[]
    for ch in(1,-1):
        g=[-c] if ch==1 else [c]
        E=[(e,1) for e in m.a+m.b+m.x if e not in(a,b,x)]+[(m.U3,ch)]+[(T,ch*(1 if slot>j else -1)) for j,T in enumerate(m.T)]
        for p,q,r in it.combinations(E,3):          # not all of [pq],[qr],[rp] equal
            w=[]
            for u,v in((p,q),(q,r),(r,p)):k,z=m.sg(a,b,x,u[0],v[0]);w.append((k,z*u[1]*v[1]))
            for s in(1,-1):
                if any(k=='c' and z==-s for k,z in w):continue
                out.append(g+[-s*z for k,z in w if k=='v'])
    return out
hm=int(sys.argv[1]);P=[(a,3+(k-a)%3,6+3*k+a,k) for k in range(3) for a in range(3)]
for bent in(0,1):
    m=Model(9,2,bent);S=Solver(name='cadical153');G=m.gp(hm);S.append_formula(G);del G;gc.collect()
    S.append_formula([c for t in P for c in rule(m,*t)]);t=time.time();r=S.solve();mod=set(S.get_model()) if r else ()
    print('bent' if bent else 'straight',f'relations on <={hm} hubs, charts free, full order rule:','POSSIBLE for the signs; charts '+''.join('+' if m.new(('chart',)+t[:3]) in mod else '-' for t in P) if r else 'IMPOSSIBLE',f'{time.time()-t:.0f}s',flush=True)
    if r and bent==0 or not r:   # sanity: all in one chart
        pass
    for z in(1,-1):print('   all charts',z,S.solve(assumptions=[z*m.new(('chart',)+t[:3]) for t in P]),flush=True)
    S.delete()
