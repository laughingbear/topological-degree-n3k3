# nine hubs of their own. (i) relations on <=2 hubs + full angular order of the signed images (transitive); (ii) relations on <=3 hubs, weak rule only (leftmost vector)
from chk import *
import gc
def order(m,a,b,x,slot):
    """signed images lie in an open half plane -> 'q is to the left of r' is a linear order: r->q, q->s implies r->s (true for every real member)"""
    E=[(e,1) for e in m.a+m.b+m.x if e not in(a,b,x)]+[(m.U3,1)]+[(T,1 if slot>j else -1) for j,T in enumerate(m.T)];out=[]
    def L(p,q):k,v=m.sg(a,b,x,p[0],q[0]);v*=p[1]*q[1];return (k,v)
    for r,q,s in it.permutations(E,3):
        c=[];true=False
        for sgn,(k,v) in((-1,L(r,q)),(-1,L(q,s)),(1,L(r,s))):
            v*=sgn
            if k=='v':c.append(v)
            elif v>0:true=True
        if not true:out.append(c)
    return out
def go(bent,hm,full):
    w='bent' if bent else 'straight';t0=time.time();m=Model(9,2,bent);S=Solver(name='cadical153');G=m.gp(hm);n=len(G);S.append_formula(G);del G;gc.collect()
    M=[]
    for k in range(3):
        for a in range(3):
            t=(a,3+(k-a)%3,6+3*k+a,k);M+=m.member(*t)+(order(m,*t) if full else [])
    S.append_formula(M);t=time.time();r=S.solve()
    print(w,f'9 hubs, 3 slots, relations on <={hm} hubs ({m.ngp}),','full order rule' if full else 'weak rule','->','POSSIBLE for the signs' if r else 'IMPOSSIBLE',f'[{n+len(M)} clauses, solve {time.time()-t:.0f}s, all {time.time()-t0:.0f}s]',flush=True)
    S.delete()
if __name__=="__main__":
  hm=int(sys.argv[1])
  for bent in(0,1):go(bent,hm,hm==2)
