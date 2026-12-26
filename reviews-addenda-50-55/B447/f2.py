# B447 own encoding of F2 from the text
import itertools as I, sys
from pysat.solvers import Cadical153
W=[(0,0),(0,1),(1,0),(1,1)]
add=lambda u,v:(u[0]^v[0],u[1]^v[1])
P=[(t,w) for t in 'abc' for w in W]; ix={p:i for i,p in enumerate(P)}
var={s:i+1 for i,s in enumerate(I.combinations(range(12),4))}
def lit(q):
    inv=sum(q[i]>q[j] for i in range(4) for j in range(i+1,4))
    v=var[tuple(sorted(q))]
    return -v if inv&1 else v
MEM=[(ix['a',add(u,v)],ix['b',u],ix['c',v]) for u in W for v in W]
def G():
    out=[]
    for p,q in I.combinations(range(12),2):
        for r,s,t,u in I.combinations([x for x in range(12) if x not in(p,q)],4):
            pr=[(lit((p,q,r,s)),lit((p,q,t,u)),1),(lit((p,q,r,t)),lit((p,q,s,u)),-1),(lit((p,q,r,u)),lit((p,q,s,t)),1)]
            # signed products must not be all + or all -
            for want in(1,-1):
                for c in I.product((1,-1),repeat=3):
                    cl=[]
                    for (x,y,e),z in zip(pr,c):
                        # assignment x=z, y=z*want*e gives product sign want; forbid
                        cl+=[-x*z,-y*z*want*e]
                    out.append(cl)
    return out
def rel(vs,a=None):
    "literals of the coefficients of the linear relation of 5 vectors (or 4 modulo a)"
    r=[]
    for i in range(len(vs)):
        rest=vs[:i]+vs[i+1:]
        l=lit(tuple(rest) if a is None else (a,)+tuple(rest))
        r.append(l if i%2==0 else -l)
    return r
def F():
    out=[]
    for S,T in I.combinations(MEM,2):
        sh=set(S)&set(T); assert len(sh)<=1
        if sh:
            a=sh.pop(); A=[x for x in S if x!=a];B=[x for x in T if x!=a]
            r=rel(A+B,a); s=[1,1,-1,-1]; L=[(r,s)]
        else:
            L=[]
            for om in S+T:
                vs=[x for x in S+T if x!=om]
                L.append((rel(vs),[1 if x in S else -1 for x in vs]))
        for r,s in L:
            for g in(1,-1): out.append([-g*x*y for x,y in zip(r,s)])
    return out
def win(kind,x,y):
    f=(lambda e,z:(e,z)) if kind==0 else (lambda e,z:(z,e))
    return [ix['a',f(0,x^y)],ix['a',f(1,x^y)],ix['b',f(0,x)],ix['b',f(1,x)],ix['c',f(0,y)],ix['c',f(1,y)]]
def E(ws,ref=None):
    out=[];w0=ws[0]
    for w in ws[1:]:
        for s in I.combinations(range(6),4):
            x=lit(tuple(w0[i] for i in s));y=lit(tuple(w[i] for i in s)); out+=[[-x,y],[x,-y]]
    return out
W1=[win(0,x,y) for x,y in W];W2=[win(1,x,y) for x,y in W]
if __name__=='__main__':
    g=G();f=F()
    # window members really are members
    for w in W1+W2:
        assert sum(set(m)<=set(w) for m in MEM)==4
    def run(n,*cs):
        s=Cadical153(); k=0
        for c in cs:
            for cl in c: s.add_clause(cl);k+=1
        print(n,k,'SAT' if s.solve() else 'UNSAT',flush=True)
    run('all',g,f,E(W1+W2))
    run('no windows',g,f)
    run('step10 only',g,f,E(W1)); run('step01 only',g,f,E(W2))
    run('each step equal inside, not across',g,f,E(W1),E(W2))
    run('crossings allowed',g,E(W1+W2))
    for d in range(8):
        ws=[w for i,w in enumerate(W1+W2) if i!=d]; run('without window %d'%d,g,f,E(ws))
    f1=[c for c in f if len(c)==4]; f2=[c for c in f if len(c)==5]
    run('F1 only',g,f1,E(W1+W2)); run('F2 only',g,f2,E(W1+W2))
