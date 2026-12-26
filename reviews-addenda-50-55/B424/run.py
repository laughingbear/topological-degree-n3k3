from my import *
import time
def go(m,M,choices,pairs):
    t0=time.time(); B=[build(m,u,M) for u in choices]
    G=B[0][1]; assert all(b[1]==G for b in B); assert all(n>0 for b in B for n in b[2].values())
    VT=[{x for t in b[0] for x in t} for b in B]; assert all(v==VT[0] for v in VT)
    eps=Fr(1)
    while 1:
        X,p=chart(m,M,eps)
        if all(signs_ok(b[0],b[1],X,p) for b in B): break
        eps/=16
    Y,Z,S,new,g,L,st=fill(G,X,p)
    assert VT[0]=={x for t in G for x in t}
    res=[check(b[0],Y,Z,S) for b in B]
    assert len({r[1] for r in map(lambda r:(0,frozenset(r[1])),res)})==1
    assert len({r[0] for r in res})==len(choices)
    # full pair test in T and with random pairs of whole thing
    tp=0;rnd=random.Random(1)
    for b,r in list(zip(B,res))[:2]:
        tt=list(b[0])
        if m<=6:
            for P,Q in itertools.combinations(tt,2): assert proper(P,Q,Y); tp+=1
        al=sorted(r[0])
        for _ in range(pairs): P,Q=rnd.sample(al,2); assert proper(P,Q,Y); tp+=1
        # pairs sharing a corner
        inc={}
        for t in al:
            for x in t: inc.setdefault(x,[]).append(t)
        for _ in range(pairs):
            P,Q=rnd.sample(inc[rnd.choice(list(inc))],2); assert proper(P,Q,Y); tp+=1
    print('m',m,'M',M,'free',len(free(m)),'choices',len(choices),'g',g,'points',len(res[0][1]),'tets T/all',len(B[0][0]),len(res[0][0]),'eps',eps,dict(st),'pairs',tp,'%.0fs'%(time.time()-t0),flush=True)
def allc(m): f=free(m); return [set(c) for r in range(len(f)+1) for c in itertools.combinations(f,r)]
def rc(m,n): 
    f=free(m); r=random.Random(m); return [set(),set(f)]+[{x for x in f if r.random()<.5} for _ in range(n)]
go(5,1,allc(5),3000); go(5,2,allc(5),1000); go(6,1,allc(6),3000); go(7,1,allc(7),2000); go(8,1,allc(8),1000); go(10,1,rc(10,6),500); go(13,1,rc(13,3),200)
