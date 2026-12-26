# takes "tree" lines of starfix: re-checks them (no pattern by brute.py, tree by peeling), looks for impossible connected parts, shrinks them, writes them as patterns
import sys,time,itertools,sat,trees,brute
from shrink import sub,conn
def star(l):
    k,T4,F,neg,surf,fe=trees.parse(l)
    from tenT import star2pat
    P=star2pat((F[0],F[1],T4,(None,neg[0],surf[0]),(None,neg[1],surf[1])),k)
    return P,k,T4,F,neg,surf,fe
def parts(P,r):
    n=len(P.tets);nb=[[j for j in range(n) if len(set(P.tets[i])&set(P.tets[j]))==3] for i in range(n)]
    S={frozenset([i]) for i in range(n)}
    for _ in range(r-1): S={s|{j} for s in S for i in s for j in nb[i] if j not in s}
    return sorted(map(sorted,S))
def test(Q,par,t=30):
    if not [o for o in Q.objs if o[0]!='S']: return False
    return sat.Model(Q,par,True).run(t)=='IMPOSSIBLE'
def slim(Q,par):
    ob=Q.objs;i=0; mk=lambda o:sat.Pattern(0,Q.n,Q.tets,o)
    # weakest first: ring sides stay out when not needed
    ob=sorted(ob,key=lambda o:'STHM'.index(o[0]))
    while i<len(ob):
        o=ob[i]
        t=ob[:i]+ob[i+1:]
        if test(mk(t),par): ob=t;continue
        if o[0]=='T' and o[3]!='*':
            t=ob[:i]+[o[:3]+('*',)]+ob[i+1:]
            if test(mk(t),par): ob=t;continue
        if o[0]=='M':
            t=ob[:i]+[('H',o[1],o[2])]+ob[i+1:]
            if test(mk(t),par): ob=t;continue
            t=ob[:i]+[('T',o[1],o[2],'*')]+ob[i+1:]
            if test(mk(t),par): ob=t;continue
        elif o[0]=='H':
            t=ob[:i]+[('T',o[1],o[2],'*')]+ob[i+1:]
            if test(mk(t),par): ob=t;continue
        i+=1
    return sat.Pattern(0,Q.n,Q.tets,ob,(),'par' if par else 'nopar')
def write(Q,idx,fn):
    with open(fn,'a') as f:
        print('pattern',idx,file=f);print('nodes',Q.n,' '.join(','.join(map(str,t)) for t in Q.tets),file=f)
        for o in Q.objs:
            if o[0]=='S': print('S',*o[1],file=f)
            else: print(o[0],o[1],*o[2],*(o[3:]),file=f)
        print('mode',Q.mode,file=f)
def attack(P,maxr,tmax=600,done=None,want=1,par=False,verbose=True):
    t0=time.time();out=[]
    for r in range(1,maxr+1):
        for ns in parts(P,r):
            if time.time()-t0>tmax: return out
            Q=sub(P,ns);key=(tuple(Q.tets),tuple(sorted(map(str,Q.objs))))
            if done is not None:
                if (key,par) in done: continue
                done.add((key,par))
            if test(Q,par):
                Q=slim(Q,par);out.append(Q)
                if verbose: print('  part of',r,'tets',Q.tets,Q.objs,'%.0fs'%(time.time()-t0),flush=True)
                if len(out)>=want: return out
        if out: return out
    return out
if __name__=='__main__':
    PS=sat.read(sys.argv[2])
    for l in open(sys.argv[1]):
        if not l.startswith('tree'): continue
        P,k,T4,F,neg,surf,fe=star(l)
        assert set(map(frozenset,brute.tree(F[0],F[1],range(k))))==set(T4)
        print('k',k,fe,'patterns inside',[X.idx for X in PS if brute.occurs(X,k,T4,F,neg,surf)],'sign choices',brute.signs(k,T4,F,neg,surf),flush=True)
        if len(sys.argv)>3: attack(P,int(sys.argv[3]),400,want=3)
