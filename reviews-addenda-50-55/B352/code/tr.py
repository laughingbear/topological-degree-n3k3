# own program B352: rays, determinants, rules (S), (+), member rule (lazy or tested on real data)
import itertools, random, sys, json, time
from fractions import Fraction as Fr
AX=[(1,0,0,0),(0,1,0,0),(0,0,-1,0),(0,0,0,-1)]
def det(M):
    M=[list(r) for r in M]
    if len(M)==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j]!=0)
def rays(p,q,t):
    return [(a,b,-1,0) for a,b in p]+[(a,b,0,-1) for a,b in q]+[(0,0,-1,-s) for s in t]+AX
def sgn(x): return (x>0)-(x<0)
class Track:
    def __init__(S,K,R,plus=True,omit=()):
        S.K,S.R=K,R; S.Q=K+R-1; S.nb=K+S.Q+R; S.n=S.nb+4
        S.name=['p%d'%i for i in range(K)]+['q%d'%i for i in range(S.Q)]+['x%d'%i for i in range(R)]+['E1','E2','E3','E4']
        S.mem=[(k,K+k+x,K+S.Q+x) for k in range(K) for x in range(R) if (k,k+x,x) not in omit]
        rnd=random.Random(5)
        def samp():
            f=(lambda:rnd.randint(1,10**6)) ; g=lambda:rnd.choice((-1,1))*rnd.randint(1,10**6)
            if plus: return rays([(f(),f()) for _ in range(K)],[(f(),-f()) for _ in range(S.Q)],[f() for _ in range(R)])
            return rays([(g(),g()) for _ in range(K)],[(g(),g()) for _ in range(S.Q)],[f() for _ in range(R)])
        smp=[samp() for _ in range(12)]
        S.val={};S.var={};nz=0;known=0
        A0=S.nb
        for c in itertools.combinations(range(S.n),4):
            ds=[sgn(det([m[i] for i in c])) for m in smp[:3]]
            if not any(ds): S.val[c]=0;nz+=1;continue
            assert all(ds),c
            if sum(i>=A0 for i in c)>=3:
                ds=[sgn(det([m[i] for i in c])) for m in smp]
                if len(set(ds))==1: S.val[c]=ds[0];known+=1;continue
                assert not plus
            S.var[c]=len(S.var)+1
        S.info=dict(zero=nz,known=known,unknown=len(S.var))
        S.inv={v:k for k,v in S.var.items()}
    # literal of det of sorted tuple: ('c',value) or ('v',var)
    def structural_zero_check(S):
        P=set(range(S.K))|{S.nb,S.nb+1,S.nb+2};Q=set(range(S.K,S.K+S.Q))|{S.nb,S.nb+1,S.nb+3};H=set(range(S.K+S.Q,S.nb))|{S.nb+2,S.nb+3}
        for c in itertools.combinations(range(S.n),4):
            s=set(c); z=s<=P or s<=Q or len(s&H)>=3
            assert z==(S.val.get(c,1)==0),c
        return True
    def Sclauses(S):
        for a,b in itertools.combinations(range(S.n),2):
            rest=[i for i in range(S.n) if i!=a and i!=b]
            for c,d,e,f in itertools.combinations(rest,4):
                terms=[]
                for (u,v),(w,z),s0 in (((c,d),(e,f),1),((c,e),(d,f),-1),((c,f),(d,e),1)):
                    sg=s0;vs=[]
                    for x,y in ((u,v),(w,z)):
                        # sign of sorting (a,b,x,y)
                        l=(a,b,x,y);inv=sum(l[i]>l[j] for i in range(4) for j in range(i+1,4))
                        if inv&1: sg=-sg
                        k=tuple(sorted(l))
                        if k in S.val: sg*=S.val[k]
                        else: vs.append(S.var[k])
                    if sg: terms.append((sg,vs))
                if not terms: continue
                assert len(terms)>=2,'one term alone cannot be nonzero'
                for tot in (1,-1):
                    # forbid: all terms have sign tot
                    opts=[]
                    for sg,vs in terms:
                        need=sg*tot; o=[]
                        for sig in itertools.product((1,-1),repeat=len(vs)):
                            pr=1
                            for z in sig: pr*=z
                            if pr==need: o.append([v*z for v,z in zip(vs,sig)])
                        opts.append(o)
                    for ch in itertools.product(*opts):
                        cl=set(-l for o in ch for l in o)
                        if any(-l in cl for l in cl): continue
                        yield list(cl)
    # omega(a,b)=(-1)^(a+b) det(E-a-b), a<b places, antisymmetric. returns (sign, var or 0)
    def omega(S,E):
        O=[[(0,0)]*6 for _ in range(6)]
        for a in range(6):
            for b in range(a+1,6):
                k=tuple(E[i] for i in range(6) if i!=a and i!=b)
                s=-1 if (a+b)&1 else 1
                if k in S.val: s*=S.val[k];v=0
                else: v=S.var[k]
                O[a][b]=(s,v);O[b][a]=(-s,v)
        return O
    def broken(S,sigma,mems=None,maxper=6):
        """clauses of the member rule broken by sign vector sigma (dict var->+-1)"""
        mems=mems or S.mem; out=set()
        for E in itertools.combinations(range(S.nb),6):
            tr={frozenset(E.index(r) for r in m if r in E) for m in mems}
            O=S.omega(E)
            V=[[s*(sigma[v] if v else 1) for s,v in row] for row in O]
            ok={}   # (s,g)-> list of reason sets
            for s in range(6):
                for g in (1,-1):
                    best=None
                    for m in tr:
                        idx=[r for r in range(6) if r!=s and r not in m]
                        if all(g*V[s][r]>=0 for r in idx) and any(V[s][r] for r in idx):
                            rs=frozenset(O[s][r][1]*sigma[O[s][r][1]] for r in idx if O[s][r][1])
                            if best is None or len(rs)<len(best): best=rs
                    if best is not None: ok[s,g]=best
            cand=[]
            for s in range(6):
                if (s,1) in ok and (s,-1) in ok: cand.append(ok[s,1]|ok[s,-1])
            for a,b,c in itertools.combinations(range(6),3):
                w=[O[b][c],O[c][a],O[a][b]];W=[V[b][c],V[c][a],V[a][b]]
                if not any(W): continue
                for tot in (1,-1):
                    r=frozenset(v*sigma[v] for s,v in w if v)
                    good=True
                    for s,x in zip((a,b,c),W):
                        if x:
                            if (s,x*tot) in ok: r=r|ok[s,x*tot]
                            else: good=False;break
                    if good: cand.append(r)
            cand.sort(key=len)
            out.update(cand[:maxper])
        return [tuple(-l for l in r) for r in out]
def solve(T,solver='cadical153',verbose=True,save=None,limit=10**9):
    from pysat.solvers import Solver
    t0=time.time();s=Solver(name=solver);n=0
    for c in T.Sclauses(): s.add_clause(c);n+=1
    print('info',T.info,'S-clauses',n,'t=%.0f'%(time.time()-t0),flush=True)
    s.add_clause([1,-1]);added=[];rd=0
    first=s.solve();print(' (S)+constants alone:',first,flush=True)
    r=first
    while r:
        mod={abs(l):(1 if l>0 else -1) for l in s.get_model()}
        for v in T.inv: mod.setdefault(v,1)
        b=T.broken(mod)
        rd+=1
        if rd%10==1: print('  round',rd,'broken',len(b),'total',len(added),'t=%.0f'%(time.time()-t0),flush=True)
        if not b: break
        for c in b: s.add_clause(list(c));added.append(c)
        r=s.solve()
    print('ANSWER',T.K,'x',T.R,'members',len(T.mem),':','HAS A SOLUTION' if r else 'NO SOLUTION','rounds',rd,'member clauses',len(added),'t=%.0f'%(time.time()-t0),flush=True)
    if save: json.dump(added,open(save,'w'))
    return r,added
