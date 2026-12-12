# P381a window-lemma checks (run in the PC kernel; needs walk378 / greedy379 / count380 on the path)
import itertools, collections, time
import walk378 as W
WT = W.WT

def mat(t,s,P,pr,first=False,last=False):
    # M[b][b'] : sigma_l = b (or 1 if first), sigma_u = 1-b' (or 1 if last)
    M={}
    for b in (0,1):
        for bp in (0,1):
            sl=1 if first else b; su=1 if last else 1-bp
            M[(b,bp)]=WT[(t,s,P,pr,sl,su)]
    return M

def best(t,s,P,pr): return min(WT[(t,s,P,pr,a,b)] for a in (0,1) for b in (0,1))

def options(first=False,last=False):
    """window options: (role, crossL, crossU, M_empty, M_priced)"""
    out=set()
    for t,s,P in base:
        cl='Sl' in s; cu='Su' in s
        allowed=[p for p in P if not (first and p=='Xup') and not (last and p=='Ylo')]
        z=best(t,s,P,frozenset())
        M0=mat(t,s,P,frozenset(),first,last); key0=tuple(sorted(M0.items()))
        out.add(('U',cl,cu,key0,key0))
        for p in allowed:
            if best(t,s,P,frozenset([p]))-z==-1:
                out.add(('E',cl,cu,key0,tuple(sorted(mat(t,s,P,frozenset([p]),first,last).items()))))
        if len(allowed)==2:
            pr=frozenset(allowed)
            if any(WT[(t,s,P,pr,a,b)]-WT[(t,s,P,frozenset(),a,b)]<=0 for a in (0,1) for b in (0,1)):
                out.add(('R',cl,cu,key0,tuple(sorted(mat(t,s,P,pr,first,last).items()))))
    return [dict(role=r,cl=cl,cu=cu,M0=dict(m0),MP=dict(mp)) for r,cl,cu,m0,mp in out]

def segmin(L,mats,R):
    # L: vector over b0 (or None if chain start: first matrix has fixed sigma_l, use b0 = 0 dummy)
    # dp over bits
    cur={0:(L[0] if L else 0), 1:(L[1] if L else 0)} if L else {0:0}
    for M in mats:
        nxt={}
        for b,v in cur.items():
            for bp in (0,1):
                w=v+M[(b,bp)]
                if bp not in nxt or w<nxt[bp]: nxt[bp]=w
        cur=nxt
    if R is None: return min(cur.values())   # chain end: last matrix ignores b' (sigma_u fixed)
    return min(v+R[b] for b,v in cur.items())

def check(shape):
    """shape: list of roles e.g. ['E'], ['E','U','R']; all placements (interior / chain start / chain end / both)"""
    res=collections.Counter(); fails=[]
    n=len(shape)
    for first in (False,True):
        for last in (False,True):
            for combo in itertools.product(*[OPT[(first and i==0, last and i==n-1)] for i in range(n)]):
                if any(o['role']!=r for o,r in zip(combo,shape)): continue
                if any(combo[i]['cu']!=combo[i+1]['cl'] for i in range(n-1)): continue
                Ls=[None] if first else Lprof[combo[0]['cl']]
                Rs=[None] if last else Rprof[combo[-1]['cu']]
                e=sum(1 for r in shape if r=='E')
                for L in Ls:
                    for R in Rs:
                        a=segmin(L,[o['MP'] for o in combo],R); b=segmin(L,[o['M0'] for o in combo],R)
                        ok = a <= b - e
                        res[(first,last,ok)]+=1
                        if not ok and len(fails)<5: fails.append((first,last,L,R,[(o['role'],o['cl'],o['cu']) for o in combo],str(a),str(b)))
    return res,fails

def win_opts_actual(A,f,k):
    fa=A[f]; s_=fa['s']; t,s,P=fa['tile'],fa['sing'],frozenset(fa['ports'])
    shared=[n for n,Q in fa['ports'].items() if Q is not None]
    z=best(t,s,P,frozenset()); out=[]
    for p in shared:
        if best(t,s,P,frozenset([p]))-z==-1: out.append(('E',frozenset([p])))
    if len(shared)==2:
        pr=frozenset(shared)
        if any(WT[(t,s,P,pr,a,b)]-WT[(t,s,P,frozenset(),a,b)]<=0 for a in (0,1) for b in (0,1)): out.append(('R',pr))
    return out

def seg_test(A,k,s,pr,role):
    """segment W(s-1),W(s),W(s+1); outer bits: sigma_l of W(s-1), sigma_u of W(s+1) (all values); inner bits mu_s, mu_{s+1}"""
    fails=0; cases=0; pats=set()
    wins={A[f]['s']:A[f] for f in A if A[f]['kind']=='W'}
    W_=wins[s]; t,sg,P=W_['tile'],W_['sing'],frozenset(W_['ports'])
    left=wins.get(s-1); right=wins.get(s+1)
    for xl in ((0,1) if left else (None,)):
        for xr in ((0,1) if right else (None,)):
            def tot(prc):
                best_=None
                for a in ((0,1) if left else (1,)):          # sigma_l of W(s) = mu_s (fixed 1 at chain start)
                    for b in ((0,1) if right else (1,)):     # sigma_u of W(s) = 1 - mu_{s+1} (fixed 1 at chain end)
                        v=WT[(t,sg,P,prc,a,b)]
                        if left: v+=WT[(left['tile'],left['sing'],frozenset(left['ports']),frozenset(),xl,1-a)]
                        if right: v+=WT[(right['tile'],right['sing'],frozenset(right['ports']),frozenset(),1-b,xr)]
                        best_=v if best_ is None else min(best_,v)
                return best_
            cases+=1
            e=1 if role=='E' else 0
            if not tot(pr)<=tot(frozenset())-e: fails+=1
    return cases,fails

def chain_F(A,k,pr_by_s):
    wins={A[f]['s']:A[f] for f in A if A[f]['kind']=='W'}
    best_=None
    for bits in itertools.product((0,1),repeat=max(0,k-2)):
        mu={s:bits[s-2] for s in range(2,k)}
        v=0
        for s,w in wins.items():
            sl=1 if s==1 else mu[s]; su=1 if s==k-1 else 1-mu[s+1]
            v+=WT[(w['tile'],w['sing'],frozenset(w['ports']),pr_by_s.get(s,frozenset()),sl,su)]
        best_=v if best_ is None else min(best_,v)
    return best_

def chain_opt_mu(A,k,pr_by_s={}):
    wins={A[f]['s']:A[f] for f in A if A[f]['kind']=='W'}
    best_=None; bm=None
    for bits in itertools.product((0,1),repeat=max(0,k-2)):
        mu={s:bits[s-2] for s in range(2,k)}; v=0
        for s,w in wins.items():
            sl=1 if s==1 else mu[s]; su=1 if s==k-1 else 1-mu[s+1]
            v+=WT[(w['tile'],w['sing'],frozenset(w['ports']),pr_by_s.get(s,frozenset()),sl,su)]
        if best_ is None or v<best_: best_,bm=v,mu
    return best_,bm,wins

def seg_change(A,k,wins,mu0,s,pr,rad):
    """re-optimise only mu bits mu_{s-rad+1..s+rad} (those touching windows s-rad+1..s+rad-1 ... ) keeping others at mu0"""
    lo=max(2,s-rad+1); hi=min(k-1,s+rad)
    free=[j for j in range(lo,hi+1)]
    def val(prc):
        best_=None
        for bits in itertools.product((0,1),repeat=len(free)):
            mu=dict(mu0); mu.update(zip(free,bits)); v=0
            for t_,w in wins.items():
                sl=1 if t_==1 else mu[t_]; su=1 if t_==k-1 else 1-mu[t_+1]
                v+=WT[(w['tile'],w['sing'],frozenset(w['ports']),prc if t_==s else frozenset(),sl,su)]
            best_=v if best_ is None else min(best_,v)
        return best_
    return val(pr)-val(frozenset())

