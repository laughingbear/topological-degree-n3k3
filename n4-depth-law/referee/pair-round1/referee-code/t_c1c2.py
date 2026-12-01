# C1 (all pairs, including adjacent) and C2 (pattern lemma) on random and climbed maps; and the authors' data through my code.
import numpy as np, json, glob, collections, sys, time
from scipy.optimize import linprog
from core import *
rng=np.random.default_rng(777)
def pattern(C,y):
    """slot pattern of y at d ~ -C_{y+1} (mod C_y), from the definition; returns (string, sum, n_cone_triangles_covering)"""
    V=len(C); Cn=C/np.linalg.norm(C,axis=1)[:,None]
    for eps in (1e-6,1e-5,1e-7,1e-4):
        d=-Cn[(y+1)%V]+eps*rng.standard_normal(4)
        E=Ev(Cn,u=d); F=E.F; isy=(F==y); has=isy.any(1); cov=(E.pos|isy).all(1)&has
        pat=[]; cone=0
        for a in np.where(has)[0]:
            G=set(int(g) for g in F[a])
            if (y+1)%V in G: cone+=int(cov[a])
        for m in range(V-4):
            j=(y+2+m)%V; G={(y-1)%V,y,j,(j+1)%V}
            a=[k for k in np.where(has)[0] if set(int(g) for g in F[k])==G][0]
            pat.append('.' if not cov[a] else '+' if E.sg[a]>0 else '-')
        pat=''.join(pat); s=pat.count('+')-pat.count('-')
        if s==Ev(Cn,rng=rng).w([y]) and E.minlam>1e-9: return pat,s,cone
    return None
def is_halfspace(C,U):
    V=len(C); A=[];bb=[]
    for k in range(V):
        if k in U: A.append(-C[k]); bb.append(-1.0)
        else: A.append(C[k]); bb.append(0.0)
    Cn=np.array(A)/np.abs(C).max()
    r=linprog(np.zeros(4),A_ub=Cn,b_ub=np.array(bb),bounds=[(None,None)]*4,method='highs'); return r.status==0
st=collections.Counter(); viol=[]
def check_map(C,tag):
    V=len(C); b=bof(V); E=Ev(C,rng=rng)
    if E.minlam<1e-9 or E.mindet<1e-12: return
    w1=E.all_w1(); w2=E.all_w2(); st[tag+': maps']+=1
    assert abs(w1).max()<=b
    for x in range(V):
        for y in range(x+1,V):
            S=w1[x]+w1[y]-w2[x,y]; d=cdist(x,y,V); st[tag+': pairs']+=1
            if abs(S)>2*b: viol.append(('S>2b',V,x,y,S))
            if S==2*b:
                st[tag+f': S=2b at V={V} dist={d}']+=1
                if (w1[x],w1[y],w2[x,y])!=(b,b,0): viol.append(('equality not (b,b,0)',V,x,y))
            if (w1[x],w1[y],w2[x,y])==(b,b,0) and S!=2*b: viol.append(('?',))
            if d>=2 and abs(w2[x,y])>1: viol.append(('|w_xy|>1 nonadjacent',V,x,y,int(w2[x,y])))
            if d>=2 and V%2==1 and w1[y]==b and w2[x,y]!=1: viol.append(('Edge Lemma',V,x,y,int(w2[x,y])))
            if d>=2 and V%2==1 and w1[x]==b and w2[x,y]!=1: viol.append(('Edge Lemma',V,x,y,int(w2[x,y])))
    # C2 at every extremal vertex
    for y in range(V):
        if abs(w1[y])==b:
            Cc=C if w1[y]==b else C*np.array([1,1,1,-1.0])   # mirror image if w_y=-b
            r=pattern(Cc,y)
            if r is None: st[tag+': pattern numerically unresolved']+=1; continue
            pat,s,cone=r; st[tag+f': extremal vertices V%2={V%2}']+=1
            good=cone==0 and '-' not in pat and '++' not in pat and pat.count('+')==b
            if V%2==1: good=good and pat=='+'+'.+'*(b-1)
            if not good: viol.append(('pattern',V,y,pat,cone))
            st[tag+f': pattern ok']+=good
            if V%2==0 and good: st[tag+f': V={V} k={[k for k in range(b+1) if pat==''.join("+" if (m%2==1 and m<=2*k-1) or (m%2==0 and m>=2*k+2) else "." for m in range(1,2*b+1))]}']+=1
T0=time.time()
for V in range(5,13):
    for it in range(150):
        C=rng.standard_normal((V,4))
        if it%3==1: C*=np.exp(rng.standard_normal((V,1)))
        if it%3==2: C+=rng.standard_normal(4)*2
        check_map(C,'random')
# climbs: maximise max_pairs S + max_v w_v (plateau walk), checking every 25th accepted state and the final state
for V in (6,7,8,9,10,11):
    b=bof(V); t1=time.time()
    while time.time()-t1<(25 if V<10 else 40):
        C=rng.standard_normal((V,4)); u=rng.standard_normal(4)
        def sc(C):
            E=Ev(C,u=u)
            if E.minlam<1e-9: return None
            w1=E.all_w1(); w2=E.all_w2(); S=w1[:,None]+w1[None,:]-w2; np.fill_diagonal(S,-99); return 2*S.max()+w1.max()
        cur=sc(C); acc=0
        if cur is None: continue
        for i in range(1500):
            Q=C.copy(); k=rng.integers(V); Q[k]+=10**rng.uniform(-2.5,0)*np.linalg.norm(C[k])*rng.standard_normal(4)
            s=sc(Q)
            if s is not None and s>=cur:
                C,cur=Q,s; acc+=1
                if acc%25==0: check_map(C,'climbed')
        check_map(C,'climbed')
# authors' data
for fn in sorted(glob.glob(PKG+'/data/found*.json')):
    for Ci,U in json.load(open(fn)):
        C=np.array(Ci,float); V=len(C); b=bof(V); x,y=U
        Ci_=[[int(v) for v in r] for r in Ci]
        for _ in range(9):
            try:
                u=[int(v) for v in rng.integers(-10**5,10**5,4)]; tr=(exact_w(Ci_,[x],u),exact_w(Ci_,[y],u),exact_w(Ci_,[x,y],u),exact_w(Ci_,[],u)); break
            except ValueError: pass
        px=pattern(C if tr[0]>0 else C*np.array([1,1,1,-1.0]),x); py=pattern(C if tr[0]>0 else C*np.array([1,1,1,-1.0]),y)
        st[f"authors' data V={V} dist={cdist(x,y,V)} exact (w_x,w_y,w_xy,deg)={tr} half-space pair (my LP): {is_halfspace(C,U)} patterns at x,y: {px[0]},{py[0]}"]+=1
        check_map(C,"authors' data")
for k,v in sorted(st.items()): print(f"{v:7d}  {k}")
print("VIOLATIONS:",len(viol),viol[:20])
