"""B1 + A8: independent check of dual-polygon identities on random page systems, any m."""
import sys, json, random; sys.path.insert(0,'/home/claude/review80/rev')
from rq import det4, sg, dot, add, sc, neg, lk, Deg, cross3, edge_tri, chain_int
from evalsys import evaluate
X=(3,-7,11,5)
def run(seed):
    rng=random.Random(seed); n=rng.randint(6,12); R=10**6
    H=[tuple(rng.randint(-R,R) for _ in range(4)) for _ in range(n)]
    Q=[tuple(rng.randint(-R,R) for _ in range(4)) for _ in range(n)]
    V=lambda i:H[i%n]
    N=[cross3(V(k),Q[k],V(k+1)) for k in range(n)]
    M=10**9; Hp=[tuple(M*a+b+c for a,b,c in zip(V(k),V(k-1),V(k+1))) for k in range(n)]
    K=[tuple(-10**12*c+rng.randint(-10**6,10**6) for c in v) for v in H]
    p=tuple(rng.randint(-10**9,10**9) for _ in range(4))
    x=lk(H,K,p); xp=lk(Hp,K,p)
    e=evaluate(H,Q,x)
    g=[]
    for k in range(n):
        gk=cross3(N[(k-1)%n],N[k],N[(k+1)%n])
        t=sg(det4(V(k),V(k+1),gk,X))*sg(det4(V(k),V(k+1),Q[k],X))
        if t==0: raise Deg
        g.append(gk if t>0 else neg(gk))
    # coherence via half-circle of G_k: g_{k-1}, g_k both on G_k; same half (w.r.t. +-v_k) iff ...
    inc=[]
    for k in range(n):
        a,b=g[(k-1)%n],g[k]
        assert dot(a,N[k])==0 and dot(a,N[(k-1)%n])==0 and dot(b,N[k])==0 and dot(b,N[(k-1)%n])==0
        # same half circle: sign of coefficient of the component orthogonal to v_k in span(v_k, a, b): use det with two generic vectors
        Y1,Y2=(1,5,-2,3),(-4,1,6,2)
        s1=sg(det4(V(k),a,Y1,Y2)); s2=sg(det4(V(k),b,Y1,Y2))
        # a,b,v_k lie in a 2-plane; a = al v + c u, b = be v + d u; det(v,a,Y1,Y2)=c det(v,u,Y1,Y2)
        inc.append(s1!=s2)
    def W(sign):
        pts=[]
        for k in range(n):
            if inc[k]: pts.append(sc(sign,V(k)))
            pts.append(g[k])
        return pts
    Wm,Wp=W(-1),W(+1)
    Wplain=list(g)
    sig=0; IH=0
    for k in range(n):
        T=(neg(V(k)),neg(V(k+1)),g[k])
        for l in range(n):
            if l in ((k-1)%n,k,(k+1)%n): continue
            if edge_tri(V(l),V(l+1),*T): sig+=sg(det4(V(k),V(k+1),V(l),V(l+1)))
        IH+=chain_int(Hp,[T])
    SL=lk(Hp,H,p); B=sum(chain_int(Hp,[(V(k),V(k+1),g[k])]) for k in range(n))
    lWm=lk(Hp,Wm,p); lWp=lk(Hp,Wp,p); lWpl=lk(Hp,Wplain,p)
    Gs=sum(lk(Hp,[neg(V(k)),g[k],V(k),neg(g[k])],p) for k in range(n) if inc[k])
    return dict(n=n,m=sum(inc),m_ray=e['m'],x=x,xp=xp,id_minus=(x-sig==lWm),id_minusH=(x-IH==lWm),id_plus=(SL-B==lWp),
                diff=(lWm-lWp==Gs),plain_is_one=(lWpl in (lWm,lWp)), plain_eq_minus=lWpl==lWm)
import collections
st=collections.Counter(); bym=collections.Counter()
for s in range(int(sys.argv[1]),int(sys.argv[2])):
    try: r=run(s)
    except (Deg,AssertionError): st['deg']+=1; continue
    st['n']+=1; bym[r['m']]+=1
    for k in ('id_minus','id_minusH','id_plus','diff','plain_is_one'):
        st[k+'_fail']+= not r[k]
    st['m_mismatch']+= r['m']!=r['m_ray']; st['x_ne_xp']+= r['x']!=r['xp']
    if r['m']>=2: st['m2_plain_is_one_fail']+= not r['plain_is_one']
print(dict(st)); print('by m', dict(bym))
