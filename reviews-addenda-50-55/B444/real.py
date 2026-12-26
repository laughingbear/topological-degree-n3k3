import pickle,json,itertools as it
from fractions import Fraction
from glob import *
from ctl5det import det,sg
G,Fc,C=pickle.load(open("raw.pkl","rb")); W=windows()
def test(fn,p,m):
    d=json.load(open(fn)); P=d['rays4']; M=[tuple(t) for t in d['members']]
    P=[[Fraction(str(x)) for x in r] for r in P]; names=d.get('corner_names')
    # recover rows/cols from the member structure: names if present, else order a.. b.. c..
    if names: ia={n:i for i,n in enumerate(names)}; 
    na=p+m-1
    A=lambda i:i+m-1; B=lambda j:na+j-1; Cc=lambda k:na+p+k-1
    ok={frozenset((A(j-k),B(j),Cc(k))) for j in range(1,p+1) for k in range(1,m+1)}=={frozenset(t) for t in M}
    if not ok and not names:
        A=lambda i:p+m+i+m-1; B=lambda j:j-1; Cc=lambda k:p+k-1
        ok={frozenset((A(j-k),B(j),Cc(k))) for j in range(1,p+1) for k in range(1,m+1)}=={frozenset(t) for t in M}; assert ok; print('order b,c,a: all',p*m,'members present')
    if not ok:
        # deduce groups by names
        a=[i for i,n in enumerate(names) if n[0]=='a']; b=[i for i,n in enumerate(names) if n[0]=='b']; c=[i for i,n in enumerate(names) if n[0]=='c']
        num=lambda i:int(names[i][1:]); a={num(i):i for i in a}; b={num(i):i for i in b}; c={num(i):i for i in c}
        found=None
        for (sj,oj),(sk,ok_),(s1,s2,o) in it.product([(1,0)],[(1,0)],it.product((1,-1),(1,-1),range(-20,21))):
            try:
                if all(frozenset((a[s1*j+s2*k+o],b[j],c[k])) in {frozenset(t) for t in M} for j in b for k in c): found=(s1,s2,o);break
            except KeyError: continue
        print(fn,"index rule a = s1 j + s2 k + o:",found,sorted(a),sorted(b),sorted(c))
        s1,s2,o=found; lb,lc=min(b),min(c); mc=max(c)
        if s1*s2==-1: bj=lambda j:b[lb+j-1]; ck=lambda k:c[lc+k-1]; j0,k0=lb-1,lc-1; ai=lambda j,k:a[s1*(j+j0)+s2*(k+k0)+o]
        else: bj=lambda j:b[lb+j-1]; ck=lambda k:c[mc-k+1]; ai=lambda j,k:a[s1*(j+lb-1)+s2*(mc-k+1)+o]
        q=len(b); r=len(c); amap={j-k:ai(j,k) for j in range(1,q+1) for k in range(1,r+1)}; A=lambda i:amap[i]; B=bj; Cc=ck; p,m=q,r
    tot=0;v=[0,0,0];zero=0;gl=[]
    for d1,d2 in ((1,3),(3,1),(1,2),(2,1)):
        rows=[0,d1,d2,d1+d2]
        if len(set(e*d1+f*d2 for e in(-1,0,1) for f in(-1,0,1)))<9: continue
        for j0 in range(1,p+1-d1-d2):
            for k0 in range(1,m+1-d1-d2):
                pts=[]
                for n in NP:
                    if n[0]=='a': pts.append(P[A(j0-k0+n[1]*d1+n[2]*d2)])
                    elif n[0]=='b': pts.append(P[B(j0+n[1]*d1+n[2]*d2)])
                    else: pts.append(P[Cc(k0+n[1]*d1+n[2]*d2)])
                s=[0]+[sg(det([pts[i] for i in u])) for u in it.combinations(range(17),4)]; zero+=s[1:].count(0); tot+=1
                for i,cl in enumerate((G if tot<=2 else [],Fc,C)): v[i]+=sum(not any(s[abs(x)]*x>0 for x in c) for c in cl)
                # how far from equal windows
                bad=0
                ws=list(W.values())
                for pl in it.combinations(range(7),4):
                    for g in (ws[1:5],ws[5:9]):
                        q=[(lambda l:s[abs(l)]*(1 if l>0 else -1))(L(*[w[i] for i in pl])) for w in g]; bad+=min(q.count(1),q.count(-1))
                gl.append(bad)
    print(fn,p,"x",m,"sub-grids tested",tot,"zero dets",zero,"violated G,F,C:",v,"| departures from equal windows (min):",min(gl),flush=True)
S="../shapes/";Bk="../breaker-calib/"
for f,p,m in ((S+"GRID-5x9-45.json",5,9),(Bk+"found-6x8-1.json",6,8),(Bk+"found-6x7-1.json",6,7),(Bk+"found-5x8-3.json",5,8)): test(f,p,m)
