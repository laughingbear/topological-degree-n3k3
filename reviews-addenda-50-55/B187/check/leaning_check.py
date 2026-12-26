# Review B187, own exact check (fractions only) of Lemma X, bottom lemma, climb inequality and the dip counts on the leaning family.
# Family rebuilt from the formulas in P684 section 5: s = 3i + t, group walls t - h = zeta_l = l^2/(10 n^2), rows r_j, hubs t_b.
import sys
from fractions import Fraction as F
from collections import Counter
f=int(sys.argv[1]); tilt=(len(sys.argv)<3 or sys.argv[2]!='flat'); n=f*f
eps=F(1,1000*n*n); eta=eps/(100*n); e=eps if tilt else F(0)
P=[]
for i in range(f):
    p=[F(3*i),F(0),F(-9*i*i,2)]; grp=[tuple(p)]
    for l in range(1,f):
        z=F(l*l,10*n*n); p=[p[0]+eta,p[1]-eta,p[2]-eta*(3*i+z)]; grp.append(tuple(p))
    P+=grp
P=[(a,b-e*a,c) for a,b,c in P]
r=[F(2*j+1,2*n) for j in range(n)]
Q=[(F(0),x+F(1,4),-x*x/2) for x in r]
B=[]
for i in range(f):
    for b in range(f):
        t=F(2*b+1,2*f); B.append((3*i+t+F(1,4),-F(9*i*i,2)-3*i*(t+F(1,4))-t*t/2))
S0,S1,H0,H1=F(-1,2),F(3*f),F(-1,10),F(3)
def walls(X):
    out=[]
    for a in range(len(X)):
        for b in range(a+1,len(X)):
            up,dn=(X[a],X[b]) if X[a][1]>X[b][1] else (X[b],X[a])
            t=up[1]-dn[1]
            if t==0: continue            # vertical wall (only in the untilted family)
            w=-(up[0]-dn[0])/t; c=-(up[2]-dn[2])/t
            lo,hi=S0,S1; ok=True
            def cut(A,C):                # keep A*s + C >= 0
                nonlocal lo,hi,ok
                if A>0: lo=max(lo,-C/A)
                elif A<0: hi=min(hi,-C/A)
                elif C<0: ok=False
            for x in X:
                if x is up or x is dn: continue
                cut(up[0]-x[0]+(up[1]-x[1])*w, up[2]-x[2]+(up[1]-x[1])*c)
                if not ok or lo>=hi: break
            cut(w,c-H0); cut(-w,H1-c)
            if ok and lo<hi: out.append(dict(up=up,dn=dn,t=t,w=w,c=c,lo=lo,hi=hi,cr=[]))
    return out
WP,WQ=walls(P),walls(Q)
val=lambda x,s,h:x[0]*s+x[1]*h+x[2]
sg=Counter()
for W in WP:
    for Y in WQ:
        if W['w']==Y['w']: continue
        s=(Y['c']-W['c'])/(W['w']-Y['w'])
        if W['lo']<s<W['hi'] and Y['lo']<s<Y['hi']:
            mu=abs(W['w']-Y['w']); sg[Y['w']>W['w']]+=1
            kb=W['dn'][1]+Y['dn'][1]; x=dict(s=s,mu=mu,kb=kb,kt=kb+W['t']+Y['t'],W=W,Y=Y)
            assert kb>0
            W['cr'].append(x); Y['cr'].append(x)
# hub polygon: upper envelope of the lines
B.sort(); hull=[]
for b in B:
    while hull:
        x=(hull[-1][1]-b[1])/(b[0]-hull[-1][0])
        if len(hull)>1 and x<=hull[-1][2]: hull.pop()
        else: break
    hull.append((b[0],b[1],x if hull else S0-100))
assert len(hull)==n
def H(s): return max(b[0]*s+b[1] for b in B)
def Hs(s,side):
    m=H(s); L=[b[0] for b in B if b[0]*s+b[1]==m]; return max(L) if side>0 else min(L)
def dips(W,oth):
    own=W['up']; g=lambda s:val(own,s,W['w']*s+W['c'])+max(val(o,s,W['w']*s+W['c']) for o in oth)
    pts=sorted({W['lo'],W['hi']}|{x['s'] for x in W['cr']}|{b[2] for b in hull if W['lo']<b[2]<W['hi']})
    d=[g(s)-H(s) for s in pts]; z=[]          # zeros of g - H with direction
    for a,b,u,v in zip(pts,pts[1:],d,d[1:]):
        if u*v<0: z.append((a+(b-a)*u/(u-v), 'in' if u>0 else 'out'))
        assert u!=0 and v!=0
    D=[(z[i][0],z[i+1][0]) for i in range(len(z)-1) if z[i][1]=='in']
    W['dips']=[]
    for a,b in D:
        c=[x for x in W['cr'] if a<x['s']<b]
        tj=lambda x:(x['Y']['t'] if x['W'] is W else x['W']['t'])
        J=dict(a=a,b=b,cr=c,bend=sum(tj(x)*x['mu'] for x in c),dl=sum(tj(x) for x in c))
        # dip identity by slopes: slope of g just inside the two ends
        e1=min([p for p in pts if p>a]); e0=max([p for p in pts if p<b])
        sa=(g(e1)-0-g(a))/(e1-a); sb=(g(b)-g(e0))/(b-e0); J['ident']=(sb-sa==J['bend']); J['I']=(sa,sb); J['g']=g
        W['dips'].append(J)
for W in WP: dips(W,Q)
for Y in WQ: dips(Y,P)
def dip_at(W,s): return next((J for J in W['dips'] if J['a']<s<J['b']),None)
print('f',f,'n',n,'crossing signs',dict(sg),'P-dips',sum(len(W['dips']) for W in WP),'Pp-dips',sum(len(W['dips']) for W in WQ))
print(' dips per P-wall that has any',Counter(len(W['dips']) for W in WP),' dips per Pp-wall',Counter(len(W['dips']) for W in WQ))
print(' jump ratio of P %.4g'%(max(W['t'] for W in WP)/min(W['t'] for W in WP)))
print(' dip identity (when vertical walls absent):',all(J['ident'] for W in WP+WQ for J in W['dips']))
print(' steep (mu>100) crossings per Pp-dip',Counter(sum(x['mu']>100 for x in J['cr']) for Y in WQ for J in Y['dips']))
nX=bad=0; rat=[]; ws=F(0); allc=0
for W in WP:
    for x in W['cr']:
        a,b=dip_at(W,x['s']),dip_at(x['Y'],x['s'])
        if a and b:
            nX+=1; lhs=x['kt']*x['mu']; rhs=a['bend']+b['bend']; bad+=lhs>rhs; rat.append(rhs/lhs)
            ws+=W['t']*x['Y']['t']*x['mu']*(x['kt']-a['dl']-b['dl'])
        allc+=bool(a) != bool(b)
print(' Lemma X: tested',nX,'violations',bad,'smallest ratio %.4f'%min(rat),'| crossings in a complete dip of only ONE wall:',allc)
print(' weighted sum over crossings doubly complete (claimed <= 0): %.4g'%ws)
for nm,own,k in (('P',WP,'Y'),('Pp',WQ,'W')):
    nb=ok=0; share=[];rj=[];rm=[];q=[];lem=0
    for W in own:
        for J in W['dips']:
            x=min(J['cr'],key=lambda x:J['g'](x['s'])-H(x['s'])); s=x['s']; Y=x[k]
            J2=dip_at(Y,s)
            if not J2: continue
            nb+=1; tj=lambda c:(c['Y'] if Y is c['W'] else c['W'])['t']
            if Y['w']>W['w']: T=[c for c in J2['cr'] if c['s']<s]; need=x['kb']*x['mu']+Hs(s,-1)-Hs(J2['a'],1)
            else: T=[c for c in J2['cr'] if c['s']>s]; need=x['kb']*x['mu']+Hs(J2['b'],-1)-Hs(s,1)
            cl=sum(tj(c)*c['mu'] for c in T); ok+=cl>=need; q.append(cl/need)
            m=max(T,key=lambda c:tj(c)*c['mu']); share.append(tj(m)*m['mu']/cl); rj.append(tj(m)/W['t']); rm.append(m['mu']/x['mu'])
    print(' climb at',nm,'bottoms:',nb,'ok',ok, '' if not nb else 'climb/need %.3f..%.3f share>=%.4f jump ratio %.3g..%.3g mu ratio %.3g..%.3g'%tuple(map(float,(min(q),max(q),min(share),min(rj),max(rj),min(rm),max(rm)))))
