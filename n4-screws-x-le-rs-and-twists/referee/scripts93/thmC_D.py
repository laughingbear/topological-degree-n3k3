# Theorem C test: count D = #{(theta,theta'): pi(P(theta))=pi(AP(theta')), rho_P<rho_AP} on every disjoint screw of
# b91scan.json (0<r<s<V/2, coinc false, x not None), using the C^1 lifted graph beta=B_P(alpha) of pi(P).
# FLOAT (root counting on a grid + bisection); compare rs - x with D, and N_above with -D.
import json, math, sys, numpy as np
G=int(sys.argv[1]) if len(sys.argv)>1 else 6000
TWO=2*math.pi
def mk(V,r,s):          # z frequency r > w frequency s >0
    f1=TWO*r/V; f2=TWO*s/V; k1=math.tan(f1/2); k2=math.tan(f2/2)
    c1,s1,c2,s2=math.cos(f1/2)**2,math.sin(f1/2)**2,math.cos(f2/2)**2,math.sin(f2/2)**2
    def BP(a):
        j=np.floor(a/f1); u=a-j*f1-f1/2; tau=np.tan(u)/k1
        return j*f2+f2/2+np.arctan(k2*tau), 0.5*np.log((c1+tau*tau*s1)/(c2+tau*tau*s2))
    return f1,BP
def count(V,r,s):
    f1,BP=mk(V,r,s); c=0.31372*f1
    a=c+np.arange(G)*f1/G; nb=na=0; roots=[]
    bp,rp=BP(a)
    for l in range(r):
        def h(al): return (BP(al)[0]-(BP(al+TWO*l-math.pi)[0]+math.pi))/TWO
        hv=h(a); hv_end=h(np.array([c+f1]))[0]
        allv=np.append(hv,hv_end); fl=np.floor(allv)
        idx=np.where(np.diff(fl)!=0)[0]
        for i in idx:
            if abs(fl[i+1]-fl[i])!=1: return None
            lev=max(fl[i],fl[i+1]); lo=a[i]; hi=a[i+1] if i+1<G else c+f1
            glo=h(np.array([lo]))[0]-lev
            for _ in range(60):
                mid=(lo+hi)/2; gm=h(np.array([mid]))[0]-lev
                if (gm>0)==(glo>0): lo,glo=mid,gm
                else: hi=mid
            al=(lo+hi)/2; rP=BP(np.array([al]))[1][0]; rA=BP(np.array([al+TWO*l-math.pi]))[1][0]
            if rP<rA: nb+=1
            else: na+=1
    return V*nb, V*na
data=json.load(open('lk/b91scan.json'))
ok=bad=skip=0; viol=0; rows=[]
for e in data:
    if e.get('coinc') or e['x'] is None: continue
    V,r,s,x=e['V'],e['r'],e['s'],e['x']
    if x>r*s: viol+=1
    res=count(V,s,r)
    if res is None: skip+=1; continue
    D,Na=res
    both=((r//e['g'])%2==1 and (s//e['g'])%2==1)
    good=(r*s-x==D and Na==D)
    ok+=good; bad+=(not good)
    if not good or (V,r,s) in [(15,1,3),(7,1,3),(14,2,6),(30,4,12),(18,5,8)]:
        print('V=%d r=%d s=%d both-odd=%s x=%d rs-x=%d D=%d N_above_pairs=%d %s'%(V,r,s,both,x,r*s-x,D,Na,'OK' if good else 'MISMATCH'))
print('G=%d: disjoint screws tested %d, x>rs violations %d, rs-x==D (and #above==D) on %d, mismatch %d, skipped %d'%(G,ok+bad,viol,ok,bad,skip))
