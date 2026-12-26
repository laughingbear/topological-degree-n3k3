from lib import *
import itertools
f=F
p=(f(-4),f(-1),f(-5,4),f(0));p1=(f(-9,8),f(-1),f(-1,2),f(23,8));q1=(f(1,4),f(-1),f(-13,8),f(-3,2));q_=(f(9,4),f(-1),f(17,8),f(15,8))
e,O,A,B=f(1),f(7,4),f(9,2),f(21,4)
def show(C,T,name):
    ts={k:C[k][3] for k in 'eOAB'}
    print(name,'order',''.join(sorted(ts,key=ts.get)),'common heights:',common(T,C) is not None)
def table(tr,refl):
    s=lambda c:((-c[0] if refl else c[0]),c[1],c[2],(-c[3] if tr else c[3]))
    C=dict(e=s((0,0,1,e)),O=s((0,0,1,O)),A=s((0,0,1,A)),B=s((0,0,1,B)),p=s(p),P=s(p1),Q=s(q1),q=s(q_))
    if refl: C=dict(e=C['e'],O=C['O'],A=C['B'],B=C['A'],p=C['q'],P=C['Q'],Q=C['P'],q=C['p'])
    return C
T=[('e','p','q'),('A','P','q'),('B','p','Q'),('O','P','Q')]
for tr in(0,1):
    for refl in(0,1): show(table(tr,refl),T,'P1030 sect.4 example, time reversed=%d reflected=%d'%(tr,refl))
# which of the hubs asked for in N' exist: zeros of the three Phi and their slopes
C=table(0,0)
for n,(a_,b_,r,t) in dict(pq_q1=('p','q','Q',e),p1q_q1=('P','q','Q',A),pq1_p1=('p','Q','P',B)).items():
    P0,P1=Phi(C[a_],C[b_],C[r],f(0)),Phi(C[a_],C[b_],C[r],f(1)); print(n,'slope',P1-P0,'zero at',-P0/(P1-P0),'time of its triangle',t)
# Lemma M with free corners: random search for 6 triangles without a crossing in the forbidden configuration
random.seed(7)
R=lambda n=40:f(random.randint(-n,n),8)
T6=[('t11','p1','q1'),('t12','p1','q2'),('t22','p2','q2'),('t21','p2','q1'),('h','s1','r'),('g','s2','r')]
def mk():
    xs=sorted(random.sample(range(-60,60),7)); c={}
    names=['p1','p2']; random.shuffle(names); qs=['q1','q2']; random.shuffle(qs)
    c[names[0]],c[names[1]],c['r'],c[qs[0]],c[qs[1]]=[(f(x,8),f(-1),R(),R()) for x in xs[:5]]
    c['s1']=(R(),f(random.choice([-1,1])),R(),R()); c['s2']=(R(),f(random.choice([-1,1])),R(),R())
    a_,h,b_=sorted(random.sample(range(-40,40),3)); a2,g,b2=sorted(random.sample(range(-40,40),3))
    for n,v in zip(('t11','h','t12','t22','g','t21'),(a_,h,b_,a2,g,b2)): c[n]=(0,0,1,f(v,8))
    return c
def valid(c):
    v={n:c[n][3] for n in('t11','h','t12','t22','g','t21')}
    return v['t11']<v['h']<v['t12'] and v['t22']<v['g']<v['t21'] and len(set(v.values()))==6 and max(c['p1'][0],c['p2'][0])<c['r'][0]<min(c['q1'][0],c['q2'][0]) and c['p1'][0]!=c['p2'][0]and c['q1'][0]!=c['q2'][0]
def score(c,cut=99):
    k=0
    for i,j in itertools.combinations(range(6),2):
        k+=pair(T6[i],T6[j],c) is None
        if k>cut: return k
    return k
import time; t0=time.time(); best=99; found=None
while time.time()-t0<330 and not found:
    c=mk(); s=score(c)
    for _ in range(350):
        d=dict(c); k=random.choice(list(d)); v=list(d[k])
        if k[0] in 'thg' : v[3]+=f(random.randint(-12,12),8)
        else:
            i=random.choice([0,2,3]); v[i]+=f(random.randint(-16,16),8)
        d[k]=tuple(v)
        if not valid(d): continue
        s2=score(d,s)
        if s2<=s: c,s=d,s2
        if s==0: found=c;break
        if time.time()-t0>330: break
    best=min(best,s)
print('Lemma M search: best number of crossing pairs',best)
if found:
    print({k:tuple(map(str,v)) for k,v in found.items()})
    print('pairs with a checked witness:',sum(pair(T6[i],T6[j],found) is not None for i,j in itertools.combinations(range(6),2)),'of 15; circles of three:',sum(common([T6[i] for i in s],{k:found[k] for i in s for k in T6[i]}) is None for s in itertools.combinations(range(6),3)),'of 20')
