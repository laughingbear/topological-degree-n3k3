from fractions import Fraction as Fr
z=[(8623224,6002698),(3155837,8539202),(-2704302,11239898),(-6981013,7785743),(-8157086,947632),(-9139745,-4874952),(-4198754,-7566511),(-886578,-9117183),(3429939,-7886346),(8019365,-6355165),(10142559,0)]
s=[5000000000000,41777607307500,81292717884000,101834613568500,38508352382500,5000000000000,99724224300000,70658039677500,20206865594500,-1960994037500,-12489275976500]
t=[195000000000000,158222392692500,118576020176000,46863106331500,134064271577500,195000000000000,-90275775700000,-61034341657500,22967151945500,78803126857500,161858543156500]
mem="1-2-5, 0-5-10, 5-8-9, 4-9-10, 0-3-4, 4-5-7, 4-6-8, 1-3-10, 2-8-10, 0-1-8, 2-3-9, 3-7-8, 1-6-9, 3-5-6, 0-7-9, 0-2-6, 6-7-10"
M=[tuple(map(int,x.strip().split('-'))) for x in mem.split(',')]
import itertools
P=[p for m in M for p in itertools.combinations(m,2)]; assert len(set(P))==len(P)==51
def det(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
for i in range(11): assert det(z[i],z[(i+1)%11],z[(i+2)%11])>0
mn=9
for a,b,c in M:
    D=det(z[a],z[b],z[c]); lo,hi=Fr(0),Fr(1)
    for p in range(11):
        if p in (a,b,c): continue
        la,lb,lc=Fr(det(z[p],z[b],z[c]),D),Fr(det(z[a],z[p],z[c]),D),Fr(det(z[a],z[b],z[p]),D)
        f=lambda h: h[p]-la*h[a]-lb*h[b]-lc*h[c]
        S,T=f(s),f(t) # (1-th)S+th T>0
        if S==T: assert S>0; continue
        r=S/(S-T)
        if T>S: lo=max(lo,r)
        else: hi=min(hi,r)
    assert lo<hi,(a,b,c); mn=min(mn,hi-lo)
print('17 members ok, shortest',float(mn))
