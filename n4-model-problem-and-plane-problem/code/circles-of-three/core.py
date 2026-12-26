import sys,glob,collections
from ex import *
def core(C,m1,m2,m3):
    S=Solver();S.set('core.minimize',True);S.set(unsat_core=True);u=vec('u');w=vec('w')
    nm=['P1<=z','z<=P2','Q2<=z','z<=Q1','t1x<=c','c<=t2x']
    lab=[]
    for tag,(a,b,v) in {'12':(m1,m2,u),'23':(m2,m3,w),'13':(m1,m3,[u[i]+w[i] for i in range(4)])}.items():
        for n,c in zip(nm,C.allowed(a,b,v)):
            S.assert_and_track(c,tag+':'+n)
    S.assert_and_track(u[0]>0,'x12');S.assert_and_track(w[0]>0,'x23')
    r=S.check()
    return None if r==sat else tuple(sorted(map(str,S.unsat_core())))
if __name__=='__main__':
    cnt=collections.Counter()
    for tr in [((2,2,3),(3,0,0),(4,3,2)),((2,2,3),(2,0,1),(4,3,2)),((3,2,2),(4,1,0),(4,3,2)),((3,3,3),(3,0,0),(4,3,2)),((1,1,3),(3,0,0),(3,3,3))]:
        cnt=collections.Counter()
        for fn in sorted(glob.glob('s44_*.txt')):
            d,mem=load(fn,4,4,1);C=Conf(d)
            if not(before(C,tr[0],tr[1]) and before(C,tr[1],tr[2])): continue
            cnt[core(C,*tr)]+=1
        print(tr)
        for k,v in cnt.most_common(6): print('   ',v,k)
