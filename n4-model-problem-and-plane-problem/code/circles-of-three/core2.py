from core import *
for tr in [((2,2,3),(3,0,0),(3,2,2)),((2,2,3),(2,0,1),(3,2,2)),((3,3,3),(3,0,0),(5,3,1)),((3,2,2),(3,0,0),(4,2,1)),((3,2,2),(4,1,0),(4,3,2)),((2,1,2),(3,0,0),(3,2,2))]:
    cnt=collections.Counter()
    for fn in sorted(glob.glob('s44_*.txt')):
        d,mem=load(fn,4,4,1);C=Conf(d)
        if not(before(C,tr[0],tr[1]) and before(C,tr[1],tr[2])): continue
        cnt[core(C,*tr)]+=1
    print(tr)
    for k,v in cnt.most_common(5): print('   ',v,k)
