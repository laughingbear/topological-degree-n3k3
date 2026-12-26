from nodetypes import *
def dec(i):
    d=[]
    for b in(3,3,3,3,2,2,3,3,3,3): d.append(i%b); i//=b
    return tuple(d[::-1])
ids=[tuple(map(int,l.split()[:1])) [0] for l in open('/home/claude/gap1/B220/work/table.txt')]
assert all(dec(i)==k for i,k in zip(ids,rows))
T2=[int(l.split()[0]) for l in open('/home/claude/gap1/B220/work/table2.txt')]
print('types',len(T2),'listed all among them',set(ids)<=set(T2))
mine={i for i in T2 if run(dec(i),1) is False}
L=set(ids); print('impossible, mine',len(mine),'listed',len(L),'listed but possible for me',sorted(L-mine)[:10],len(L-mine),'only mine',sorted(mine-L)[:10],len(mine-L))
import random; five=random.Random(223).sample(sorted(L),5); print('five at random:',[(i,dec(i),i in mine) for i in five])
