# for each pattern: can one level-3 role be dropped? and a small sufficient set of roles by greedy dropping, dearest first
import sys,time,collections,sat
from pthr import test
from concurrent.futures import ProcessPoolExecutor
PS=sat.read('patterns.pat')
R=['vB','vT','BB','BT','TT','vO','BO','TO']
nm=lambda a,d:a+d if a+d in R else d+a
def go(i):
    allr=set(R); P=PS[i]
    one=[r for r in R if test(P,lambda L,a,d:L<=2 or(L==3 and nm(a,d)!=r))=='IMPOSSIBLE']
    keep=set(R)
    for r in ['TO','TT','BT','BO','vT','vO','vB','BB']:
        k2=keep-{r}
        if test(P,lambda L,a,d:L<=2 or(L==3 and nm(a,d) in k2))=='IMPOSSIBLE': keep=k2
    # level 2 roles as well
    k2=set(R)-{'BB'}
    for r in ['TO','TT','BT','vT','BO','vO','vB']:
        q=k2-{r}
        if test(P,lambda L,a,d:L<=1 or(L==2 and nm(a,d) in q)or(L==3 and nm(a,d) in keep))=='IMPOSSIBLE': k2=q
    return i,one,sorted(keep),sorted(k2)
if __name__=='__main__':
    with ProcessPoolExecutor(2) as ex:
        for i,o,k,k2 in ex.map(go,range(len(PS))): print(i,'droppable',','.join(o),'| L3 kept',','.join(k),'| L2 kept',','.join(k2),flush=True)
