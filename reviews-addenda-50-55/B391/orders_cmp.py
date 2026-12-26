# B391: my forcing engine on all 720 orders of list 1, compared with the earlier table (READ ONLY input).
import itertools, sys
from force import fixpoint, N1, L1
tab={}
for line in open(sys.argv[1]):
    w=line.split()
    if len(w)>=2 and len(w[0])==6 and w[0].isdigit(): tab[w[0]]=w[1]
cnt={}
bad=[]
for perm in itertools.permutations('123456'):
    o=''.join(perm); order=[0]*6
    for pos,ch in enumerate(o): order[int(ch)-1]=pos+1
    mine='CONTRA' if fixpoint(N1,L1,order).startswith('CONTRADICTION') else 'open'
    key=(mine,tab.get(o,'missing')); cnt[key]=cnt.get(key,0)+1
    if mine=='CONTRA' and tab.get(o)!='IMPOSSIBLE': bad.append(o)
for k in sorted(cnt): print(k,cnt[k])
print('orders where my forcing contradicts but the table says REALISED:',bad)
