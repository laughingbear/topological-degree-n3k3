# longest alternating words allowed by the page's own Lemmas 2, 2' if V is east above Z, W east below Z
from itertools import combinations
def bad(w,k):  # positions <k below Z
    n=len(w)
    for c in combinations(range(n),5):
        s=''.join(w[i] for i in c)
        if s=='ababa' and c[1]>=k: return True     # both b above
        if s=='babab' and c[3]<k: return True      # both a below
    return False
def halfonly(w,k):
    return any((''.join(w[i] for i in c)=='ababa' and c[0]>=k) or (''.join(w[i] for i in c)=='babab' and c[4]<k) for c in combinations(range(len(w)),5))
for r in range(5,12):
    for st in 'ab':
        w=''.join(('ab' if st=='a' else 'ba')[i%2] for i in range(r))
        print(r,w,'splits allowed: full lemmas',[k for k in range(r+1) if not bad(w,k)],'| page argument',[k for k in range(r+1) if not halfonly(w,k)])
