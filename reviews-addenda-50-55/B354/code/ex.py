import glob,os
from b354 import *
fs=sorted(glob.glob('/home/claude/blitzC/h10-build/p3/*.txt'))+['/home/claude/blitzC/h11-ruleout/TRACK33.txt']
hist=defaultdict(int);A=B=0
for f in fs:
    try:
        R=[l.split() for l in open(f) if l.strip()]
        n,m,h=map(int,R[0][:3]); rows=[tuple(Fr(z) for z in r) for r in R[1:1+n+m+h]]
        P,Q,X=rows[:n],rows[n:n+m],rows[n+m:]
        assert all(len(r)==3 for r in P+Q) and all(len(r)==2 for r in X)
    except Exception as e: print(os.path.basename(f),'not read:',repr(e)[:60]);continue
    try: ev,st=full(P,Q,X,Fr(1,97)); s=check(P,Q,X,ev,st)
    except Exception as e: print(os.path.basename(f),'FAILED',repr(e)[:80]);continue
    tr=[(k,k+x,x) for x in range(h) for k in range(n)]
    hit=max(sum(t in set(st) for t in tr), sum((k,k+h-1-x,x) in set(st) for x in range(h) for k in range(n)))
    A+=s['A'];B+=s['B'];hist[s['runs']]+=1
    print(os.path.basename(f),(n,m,h),'cells',s['cells'],'one per state',s['cells']==s['members'],'runs',s['runs'],s['word'],'greedy family',family(st),'track members',hit)
print('A',A,'B',B,dict(hist))
