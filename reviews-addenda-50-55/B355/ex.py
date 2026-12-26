import glob
from fractions import Fraction as Fr
from trace import analyse,famcount,Degenerate
for f in sorted(glob.glob('/home/claude/blitzC/h10-build/p3/*.txt'))+['/home/claude/blitzC/h11-ruleout/TRACK33.txt']:
    try:
        L=[l.split() for l in open(f) if l.strip()]
        a,b,c=map(int,L[0][:3]); R=[tuple(map(Fr,l)) for l in L[1:1+a+b+c]]
        P,Q,X=R[:a],R[a:a+b],R[a+b:]
        assert all(len(z)==3 for z in P+Q) and all(len(z)==2 for z in X)
        sg=all(p[0]>0 and p[1]>0 for p in P) and all(q[0]>0>q[1] for q in Q)
        r=analyse(P,Q,X)
        print(f.split('/')[-1],(a,b,c),'signs+',sg,'members',len(set(r['cells'])),'greedy fam',famcount(r['cells']),'runs',r['best'],r['arg'] and r['arg'][2],'max r',r['rmax'],'1A',r['chk'])
    except Degenerate: print(f.split('/')[-1],'degenerate')
    except Exception as e: print(f.split('/')[-1],'skip',type(e).__name__,e)
