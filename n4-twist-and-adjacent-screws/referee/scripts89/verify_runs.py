import sys,glob,itertools; sys.path.insert(0,'/home/claude/review89/rev')
from core89 import *; from evalq import evaluate
best={}
for f in sorted(glob.glob('runs/*.txt')):
    L=open(f).read().split('\n'); h=L[0].split(); g=list(map(int,L[1].split()[1:]))
    V=int(h[1]); a4=int(h[3]); G=[tuple(g[4*i:4*i+4]) for i in range(V)]
    allmin=all(det4(*[G[i] for i in c])!=0 for c in itertools.combinations(range(V),4))
    R=evaluate(G)
    al=a4/4
    val=max(abs(R['x']+al*R['x2s']),abs(R['xs']+al*R['x2']))
    key=(V,a4)
    print(f,'V',V,'alpha',al,'minors_ok',allmin,'allchecks',R['allok'],'x,x2,xs,x2s,sigma',(R['x'],R['x2'],R['xs'],R['x2s'],R['sigma']),
          'J',val,'ratio %.4f'%(val/V/V),'H2m',R['H2_margin'],'H3m',R['H3_margin'],'H3xm',R['H3x_margin'],'C best4',h[h.index('best4')+1])
    assert 4*val==int(h[h.index('best4')+1]), 'C/Python mismatch'
    if key not in best or val>best[key][0]: best[key]=(val,f)
print('BEST per (V,alpha):')
for k in sorted(best): print(k, best[k][0], '%.4f'%(best[k][0]/k[0]**2), 'V^2/4=',k[0]**2/4, best[k][1])
