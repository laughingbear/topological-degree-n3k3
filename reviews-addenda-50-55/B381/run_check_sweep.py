import sys, time, math, itertools, random
sys.path.insert(0,'/home/claude/blitz-D-2026-12-26/step5/cp-break')
sys.path.insert(0,'/home/claude/blitz-D-2026-12-26/readers/B381')
import construct
from own_check_A import check
t=time.time(); n=0; bad=[]
for A in range(2,31):
    for R in range(1,21):
        if time.time()-t>75: break
        try:
            r=construct.build(A,R,(0,0,0))
            res=check(r['m'],r['start'],[(f[1],f[2]) for f in r['flips']],r['members'])
            assert res['members']==A*R+math.ceil(R/2)-1 and r['m']==2*A+4*R-2
            n+=1
        except AssertionError as e: bad.append((A,R,str(e)))
    else: continue
    break
print('pairs (A,R) checked with own checker:',n,'failures:',bad[:5],'last A,R',A,R,'%.0fs'%(time.time()-t))
# negative tests: the checker must reject damaged data
r=construct.build(6,4,(0,0,0)); fl=[(f[1],f[2]) for f in r['flips']]
rej=0
random.seed(1)
for trial in range(200):
    f2=list(fl); i=random.randrange(len(f2)-1); f2[i],f2[i+1]=f2[i+1],f2[i]
    try: check(r['m'],r['start'],f2,r['members'])
    except AssertionError: rej+=1
print('swapping two neighbouring flips: rejected',rej,'of 200 (some swaps of independent flips are legal)')
try:
    check(r['m'],r['start'],fl+[(fl[-1][1],fl[-1][0])],r['members']); print('undo flip accepted ??')
except AssertionError as e: print('undo of last flip rejected:',e)
mem=list(r['members']); a,b,c=mem[0]; mem.append((a,b,(c+1)%r['m'] if (c+1)%r['m'] not in (a,b) else (c+2)%r['m']))
try:
    check(r['m'],r['start'],fl,mem); print('bad member accepted ??')
except AssertionError as e: print('extra member sharing a pair rejected:',e)
