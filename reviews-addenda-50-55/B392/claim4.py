import sys, json, time
import rules5
from fractions import Fraction as F
which=sys.argv[1]; to=int(sys.argv[2]); logic=sys.argv[3] if len(sys.argv)>3 else None
S='/home/claude/blitz-D-2026-12-26/step5'
if which=='core':
    m=10; fam=[(0,4,6),(0,5,9),(0,7,8),(1,4,8),(1,5,6),(1,7,9),(2,4,7),(2,5,8),(2,6,9),(3,5,7),(3,6,8)]
elif which=='real13':
    d=json.load(open(S+'/r5-class/r2_m10_13.json')); m=10; fam=[tuple(sorted(t)) for t in d['family']]
elif which=='real12':
    d=json.load(open(S+'/r5-class/r2_m9_12.json')); m=9; fam=[tuple(sorted(t)) for t in d['family']]
elif which=='six':
    m=11; fam=[(0,6,8),(0,4,10),(1,4,9),(1,6,7),(2,5,7),(2,3,9)]
t0=time.time()
order=list(range(len(fam))) if which=='six' else None
r,Q,times=rules5.solve(m,fam,to,order=order,logic=logic)
print(which,'m',m,'members',len(fam),'logic',logic,'z3 answer:',r,'seconds %.1f'%(time.time()-t0))
if r=='sat':
    mem,bad,tests=rules5.check_rules(m,Q,fam,times,window=(F(0),F(1)))
    print('  model re-checked with fractions: members ok',mem,'five-sets violating R5 in window (0,1):',bad,'tests',tests)
    print('  order of times:',[fam[i] for i in sorted(range(len(fam)),key=lambda i:times[i])])
