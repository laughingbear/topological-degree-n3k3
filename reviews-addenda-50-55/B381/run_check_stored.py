import json, sys
sys.path.insert(0,'/home/claude/blitz-D-2026-12-26/readers/B381')
from own_check_A import check
d=json.load(open('/home/claude/blitz-D-2026-12-26/step5/cp-break/A_construction_small.json'))
for k,x in d.items():
    m=x['m']; fl=[(tuple(f[1]),tuple(f[2])) for f in x['flips']]
    # the stated quad must be the four corners of the two diagonals
    for f in x['flips']: assert sorted(f[0])==sorted(set(f[1])|set(f[2])), "quad mismatch"
    r=check(m,[tuple(s) for s in x['start']],fl,x['members'])
    A,R=map(int,k.split('_')); import math
    formula=A*R+math.ceil(R/2)-1
    print(k,'sizes',x['sizes'],r,'formula A*R+ceil(R/2)-1 =',formula,'m=2A+4R-2 =',2*A+4*R-2,'m^2/32=%.1f'%(m*m/32))
