# B392 claims 5 and sanity of the rule statement: (a) rules hold for exact real families (they must), (b) authors' model files.
import json,sys,glob
from fractions import Fraction as F
from itertools import combinations
import rules5
S='/home/claude/blitz-D-2026-12-26/step5'
print('(a) rules derived from exact real heights (must hold: sanity test of MY statement of the rules)')
for f in [S+'/r5-class/r2_m9_12.json',S+'/r5-class/r2_m10_13.json',S+'/r5-class/fam_m10_k13_s1_n12_REAL2_seed1.json',S+'/r5-class/max_m9_k12_sts0_REAL_seed1.json',S+'/cp-break/r2_m10.json',S+'/cp-break/r2_m13.json','six_claim5_order.json']:
    d=json.load(open(f)); m=d['m']; z=[(F(x),F(y)) for x,y in d['z']]
    s=[F(x) for x in d['s']]; dd=[F(x) for x in d['d']] if 'd' in d else [F(t)-F(x) for x,t in zip(d['s'],d['t'])]
    Q=rules5.quads_from_heights(m,z,s,dd)
    never=sum(1 for q in Q if Q[q][0] is None)
    mem,bad,tests=rules5.check_rules(m,Q,[],[])
    print(f.split('/')[-1],'m',m,'quads',len(Q),'never changing',never,'five-sets violating R5 on the whole line:',bad,'tests',tests)
print('(b) authors model files: members at their times and R5 at all generic times')
for f in sys.argv[1:]:
    d=json.load(open(f)); m=d['m']; fam=[tuple(sorted(t)) for t in d['family']]; times=[F(t) for t in d['times']]
    raw={tuple(int(x) for x in k.split('_')):v for k,v in d['quads'].items()}
    kinds=set(str(v[1]) for v in raw.values())
    out=[]
    for conv in (0,1):   # two readings of the direction flag
        Q={}
        for q,v in raw.items():
            tau=None if v[0] is None else F(v[0])
            Q[q]=(tau, (v[1]==conv))
        ties=sum(1 for q in Q if Q[q][0] in times)
        mem,bad,tests=rules5.check_rules(m,Q,fam,times)
        memw,badw,testsw=rules5.check_rules(m,Q,fam,times,window=(min(times)-F(1,2),max(times)+F(1,2)))
        out.append((conv,mem,bad,tests,badw,testsw,ties))
    print(f.split('/')[-1],'m',m,'k',len(fam),'quads',len(raw),'of',len(list(combinations(range(m),4))),'flag values',kinds)
    for o in out: print('    reading dir==%d means first diagonal i-k before the change: members ok %s; five-sets violating R5 whole line %d (tests %d); in window of member times %d (tests %d); member time = change time %d'%o)
