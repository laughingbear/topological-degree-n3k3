import itertools
from model import alt_split
# Step 3: order of N-a: k s1 s2 k' l1 l2 l3 ; place O (3 of the 5 non-k positions); condition: for each o in O,
# the split of the hexagon (N-a)-o has the two other O-corners in different parts.
order=['k','s1','s2',"k'",'l1','l2','l3']
pos=['s1','s2','l1','l2','l3']
good=[]
for O in itertools.combinations(pos,3):
    ok=True
    for o in O:
        h=[e for e in order if e!=o]
        A=set(h[0::2])
        o1,o2=[x for x in O if x!=o]
        if (o1 in A)==(o2 in A): ok=False
    if ok: good.append(O)
print("Step 3 placements:",good)
# Step 6: roles. For s with order s h1..h6, h1 in A.
def D_by_roles():
    # D(h) for corner with role; roles: h1=uA h2=iB h3=mA h4=mB h5=iA h6=uB
    return {'uA':{'mA','iA'},'iB':{'mA','iA'},'mA':{'iA','iB'},'mB':{'iA','iB'},'iA':{'iB','mB'},'uB':{'iB','mB'}}
D=D_by_roles()
# recompute D from the definition as a check
h=['s','h1','h2','h3','h4','h5','h6']; role={'h1':'uA','h2':'iB','h3':'mA','h4':'mB','h5':'iA','h6':'uB'}
for j in h[1:]:
    hh=[e for e in h if e!=j]; part=set(hh[0::2]) if 's' in hh[0::2] else set(hh[1::2])
    assert {role[x] for x in part-{'s'}}==D[role[j]], j
print("D table recomputed from the definition: OK")
corners=['uA','mA','iA','uB','mB','iB']   # named by k-roles
R=['u','m','i']
surv=[]
for pA in itertools.permutations(R):
    for pB in itertools.permutations(R):
        kp_role={}
        for r,r2 in zip(R,pA): kp_role[r+'A']=r2+'A'
        for r,r2 in zip(R,pB): kp_role[r+'B']=r2+'B'
        inv={v:c for c,v in kp_role.items()}
        Dk={c:D[c] for c in corners}
        Dkp={c:{inv[x] for x in D[kp_role[c]]} for c in corners}
        inter={c:len(Dk[c]&Dkp[c]) for c in corners}
        # all assignments O (3 corners, empty), {a,b} (2 corners, one point)
        for O in itertools.combinations(corners,3):
            if any(inter[c]!=0 for c in O): continue
            rest=[c for c in corners if c not in O]
            for ab in itertools.combinations(rest,2):
                if any(inter[c]!=1 for c in ab): continue
                a,b=ab
                e82 = (not (Dk[a]&Dk[b])) or (not (Dkp[a]&Dkp[b]))
                surv.append((''.join(pA),''.join(pB),O,ab,e82))
for s in surv: print(s)
print("instances:",len(surv)," E8-2 fails:",sum(1 for s in surv if not s[4]))
