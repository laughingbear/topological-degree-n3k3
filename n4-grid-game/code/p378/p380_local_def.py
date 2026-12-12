# P380 refined local definition, run in the PC kernel after count380.py (uses its paths / max_disjoint)
import itertools, collections
import walk378 as W, greedy379 as Gr, count380 as K

def relay_ok(g, f, Qin, Qout):
    fa=g.A[f]
    names={Q:n for n,Q in fa['ports'].items() if Q is not None}
    if fa['kind']=='B':
        P=frozenset(fa['ports']); pr=frozenset([names[Qin],names[Qout]])
        return W.BT[(fa['c'],P,pr)]-W.BT[(fa['c'],P,frozenset())]==0
    # window relay: change 0 at some sigma (sigma fixed by mu; require min over sigma change <= 0)
    t,s,P=fa['tile'],fa['sing'],frozenset(fa['ports']); pr=frozenset([names[Qin],names[Qout]])
    return any(W.WT[(t,s,P,pr,a,b)]-W.WT[(t,s,P,frozenset(),a,b)]<=0 for a in (0,1) for b in (0,1))

def end_ok(g,f,Q):
    fa=g.A[f]; names={Q2:n for n,Q2 in fa['ports'].items() if Q2 is not None}
    if fa['kind']=='B':
        return fa['c']==3
    t,s,P=fa['tile'],fa['sing'],frozenset(fa['ports'])
    z=min(W.WT[(t,s,P,frozenset(),a,b)] for a in (0,1) for b in (0,1))
    return min(W.WT[(t,s,P,frozenset([names[Q]]),a,b)] for a in (0,1) for b in (0,1))-z==-1

def loc2_ok(g,labs,faces):
    if len(labs)>4: return False
    if not (end_ok(g,faces[0],labs[0]) and end_ok(g,faces[-1],labs[-1])): return False
    return all(relay_ok(g,faces[i],labs[i-1],labs[i]) for i in range(1,len(faces)-1))
