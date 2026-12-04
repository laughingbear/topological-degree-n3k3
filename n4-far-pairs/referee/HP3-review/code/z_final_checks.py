
import glob, collections
LOG=open('hp3review/logs/Z_final_checks.log','w')
def P(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); LOG.write(s+'\n'); LOG.flush()
# (1) Lemma M form used in the hand derivation: value = p if p = q = tau_{j+1} = -tau_j, with p=[u-1,u,j,j+1], q=[u,u+1,j,j+1], tau_k=[u-1,u,k,u+1] in chi^N
rnd=random.Random(5); bad=0; n=0
for trial in range(300):
    Vv=rnd.choice([9,11,12,13,21]); chi={S:rnd.choice((1,-1)) for S in itertools.combinations(range(Vv),4)}
    for _ in range(40):
        u=rnd.randrange(Vv); j=rnd.choice(rf.fan_slots(Vv,u)); N=tuple(sorted(rnd.sample(range(Vv),rnd.randrange(0,5))))
        B=lambda *t: rf.ev_br(chi,tuple(x%Vv for x in t),N)
        p=B(u-1,u,j,j+1); q=B(u,u+1,j,j+1); t1=B(u-1,u,j+1,u+1); t0=B(u-1,u,j,u+1)
        lm=p if (p==q==t1==-t0) else 0; n+=1; bad+=(lm!=rf.ev_slot(chi,Vv,u,N,j))
P(f'Lemma M form vs the slot definition of section 0: {n} random (sign function, u, N, j) cases, {bad} mismatches')
# (2) the hand lemma, symbolic check of the five bracket identities by random sign functions at the instance labels
a_,y_,x_,z_,w_,e_=20,0,1,9,10,11; bad=0
for trial in range(2000):
    chi={S:rnd.choice((1,-1)) for S in itertools.combinations(range(21),4)}; B=lambda *t: rf.ev_br(chi,t)
    ids=[B(y_,w_,x_,z_)==B(z_,w_,y_,x_), B(y_,w_,e_,a_)==-B(a_,y_,w_,e_), B(y_,w_,x_,e_)==-B(y_,x_,w_,e_), B(y_,w_,z_,a_)==B(z_,w_,a_,y_), B(y_,w_,x_,a_)==-B(a_,y_,w_,x_), B(y_,w_,z_,e_)==-B(z_,w_,y_,e_), B(w_,e_,a_,y_)==B(a_,y_,w_,e_)]
    bad+=(not all(ids))
P(f'bracket identities used in the hand proof of the one-relation lemma: 2000 random sign functions, {bad} failures')
# (3) Part C tally
rows=[]
for f in sorted(glob.glob('hp3review/logs/C1_ruleE_V*.jsonl')): rows+=[json.loads(l) for l in open(f)]
def canon(Vv,U): return min(tuple(sorted((s*x+r)%Vv for x in U)) for r in range(Vv) for s in (1,-1))
cls={}
for r in rows:
    k=(r['V'],canon(r['V'],r['U'])); cls.setdefault(k,set()).add((r['deficit'],r['ruleE']))
P(f'rule E: {len(rows)} positions (all t = 3..V-2), {sum(r["ok"] for r in rows)} agree with the rule; classes up to rotation and reflection: {len(cls)}; classes where mirror images disagree: {sum(1 for v in cls.values() if len(v)>1)}')
for Vv in (11,13,15,17,19,21):
    cs={k:v for k,v in cls.items() if k[0]==Vv}; P(f'   V={Vv}: {len(cs)} classes:',' '.join(f"{k[1]}:D={list(v)[0][0]}" for k,v in sorted(cs.items())))
P('   orderings evaluated on the models (all 6 orderings equal in every model):',all(len(r['orderings_evaluated'])==1 and r['orderings_evaluated'][0]==r['max'] for r in rows))
P('   solvers per V:',{Vv:sorted({s for r in rows if r['V']==Vv for st in r['steps'] for s in st[1]}) for Vv in (11,13,15,17,19,21)})
# compare with the bundle's rows
B='/home/claude/hp3/bundle/data/'; mism=0; nb=0
for f in ('ps17_job020.jsonl','ps19_job020.jsonl','ps21_simular.jsonl'):
    for l in open(B+f):
        d=json.loads(l); mine=[r for r in rows if r['V']==d['V'] and tuple(r['U'])==tuple(d['U'])][0]; nb+=1; mism+=(mine['max']!=d['max'])
import ast
for l in open('/home/claude/hp3/bundle/logs/p2.log'):
    if l.startswith('{'):
        d=ast.literal_eval(l)
        if d['h']==3 and d['U'][1]==1 and d['U'][2]>=3:
            mine=[r for r in rows if r['V']==15 and tuple(r['U'])==tuple(d['U'])][0]; nb+=1; mism+=(mine['max']!=d['O'])
P(f'   bundle rows compared (V = 15, 17, 19, 21): {nb}, differences {mism}')
