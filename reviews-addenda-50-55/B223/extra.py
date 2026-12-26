import sys, subprocess, os, tempfile, copy, random, time
from my import *
Ps=readpat('/home/claude/gap1/B220/work/final137.pat')
if sys.argv[1]=='p2':
    b=[]
    for P in Ps:
        build(P)
        if P['p2']: b.append((P['id'],P['p2']))
    c=[P['id'] for P in Ps if set(range(P['n']))!=set(x for t in P['nodes'] for x in t)]
    print('sides pq cc in K used without a fan triangle on them:',b,'| named corners outside the part:',c)
if sys.argv[1]=='cert':
    for i in map(int,sys.argv[2:]):
        m=build(Ps[i]); assert m.solve() is False
        R=gp(m.V,'c',5,m.named+[m.r],need=m.r)+split33(m.V,m.named+[m.r],need=m.r)+m.R
        with Solver('glucose4',bootstrap_with=R) as G: ok=sum(not G.solve(assumptions=c+[b]) for c,b in m.cores)
        d=tempfile.mkdtemp(); F=m.F+m.learn
        with open(d+'/a.cnf','w') as f:
            f.write('p cnf %d %d\n'%(m.V.n,len(F))); f.writelines(' '.join(map(str,c))+' 0\n' for c in F)
        r=subprocess.run(['/home/claude/gap1/main/cadical/build/cadical','-q',d+'/a.cnf',d+'/a.drat'],capture_output=True).returncode
        o=subprocess.run(['/home/claude/gap1/main/drat-trim/drat-trim',d+'/a.cnf',d+'/a.drat','-t','500'],capture_output=True,text=True).stdout
        print(i,'final clauses:','DRAT VERIFIED' if 's VERIFIED' in o else 'NOT','| learned statements confirmed by glucose',ok,'of',len(m.cores),flush=True)
        subprocess.run(['rm','-r',d])
if sys.argv[1]=='weak':   # leave out one object: does my program still find solutions?
    ans={True:0,False:0,None:0}
    for i in map(int,sys.argv[2:]):
        for j in range(len(Ps[i]['obj'])):
            P=copy.deepcopy(Ps[i]); w=P['obj'].pop(j)
            tr=[set(map(int,o[2:5])) for o in P['obj'] if o[0]!='S']
            P['told']=[t for t in P['told'] if any(set(t)<=u for u in tr)]       # keep P2
            ans[build(P).solve(60)]+=1
    print('weakened patterns: possible',ans[True],'impossible',ans[False],'open',ans[None])
