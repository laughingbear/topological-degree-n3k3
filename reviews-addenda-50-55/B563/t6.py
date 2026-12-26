# compare the author's clause files with mine, clause by clause (variables matched by the vectors they stand for)
from chk import *
import subprocess,os
for name,nx,bent,hm in(('Ans_S',3,0,9),('Ans_B',3,1,9),('O2_S',9,0,2),('O2_B',9,1,2)):
    f='/tmp/B563_'+name+'.cnf';print(name,subprocess.run(['/tmp/genB563','../files/spec/'+name,f],capture_output=True,text=True).stdout.strip())
    key=[None]+[tuple(map(int,l.split())) for l in open(f+'.map').read().split('\n')[1:] if l.strip()]
    m=Model(nx,2,bent);G=m.gp(hm);mem=[(a,3+(k-a)%3,6+(k if nx==3 else 3*k+a),k) for k in range(3) for a in range(3)]
    if nx==3:from t5 import order
    M=[c for t in mem for c in order(m,*t)];mine={frozenset(c) for c in G}
    tr=[0]+[m.new(k if len(k)==5 else ('minor',)+k) for k in key[1:]]
    his=set();n=0;f=open(f)
    f.readline()
    for l in f:his.add(frozenset((1 if z>0 else -1)*tr[abs(z)] for z in map(int,l.split()[:-1])));n+=1
    # triples that the order rule forbids = "three surround the origin"
    M={frozenset(c) for c in M};a=his-mine;b=mine-his
    print('  author clauses',len(his),'mine (relations)',len(mine),'| only his',len(a),', of these member clauses of mine',len(a&M),'| my member clauses',len(M),'missing in his',len(M-his),'| only mine among relations',len(b),flush=True)
    cl=[list(c) for c in his];print('  his file with another solver:',solve(cl,'glucose4' if nx==3 else 'cadical195')[:2],flush=True)
    os.remove('/tmp/B563_'+name+'.cnf');del cl,his,mine,G
