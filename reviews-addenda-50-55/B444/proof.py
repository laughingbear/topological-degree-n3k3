import pickle,subprocess
from glob import *
G,Fc,C=pickle.load(open("raw.pkl","rb")); W=windows(); keys=list(W)
def run(cl,nv,tag):
    with Solver(name="glucose4",bootstrap_with=cl,with_proof=True) as S:
        r=S.solve(); pr=S.get_proof() if not r else []
    open(f"/tmp/{tag}.cnf","w").write(f"p cnf {nv} {len(cl)}\n"+"\n".join(" ".join(map(str,c))+" 0" for c in cl)+"\n")
    open(f"/tmp/{tag}.drup","w").write("\n".join(pr)+"\n")
    print(tag,"glucose4","SAT" if r else "UNSAT","proof lines",len(pr),"| checker:",subprocess.run(["./rup",f"/tmp/{tag}.cnf",f"/tmp/{tag}.drup"],capture_output=True,text=True).stdout.strip(),flush=True)
for r,p,q in table():
    N,T=(RP,TP) if r[0]=='P' else (RQ,TQ); n,cl,un,_=rank5(N,T,p,q); run(cl+un,n,r)
for tag,ks in (("nine",keys),("eight",[k for k in keys if k!=('L','L')])):
    m,nc,_=glue([W[k] for k in ks]); run([list(c) for c in apply(G,m)|apply(Fc,m)|apply(C,m)],2380,tag)
# negative control of the checker: satisfiable problem with the proof of 'eight'
m,_,_=glue([W[k] for k in keys if k!=('L','L')]); cl=[list(c) for c in apply(G,m)|apply(Fc,m)]
open("/tmp/ctl.cnf","w").write(f"p cnf 2380 {len(cl)}\n"+"\n".join(" ".join(map(str,c))+" 0" for c in cl)+"\n")
print("control, no circle rules:",subprocess.run(["./rup","/tmp/ctl.cnf","/tmp/eight.drup"],capture_output=True,text=True).stdout.strip())
