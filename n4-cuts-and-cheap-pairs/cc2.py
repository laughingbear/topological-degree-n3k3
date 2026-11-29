# cc2.py V k0 d1 d2 ... : exact minimal number of cheap pairs at each degree, starting the search at k0
import sys, json, cheapcount as c
V=int(sys.argv[1]); k0=int(sys.argv[2])
def q(d,k):
    r,t,mod=c.run(V,d,k,want_model=True); print(f"V = {V} degree {d}: at most {k} cheap pairs: {r} ({t:.1f} s)",flush=True)
    if r=='sat': json.dump(dict(V=V,d=d,k=k,B=f"cheap{k}",chi=[[list(a),v] for a,v in mod["chi"].items()],expensive=mod["exp"]),open(f"model_cheap_V{V}_d{d}_k{k}.json","w"))
    return r=='sat'
for d in map(int,sys.argv[3:]):
    k=k0
    if q(d,k):
        while k>0 and q(d,k-1): k-=1
    else:
        k+=1
        while not q(d,k): k+=1
    print(f"RESULT V = {V} degree {d}: at least {k} cheap pairs, and a candidate with exactly {k}",flush=True)
