import sys, json, cheapcount as c
V,d,k=map(int,sys.argv[1:4]); r,t,mod=c.run(V,d,k,want_model=True); print(f"V = {V} degree {d}: at most {k} cheap pairs: {r} ({t:.1f} s)",flush=True)
if mod: json.dump(dict(V=V,d=d,k=k,chi=[[list(a),v] for a,v in mod["chi"].items()]),open(f"model_cheap_V{V}_d{d}_k{k}.json","w"))
