import re
src=open('poly.py').read().split("t0=time.time(); seed")[0]
src=src.replace("    assert len(set(tau.values()))==len(tau)","    if len(set(tau.values()))!=len(tau):\n        c=Counter(tau.values()); bad=[z for z in tau if c[tau[z]]>1]; print(mode,edge,s,[(V[z],float(tau[z])) for z in bad],V[a],V[b]); raise SystemExit")
exec(src)
for i in range(400):
    mode=('inside','flatish','far','touch')[i%4]; rng=random.Random(i)
    run(100000+i,rng.choice((8,12,16)),rng.choice((8,12,16,20)),mode)
