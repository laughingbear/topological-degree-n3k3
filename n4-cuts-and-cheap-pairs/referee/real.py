#!/usr/bin/env python3
"""Referee's realiser: gradient descent (Adam) on unit vectors to match a sign pattern on 4-subsets, then report the
actual (floating) degree/costs of what was reached.   real.py model.json SEED0 NSEEDS STEPS"""
import sys, os, json, itertools, numpy as np
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__))); import fast
J=json.load(open(sys.argv[1])); L=J["chi"] if isinstance(J,dict) else J
chi={tuple(k):v for k,v in L}; V=max(max(k) for k in chi)+1
I=np.array(list(itertools.combinations(range(V),4))); s=np.array([chi[tuple(k)] for k in I],float)
b=(V-3)//2; u=np.array([0.31,-0.72,1.13,0.54]); best=None
for seed in range(int(sys.argv[2]),int(sys.argv[2])+int(sys.argv[3])):
    rng=np.random.default_rng(seed); C=rng.normal(size=(V,4)); m=np.zeros_like(C); v=np.zeros_like(C); tau=0.05
    for step in range(1,int(sys.argv[4])+1):
        X=C/np.linalg.norm(C,axis=1)[:,None]; M=X[I]; d=np.linalg.det(M)
        z=-s*d/tau; w=1/(1+np.exp(-np.clip(z,-50,50)))            # d softplus(z)/dz
        G=(w*(-s)/tau*d)[:,None,None]*np.transpose(np.linalg.inv(M),(0,2,1))   # d det/dM = det * M^-T
        g=np.zeros_like(C); np.add.at(g,I,G)
        g=g-np.sum(g*X,1)[:,None]*X                                  # tangent part (chain rule through normalisation, up to scale)
        m=0.9*m+0.1*g; v=0.999*v+0.001*g*g; C=X-0.01*(m/(1-0.9**step))/(np.sqrt(v/(1-0.999**step))+1e-9)
        if step%500==0: tau=max(tau*0.7,0.003)
    X=C/np.linalg.norm(C,axis=1)[:,None]; wrong=int(np.sum(np.sign(np.linalg.det(X[I]))!=s))
    D,a,mm=fast.costs(X,u); cheap=int(np.sum(a<=b)); cu=fast.cuts(X)
    print(f"seed {seed}: wrong signs {wrong} | degree {D} cuts {cu} costs {a.tolist()} cheap {cheap}",flush=True)
    key=(wrong,cheap) if os.environ.get("BY")=="wrong" else (cheap,wrong)
    if best is None or key<best[0]:
        best=(key,X); json.dump(dict(V=V,info=[D,a.tolist()],wrong=wrong,C=np.round(X*10**6).astype(int).tolist()),open("runs/real_"+sys.argv[1].split("/")[-1],"w"))
