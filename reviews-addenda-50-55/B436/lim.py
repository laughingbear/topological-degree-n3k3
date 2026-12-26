from srch import *
for J in (20,40):
  for m,x in ((7,(0.7483,0.0774,0.0087,-0.0253)),(-9,(0.2452,0.0719,-0.0154,-0.0336))):
    for sg,o in ((1,0),(1,1)):
        P=Prob(m,None,J=J,o=o,sg=sg); 
        x1,b=opt(P,x,it=100000,tm=20,step=.02); print(J,m,sg,o,P.score(x),'opt',b,x1.tolist(),len(P.F),flush=True)
        v=P.vals(x1); i=np.argsort(np.abs(v))[:5]; print('   smallest',[(P.T[t].tolist(),float(v[t])) for t in i])
