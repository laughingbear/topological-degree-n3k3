from real import *
from R import *
x=(0.2494,0.0756,-0.0135,-0.0319)
def costs(P):
    V=len(P);F=hull(P,range(V));b=beta(F);return b,[b-beta(hull(P,[i for i in range(V) if i!=v])) for v in(0,1)]
if __name__=="__main__":
  for k,p in((30,(0.7448161910611235,0.07650044943405465,0.007786335216617096,-0.025079413348072697)),(30,(0.2597746225967109,0.07525064205186138,-0.012179715810718016,-0.03301068725243281)),(26,(0.29854661585475767,0.08914963210255421,-0.005096022964629226,-0.026046560677103415))):
    print('costs of both orbits V',2*k,costs(pts(k,p)),flush=True)
if 0:
  for k in (30,40,50,60,80,100):
    t=test(k,x); print('fixed parameters V',2*k,t and (t[0],t[1],t[3]),flush=True)
