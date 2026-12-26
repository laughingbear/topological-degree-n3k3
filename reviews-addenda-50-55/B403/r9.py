from price import *
import collections
c=collections.Counter()
for P in load():
    if P['n']==9: 
        s=Pat(P,rho=P['rho']+1);r,_=s.run(tlim=100);c[r]+=1
print('n=9, rho+1:',c)
