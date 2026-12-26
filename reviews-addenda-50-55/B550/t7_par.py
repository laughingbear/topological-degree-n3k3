from t4_translate import *
for seed in range(16):
    C,X,Z,f=make(seed,seed%2==1); Y=faces(C,X,Z); rays,H,fam,ed=translate(C,X,Z,Y)
    P=set((T[1],T[2]) for T,l in fam if rays[T[1]][0]*rays[T[2]][1]==rays[T[1]][1]*rays[T[2]][0])
    if P: print(seed,[(z,w,[str(u) for u in C[z][:4]],[str(u) for u in C[w][:4]]) for z,w in P][:2])
