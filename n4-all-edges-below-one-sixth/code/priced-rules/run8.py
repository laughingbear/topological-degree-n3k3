import pickle,lp1,stars,price,sys
sub={k:[s for s in stars.allstars(k) if price.ball(s,k) is not None] for k in (5,7)}; sub[8]=pickle.load(open('S8.pkl','rb'))
if len(sys.argv)>2: sub[9]=pickle.load(open(sys.argv[2],'rb'))
x,rows,S=lp1.run(sorted(sub),8,tmax=float(sys.argv[1]),sub=sub,batch=32,maxit=200)
pickle.dump((x,rows),open('run%d.pkl'%max(sub),'wb'))
for n,v in x.items():
    if abs(v)>1e-9: print(n,'%.6g'%v)
