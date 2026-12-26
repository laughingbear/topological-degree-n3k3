# multipliers for the priced test, one damage grade (or several), all degrees: linear program <-> dynamic program sf2
import sys,subprocess,os,time,json,numpy as np,highspy,math
W=['m','u','a1','a2','M','Xb','h','b2','bs','bi']
class M:
    def __init__(s,box=60.0):
        h=s.h=highspy.Highs(); h.setOptionValue('output_flag',False); s.ix={}; s.rows={}
        for n in ['eps','c0','al','be','de']+W: s.ix[n]=h.getNumCol(); h.addVar(-box,box)
        s.row({'m':3,'al':-1,'de':1,'c0':.5},ub=0); s.row({'u':2,'a1':2,'al':-1},ub=0); s.row({'bs':1,'a2':3,'al':-1,'de':-1},ub=0)
        s.row({'bi':4,'al':-1,'de':-2},ub=0); s.row({'Xb':1,'M':3,'al':-1,'be':-3,'de':-1},ub=0); s.row({'h':1,'b2':3,'al':-1,'be':-3,'de':-2},ub=0)
        s.row({'al':1,'be':1,'c0':-.5,'eps':1},ub=0,lb=0)
        h.changeColCost(0,1); h.changeObjectiveSense(highspy.ObjSense.kMaximize)
    def row(s,d,ub=None,lb=None):
        inf=highspy.kHighsInf; s.h.addRow(-inf if lb is None else lb,inf if ub is None else ub,len(d),np.array([s.ix[k] for k in d],dtype=np.int32),np.array(list(d.values()),dtype=float))
    def star(s,fe,dm):
        """dm: total damage cost in units"""
        key=(tuple(fe),dm)
        if key in s.rows: return False
        n=max(1,sum(fe)/10); s.rows[key]=1
        d={'c0':-1/n}; d.update({w:x/n for w,x in zip(W,fe) if x}); s.row(d,lb=-dm/n); return True
    def solve(s):
        s.h.run(); x=s.h.getSolution().col_value; return {n:x[i] for n,i in s.ix.items()}
def dp(pat,x,DM,scale,want=12,tmax=600,stop=-1,gtab=1,extra=()):
    w=[-math.floor(x['c0']*scale)*1]+[math.floor(x[n]*scale) for n in W]
    fn='wtmp%d.txt'%os.getpid(); open(fn,'w').write(' '.join(map(str,w)))
    env={**os.environ,'DMG':','.join(str(int(d*scale)) for d in DM),'GTAB':str(gtab),'OMP_NUM_THREADS':'2'}
    r=subprocess.run(['./sf2','fix',pat,fn,'eps',str(stop),'stopbelow',str(stop),'want',str(want)]+list(extra),capture_output=True,text=True,env=env,timeout=tmax)
    out=[]; fin=None
    for l in r.stdout.splitlines():
        if l.startswith('star'):
            a=l.split(); i=a.index(':'); out.append((int(a[2]),int(a[6]),int(a[8]),list(map(int,a[i+1:]))))
        elif l.startswith(('FIXED','STOPPED')): fin=l
    return out,fin
def dcost(nd,DM):
    # printed damage: grade1 counts 1, grade g>1 counts 100*g : only used with one or two grades
    if len(DM)==1: return nd*DM[0]
    if len(DM)==2: return (nd%200)*DM[0]+(nd//200)*DM[1]
def loop(pat,DM,box=60,scale=1000,tmax=1500,gtab=1,m=None,tolr=0.02):
    m=m or M(box); t0=time.time(); it=0; best=None
    while time.time()-t0<tmax:
        x=m.solve(); it+=1
        tol=max(2,int(scale*abs(x['eps'])*tolr)+20)
        st,fin=dp(pat,x,DM,scale,stop=-tol,gtab=gtab)
        add=0
        for k,F,nd,fe in st:
            add+=m.star(fe,dcost(nd,DM))
        if it%10==1 or not add: print('it',it,'eps %.5f'%x['eps'],'c0 %.3f'%x['c0'],fin,'kmin',min([s[0] for s in st] or [0]),'new',add,'%.0fs'%(time.time()-t0),flush=True)
        if not add: best=x; break
    return x,m,best is not None
if __name__=='__main__':
    x,m,ok=loop(sys.argv[1],[float(v) for v in sys.argv[2].split(',')],box=float(sys.argv[3]),tmax=float(sys.argv[4]))
    print('CONVERGED' if ok else 'NOT YET',json.dumps(x))
