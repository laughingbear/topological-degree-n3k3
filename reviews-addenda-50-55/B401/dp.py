"""python3 dp.py FILE.pat weights.json [--D x] [--minchild y] [--maxnodes K] [--nopat]
budgets of P881 sec. 4 (exact), k = 4, and the dynamic program for (H).  weights in units (strings of fractions):
keys eps,c0,al,be,de,m,u,a1,a2,M,Xb,h,b2,bs,bi,OM.   D: value of a free open end (default 2*c0; any D is sound, too small D may give a star with OPEN)."""
import sys,json,subprocess
from fractions import Fraction as Fr
from math import lcm
from signmodel import read_patterns
FACE=[(0,1,2),(2,3,0),(1,2,3),(3,0,1)];SIDE=[(0,1),(1,2),(2,3),(3,0)]
def budgets(E):
    bad=[]
    def le(n,a,b):
        if a>b: bad.append((n,str(a),'>',str(b)))
    al,be,de,c0,OM=E['al'],E['be'],E['de'],E['c0'],E['OM']
    if al+be!=c0/2-E['eps']: bad.append(('al+be=c0/2-eps',str(al+be),str(c0/2-E['eps'])))
    le('3m',3*E['m'],al-de-c0/2);le('2u+2a1',2*E['u']+2*E['a1'],al);le('bs+3a2',E['bs']+3*E['a2'],al+de);le('4bi',4*E['bi'],al+2*de)
    le('Xb+3M',E['Xb']+3*E['M'],al+3*be+de);le('h+3b2',E['h']+3*E['b2'],al+3*be+2*de);le('OM>=0',Fr(0),OM)
    if E['eps']<=0: bad.append(('eps>0',))
    best=None;DEF=[2,0,1,2,0]
    for lv in (1,-1):
        for a in range(5):
            z=4-a
            for j in range(0,5):
                for n in range(max(0,z-j),min(z,4-j)+1):
                    if j==0: continue                                # V>=7: T + v is not the whole hull
                    if a==4 and lv>0: continue                       # pattern (5) is clean
                    p1=(a==1 and lv<0)
                    if p1 and n==0: continue                         # pattern (1), clean
                    r=0 if p1 else 1;even=((a+(lv>0))%2==0)
                    b=al+be*z+de*(j-2)-(c0/2 if j==1 else 0)+70*DEF[a]+(21 if even else 0)-4*r+n*(151-4*be)/4
                    if best is None or b<best[0]: best=(b,'sign of lambda_v',lv,'a',a,'j',j,'n',n)
    le('4OM  (least at %s)'%(best[1:],),4*OM,best[0])
    k=595+4*al+5*be+2*de-c0/2
    if k<45: bad.append(('595+4al+5be+2de-c0/2>=45',str(k)))
    print('budgets:','ALL HOLD' if not bad else 'VIOLATED '+str(bad),'; largest OM allowed',best[0]/4,'; eps/840 =',E['eps']/840,'~ %.3g'%float(E['eps']/840))
    return not bad
def variants(pt):
    """4 forms: reversal and exchange of p and q. Node corners always (a,b,c,d) in the circular order of the form, ac on the q-fan"""
    for rev in (0,1):
        for sw in (0,1):
            nd=[]
            for x in pt.nodes:
                if rev: x=(x[2],x[1],x[0],x[3])
                if sw: x=(x[1],x[2],x[3],x[0])
                nd.append(tuple(x))
            f=lambda e:({'p':'q','q':'p'}[e] if sw else e)
            yield nd,[((o[0],f(o[1]))+o[2:] if o[0]!='S' else o) for o in pt.obj]
def encode(pt,nd,obj):
    m=len(nd);R=set();need={};end=lambda f:'q' if f<2 else 'p';faces={}
    for u,x in enumerate(nd):
        for f in range(4): faces.setdefault(frozenset(x[i] for i in FACE[f]),[]).append((u,f))
    def add(e,t,k,h):
        t=frozenset(t);l=faces.get(t,[])
        if len(l)!=1 or end(l[0][1])!=e: raise ValueError('pattern %s: object %s %s is not a free face of this fan'%(pt.id,e,sorted(t)))
        u,f=l[0];tri=[nd[u][i] for i in FACE[f]];mask=0
        for i,n in enumerate(['5','X']+['1:%d'%c for c in tri]):
            if n in k: mask|=1<<i
        o=need.get((u,f),31);need[(u,f)]=((o&31)&mask)|(32 if h or o&32 else 0)
    ALL=lambda t:['5','X']+['1:%d'%c for c in t]
    for o in obj:
        if o[0]=='T': add(o[1],o[2],ALL(o[2]) if o[3]=='*' else [o[3]],False)
        elif o[0]=='H': add(o[1],o[2],['5','X'],True)
        elif o[0]=='M': c,l,r=o[2];add(o[1],o[2],['5'],True);R|={frozenset((c,l)),frozenset((c,r))}
        else: R.add(frozenset(o[1]))
    allsides=set(frozenset((x[i],x[j])) for x in nd for i,j in SIDE);assert R<=allsides,('ring side is not a side of a tetrahedron',pt.id)
    out=['%s %d %d'%(pt.id if pt.id.isdigit() else 0,pt.rho,m)];links=0
    for u,x in enumerate(nd):
        L=[]
        for f in range(4):
            fs=frozenset(x[i] for i in FACE[f]);oth=[v for v in faces[fs] if v[0]!=u];assert len(oth)<=1
            if oth:
                v,g=oth[0];links+=1;assert (g<2)!=(f<2),('glued q to q',pt.id)
                y=nd[v];dg=frozenset((y[1],y[3])) if f<2 else frozenset((y[0],y[2]));r=2 if f&1 else 0;z=x[r:]+x[:r]
                c={frozenset((z[0],z[1])):0,frozenset((z[1],z[2])):1}[dg] if f<2 else {frozenset((z[2],z[3])):0,frozenset((z[1],z[2])):1}[dg]
                L+=[v,c,-1]
            else: L+=[-1,0,need.get((u,f),-1)]
        for i,j in SIDE: L.append(int(frozenset((x[i],x[j])) in R))
        out.append(' '.join(map(str,L)))
    assert links==2*(m-1),('not a tree',pt.id)
    return out
def scaled(w):
    s=1
    for k in ('c0','m','u','a1','a2','M','Xb','h','b2','bs','bi','OM'): s=lcm(s,w[k].denominator)
    return s,{k:int(v*s) for k,v in w.items() if (v*s).denominator==1}
def write(P,w,fn='dp.in'):
    s,z=scaled(w);L=[' '.join(map(str,[s,z['c0'],z['OM'],z['u'],z['a2'],z['bi'],z['m'],z['a1'],z['bs'],z['M'],z['b2'],z['Xb'],z['h']]))];body=[];n=0
    for pt in P:
        for nd,ob in variants(pt): body+=encode(pt,nd,ob);n+=1
    open(fn,'w').write('\n'.join(L+[str(n)]+body)+'\n');return s,z
if __name__=='__main__':
    a=sys.argv;P=read_patterns(a[1]);w={k:Fr(v) for k,v in json.load(open(a[2])).items()};budgets(w)
    if '--nopat' in a: P=[]
    op=lambda n,d:Fr(a[a.index(n)+1]) if n in a else d
    fn=a[a.index('--in')+1] if '--in' in a else 'dp.in'
    s,z=write(P,w,fn);D=int(op('--D',2*w['c0'])*s);mc=int(op('--minchild',-w['c0']/2)*s)
    print('scale',s,'patterns',len(P),'open-end value D =',D,flush=True)
    sys.exit(subprocess.run(['./dp',fn,str(D),str(mc)]+([str(int(op('--maxnodes',0)))] if '--maxnodes' in a else [])).returncode)
