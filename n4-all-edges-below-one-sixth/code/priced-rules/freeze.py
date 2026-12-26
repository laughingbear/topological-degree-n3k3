# exact weights from a linear program solution: freeze.py PAT LP OUT.json [shift]
import sys,pickle,json,subprocess,os,math
from fractions import Fraction as Fr
from lp5 import budgets
from lpdp import W
S=10**7
def main(pat,lp,out,mu=0.02,unclean=True):
    x,_=pickle.load(open(lp,'rb')); fl=lambda v:Fr(math.floor(v*S),S)
    al,be,de=fl(x['al']),fl(x['be']),fl(x['de']); c0=fl(x['c0']-mu*x['eps']); eps=c0/2-al-be
    w={k:fl(x[k]-2/S) for k in W+['OM']}
    for a,b in ((3*w['m'],al-de-c0/2),(2*w['u']+2*w['a1'],al),(w['bs']+3*w['a2'],al+de),(4*w['bi'],al+2*de),(w['Xb']+3*w['M'],al+3*be+de),(w['h']+3*w['b2'],al+3*be+2*de)): print('budget slack',float(b-a)); assert a<=b
    for c,z,j,n,_ in budgets(1,24): assert 4*w['OM']<=Fr(round(c*10),10)+al+be*z+de*(j-2)-(c0/2 if j==1 else 0)+n*(151-4*be)/4,(c,z,j,n)
    assert w['OM']>=0 and 4*be<=151 and 595+4*al+5*be+2*de-c0/2>=45
    for nu in range(1,5):
        for i in range(5-nu): assert -c0+nu*w['OM']+i*w['m']+(4-nu-i)*w['u']>=0
    d={'eps':eps,'c0':c0,'al':al,'be':be,'de':de,**w}; json.dump({k:str(v) for k,v in d.items()},open(out,'w'))
    print('eps',float(eps),'gain eps/840 = %.4g'%float(eps/840))
    fn='wf.txt'; open(fn,'w').write(' '.join(str(int(v*S)) for v in [-c0]+[w[k] for k in W+['OM']]))
    env={**os.environ,'DMG':'%d,%d,%d'%(S,2*S,3*S),'UNCLEAN':'1'}; env.setdefault('OMP_NUM_THREADS','2')
    r=subprocess.run(['./sf4','fix',pat,fn,'eps','0','stopbelow','0','want','3'],capture_output=True,text=True,env=env); print(r.stdout[-600:]); print(r.stderr.splitlines()[-1])
main(sys.argv[1],sys.argv[2],sys.argv[3],float(sys.argv[4]) if len(sys.argv)>4 else .02)
