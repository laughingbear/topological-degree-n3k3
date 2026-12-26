s=open('star.cpp').read()
def r(a,b,n=1):
    global s; assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("const int SW[5]={0,4,3,2,1};","const int SW[6]={0,4,3,2,1,5}; // 5 = ring side whose surface tetrahedron pqxy is negative; both faces at it must be glued or open")
r("(l==0?0:(l==2||l==3)?1:2)","(l==0?0:(l==2||l==3||l==5)?1:2)")
for i in range(4): r(f"for(int l{i}=0;l{i}<5;l{i}++)",f"for(int l{i}=0;l{i}<6;l{i}++)")
r("if(l){if(f<2&&(l==1||l==2))return false;","if(l){if(l==5)return false;if(f<2&&(l==1||l==2))return false;")
r("if(f>=2){if(l<3)return false;","if(l==5)return false;if(f>=2){if(l<3)return false;")
r("inp=l>=3;","inp=(l==3||l==4);if(l==5&&(p.fs[fq]>0||p.fs[fp]>0))ok=false;")
r("if((r.ring>>e&1)&&p.lab[e])return false;","if((r.ring>>e&1)&&p.lab[e]&&p.lab[e]!=5)return false;")
r("?1:0))*5+t;","?1:0))*6+t;"); r("(p.lab[0]==2))*5+p.lab[1]","(p.lab[0]==2))*6+p.lab[1]")
open('star.cpp','w').write(s)
for f in ('fix.h','modes.h'):
    t=open(f).read().replace('byBase[80]','byBase[96]').replace('(80)','(96)').replace('b<80','b<96'); assert '80' not in t.replace('0x','') or print(f,[l for l in t.split('\n') if '80' in l][:3]) is None; open(f,'w').write(t)
