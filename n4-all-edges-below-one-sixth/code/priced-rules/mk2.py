s=open('star.cpp').read()
def rep(a,b,n=1):
    global s
    assert s.count(a)>=1,a; s=s.replace(a,b) if n==0 else s.replace(a,b,n)
rep("struct Pat{int id,n;","struct Pat{int id,n;int gr=1;")
rep('if(w=="nodes")','if(w=="grade"){s>>P.gr;}\n else if(w=="nodes")')
rep("struct Req{bool border","struct Req{int gr=1;bool border")
rep("string key()const{string s;","string key()const{string s=to_string(gr)+\"g\";")
rep("array<int,4>fr,int from){Req r;","array<int,4>fr,int from){Req r;r.gr=P.gr;")
rep("struct Prod{int lab[4],ac,bd;","int GMAX=0,GTAB=1; vector<long long> DMG; struct Prod{int dm=0;int lab[4],ac,bd;")
# loop over damage grades
rep("p.own.clear();p.cond.clear();p.forb.clear();p.dead=false;int need[4];vector<string>sg;if(noTable)sg={\"00000000\"};else{",
 "for(int dm=0;dm<=GMAX;dm++){p.base=root?-1:((p.ac==1)*2+(p.lab[0]==2))*5+p.lab[1];for(int f=0;f<4;f++)if(p.fs[f]==0)childBase(p,f,p.ch[f]);p.dm=dm;p.own.clear();p.cond.clear();p.forb.clear();p.dead=false;int need[4];vector<string>sg;if(noTable)sg={\"00000000\"};else if(dm>=GTAB){int nf=0;for(int f=0;f<4;f++)nf+=p.fs[f]<=0;for(int z=0;z<(1<<(2*nf));z++){string q;for(int b=0;b<2*nf;b++)q+=char(48+(z>>b&1));sg.push_back(q);}}else{")
rep("if(sg.empty())continue;\n   auto any","if(sg.empty())continue;\n   auto any")
rep("for(auto&r:(root?roots:tops))if(matches(","for(auto&r:(root?roots:tops))if(r.gr>dm&&matches(")
rep("for(size_t e=0;e<elems.size();e++)if(matches(","for(size_t e=0;e<elems.size();e++)if(elems[e].gr>dm&&matches(")
rep("(root?rootp:prods).push_back(P);}}}}","(root?rootp:prods).push_back(P);}}}}}")
rep("noTable=getenv(\"NOTABLE\");","noTable=getenv(\"NOTABLE\");if(getenv(\"DMG\")){stringstream q(getenv(\"DMG\"));string x;while(getline(q,x,','))DMG.push_back(atoll(x.c_str()));GMAX=DMG.size();}if(getenv(\"GTAB\"))GTAB=atoi(getenv(\"GTAB\"));")
rep('#include "fix.h"','#include "fix2.h"')
open('star2.cpp','w').write(s)
f=open('fix.h').read()
f=f.replace("auto weight=[&](const Prod&p){ll s=0;","auto weight=[&](const Prod&p){ll s=p.dm?DMG[p.dm-1]:0;")
f=f.replace('printf("star k %d open %d F %lld :",n+3,o,t);','int nd=0;function<void(int)>cd=[&](int x){if(arms[x].prod<0)return;nd+=prods[arms[x].prod].dm*(prods[arms[x].prod].dm>1?100:1);for(int g=1;g<4;g++)if(prods[arms[x].prod].fs[g]==0)cd(arms[x].ch[g]);};cd(a);nd+=rootp[i].dm*(rootp[i].dm>1?100:1);printf("star k %d open %d F %lld dmg %d :",n+3,o,t,nd);')
open('fix2.h','w').write(f)
