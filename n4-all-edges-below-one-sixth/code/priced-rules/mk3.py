# star3.cpp: damage 0..GMAX at each node (price DMG[dm-1]); pattern with line "rho r": forbidden while total damage in the part < r (r=99: always)
s=open('star.cpp').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
rep("struct Pat{int id,n;","const int INFA=9; int GMAX=0,RTAB=3; vector<long long> DMG;\nstruct Pat{int id,n;int al=0;")
rep('if(w=="nodes")','if(w=="rho"){int r;s>>r;P.al=r>=99?INFA:r-1;}\n else if(w=="nodes")')
rep("vector<Req> elems; map<string,int> elemId;","vector<Req> elems; map<string,int> elemId; map<pair<int,int>,int> eaId; vector<pair<int,int>> EA; /*element with allowance*/ int ea(int e,int a){auto k=make_pair(e,a);auto it=eaId.find(k);if(it!=eaId.end())return it->second;EA.push_back(k);return eaId[k]=EA.size()-1;}")
rep("struct Req{bool border","struct Req{int al=0;bool border")
# tops and roots carry the allowance
rep("Req r=mkReq(P,i,fr,-1);string k=r.key();","Req r=mkReq(P,i,fr,-1);r.al=P.al;string k=r.key()+\"a\"+to_string(P.al);")
rep("struct Prod{int lab[4],ac,bd;","struct Prod{int dm=0;int lab[4],ac,bd;")
rep("p.own.clear();p.cond.clear();p.forb.clear();p.dead=false;int need[4];vector<string>sg;if(noTable)sg={\"00000000\"};else{",
 "for(int dm=0;dm<=GMAX;dm++){p.base=root?-1:((p.ac==1)*2+(p.lab[0]==2))*5+p.lab[1];for(int f=0;f<4;f++)if(p.fs[f]==0)childBase(p,f,p.ch[f]);p.dm=dm;p.own.clear();p.cond.clear();p.forb.clear();p.dead=false;int need[4];vector<string>sg;if(noTable)sg={\"00000000\"};else if(dm>=RTAB){int nf=0;for(int f=0;f<4;f++)nf+=p.fs[f]<=0;for(int z=0;z<(1<<(2*nf));z++){string q;for(int b=0;b<2*nf;b++)q+=char(48+(z>>b&1));sg.push_back(q);}}else{")
i=s.index("for(auto&r:(root?roots:tops))if(matches("); j=s.index("for(auto&w:sg){Prod P=p;")
s=s[:i]+"""auto split=[&](int A,function<void(const int*)>cb){ // allowances for the needed children
     int nn[4],m=0;for(int f=0;f<4;f++)if(need[f]>=0)nn[m++]=f;int q[4]={-1,-1,-1,-1};
     if(A==INFA){for(int f=0;f<4;f++)if(need[f]>=0)q[f]=ea(need[f],INFA);cb(q);return;}
     int R=A-dm;if(R<0)return;if(!m){cb(q);return;}
     function<void(int,int)>g=[&](int z,int left){if(z==m-1){q[nn[z]]=ea(need[nn[z]],left);cb(q);return;}for(int a=0;a<=left;a++){q[nn[z]]=ea(need[nn[z]],a);g(z+1,left-a);}};g(0,R);};
   for(auto&r:(root?roots:tops))if(matches(p,r,root?-1:0,need))split(r.al,[&](const int*n){if(!any())p.dead=true;else{Prod::C q;q.e=-1;memcpy(q.need,n,sizeof q.need);p.forb.push_back(q);}});
   if(!root)for(size_t z=0;z<EA.size();z++){int e=EA[z].first,A=EA[z].second;if(matches(p,elems[e],0,need))split(A,[&](const int*n){if(!any())p.own.push_back(z);else{Prod::C q;q.e=z;memcpy(q.need,n,sizeof q.need);p.cond.push_back(q);}});}
   """+s[j:]
rep("(root?rootp:prods).push_back(P);}}}}","(root?rootp:prods).push_back(P);}}}}}")
rep("noTable=getenv(\"NOTABLE\");","noTable=getenv(\"NOTABLE\");if(getenv(\"DMG\")){stringstream q(getenv(\"DMG\"));string x;while(getline(q,x,','))DMG.push_back(atoll(x.c_str()));GMAX=DMG.size();}if(getenv(\"RTAB\"))RTAB=atoi(getenv(\"RTAB\"));")
# elements first closed under children allowances, then productions
rep("buildPats();NW=(elems.size()+63)/64;if(!NW)NW=1;mkProds(false);mkProds(true);","buildPats();closeEA();mkProds(true);size_t n0=EA.size();mkProds(false);if(EA.size()!=n0){fprintf(stderr,\"element list not closed %zu %zu\\n\",n0,EA.size());exit(1);}NW=(EA.size()+63)/64;if(!NW)NW=1;")
rep("typedef vector<uint64_t> BS; int NW;","""// all pairs (element, allowance) that can be asked for: descend from tops and roots
void closeEA(){auto kids=[&](const Req&r,int A){for(int f=0;f<4;f++)if(r.child[f]>=0){if(A==INFA)ea(r.child[f],INFA);else for(int a=0;a<=A;a++)ea(r.child[f],a);}};for(auto*l:{&tops,&roots})for(auto&r:*l)kids(r,r.al);for(size_t z=0;z<EA.size();z++){auto x=EA[z];kids(elems[x.first],x.second);}}
typedef vector<uint64_t> BS; int NW;""")
rep('#include "fix.h"','#include "fix3.h"')
s=s.replace("elems.size(),tops.size()","EA.size(),tops.size()")
open('star3.cpp','w').write(s)
f=open('fix.h').read()
f=f.replace("auto weight=[&](const Prod&p){ll s=0;","auto weight=[&](const Prod&p){ll s=p.dm?DMG[p.dm-1]:0;")
f=f.replace('printf("star k %d open %d F %lld :",n+3,o,t);','int nd[4]={0,0,0,0};function<void(int)>cd=[&](int x){if(arms[x].prod<0)return;nd[prods[arms[x].prod].dm]++;for(int g=1;g<4;g++)if(prods[arms[x].prod].fs[g]==0)cd(arms[x].ch[g]);};cd(a);nd[rootp[i].dm]++;printf("star k %d open %d F %lld dmg %d %d %d :",n+3,o,t,nd[1],nd[2],nd[3]);')
f=f.replace("for(size_t e=0;e<elems.size();e++)if(has(b,e))","for(size_t e=0;e<EA.size();e++)if(has(b,e))")
open('fix3.h','w').write(f)
