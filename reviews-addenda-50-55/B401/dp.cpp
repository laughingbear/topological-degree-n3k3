// B401: dynamic program for (H) of P881 section 7 (amended text).  Reads dp.in (made by dp.py) and table.bin.
// usage: dp dp.in D minchild [maxnodes]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> vi;
ll U,c0,OM,W5[2][4],WX[2],WM,Wb2; // W5[hidden in surface][inner sides]
struct PV{int id,rho;vector<array<int,4>> nb,ch,need,Rs,item;}; // per node, per face (Rs per side)
vector<PV> pv; int nitem=0;
// need: -1 none; else kind mask (5,X,1@first,1@middle,1@last corner of the face) | 32 if the hidden face must be in the surface
struct Prod{ll w;signed char dmg,lab[4],sg[6],st[4]; /*0..9 clean kind*2+hidden, 10 not clean, 20/21 glued with choice 0/1*/unsigned char PQ[4];};
vector<Prod> prods; vector<unsigned char> tab;
struct LM{int rho,out;signed char nc,slot[3];int it[3];};
int bucket(const Prod&X,int f,bool childview){ // key of the glued triangle; last bit = kind of the CHILD's face (0 q-kind,1 p-kind)
  int r=(f&1)?2:0; auto L=[&](int s){return (int)X.lab[(s+r)%4];}; auto S=[&](int s){return (int)X.sg[(s+r)%4];};
  int ac=X.sg[4]*(r?-1:1), bd=X.sg[5]*(r?-1:1), c=X.st[f]-20,dA,dB,th,tl;
  if(f<2){dA=ac;int d=c?1:0;dB=S(d);th=S(1-d);tl=L(1-d);} else {dB=-bd;int d=c?1:2;dA=S(d);th=S(3-d);tl=L(3-d);}
  int t= tl==0?0: tl==1?(th>0?1:2):(th>0?3:4);
  int k=(((c*2+(dA>0))*2+(dB>0))*5+t)*4+X.PQ[f]; int own= f<2?0:1; return k*2+(childview? own : 1-own);}
const int NB=320;
struct State{ll v;int b,sz;vector<unsigned char>it;int prod,up;int ch[3];bool dead,act;vector<int> fr;};
deque<State> S; vector<vi> act(NB),useful(NB); vector<unordered_map<int,int>> uidx(NB);
ll D; int maxn=0; ll mintot=LLONG_MAX; int bestprod=-1,bestch[4]; vector<int> bestfr; map<int,ll> mins;
bool dominates(const State&a,const State&b){ if(a.v>b.v||(maxn&&a.sz!=b.sz))return false; for(size_t i=0;i<a.it.size();i++) if(a.it[i]<b.it[i]) return false; return true;}
typedef pair<ll,int> pli; priority_queue<pli,vector<pli>,greater<pli>> Q; ll npush=0;
bool push(State&&s){ npush++; auto&A=act[s.b]; for(int i:A) if(!S[i].dead&&dominates(S[i],s)) return false;
  size_t j=0; for(size_t i=0;i<A.size();i++){ if(dominates(s,S[A[i]])) S[A[i]].dead=true; else A[j++]=A[i]; } A.resize(j);
  s.dead=false;s.act=false; int id=S.size(); A.push_back(id); Q.push({s.v,id}); S.push_back(move(s)); return true;}
const char*KN[5]={"5","X","1a","1b","1c"};
// printed star: nested tetrahedra, machine readable: ( dmg labs signs [face fields] )
void show(int id);
void showX(const Prod&X,const vi&ch,int up){ printf("( %d ",X.dmg); for(int i=0;i<4;i++)printf("%c%c",("RPQ"[X.lab[i]]),X.sg[i]>0?'+':'-'); printf(" %c%c",X.sg[4]>0?'+':'-',X.sg[5]>0?'+':'-');
  size_t k=0; for(int f=0;f<4;f++){ if(f==up)printf(" up%d:%d",X.st[f]-20,X.PQ[f]); else if(X.st[f]>=20){printf(" g%d:%d ",X.st[f]-20,X.PQ[f]);show(ch.at(k++));} else if(X.st[f]==10)printf(" OM"); else printf(" %s%s",KN[X.st[f]/2],X.st[f]%2?"H":"");} printf(" )");}
map<int,pair<Prod,vi>> freeX; int nfree=0;
void show(int id){State&s=S[id]; if(s.prod==-1){printf("OPEN");return;} if(s.prod<=-2){auto&z=freeX.at(-2-s.prod);showX(z.first,z.second,s.up);return;} vi c; for(int j=0;j<3;j++)if(s.ch[j]>=0)c.push_back(s.ch[j]); showX(prods[s.prod],c,s.up);}
struct FaceInfo{bool cl,i0,i1;int g0,g1,gd,opp,s0,s1;bool qk;int inn;};
FaceInfo info(const signed char*lab,const signed char*sg,int f){FaceInfo z;int r=f&1?2:0;z.qk=f<2;z.s0=((z.qk?0:1)+r)%4;z.s1=((z.qk?1:2)+r)%4;z.g0=sg[z.s0];z.g1=sg[z.s1];z.opp=z.qk?1:2;z.gd=z.qk? sg[4]*(r?-1:1):-sg[5]*(r?-1:1);z.i0=lab[z.s0]!=0;z.i1=lab[z.s1]!=0;z.inn=1+z.i0+z.i1;z.cl=lab[z.s0]!=z.opp&&lab[z.s1]!=z.opp;return z;}
struct Opt{int st;ll w;int cl;int pq;};
void cleanOpts(const FaceInfo&z,vector<Opt>&O){ if(!z.cl)return; // triangle x,y,z: s0=xy, s1=yz, diagonal xz. pq bit1 = p+t positive, bit2 = q+t positive
  if(z.g0>0&&z.g1>0&&z.gd>0){O.push_back({0,W5[0][z.inn],1,3});O.push_back({1,W5[1][z.inn],2,3});}
  if(z.g0<0&&z.g1<0&&z.gd<0&&z.i0&&z.i1){int pq=z.qk?2:1;O.push_back({2,WX[0],1,pq});O.push_back({3,WX[1],2,pq});}
  if(z.g0<0&&z.gd<0&&z.g1>0&&z.i0)O.push_back({4,z.i1?Wb2:WM,1,0});
  if(z.g0<0&&z.g1<0&&z.gd>0&&z.i0&&z.i1)O.push_back({6,Wb2,1,0});
  if(z.g1<0&&z.gd<0&&z.g0>0&&z.i1)O.push_back({8,z.i0?Wb2:WM,1,0});}
void labels(int L,int dg,signed char*lab,signed char*sg){int x=L;for(int i=0;i<4;i++){int t=x%5;x/=5;lab[i]=t==0?0:(t<3?1:2);sg[i]=(t==0||t==1||t==3)?1:-1;} sg[4]=dg&1?1:-1;sg[5]=dg&2?1:-1;}
int main(int ac_,char**av){
  ifstream in(av[1]); D=atoll(av[2]); ll mc=atoll(av[3]); if(ac_>4)maxn=atoi(av[4]);
  in>>U>>c0>>OM; for(int h=0;h<2;h++)for(int i=1;i<4;i++)in>>W5[h][i]; in>>WM>>Wb2>>WX[1]>>WX[0]; int np;in>>np;
  for(int i=0;i<np;i++){PV P;int m;in>>P.id>>P.rho>>m;P.nb.resize(m);P.ch.resize(m);P.need.resize(m);P.Rs.resize(m);P.item.resize(m);
    for(int u=0;u<m;u++){for(int f=0;f<4;f++)in>>P.nb[u][f]>>P.ch[u][f]>>P.need[u][f];for(int s=0;s<4;s++)in>>P.Rs[u][s]; for(int f=0;f<4;f++)P.item[u][f]=P.nb[u][f]>=0?nitem++:-1;}
    pv.push_back(P);}
  if(!in){puts("bad dp.in");return 2;}
  tab.resize(81*16384);{ifstream t("table.bin",ios::binary);t.read((char*)tab.data(),tab.size());if(!t){puts("no table.bin: run typetable.py");return 2;}}
  // -------- productions: tetrahedra with all border triangles clean, damage 0..2, type allowed
  ll wmin=min({0LL,W5[0][1],W5[0][2],W5[0][3],W5[1][1],W5[1][2],W5[1][3],WM,Wb2,WX[0],WX[1],mc});
  for(int L=0;L<625;L++)for(int dg=0;dg<4;dg++){Prod X;labels(L,dg,X.lab,X.sg);int base=0;for(int i=0;i<6;i++)if(X.sg[i]>0)base|=1<<i; vector<Opt> O[4];
    for(int f=0;f<4;f++){auto z=info(X.lab,X.sg,f);cleanOpts(z,O[f]);
      if(X.lab[z.s0]==z.opp)for(int e=0;e<4;e++)O[f].push_back({z.qk?20:21,mc,0,e}); if(X.lab[z.s1]==z.opp)for(int e=0;e<4;e++)O[f].push_back({z.qk?21:20,mc,0,e});}
    for(auto&a:O[0])for(auto&b:O[1])if(a.w+b.w+2*wmin<D)for(auto&c:O[2])if(a.w+b.w+c.w+wmin<D)for(auto&d:O[3]){ll wd=a.w+b.w+c.w+d.w;if(wd>=D)continue; const Opt*o[4]={&a,&b,&c,&d};int ng=0,bits=base;
      for(int f=0;f<4;f++){ng+=o[f]->st>=20;if(o[f]->pq&1)bits|=1<<(6+f);if(o[f]->pq&2)bits|=1<<(10+f);} if(!ng)continue; int st=a.cl+3*b.cl+9*c.cl+27*d.cl; if(tab[st*16384+bits]>=3)continue;
      X.w=0;for(int f=0;f<4;f++){X.st[f]=o[f]->st;X.PQ[f]=o[f]->pq;if(o[f]->st<20)X.w+=o[f]->w;} for(int m=0;m<3&&wd+m*U<D;m++){if(tab[st*16384+bits]>m)continue;X.dmg=m;prods.push_back(X);}}}
  fprintf(stderr,"productions %zu, items %d, pattern forms %zu\n",prods.size(),nitem,pv.size());
  // -------- local matches (pattern node on tetrahedron, rotation r = 0 or 2)
  auto other=[&](int P,int u,int w){for(int h=0;h<4;h++)if(pv[P].nb[w][h]==u)return h;abort();};
  vector<const vector<array<int,3>>*> loc(prods.size()); map<array<signed char,8>,vector<array<int,3>>> memo; vector<vector<char>> us(NB,vector<char>(nitem,0));
  for(size_t i=0;i<prods.size();i++){Prod&X=prods[i];array<signed char,8>k;for(int j=0;j<4;j++){k[j]=X.st[j];k[4+j]=X.lab[j]==0;} auto it=memo.find(k); if(it==memo.end()){vector<array<int,3>> v;
      for(size_t P=0;P<pv.size();P++)for(size_t u=0;u<pv[P].nb.size();u++)for(int r=0;r<2;r++){bool ok=true;for(int f=0;f<4&&ok;f++){int s=X.st[r?f^1:f]; if(pv[P].nb[u][f]>=0)ok=s==20+pv[P].ch[u][f]; else if(s>=20)ok=pv[P].need[u][f]<0; else if(pv[P].need[u][f]>=0){int nd=pv[P].need[u][f];ok=(nd>>(s/2)&1)&&(!(nd&32)||(s&1));} if(ok&&pv[P].Rs[u][f])ok=X.lab[(f+2*r)%4]==0;} if(ok)v.push_back({(int)P,(int)u,r});}
      it=memo.emplace(k,v).first;} loc[i]=&it->second;
    for(auto&m:*loc[i])for(int f=0;f<4;f++){int w=pv[m[0]].nb[m[1]][f];if(w>=0)us[bucket(X,m[2]?f^1:f,false)][pv[m[0]].item[w][other(m[0],m[1],w)]]=1;}}
  size_t tot=0;for(int b=0;b<NB;b++){for(int i=0;i<nitem;i++)if(us[b][i]){uidx[b][i]=useful[b].size();useful[b].push_back(i);}tot+=useful[b].size();}
  vector<vector<array<int,3>>> use(NB); vector<array<vector<LM>,3>> lm(prods.size());
  for(size_t i=0;i<prods.size();i++){Prod&X=prods[i];int ng=0;for(int f=0;f<4;f++)ng+=X.st[f]>=20;
    for(int ui=0;ui<3;ui++){int up=ui==0?0:ui==1?2:-1; if(up>=0&&X.st[up]<20)continue; if(up<0&&!(ng==1&&(X.st[0]>=20||X.st[2]>=20)))continue;
      for(auto&m:*loc[i]){PV&P=pv[m[0]];LM l;l.rho=P.rho;l.out=-1;l.nc=0;bool isup=false; for(int f=0;f<4;f++)if(P.nb[m[1]][f]>=0){int g=m[2]?f^1:f; if(g==up){l.out=P.item[m[1]][f];isup=true;} else {int w=P.nb[m[1]][f];l.slot[(int)l.nc]=g;l.it[(int)l.nc]=uidx[bucket(X,g,false)].at(P.item[w][other(m[0],m[1],w)]);l.nc++;}}
        if(l.nc>3)abort(); if(isup){int b=bucket(X,up,true);auto z=uidx[b].find(l.out);if(z==uidx[b].end())continue;l.out=z->second;} lm[i][ui].push_back(l);}
      for(int f=0;f<4;f++)if(X.st[f]>=20&&f!=up)use[bucket(X,f,false)].push_back({(int)i,ui,f});}}
  fprintf(stderr,"useful items per triangle key %.1f\n",tot/(double)NB);
  auto eval=[&](int i,int ui,const int*c4){Prod&X=prods[i];int up=ui==0?0:ui==1?2:-1;ll v=X.w+X.dmg*U;int sz=1;for(int f=0;f<4;f++)if(X.st[f]>=20&&f!=up){v+=S[c4[f]].v;sz+=S[c4[f]].sz;}
    if(up>=0&&v>=D)return; if(maxn&&sz>maxn-(up>=0))return; if(up<0&&!maxn&&v-c0>=mintot)return;
    State s;if(up>=0){s.b=bucket(X,up,true);s.it.assign(useful[s.b].size(),255);}
    for(auto&l:lm[i][ui]){int d=X.dmg;bool ok=true;for(int j=0;j<l.nc&&ok;j++){int e=S[c4[(int)l.slot[j]]].it[l.it[j]];if(e==255)ok=false;else d+=e;} if(!ok||d>=l.rho)continue; if(l.out<0)return; if(d<s.it[l.out])s.it[l.out]=d;}
    int k=0,cc[4];for(int f=0;f<4;f++)if(X.st[f]>=20&&f!=up)cc[k++]=c4[f];
    if(up<0){ll t=v-c0;if(maxn){auto z=mins.find(sz);if(z==mins.end()||z->second>t)mins[sz]=t;} if(t<mintot){mintot=t;bestprod=i;for(int j=0;j<k;j++)bestch[j]=cc[j];}return;}
    s.v=v;s.sz=sz;s.prod=i;s.up=up;for(int j=0;j<3;j++)s.ch[j]=j<k?cc[j]:-1;push(move(s));};
  if(!maxn)for(int b=0;b<NB;b++){State s;s.v=D;s.b=b;s.sz=0;s.it.assign(useful[b].size(),255);s.prod=-1;s.up=-1;push(move(s));}
  for(size_t i=0;i<prods.size();i++)for(int ui=0;ui<2;ui++){int up=ui?2:0,ng=0;for(int f=0;f<4;f++)ng+=prods[i].st[f]>=20;if(ng==1&&prods[i].st[up]>=20){int c[4];eval(i,ui,c);}}
  ll pops=0;bool viol=false;
  auto run=[&](){while(!Q.empty()){auto [v,id]=Q.top();Q.pop();if(S[id].dead||S[id].act)continue;S[id].act=true;pops++;if(v<mc){printf("child value %lld below minchild %lld: rerun with a lower --minchild\n",v,mc);exit(3);}
    if(pops%20000==0)fprintf(stderr,"pops %lld v %lld states %zu queue %zu mintot %lld\n",pops,v,S.size(),Q.size(),mintot);
    int b=S[id].b;for(auto&t:use[b]){Prod&X=prods[t[0]];int up=t[1]==0?0:t[1]==1?2:-1;int o[2],k=0;for(int f=0;f<4;f++)if(X.st[f]>=20&&f!=up&&f!=t[2])o[k++]=f;int c[4];c[t[2]]=id;ll base=X.w+X.dmg*U+S[id].v;
      if(k==0)eval(t[0],t[1],c);
      else{vi A=act[bucket(X,o[0],false)],B0;if(k==2)B0=act[bucket(X,o[1],false)];for(int x:A){if(S[x].dead||!S[x].act||base+S[x].v+(k==2?mc:0)>=D)continue;c[o[0]]=x;if(k==1)eval(t[0],t[1],c);else for(int y:B0){if(S[y].dead||!S[y].act||base+S[x].v+S[y].v>=D)continue;c[o[1]]=y;eval(t[0],t[1],c);}}}
      if(mintot<0&&!maxn){viol=true;return;}}}};
  // free tetrahedra: damage 3, or damage 0 with at least one triangle that is not clean: all signs, all labels, no memory
  auto freepass=[&]()->int{vector<ll>best(NB,LLONG_MAX/8);vi bi(NB,-1);for(int b=0;b<NB;b++)for(int i:act[b])if(!S[i].dead&&S[i].v<best[b]){best[b]=S[i].v;bi[b]=i;} int ch=0;
    for(int L=0;L<625;L++)for(int dg=0;dg<4;dg++){Prod X;labels(L,dg,X.lab,X.sg);ll m[4];Opt o[4];int cid[4];
      for(int f=0;f<4;f++){auto z=info(X.lab,X.sg,f);vector<Opt>O;cleanOpts(z,O);O.push_back({10,OM,0,0});o[f]=O[0];cid[f]=-1;for(auto&a:O)if(a.w<o[f].w)o[f]=a;
        for(int c=0;c<2;c++){int s=(z.qk==(c==0))?z.s0:z.s1;if(X.lab[s]!=z.opp)continue;X.st[f]=20+c;for(int e=0;e<4;e++){X.PQ[f]=e;int b=bucket(X,f,false);if(best[b]<o[f].w){o[f]={20+c,best[b],0,e};cid[f]=bi[b];}}} m[f]=o[f].w;}
      // best glued option of every face, for closed trees (at least one face must be glued; k = 4 is separate)
      Opt og[4];int cg[4];for(int f=0;f<4;f++){auto z=info(X.lab,X.sg,f);cg[f]=-1;og[f].w=LLONG_MAX/8;for(int c=0;c<2;c++){int s=(z.qk==(c==0))?z.s0:z.s1;if(X.lab[s]!=z.opp)continue;X.st[f]=20+c;for(int e=0;e<4;e++){X.PQ[f]=e;int b=bucket(X,f,false);if(bi[b]>=0&&best[b]<og[f].w){og[f]={20+c,best[b],0,e};cg[f]=bi[b];}}}}
      for(int up:{-1,-2,-3,-4,0,2}){int fg=up<0?-1-up:-1; if(fg>=0&&cg[fg]<0)continue; ll T=0,ex=3*U;int xf=-1;for(int f=0;f<4;f++)if(f!=up){if(f==fg){T+=og[f].w;continue;}T+=m[f];if(OM-m[f]<ex){ex=OM-m[f];xf=f;}} T+=ex; Prod Y=X;Y.dmg=xf<0?3:0;Y.w=0;vi cc;for(int f=0;f<4;f++)if(f!=up){if(f==xf){Y.st[f]=10;continue;}const Opt&q=f==fg?og[f]:o[f];Y.st[f]=q.st;Y.PQ[f]=q.pq;if(q.st>=20)cc.push_back(f==fg?cg[f]:cid[f]);}
        if(up<0){if(T-c0<mintot){mintot=T-c0;freeX[nfree]={Y,cc};bestprod=-2-nfree;nfree++;}continue;}
        if(T>=D)continue;auto z=info(X.lab,X.sg,up);for(int c=0;c<2;c++){int s=(z.qk==(c==0))?z.s0:z.s1;if(X.lab[s]!=z.opp)continue;Y.st[up]=20+c;for(int e=0;e<4;e++){Y.PQ[up]=e;State s;s.b=bucket(Y,up,true);s.v=T;s.sz=1;s.it.assign(useful[s.b].size(),255);s.prod=-2-nfree;s.up=up;for(int j=0;j<3;j++)s.ch[j]=-1;if(push(move(s))){freeX[nfree]={Y,cc};nfree++;ch++;}}}}
    }return ch;};
  run();if(!viol&&!maxn)while(true){int c=freepass();if(mintot<0){viol=true;break;}if(!c)break;fprintf(stderr,"new free states %d\n",c);run();if(viol)break;}
  size_t live=0;ll vm=LLONG_MAX;for(auto&a:act)for(int i:a)if(!S[i].dead){live++;vm=min(vm,S[i].v);}
  printf("productions %zu pops %lld pushed %lld live open states %zu smallest open value %lld\n",prods.size(),pops,npush,live,vm);
  if(maxn){for(auto&m:mins)printf("degree %d minimal total %lld\n",m.first+3,m.second);}
  else printf("%s: minimal closed total found %lld = %.6f units\n",viol?"VIOLATION":"PROVED, FIXED POINT",mintot,mintot/(double)U);
  if(bestprod!=-1){printf("star of that total: ");if(bestprod<=-2){auto&z=freeX.at(-2-bestprod);showX(z.first,z.second,-1);}else{vi c;Prod&X=prods[bestprod];for(int f=0,j=0;f<4;f++)if(X.st[f]>=20)c.push_back(bestch[j++]);showX(X,c,-1);}puts("");}
  if(!maxn){ // k=4: one tetrahedron, four border triangles, every label and sign, types ignored (stronger than asked)
    ll m4=LLONG_MAX;for(int L=0;L<625;L++)for(int dg=0;dg<4;dg++){Prod X;labels(L,dg,X.lab,X.sg);ll t=-c0;for(int f=0;f<4;f++){vector<Opt>O;cleanOpts(info(X.lab,X.sg,f),O);ll w=OM;for(auto&a:O)w=min(w,a.w);t+=w;}m4=min(m4,t);}
    printf("k=4: minimum over all labels (types ignored) %lld = %.6f units: %s\n",m4,m4/(double)U,m4>=0?"OK":"VIOLATION");}
  return viol;
}
