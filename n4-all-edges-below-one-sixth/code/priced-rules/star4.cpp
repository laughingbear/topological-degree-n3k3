// B220 step 3: own dynamic program over the tree of W tetrahedra. Plain words: arm = part of the tree behind a glued triangle.
// node (a,b,c,d): ac side of the q-fan, bd side of the p-fan. faces f0=abc,f1=cda (q), f2=dab,f3=bcd (p). edges e0=ab,e1=bc,e2=cd,e3=da,4=ac,5=bd.
// label of e0..e3: 0 ring side, 1/2 side of the p-fan, 3/4 side of the q-fan; 1,3: negative at the end reached through the q-face, 2,4: through the p-face.
// arm in canonical position: entry face f0, the parent's own diagonal is ab, third edge bc.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef vector<int> vi;
const int FC[4][3]={{0,1,2},{2,3,0},{3,0,1},{1,2,3}};
const int FE[4][2]={{0,1},{2,3},{3,0},{1,2}};           // the two edges that are not diagonals
const int FD[4]={4,4,5,5};
const int EC[6][2]={{0,1},{1,2},{2,3},{3,0},{0,2},{1,3}};
const int EQ[4]={0,0,1,1}, EP[4]={2,3,3,2};             // q-face and p-face at an edge
const int SW[5]={0,4,3,2,1};
const char*KN[11]={"mark","u","a1","a2","M","Xb","h","b2","bs","bi","unclean"};
int edgeOf(int x,int y){for(int e=0;e<6;e++)if((EC[e][0]==x&&EC[e][1]==y)||(EC[e][0]==y&&EC[e][1]==x))return e;return -1;}
const int INFA=9; int GMAX=0,RTAB=3; vector<long long> DMG;
struct Pat{int id,n;int al=0;vector<array<int,4>>t;struct O{char k;int c[3];string kind;};vector<O>o;vector<array<int,4>>link;};
vector<Pat> pats;
struct Req{int al=0;bool border[4]={0,0,0,0},surf[4]={0,0,0,0};int neg[4]={-1,-1,-1,-1};int ring=0;int child[4]={-1,-1,-1,-1},ch[4]={-1,-1,-1,-1};
 string key()const{string s;for(int f=0;f<4;f++)s+=to_string(border[f])+to_string(surf[f])+","+to_string(neg[f])+","+to_string(child[f])+","+to_string(ch[f])+";";return s+to_string(ring);} };
vector<Req> elems; map<string,int> elemId; map<pair<int,int>,int> eaId; vector<pair<int,int>> EA; /*element with allowance*/ int ea(int e,int a){auto k=make_pair(e,a);auto it=eaId.find(k);if(it!=eaId.end())return it->second;EA.push_back(k);return eaId[k]=EA.size()-1;} vector<Req> tops,roots; // tops: whole pattern, highest node here, entry face unused; roots: all faces
void readp(const char*fn){ifstream in(fn);string l;while(getline(in,l)){stringstream s(l);string w;s>>w;if(w=="pattern"){pats.push_back(Pat());s>>pats.back().id;continue;}if(pats.empty())continue;Pat&P=pats.back();
 if(w=="rho"){int r;s>>r;P.al=r>=99?INFA:r-1;}
 else if(w=="nodes"){s>>P.n;string x;while(s>>x){array<int,4>a;sscanf(x.c_str(),"%d,%d,%d,%d",&a[0],&a[1],&a[2],&a[3]);P.t.push_back(a);}}
 else if(w=="T"||w=="M"||w=="H"){Pat::O o;o.k=w[0];string f;s>>f>>o.c[0]>>o.c[1]>>o.c[2];if(w=="T")s>>o.kind;P.o.push_back(o);}
 else if(w=="S"){Pat::O o;o.k='S';s>>o.c[0]>>o.c[1];o.c[2]=-1;P.o.push_back(o);} }
 for(auto&P:pats){P.link.assign(P.t.size(),{-1,-1,-1,-1});for(size_t i=0;i<P.t.size();i++)for(int f=0;f<4;f++){set<int>A;for(int x:FC[f])A.insert(P.t[i][x]);for(size_t j=0;j<P.t.size();j++)if(j!=i)for(int g=0;g<4;g++){set<int>B;for(int x:FC[g])B.insert(P.t[j][x]);if(A==B)P.link[i][f]=j;}}}}
int mkElem(const Pat&P,int i,int fabs_,int j,int&u,int&w);
// requirement of node i seen in the frame fr (absolute corners); from = neighbour already used (or -1)
Req mkReq(const Pat&P,int i,array<int,4>fr,int from){Req r;
 for(int f=0;f<4;f++){set<int>A;for(int x:FC[f])A.insert(fr[x]);
  for(auto&o:P.o){if(o.k=='S')continue;set<int>B(o.c,o.c+3);if(A!=B)continue;r.border[f]=true;if(o.k!='T')r.surf[f]=true;
   if(o.k=='M'){for(int e:FE[f]){int x=fr[EC[e][0]],y=fr[EC[e][1]];if(x!=o.c[0]&&y!=o.c[0]){fprintf(stderr,"mark?\n");exit(1);}r.ring|=1<<e;}}
   if(o.k=='T'&&o.kind!="*"){int m=0;int E3[3]={FE[f][0],FE[f][1],FD[f]};if(o.kind=="X")for(int e:E3)m|=1<<e;else if(o.kind[0]=='1'){int c=atoi(o.kind.c_str()+2);for(int e:E3)if(fr[EC[e][0]]==c||fr[EC[e][1]]==c)m|=1<<e;}
    if(r.neg[f]>=0&&r.neg[f]!=m){fprintf(stderr,"kind?\n");exit(1);}r.neg[f]=m;}}
  int absf=-1;for(int g=0;g<4;g++){set<int>B;for(int x:FC[g])B.insert(P.t[i][x]);if(A==B)absf=g;}
  int j=P.link[i][absf];if(j>=0&&j!=from){int u,w;r.child[f]=mkElem(P,i,absf,j,u,w);int cu=-1,cw=-1;for(int x=0;x<4;x++){if(fr[x]==u)cu=x;if(fr[x]==w)cw=x;}r.ch[f]=edgeOf(cu,cw);} }
 for(auto&o:P.o)if(o.k=='S')for(int e=0;e<4;e++){int x=fr[EC[e][0]],y=fr[EC[e][1]];if((x==o.c[0]&&y==o.c[1])||(x==o.c[1]&&y==o.c[0]))r.ring|=1<<e;}
 return r;}
int mkElem(const Pat&P,int i,int g,int j,int&u,int&w){ // shared triangle = face g of node i
 int d0=P.t[i][EC[FD[g]][0]],d1=P.t[i][EC[FD[g]][1]];w=-1;for(int x:FC[g])if(P.t[i][x]!=d0&&P.t[i][x]!=d1)w=P.t[i][x];
 auto&T=P.t[j];u=-1;for(int e=4;e<6;e++){int x=T[EC[e][0]],y=T[EC[e][1]];if(y==w)swap(x,y);if(x==w&&(y==d0||y==d1))u=y;}
 if(u<0){fprintf(stderr,"link?\n");exit(1);}int v=u==d0?d1:d0;int d=-1;for(int x:T)if(x!=u&&x!=v&&x!=w)d=x;
 Req r=mkReq(P,j,{u,v,w,d},i);string k=r.key();auto it=elemId.find(k);if(it!=elemId.end())return it->second;elems.push_back(r);return elemId[k]=elems.size()-1;}
void buildPats(){set<string>st,sr;for(auto&P:pats)for(size_t i=0;i<P.t.size();i++){auto&T=P.t[i];for(int s=0;s<2;s++)for(int m=0;m<4;m++){array<int,4>fr=T;if(s)fr={T[1],T[2],T[3],T[0]};if(m&1)swap(fr[0],fr[2]);if(m&2)swap(fr[1],fr[3]);
   Req r=mkReq(P,i,fr,-1);r.al=P.al;string k=r.key()+"a"+to_string(P.al);if(sr.insert(k).second)roots.push_back(r);if(!r.border[0]&&r.child[0]<0&&st.insert(k).second)tops.push_back(r);}}}
struct Prod{int dm=0;int lab[4],ac,bd;int fs[4];int ch[4],cb[4],kind[4];int neg[4];int base;/*entry*/ vector<int> own;/*elements that hold at once*/ struct C{int e;int need[4];};vector<C>cond,forb;bool dead=false;};
int negAt(const Prod&p,int f,int e){if(e==4)return p.ac==(f==1);if(e==5)return p.bd==(f==3);int l=p.lab[e];if(!l)return 0;bool toq=(l==1||l==3);return (f<2)?toq:!toq;}
bool classify(Prod&p,int f){int in=1,ng=negAt(p,f,FD[f]),m=ng?1<<FD[f]:0;for(int e:FE[f]){int l=p.lab[e];if(l){if(f<2&&(l==1||l==2))return false;if(f>=2&&(l>=3))return false;in++;if(negAt(p,f,e)){ng++;m|=1<<e;}}}
 bool s=p.fs[f]==2;p.neg[f]=m;if(ng==1)return false;if(ng==2){if(s)return false;p.kind[f]=in==2?4:7;return true;}if(ng==3){p.kind[f]=s?5:6;return true;}
 p.kind[f]=in==1?(s?0:1):in==2?(s?2:3):(s?8:9);return true;}
bool childBase(Prod&p,int f,int x){int y=FE[f][0]==x?FE[f][1]:FE[f][0];int l=p.lab[x];int away;if(f>=2){if(l<3)return false;away=l==4;}else{if(l!=1&&l!=2)return false;away=l==1;}
 int t=p.lab[y];if(f<2)t=SW[t];p.cb[f]=(away*2+(negAt(p,f,FD[f])?1:0))*5+t;p.ch[f]=x;return true;}
bool matches(const Prod&p,const Req&r,int entry,int need[4]){for(int f=0;f<4;f++)if(p.fs[f]==3)return false;for(int e=0;e<4;e++)if((r.ring>>e&1)&&p.lab[e])return false;
 for(int f=0;f<4;f++){need[f]=-1;if(f==entry){if(r.border[f]||r.child[f]>=0)return false;continue;}
  if(r.border[f]){if(p.fs[f]==0||p.fs[f]==3)return false;if(r.surf[f]&&p.fs[f]!=2)return false;if(r.neg[f]>=0&&r.neg[f]!=p.neg[f])return false;}
  if(r.child[f]>=0){if(p.fs[f]!=0||p.ch[f]!=r.ch[f])return false;need[f]=r.child[f];}}return true;}
vector<Prod> prods, rootp; bool openMode=false; map<int,vector<string>> okSigns; int CM=4; bool noTable=false;
int typeKey(const Prod&p){int k=0;for(int e=0;e<4;e++){int l=p.lab[e];k=k*3+(l==0?0:(l==2||l==3)?1:2);}k=k*2+p.ac;k=k*2+p.bd;for(int f=0;f<4;f++)k=k*3+((p.fs[f]>0&&p.fs[f]<3)?p.fs[f]:0);return k;}
void mkProds(bool root){Prod p;for(int l0=0;l0<5;l0++)for(int l1=0;l1<5;l1++)for(int l2=0;l2<5;l2++)for(int l3=0;l3<5;l3++)for(p.ac=0;p.ac<2;p.ac++)for(p.bd=0;p.bd<2;p.bd++){
  if(!root&&l0!=1&&l0!=2)continue;p.lab[0]=l0;p.lab[1]=l1;p.lab[2]=l2;p.lab[3]=l3;
  // choices per face: 1,2 closed; 3,4 glued with the new diagonal on the first/second edge
  int c[4];for(c[0]=root?1:0;c[0]<(root?CM+1:1);c[0]++)for(c[1]=1;c[1]<=CM;c[1]++)for(c[2]=1;c[2]<=CM;c[2]++)for(c[3]=1;c[3]<=CM;c[3]++){
   if(root){int g=0;for(int f=0;f<4;f++)g+=(c[f]==3||c[f]==4);if(openMode?g<1:g!=1)continue;}
   bool ok=true;for(int f=root?0:1;f<4&&ok;f++){p.kind[f]=-1;p.neg[f]=0;p.ch[f]=-1;p.cb[f]=-1;if(c[f]==5){p.fs[f]=3;p.kind[f]=10;}else if(c[f]<3){p.fs[f]=c[f];ok=classify(p,f);}else{p.fs[f]=0;ok=childBase(p,f,FE[f][c[f]-3]);}}
   if(!root){p.fs[0]=-1;p.kind[0]=-1;p.neg[0]=0;p.ch[0]=p.cb[0]=-1;}if(!ok)continue;
   // a side of the p-fan needs its diagonal beyond the q-face and the other way round; both ways not
   for(int e=0;e<4&&ok;e++){int l=p.lab[e];int fq=EQ[e],fp=EP[e];bool inq=(l==1||l==2),inp=l>=3;if(inq&&p.fs[fq]>0&&p.fs[fq]<3)ok=false;if(inp&&p.fs[fp]>0&&p.fs[fp]<3)ok=false;}
   if(!ok)continue;p.base=root?-1:((p.ac==1)*2+(p.lab[0]==2))*5+p.lab[1];
   for(int dm=0;dm<=GMAX;dm++){p.base=root?-1:((p.ac==1)*2+(p.lab[0]==2))*5+p.lab[1];for(int f=0;f<4;f++)if(p.fs[f]==0)childBase(p,f,p.ch[f]);p.dm=dm;p.own.clear();p.cond.clear();p.forb.clear();p.dead=false;int need[4];vector<string>sg;if(noTable)sg={"00000000"};else if(dm>=RTAB||p.fs[0]==3||p.fs[1]==3||p.fs[2]==3||p.fs[3]==3){int nf=0;for(int f=0;f<4;f++)nf+=(p.fs[f]<=0||p.fs[f]==3);for(int z=0;z<(1<<(2*nf));z++){string q;for(int b=0;b<2*nf;b++)q+=char(48+(z>>b&1));sg.push_back(q);}}else{auto it=okSigns.find(typeKey(p));if(it==okSigns.end()){fprintf(stderr,"type not in table\n");exit(1);}sg=it->second;}if(sg.empty())continue;
   auto any=[&](){return need[0]>=0||need[1]>=0||need[2]>=0||need[3]>=0;};
   auto split=[&](int A,function<void(const int*)>cb){ // allowances for the needed children
     int nn[4],m=0;for(int f=0;f<4;f++)if(need[f]>=0)nn[m++]=f;int q[4]={-1,-1,-1,-1};
     if(A==INFA){for(int f=0;f<4;f++)if(need[f]>=0)q[f]=ea(need[f],INFA);cb(q);return;}
     int R=A-dm;if(R<0)return;if(!m){cb(q);return;}
     function<void(int,int)>g=[&](int z,int left){if(z==m-1){q[nn[z]]=ea(need[nn[z]],left);cb(q);return;}for(int a=0;a<=left;a++){q[nn[z]]=ea(need[nn[z]],a);g(z+1,left-a);}};g(0,R);};
   for(auto&r:(root?roots:tops))if(matches(p,r,root?-1:0,need))split(r.al,[&](const int*n){if(!any())p.dead=true;else{Prod::C q;q.e=-1;memcpy(q.need,n,sizeof q.need);p.forb.push_back(q);}});
   if(!root)for(size_t z=0;z<EA.size();z++){int e=EA[z].first,A=EA[z].second;if(matches(p,elems[e],0,need))split(A,[&](const int*n){if(!any())p.own.push_back(z);else{Prod::C q;q.e=z;memcpy(q.need,n,sizeof q.need);p.cond.push_back(q);}});}
   set<string>dr;for(auto w:sg){{string q;size_t z=0;for(int f=0;f<4;f++)if(p.fs[f]<=0||p.fs[f]==3){if(p.fs[f]!=3)q+=w.substr(z,2);else q+="00";z+=2;}else ;w=q;if(!noTable&&!dr.insert(w).second)continue;}Prod P=p;size_t z=0;for(int f=0;f<4;f++)if(p.fs[f]==3)z+=2;else if(p.fs[f]<=0){int A=w[z]-48,B=w[z+1]-48;z+=2;if(p.fs[f]<0)P.base=P.base*4+A*2+B;else P.cb[f]=P.cb[f]*4+(f<2?B*2+A:A*2+B);}(root?rootp:prods).push_back(P);}}}}}
// all pairs (element, allowance) that can be asked for: descend from tops and roots
void closeEA(){auto kids=[&](const Req&r,int A){for(int f=0;f<4;f++)if(r.child[f]>=0){if(A==INFA)ea(r.child[f],INFA);else for(int a=0;a<=A;a++)ea(r.child[f],a);}};for(auto*l:{&tops,&roots})for(auto&r:*l)kids(r,r.al);for(size_t z=0;z<EA.size();z++){auto x=EA[z];kids(elems[x.first],x.second);}}
typedef vector<uint64_t> BS; int NW;
struct H{size_t operator()(const BS&b)const{uint64_t h=1469598103934665603ULL;for(auto x:b){h^=x;h*=0x9E3779B97F4A7C15ULL;h^=h>>29;}return h;}};
inline bool has(const BS&b,int e){return b[e>>6]>>(e&63)&1;}
#include "modes4.h"
#ifdef HAVEFIX
#include "fix4.h"
#include "eval.h"
#endif
int main(int c,char**v){string m=v[1];for(int i=2;i<c;i++)if(!strcmp(v[i],"open"))openMode=true;readp(v[2]);noTable=getenv("NOTABLE");if(getenv("UNCLEAN"))CM=5;if(getenv("DMG")){stringstream q(getenv("DMG"));string x;while(getline(q,x,','))DMG.push_back(atoll(x.c_str()));GMAX=DMG.size();}if(getenv("RTAB"))RTAB=atoi(getenv("RTAB"));{ifstream in("table2.txt");string l;while(getline(in,l)){stringstream q(l);int k,g,n;string w;q>>k>>g>>n;auto&v=okSigns[k];while(q>>w)v.push_back(w);}}buildPats();closeEA();mkProds(true);size_t n0=EA.size();mkProds(false);if(EA.size()!=n0){fprintf(stderr,"element list not closed %zu %zu\n",n0,EA.size());exit(1);}NW=(EA.size()+63)/64;if(!NW)NW=1;
 fprintf(stderr,"patterns %zu elements %zu tops %zu roots %zu productions %zu root forms %zu\n",pats.size(),EA.size(),tops.size(),roots.size(),prods.size(),rootp.size());
 if(m=="count")modeCount(atoi(v[3]));
#ifdef HAVEFIX
 else if(m=="eval")modeEval();
 else modeOther(m,c,v);
#endif
}
