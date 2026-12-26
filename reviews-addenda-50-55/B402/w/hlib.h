// (H) by exact branch and bound for small degree; own label model from signs of vectors
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef unsigned U;
D c0,wm,wu,wa1,wa2,wM,wXb,wh,wb2,wbs,wbi,wOM;
static bool tab[1<<14]; // bits: e01 e12 e23 e30 e02 e13 (tuple positions, e(vi,vj)); A0..A3 (face omitting i), B0..B3 ; 1=allowed
int psgn(vector<int> t){int s=1;for(size_t i=0;i<t.size();i++)for(size_t j=i+1;j<t.size();j++)if(t[i]>t[j])s=-s;return s;}
void mktab(bool noV){ // corners p=0,q=1,v0..v3=2..5
 long cnt=0;for(int m=0;m<(1<<14);m++){auto b=[&](int i){return m>>i&1?1:-1;};bool ok=false;
  for(int c=-1;c<=1&&!ok;c+=2){map<vector<int>,int> X;
   X[{0,1,2,3}]=b(0);X[{0,1,3,4}]=b(1);X[{0,1,4,5}]=b(2);X[{0,1,2,5}]=-b(3);X[{0,1,2,4}]=b(4);X[{0,1,3,5}]=b(5);X[{2,3,4,5}]=c;
   for(int f=0;f<4;f++){vector<int>t={2+(f+1)%4,2+(f+2)%4,2+(f+3)%4};int s=psgn(t);sort(t.begin(),t.end());X[{1,t[0],t[1],t[2]}]=s*b(6+f);X[{0,t[0],t[1],t[2]}]=-s*b(10+f);}
   auto x=[&](vector<int>t){int s=psgn(t);sort(t.begin(),t.end());return s*X.at(t);};
   bool g=true;
   for(int e=0;e<2;e++){int n=0;vector<int> S={e,2,3,4,5};for(int i=0;i<5;i++){vector<int>t;for(int j=0;j<5;j++)if(j!=i)t.push_back(S[j]);n+=x(t)*(i%2?-1:1)>0;}if(n%2==0)g=false;}
   if(g&&!noV)for(int i=0;i<6&&g;i++)for(int j=i+1;j<6;j++){vector<int>r;for(int k=0;k<6;k++)if(k!=i&&k!=j)r.push_back(k);int a=x({i,j,r[0],r[1]})*x({i,j,r[2],r[3]}),bb=-x({i,j,r[0],r[2]})*x({i,j,r[1],r[3]}),cc=x({i,j,r[0],r[3]})*x({i,j,r[1],r[2]});if(a==bb&&bb==cc)g=false;}
   ok=g;}
  tab[m]=ok;cnt+=ok;}
 fprintf(stderr,"tetra sign vectors allowed %ld of 16384\n",cnt);}
// face info
struct Face{signed char st; // 0 glued 1 clean 2 unclean
 signed char pat; // 0:(5) 1: X  2,3,4: (1) at triangle corner x,y,z
 signed char hid; signed char inn;};
struct Tet{int v[4];signed char side[4]; //0 R,1 via face j+2,2 via face j+3
 Face f[4];int nb[4];int dmg;bool dirty;};
struct Pr{ // production
 float cost; unsigned short e; // 6 bits e
 unsigned char A,B; signed char side[4]; Face f[4]; signed char dmg,f0,open; bool dirty;};
// ---- patterns
struct Obj{int t;int s;int c[3];int kind;}; // t 0 T,1 H,2 M,3 S ; s 0=p 1=q ; kind: 0 *,1 '5',2 X, 3 1:c (c index)
struct Pat{int id,rho,m,n;int nd[12][4];vector<Obj> o; int nb[12][4];int nbn[12][4]; // neighbour node by face
 int need[12][4]; // face requirement: 0 none 1 glued 2 border clean ; 
 };
vector<Pat> P;
void rd(const char*fn){ifstream f(fn);string l;vector<Pat> B;while(getline(f,l)){istringstream s(l);string w;if(!(s>>w))continue;if(w=="pattern"){B.push_back({});s>>B.back().id;}else if(w=="nodes"){auto&p=B.back();s>>p.n;p.m=0;string x;while(s>>x){sscanf(x.c_str(),"%d,%d,%d,%d",p.nd[p.m],p.nd[p.m]+1,p.nd[p.m]+2,p.nd[p.m]+3);p.m++;}}else if(w=="rho")s>>B.back().rho;else if(w=="mode");else{Obj o;o.t=w=="T"?0:w=="H"?1:w=="M"?2:3;o.kind=0;o.s=0;if(o.t<3){string z;s>>z;o.s=z=="q";s>>o.c[0]>>o.c[1]>>o.c[2];if(o.t==0){s>>z;if(z=="*")o.kind=0;else if(z=="5")o.kind=1;else if(z=="X")o.kind=2;else{int c=atoi(z.substr(2).c_str());o.kind=3;for(int i=0;i<3;i++)if(o.c[i]==c)swap(o.c[i],o.c[0]);if(o.c[0]!=c)abort();}}}else{s>>o.c[0]>>o.c[1];o.c[2]=-1;}B.back().o.push_back(o);}}
 for(auto&b:B)for(int sw=0;sw<2;sw++)for(int rv=0;rv<2;rv++){Pat p=b;
  for(int i=0;i<p.m;i++){int*v=p.nd[i];if(rv)swap(v[1],v[3]);if(sw){int a=v[0];v[0]=v[1];v[1]=v[2];v[2]=v[3];v[3]=a;}}
  if(sw)for(auto&o:p.o)o.s^=1;
  for(int i=0;i<p.m;i++)for(int f=0;f<4;f++){p.nb[i][f]=-1;p.need[i][f]=0;for(int j=0;j<p.m;j++)if(j!=i){int c=0;for(int k=0;k<4;k++)if(k!=f)for(int l=0;l<4;l++)c+=p.nd[j][l]==p.nd[i][k];if(c==3){p.nb[i][f]=j;p.need[i][f]=1;}}
   for(auto&o:p.o)if(o.t<3){int c=0;for(int k=0;k<4;k++)if(k!=f)for(int l=0;l<3;l++)c+=o.c[l]==p.nd[i][k];if(c==3){if(p.need[i][f]==1)abort();if((f%2)!=o.s){fprintf(stderr,"fan kind mismatch pattern %d\n",p.id);abort();}p.need[i][f]=2;}}}
  P.push_back(p);}
 fprintf(stderr,"%zu patterns, %zu variants\n",B.size(),P.size());}
vector<Tet> T;long matches=0;
static bool cyc2(const int*a,const int*b){return (a[0]==b[0]&&a[1]==b[1]&&a[2]==b[2]&&a[3]==b[3])||(a[0]==b[2]&&a[1]==b[3]&&a[2]==b[0]&&a[3]==b[1]);}
bool embed(const Pat&p,int i,int t,int rot){ // node i -> tet t ; returns true if a violating occurrence
 int mp[24];fill(mp,mp+24,-1);int tm[12];fill(tm,tm+12,-1);vector<int> q={i};for(int k=0;k<4;k++)mp[p.nd[i][k]]=T[t].v[(k+2*rot)%4];tm[i]=t;int dm=T[t].dmg;
 for(size_t h=0;h<q.size();h++){int a=q[h];const Tet&X=T[tm[a]];int r=mp[p.nd[a][0]]==X.v[0]?0:2;
  for(int f=0;f<4;f++)if(p.nb[a][f]>=0){int j=p.nb[a][f];int F=(f+r)%4;if(X.f[F].st!=0)return false;int y=X.nb[F];if(y<0)return false;if(tm[j]>=0){if(tm[j]!=y)return false;continue;}if(T[y].dirty)return false;
    int nw=-1,nwc=-1;for(int k=0;k<4;k++){bool in=false;for(int l=0;l<4;l++)if(X.v[l]==T[y].v[k]&&l!=F)in=true;if(!in)nw=T[y].v[k];}
    for(int k=0;k<4;k++){int c=p.nd[j][k];bool in=false;for(int l=0;l<4;l++)if(p.nd[a][l]==c&&l!=f)in=true;if(!in)nwc=c;}
    if(mp[nwc]>=0&&mp[nwc]!=nw)return false;mp[nwc]=nw;int im[4];for(int k=0;k<4;k++)im[k]=mp[p.nd[j][k]];if(!cyc2(im,T[y].v))return false;tm[j]=y;dm+=T[y].dmg;q.push_back(j);}}
 for(int a=0;a<p.m;a++){const Tet&X=T[tm[a]];int r=mp[p.nd[a][0]]==X.v[0]?0:2;for(int f=0;f<4;f++){int F=(f+r)%4;if(p.need[a][f]==2&&X.f[F].st!=1)return false;}}
 auto ring=[&](int x,int y){for(int a=0;a<p.m;a++){const Tet&X=T[tm[a]];for(int j=0;j<4;j++){int u=X.v[j],w=X.v[(j+1)%4];if((u==x&&w==y)||(u==y&&w==x))return X.side[j]==0;}}return false;};
 for(auto&o:p.o){if(o.t==3){if(!ring(mp[o.c[0]],mp[o.c[1]]))return false;continue;}
  bool found=false;for(int a=0;a<p.m&&!found;a++){const Tet&X=T[tm[a]];for(int F=0;F<4;F++){if(F%2!=o.s)continue;int c=0;for(int k=0;k<4;k++)if(k!=F)for(int l=0;l<3;l++)c+=mp[o.c[l]]==X.v[k];if(c!=3)continue;found=true;const Face&g=X.f[F];if(g.st!=1)return false;
    if(o.t>=1&&!g.hid)return false;
    if(o.kind==1&&g.pat!=0)return false;if(o.kind==2&&g.pat!=1)return false;if(o.kind==3){if(g.pat<2)return false;if(X.v[(F+1+g.pat-2)%4]!=mp[o.c[0]])return false;}
    break;}}
  if(!found)return false;
  if(o.t==2){if(!ring(mp[o.c[0]],mp[o.c[1]])||!ring(mp[o.c[0]],mp[o.c[2]]))return false;}}
 matches++;
 return dm<p.rho;}
bool viol(int t){if(T[t].dirty)return false;for(auto&p:P){if(p.m>(int)T.size())continue;if(T[t].dmg>=p.rho)continue;for(int i=0;i<p.m;i++)for(int r=0;r<2;r++){bool ok=true;for(int f=0;f<4;f++){int F=(f+2*r)%4;if(p.need[i][f]==1&&T[t].f[F].st!=0){ok=false;break;}if(p.need[i][f]==2&&T[t].f[F].st!=1){ok=false;break;}}if(ok&&embed(p,i,t,r))return true;}}return false;}
// ---- states : K, s1,s2 (0 R 1 D 2 O), e1 e2 e3 A B
int code(int K,int s1,int s2,int e1,int e2,int e3,int A,int B){return ((((((K*3+s1)*3+s2)*2+e1)*2+e2)*2+e3)*2+A)*2+B;}
const int NS=576;const D INF=1e18;D F[40][NS];int maxm=0;
int eidx(int i,int j,int&s){s=1;static int M[4][4]={{-1,0,4,-4},{-1,-1,1,5},{-1,-1,-1,2},{3,-1,-1,-1}};
 if(i==3&&j==0)return 3;if(i==0&&j==3){s=-1;return 3;}if(i<j)return M[i][j];s=-1;return M[j][i];}
D wt(int pat,int inn,int hid){if(pat==0)return inn==1?(hid?wm:wu):inn==2?(hid?wa1:wa2):(hid?wbs:wbi);if(pat==1)return hid?wXb:wh;return inn==2?wM:wb2;}
// all choices of a tetra given partially fixed data. fixed masks: em,ev (6), Am,Av,Bm,Bv (4), side fixed or -1; entry face f0 (-1 none)
void gen(int em,int ev,int Am,int Av,int Bm,int Bv,const int*sd,int f0,int open,vector<Pr>&out){
 for(int e=0;e<64;e++)if((e&em)==ev)for(int A=0;A<16;A++)if((A&Am)==Av)for(int B=0;B<16;B++)if((B&Bm)==Bv){bool ty=tab[e|A<<6|B<<10];
  auto E=[&](int i,int j){int s;int k=eidx(i,j,s);return ((e>>k&1)?1:-1)*s;};
  int ss[4];for(ss[0]=0;ss[0]<3;ss[0]++)for(ss[1]=0;ss[1]<3;ss[1]++)for(ss[2]=0;ss[2]<3;ss[2]++)for(ss[3]=0;ss[3]<3;ss[3]++){bool ok=true;for(int j=0;j<4;j++)if(sd[j]>=0&&sd[j]!=ss[j])ok=false;if(!ok)continue;
   Pr p;p.e=e;p.A=A;p.B=B;p.f0=f0;p.open=open;for(int j=0;j<4;j++)p.side[j]=ss[j];
   // faces
   int nopt[4];Face op[4][3];D oc[4][3];
   for(int f=0;f<4;f++){int x=(f+1)%4,y=(f+2)%4,z=(f+3)%4; // sides xy=j=f+1, yz=j=f+2
    auto vf=[&](int j){return ss[j]==0?-1:ss[j]==1?(j+2)%4:(j+3)%4;};
    bool gl=vf(x)==f||vf(y)==f;nopt[f]=0;
    if(f==f0||gl){op[f][0]={0,0,0,0};oc[f][0]=0;nopt[f]=1;continue;}
    int inn=1+(ss[x]!=0)+(ss[y]!=0);op[f][nopt[f]]={2,0,0,(signed char)inn};oc[f][nopt[f]++]=wOM;
    int l[5]={(B>>f&1)?1:-1,(A>>f&1)?1:-1,E(y,z),E(z,x),E(x,y)}; // hidden/other as fan at p: lam_q=B hidden, lam_p=A ; corners x,y,z
    int hidden=(f%2==0)?l[0]:l[1],own=(f%2==0)?l[1]:l[0]; int n=hidden>0;n+=own>0;for(int i=2;i<5;i++)n+=l[i]>0;
    if(n==5){for(int h=0;h<2;h++){op[f][nopt[f]]={1,0,(signed char)h,(signed char)inn};oc[f][nopt[f]++]=wt(0,inn,h);}}
    else if(n==1&&own<0){int pos=hidden>0?1:l[2]>0?2:l[3]>0?3:4;
      // negative sides must be inner
      bool rs[3]={ss[y]==0,false,ss[x]==0}; // side opposite x is yz ; opposite y is zx(diag) ; opposite z is xy
      bool cl=true;for(int i=0;i<3;i++)if(l[2+i]<0&&rs[i])cl=false;
      if(cl){if(pos==1){for(int h=0;h<2;h++){op[f][nopt[f]]={1,1,(signed char)h,(signed char)inn};oc[f][nopt[f]++]=wt(1,3,h);}}else{op[f][nopt[f]]={1,(signed char)pos,0,(signed char)inn};oc[f][nopt[f]++]=wt(pos,inn,0);}}}
   }
   for(int a=0;a<nopt[0];a++)for(int b=0;b<nopt[1];b++)for(int c=0;c<nopt[2];c++)for(int d=0;d<nopt[3];d++){p.f[0]=op[0][a];p.f[1]=op[1][b];p.f[2]=op[2][c];p.f[3]=op[3][d];D w=oc[0][a]+oc[1][b]+oc[2][c]+oc[3][d];p.dirty=false;for(int f=0;f<4;f++)if(p.f[f].st==2)p.dirty=true;
    if(p.dirty){p.dmg=0;p.cost=w;out.push_back(p);}
    else for(int q=ty?0:3;q<4;q++){p.dmg=q;p.cost=w+q;out.push_back(p);}}
  }}}
int stOf(const Pr&p,int f){int x=(f+1)%4,y=(f+2)%4,z=(f+3)%4;auto E=[&](int i,int j){int s;int k=eidx(i,j,s);return ((p.e>>k&1)?1:-1)*s>0;};
 auto S=[&](int j){if(p.side[j]==0)return 0;int v=p.side[j]==1?(j+2)%4:(j+3)%4;return v==f?1:2;};
 return code(f%2,S(x),S(y),E(x,y),E(y,z),E(z,x),p.A>>f&1,p.B>>f&1);}
struct En{float b;int pr;signed char sz[4];};
vector<Pr> prod[NS];vector<En> lst[40][NS];float cut[40][NS];
void mkprod(int st){int s=st;int B=s%2;s/=2;int A=s%2;s/=2;int e3=s%2;s/=2;int e2=s%2;s/=2;int e1=s%2;s/=2;int s2=s%3;s/=3;int s1=s%3;s/=3;int K=s;if(s1!=1&&s2!=1)return;
 for(int o=0;o<2;o++){if((o?s2:s1)!=1)continue; // new tuple positions of x,y,z ; w
  int px,py,pz,f0;if(o==0){if(K==0){px=0;py=2;pz=3;f0=1;}else{px=3;py=1;pz=2;f0=0;}}else{if(K==0){px=3;py=0;pz=2;f0=1;}else{px=2;py=3;pz=1;f0=0;}}
  int em=0,ev=0;auto se=[&](int i,int j,int val){int s;int k=eidx(i,j,s);em|=1<<k;int v=s>0?val:!val;if(v)ev|=1<<k;};se(px,py,e1);se(py,pz,e2);se(pz,px,e3);
  int sd[4]={-1,-1,-1,-1};auto sj=[&](int i,int j){if((i+1)%4==j)return i;if((j+1)%4==i)return j;abort();};auto via=[&](int j,int f){return (j+2)%4==f?1:(j+3)%4==f?2:(abort(),0);};
  sd[sj(pz,px)]=via(sj(pz,px),f0);int j=o==0?sj(py,pz):sj(px,py);int os=o==0?s2:s1;int of=(j+2)%4==f0?(j+3)%4:(j+2)%4;sd[j]=os==0?0:os==2?via(j,f0):via(j,of);
  gen(em,ev,1<<f0,A<<f0,1<<f0,B<<f0,sd,f0,o,prod[st]);}
 }
D DELTA=5;
void mklist(int m,int st){auto&L=lst[m][st];L.clear();for(size_t i=0;i<prod[st].size();i++){auto&p=prod[st][i];int g[3],n=0;for(int f=0;f<4;f++)if(f!=p.f0&&p.f[f].st==0)g[n++]=f;int r=m-1;if(n==0?r!=0:r<n)continue;int ss[3]={0};for(int k=0;k<n;k++)ss[k]=stOf(p,g[k]);
  En e;e.pr=i;auto add=[&](int a,int b,int c){D w=p.cost;int z[3]={a,b,c};for(int f=0;f<4;f++)e.sz[f]=0;for(int k=0;k<n;k++){w+=F[z[k]][ss[k]];e.sz[g[k]]=z[k];}if(w<1e9){e.b=w;L.push_back(e);}};
  if(n==0)add(0,0,0);if(n==1)add(r,0,0);if(n==2)for(int a=1;a<r;a++)add(a,r-a,0);if(n==3)for(int a=1;a<r-1;a++)for(int b=1;a+b<r;b++)add(a,b,r-a-b);}
 sort(L.begin(),L.end(),[](const En&a,const En&b){return a.b<b.b;});cut[m][st]=1e18;if(!L.empty()){size_t k=0;while(k<L.size()&&L[k].b<L[0].b+DELTA)k++;if(k<L.size()){cut[m][st]=L[k].b;L.resize(k);}L.shrink_to_fit();}}
struct Op{int t,f,st,m;};D inc;long nodes=0,cuthit=0;vector<Tet> bestT;int ncor;
int cntNeg=0;
void dfs(vector<Op>&op,D cur,D bnd){ // cur cost of placed, bnd = sum F of open
 nodes++;if(op.empty()){if(cur<inc){inc=cur;bestT=T;}return;}
 Op o=op.back();op.pop_back();D rest=bnd-F[o.m][o.st];auto&L=lst[o.m][o.st];
 size_t i=0;for(;i<L.size();i++){auto&en=L[i];if(cur+rest+en.b>=inc-1e-7)break;const Pr&p=prod[o.st][en.pr];
  Tet X;const Tet&Y=T[o.t];int x=Y.v[(o.f+1)%4],y=Y.v[(o.f+2)%4],z=Y.v[(o.f+3)%4],K=o.f%2,w=ncor++;
  if(p.open==0){if(K==0){X.v[0]=x;X.v[1]=w;X.v[2]=y;X.v[3]=z;}else{X.v[0]=w;X.v[1]=y;X.v[2]=z;X.v[3]=x;}}else{if(K==0){X.v[0]=y;X.v[1]=w;X.v[2]=z;X.v[3]=x;}else{X.v[0]=w;X.v[1]=z;X.v[2]=x;X.v[3]=y;}}
  for(int f=0;f<4;f++){X.f[f]=p.f[f];X.nb[f]=-1;X.side[f]=p.side[f];}X.dmg=p.dmg;X.dirty=p.dirty;X.nb[(int)p.f0]=o.t;int id=T.size();T.push_back(X);T[o.t].nb[o.f]=id;
  if(!viol(id)){size_t k0=op.size();D b=rest;for(int f=0;f<4;f++)if(en.sz[f]){int s=stOf(p,f);op.push_back({id,f,s,en.sz[f]});b+=F[en.sz[f]][s];}
   dfs(op,cur+p.cost,b);op.resize(k0);}
  T.pop_back();T[o.t].nb[o.f]=-1;ncor--;}
 if(i==L.size()&&cur+rest+cut[o.m][o.st]<inc-1e-7)cuthit++;
 op.push_back(o);}
void show(){for(auto&t:bestT){fprintf(stderr," [%d,%d,%d,%d side %d%d%d%d dmg%d",t.v[0],t.v[1],t.v[2],t.v[3],t.side[0],t.side[1],t.side[2],t.side[3],t.dmg);for(int f=0;f<4;f++)fprintf(stderr," %d:%d/%d%s",f,t.f[f].st,t.f[f].pat,t.f[f].hid?"s":"");fprintf(stderr,"]");}fprintf(stderr,"\n");}
int main_h(int c,char**v){int KM=atoi(v[1]);int npat=c>2?atoi(v[2]):0;if(c>3)DELTA=atof(v[3]);
 {ifstream f("weights.json");string s((istreambuf_iterator<char>(f)),{});auto ge=[&](string k){size_t i=s.find("\""+k+"\":");i=s.find('"',i+k.size()+3)+1;D x,y;sscanf(s.c_str()+i,"%lf/%lf",&x,&y);return x/y;};
 c0=ge("c0");wm=ge("m");wu=ge("u");wa1=ge("a1");wa2=ge("a2");wM=ge("M");wXb=ge("Xb");wh=ge("h");wb2=ge("b2");wbs=ge("bs");wbi=ge("bi");wOM=ge("OM");}
 mktab(false);rd("patterns.pat");if(npat==1)P.clear(); if(npat>1){vector<Pat>Q;for(auto&p:P)if(p.id!=npat-2)Q.push_back(p);P=Q;}
 for(int m=0;m<40;m++)for(int s=0;s<NS;s++)F[m][s]=INF;
 for(int s=0;s<NS;s++){mkprod(s);stable_sort(prod[s].begin(),prod[s].end(),[](const Pr&a,const Pr&b){return a.cost<b.cost;});}
 {size_t z=0;for(int s=0;s<NS;s++)z+=prod[s].size();fprintf(stderr,"productions %zu\n",z);}
 int sdn[4]={-1,-1,-1,-1};vector<Pr> root;gen(0,0,0,0,0,0,sdn,-1,0,root);fprintf(stderr,"roots %zu\n",root.size());
 for(int k=4;k<=KM;k++){int m=k-3;auto t0=chrono::steady_clock::now();
  // closed star, leaf root : exactly one glued face (or none for k=4)
  struct RR{D b;int i;};vector<RR> L;for(size_t i=0;i<root.size();i++){auto&p=root[i];int g=0,gf=-1;for(int f=0;f<4;f++)if(p.f[f].st==0)g++,gf=f;if(k==4?g!=0:g!=1)continue;if(gf>=0&&gf>1)continue; /* rotation by two */ D b=p.cost+(g?F[m-1][stOf(p,gf)]:0);if(b<1e9)L.push_back({b,(int)i});}
  sort(L.begin(),L.end(),[](const RR&a,const RR&b){return a.b<b.b;});inc=1e9;nodes=cuthit=0;
  for(auto&r:L){if(r.b>=inc-1e-7)break;auto&p=root[r.i];T.clear();Tet X;for(int f=0;f<4;f++){X.v[f]=f;X.f[f]=p.f[f];X.nb[f]=-1;X.side[f]=p.side[f];}X.dmg=p.dmg;X.dirty=p.dirty;ncor=4;T.push_back(X);if(viol(0))continue;vector<Op> op;D b=0;for(int f=0;f<4;f++)if(p.f[f].st==0){int s=stOf(p,f);op.push_back({0,f,s,m-1});b+=F[m-1][s];}dfs(op,p.cost,b);}
  printf("k=%d  min over stars of -c0+weights+damages = %.6f   (nodes %ld, cut hits %ld, %.1fs)\n",k,inc-c0,nodes,cuthit,chrono::duration<D>(chrono::steady_clock::now()-t0).count());fflush(stdout);show();
  if(k==KM)break;
  // F[m]
  nodes=cuthit=0;t0=chrono::steady_clock::now();D mn=1e9;for(int s=0;s<NS;s++)if(!prod[s].empty()){mklist(m,s);if(lst[m][s].empty())continue;
   // dummy parent
   T.clear();Tet Y;int K=s/288;int f=K;for(int i=0;i<4;i++){Y.v[i]=i;Y.f[i]={0,0,0,0};Y.nb[i]=-1;Y.side[i]=0;}Y.dirty=true;Y.dmg=0;T.push_back(Y);ncor=4;inc=1e9;vector<Op> op={{0,f,s,m}};F[m][s]=lst[m][s][0].b;D lb=F[m][s];dfs(op,0,lb);F[m][s]=inc-1e-7;mn=min(mn,inc);}
  size_t z=0;for(int s=0;s<NS;s++)z+=lst[m][s].size();
  printf("   open parts with %d tetrahedra: least weight %.5f (nodes %ld cut %ld list %zu matches %ld, %.1fs)\n",m,mn,nodes,cuthit,z,matches,chrono::duration<D>(chrono::steady_clock::now()-t0).count());fflush(stdout);}
}
