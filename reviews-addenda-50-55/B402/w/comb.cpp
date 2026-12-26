// real shapes: identities, stars G, W tree, damages
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; typedef double D;
mt19937_64 R; D nr(){static normal_distribution<D>n;return n(R);} D ur(){return uniform_real_distribution<D>(0,1)(R);}
D c0,al,be,de,wm,wu,wa1,wa2,wM,wXb,wh,wb2,wbs,wbi,wOM,eps_;
struct Sh{int V; D x[12][4],w[12][4];};
static D det4(const D*a,const D*b,const D*c,const D*d){
 D s0=a[0]*b[1]-a[1]*b[0],s1=a[0]*b[2]-a[2]*b[0],s2=a[0]*b[3]-a[3]*b[0],s3=a[1]*b[2]-a[2]*b[1],s4=a[1]*b[3]-a[3]*b[1],s5=a[2]*b[3]-a[3]*b[2];
 D c5=c[2]*d[3]-c[3]*d[2],c4=c[1]*d[3]-c[3]*d[1],c3=c[1]*d[2]-c[2]*d[1],c2=c[0]*d[3]-c[3]*d[0],c1=c[0]*d[2]-c[2]*d[0],cc=c[0]*d[1]-c[1]*d[0];
 return s0*c5-s1*c4+s2*c3+s3*c2-s4*c1+s5*cc;}
struct An{ // analysis
 int V; signed char g[4096],chi[4096]; U pos[4096]; // pos[T]= corners v with g(v,T)>0
 vector<U> F; int q,d,glob; U full;
 bool geom(const Sh&s){V=s.V;full=(1u<<V)-1;int id[5];
  for(U S=0;S<=full;S++) if(__builtin_popcount(S)==5){int k=0;for(int i=0;i<V;i++)if(S>>i&1)id[k++]=i;D e[4][4];for(int i=0;i<4;i++)for(int j=0;j<4;j++)e[i][j]=s.x[id[i+1]][j]-s.x[id[0]][j];D z=det4(e[0],e[1],e[2],e[3]);if(fabs(z)<1e-9)return false;g[S]=z>0?1:-1;}
  F.clear();for(U T=0;T<=full;T++)if(__builtin_popcount(T)==4){U B=0;for(int v=0;v<V;v++)if(!(T>>v&1)){int i=__builtin_popcount(T&((1u<<v)-1));if((g[T|1u<<v]>0)==(i%2==0))B|=1u<<v;}pos[T]=B;if(B==0||B==(full&~T))F.push_back(T);}
  return (int)F.size()==V*(V-3)/2;}
 bool vec(const Sh&s){int id[4];for(U T=0;T<=full;T++)if(__builtin_popcount(T)==4){int k=0;for(int i=0;i<V;i++)if(T>>i&1)id[k++]=i;D z=det4(s.w[id[0]],s.w[id[1]],s.w[id[2]],s.w[id[3]]);if(fabs(z)<1e-9)return false;chi[T]=z>0?1:-1;}
  glob=1;return true;}
 int lam(U S,int v)const{int i=__builtin_popcount(S&((1u<<v)-1));return glob*(i%2?-1:1)*g[S]*chi[S&~(1u<<v)];}
 int npos(U S)const{int a=0;for(U z=S;z;z&=z-1)a+=lam(S,__builtin_ctz(z))>0;return a;}
 int fs(U T)const{int v=__builtin_ctz(full&~T);return lam(T|1u<<v,v);}
 bool surf(U T)const{return pos[T]==0||pos[T]==(full&~T);}
 bool exact(U T,U B)const{return pos[T]==B||pos[T]==(full&~T&~B);}
};
// degree & A1 at random direction
void degA(const Sh&s,An&a,int&A0,int&A1){D y[4]={nr(),nr(),nr(),nr()};A0=A1=0;for(U T:a.F){int id[4],k=0;for(int i=0;i<a.V;i++)if(T>>i&1)id[k++]=i;const D*c[4]={s.w[id[0]],s.w[id[1]],s.w[id[2]],s.w[id[3]]};D dd=det4(c[0],c[1],c[2],c[3]);int neg=0;for(int i=0;i<4;i++){const D*z=c[i];c[i]=y;neg+=det4(c[0],c[1],c[2],c[3])/dd<0;c[i]=z;}if(neg==0)A0+=a.fs(T);if(neg==1)A1+=a.fs(T);}}
int DEF[5]={2,0,1,2,0};
struct Star{int p,q,k;D G,G2;int dam;};
long nW=0,badW=0; void hook(An&a,int p,int q,vector<U>&W,vector<int>&dam,vector<U>*fan);
// returns stars; check: verify structure
void stars(An&a,vector<Star>&out,bool check,bool randplace=false){out.clear();int V=a.V;
 for(int p=0;p<V;p++)for(int q=p+1;q<V;q++){U pq=1u<<p|1u<<q;int nb[12][2],c[12]={0};U ring=0;for(U T:a.F)if((T&pq)==pq){U r=T&~pq;int x=__builtin_ctz(r),y=__builtin_ctz(r&(r-1));nb[x][c[x]++]=y;nb[y][c[y]++]=x;ring|=r;}
  int k=__builtin_popcount(ring);if(k<4)continue;
  D w=0;D ch=0;vector<int> rv;for(int i=0;i<V;i++)if(ring>>i&1)rv.push_back(i);
  vector<U> W;vector<pair<U,int>> facts; // ring set, charge
  int nf[2]={0,0};U rest=a.full&~pq;vector<U> fan[2];
  for(int A=0;A<k;A++)for(int B=A+1;B<k;B++)for(int C=B+1;C<k;C++){U t=1u<<rv[A]|1u<<rv[B]|1u<<rv[C];
   for(int sd=0;sd<2;sd++){int P=sd?q:p,Q=sd?p:q; // hole pair (P, t+Q)
    U T=t|1u<<Q;
    if(a.surf(T)&&a.fs(T)<0)facts.push_back({t,6});
    if(a.exact(T,1u<<P)){fan[sd].push_back(t);nf[sd]++;U S=T|1u<<P;int lv=a.lam(S,P);int ps=a.npos(S);
      int inn=0;for(U z=t;z;z&=z-1){U f=S&~(z&-z);inn+=!a.surf(f);}
      bool hid=a.surf(S&~(1u<<Q));D W_=wOM;
      if(ps==5){W_=inn==1?(hid?wm:wu):inn==2?(hid?wa1:wa2):(hid?wbs:wbi);if(inn==0)abort();}
      else if(ps==1&&lv<0){bool cl=true;int px=-1;for(U z=T;z;z&=z-1){int v=__builtin_ctz(z);if(a.lam(S,v)>0)px=v;else if(a.surf(S&~(1u<<v)))cl=false;}
        if(cl){if(px==Q)W_=hid?wXb:wh;else W_=inn==2?wM:wb2; if(px==Q&&inn!=3)abort();if(px!=Q&&hid)abort();if(inn<2)abort();}}
      w+=W_;}
    for(U z=ring&~t;z;z&=z-1){int v=__builtin_ctz(z);if(a.exact(T,1u<<v)){U S=T|1u<<v;int ps=a.npos(S);if(!(ps==5||(ps==1&&a.lam(S,v)<0)))facts.push_back({t|1u<<v,1});}}
   }
   for(int DD=C+1;DD<k;DD++){U T=t|1u<<rv[DD];if(a.exact(T,pq)){W.push_back(T);for(int e:{p,q})if(a.npos(T|1u<<e)%2==0)facts.push_back({T,3});}
     for(U z=ring&~T;z;z&=z-1){int v=__builtin_ctz(z);if(a.exact(T,pq|1u<<v)&&a.npos(T|1u<<v)%2==0)facts.push_back({T|1u<<v,1});}}
  }
  if(nf[0]!=k-2||nf[1]!=k-2)abort();
  for(auto&f:facts)ch+=f.second;
  // tree
  int m=W.size();vector<vector<int>> adj(m);int ne=0;for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(__builtin_popcount(W[i]&W[j])==3){adj[i].push_back(j);adj[j].push_back(i);ne++;}
  if(check){nW++;bool ok=m==k-3&&ne==m-1;
   // ring order
   vector<int> o;int pr=-1,cu=rv[0];do{o.push_back(cu);int nx=nb[cu][0]==pr?nb[cu][1]:nb[cu][0];pr=cu;cu=nx;}while(cu!=rv[0]&&(int)o.size()<=k);ok&=(int)o.size()==k;vector<int> ps(12);for(int i=0;i<k;i++)ps[o[i]]=i;
   map<U,int> kind; auto infan=[&](U t,int sd){return count(fan[sd].begin(),fan[sd].end(),t)>0;};
   set<U> e0,e1;for(int sd=0;sd<2;sd++)for(U t:fan[sd])for(U z=t;z;z&=z-1){U e=t&~(z&-z);int x=__builtin_ctz(e),y=__builtin_ctz(e&(e-1));int df=abs(ps[x]-ps[y]);if(df!=1&&df!=k-1)(sd?e1:e0).insert(e);}
   for(U e:e0)if(e1.count(e))ok=false; if((int)e0.size()!=k-3||(int)e1.size()!=k-3)ok=false;
   map<U,vector<int>> tri;int gsg=0;
   for(U T:W){vector<int> v;for(int i:o)if(T>>i&1)v.push_back(i);U ac=1u<<v[0]|1u<<v[2],bd=1u<<v[1]|1u<<v[3];int f;if(e0.count(ac)&&e1.count(bd))f=0;else if(e1.count(ac)&&e0.count(bd))f=1;else{ok=false;continue;}
     for(int i=0;i<4;i++){U t=T&~(1u<<v[i]);tri[t].push_back((i%2)?f:1-f);} // removing b or d leaves ac
   }
   int bord=0;for(auto&x:tri){if(x.second.size()==1){bord++;if(!infan(x.first,x.second[0]))ok=false;}else if(x.second.size()==2){if(x.second[0]==x.second[1])ok=false;}else ok=false;}
   if(bord!=2*(k-2))ok=false;
   // connectivity
   vector<int>st={0};vector<char>se(m,0);if(m)se[0]=1;int cn=0;while(!st.empty()){int u=st.back();st.pop_back();cn++;for(int x:adj[u])if(!se[x])se[x]=1,st.push_back(x);}if(cn!=m)ok=false;
   if(!ok)badW++;}
  // placement
  vector<int> dam(m,0);bool pf=true;
  for(auto&f:facts){U C=f.first;vector<int> pl;
    if(__builtin_popcount(C)==3){for(int i=0;i<m;i++)if((W[i]&C)==C)pl.push_back(i);}
    if(pl.empty()){ vector<int> cand;for(int i=0;i<m;i++){bool all=true;for(int nb0:adj[i]){U cs=0;vector<int>st={nb0};vector<char>se(m,0);se[i]=se[nb0]=1;while(!st.empty()){int u=st.back();st.pop_back();cs|=W[u];for(int x:adj[u])if(!se[x])se[x]=1,st.push_back(x);}if((cs&C)==C)all=false;}if(all)cand.push_back(i);}
      if(cand.empty()){pf=false;continue;} pl.push_back(cand[randplace?R()%cand.size():0]);}
    if(pl.size()>2)pf=false;
    for(int i:pl)dam[i]+=f.second==6?3:f.second;}
  if(!pf)badW++;
  hook(a,p,q,W,dam,fan);
  int sd=0;for(int x:dam)sd+=min(3,x);if(sd>ch+1e-9)badW++;
  out.push_back({p,q,k,-c0+w+ch,-c0+w+sd,sd});
 }}
// Lemma 1 identities, returns false if wrong
bool ident(const Sh&s,An&a,D sumG){int V=a.V;int A0,A1;degA(s,a,A0,A1);int q=0;for(U T:a.F)q+=a.fs(T)<0;int def=0,ho=0;D pi_=0,pr=0;int sz=0,sj=0,j1=0;
 for(U T=0;T<=a.full;T++)if(__builtin_popcount(T)==4)for(int sd=0;sd<2;sd++){U B=sd?a.pos[T]:(a.full&~T&~a.pos[T]);int L=__builtin_popcount(B);if(!L)continue;for(U z=B;z;z&=z-1){int v=__builtin_ctz(z);U S=T|1u<<v;int np=a.npos(S);D pi=24./(L*(L+1.)*(L+2)*(L+3)*(L+4));if(np%2==0)pi_+=pi;if(L==1){ho++;int aa=np-(a.lam(S,v)>0);def+=DEF[aa];sz+=4-aa;int j=0;for(U y=T;y;y&=y-1)j+=!a.surf(S&~(y&-y));sj+=j-2;j1+=j==1;}}}
 int E3=0;for(int p=0;p<V;p++)for(int r=p+1;r<V;r++){int c=0;U pq=1u<<p|1u<<r;for(U T:a.F)c+=(T&pq)==pq;E3+=c==3;}
 bool ok=ho==V*(V-4)&&sz==V*(V-5)+4*q&&sj==-2*V&&j1==2*E3;
 ok&=fabs(7*V+2.5*q+3*(A1+q/2.)+def-(2*V*V-12*A0))<1e-6;
 D X=2*V*V-12*A0;ok&=fabs(X-(8.5*V-4.5+2.5*q+def+1.5*pi_))<1e-6;
 // 2D step
 for(int v=0;v<V&&V>6;v++){ // remove v : recompute via sub-shape
   Sh t=s;for(int i=v;i<V-1;i++){memcpy(t.x[i],s.x[i+1],32);memcpy(t.w[i],s.w[i+1],32);}t.V=V-1;An b;if(!b.geom(t)){ok=false;continue;}b.vec(t);b.glob=a.glob;int B0,B1;degA(t,b,B0,B1);int qb=0;for(U T:b.F)qb+=b.fs(T)<0;int ev=0;for(U T=0;T<=a.full;T++)if(__builtin_popcount(T)==4&&!(T>>v&1)&&a.exact(T,1u<<v))ev+=a.npos(T|1u<<v)%2==0;if(2*A1+q-2*B1-qb!=1+ev)ok=false;}
 // Lemma 3 : sum G <= 70X - eps V^2 - V(595+...)+315
 D rhs=70*X-eps_*V*V-V*(595+4*al+5*be+2*de-c0/2)+315; if(sumG>rhs+1e-6)ok=false;
 if(!ok){printf("IDENT BAD V%d ho%d sz%d q%d sj%d j1 %d E3 %d d%d A1 %d def%d X%g sumG %g rhs %g\n",V,ho,sz,q,sj,j1,E3,A0,A1,def,X,sumG,rhs);}
 return ok;}
void curve(Sh&s,int V){s.V=V;for(int i=0;i<V;i++){D t=2*M_PI*(i+0.6*ur())/V;s.x[i][0]=cos(t);s.x[i][1]=sin(t);s.x[i][2]=cos(2*t);s.x[i][3]=sin(2*t);}}
void dump(FILE*f,const Sh&s,const char*tag){fprintf(f,"%s %d",tag,s.V);for(int i=0;i<s.V;i++){for(int j=0;j<4;j++)fprintf(f," %.17g",s.x[i][j]);for(int j=0;j<4;j++)fprintf(f," %.17g",s.w[i][j]);}fprintf(f,"\n");}
void main_real(int c,char**v){ // seed seconds mode Vmin Vmax dumpfile
 R.seed(atoi(v[1]));D tl=atof(v[2]);int mode=atoi(v[3]);int v0=atoi(v[4]),v1=atoi(v[5]);FILE*df=c>6?fopen(v[6],"w"):0;
 {FILE*f=fopen("weights.json","r");char b[2000];b[fread(b,1,1999,f)]=0;string s=b;auto ge=[&](string k){size_t i=s.find("\""+k+"\":");i=s.find('"',i+k.size()+3)+1;D x,y;sscanf(s.c_str()+i,"%lf/%lf",&x,&y);return x/y;};
 c0=ge("c0");al=ge("al");be=ge("be");de=ge("de");wm=ge("m");wu=ge("u");wa1=ge("a1");wa2=ge("a2");wM=ge("M");wXb=ge("Xb");wh=ge("h");wb2=ge("b2");wbs=ge("bs");wbi=ge("bi");wOM=ge("OM");eps_=ge("eps");}
 auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-T0).count();};
 long shapes=0,st=0,bad=0,neg=0,ids=0;D mn=1e9;map<int,D> mk;map<int,long> ck;D bestX=1e9;
 set<vector<int>> degs;
 while(el()<tl){int V=v0+R()%(v1-v0+1);Sh s;An a;do curve(s,V);while(!a.geom(s));
  // walk geometry
  auto nmove=[&](Sh&s,D sc){Sh t=s;int i=R()%V;for(int j=0;j<4;j++)t.x[i][j]+=sc*nr();An b;if(b.geom(t)){s=t;return true;}return false;};
  for(int z=0;z<400;z++)nmove(s,pow(10,-2.5+2.3*ur()));
  int init=R()%3;for(int i=0;i<V;i++)for(int j=0;j<4;j++)s.w[i][j]=init==0?s.x[i][j]+.3*nr():nr();
  if(init==2){D ph=ur()*6.28;for(int i=0;i<V;i++){D t=2*M_PI*i*(1+(int)(R()%3))/V+ph;s.w[i][0]=cos(t);s.w[i][1]=sin(t);s.w[i][2]=cos(2*t)+.1*nr();s.w[i][3]=sin(2*t)+.1*nr();}}
  a.geom(s);if(!a.vec(s))continue;vector<Star> o;
  auto eval=[&](Sh&s,An&a,bool chk)->D{int A0,A1;a.glob=1;degA(s,a,A0,A1);if(A0<0){a.glob=-1;}
    stars(a,o,chk,true);D sum=0,m=1e9;for(auto&x:o){sum+=x.G;m=min(m,min(x.G,x.G2));st++;ck[x.k]++;if(!mk.count(x.k)||mk[x.k]>x.G2)mk[x.k]=x.G2;if(x.G2<-1e-9){neg++;if(neg<10)printf("NEG G V%d k%d G %g G2 %g\n",V,x.k,x.G,x.G2),dump(stdout,s,"NEG");}}
    if(chk){ids++;if(!ident(s,a,sum)){bad++;}}
    mn=min(mn,m);bestX=min(bestX,(2.*V*V-12*abs(A0)));
    if(mode==0)return m; if(mode>=4){D z=1e3;for(auto&x:o)if(x.k==mode)z=min(z,x.G2);return z;} if(mode==1){return 2.*V*V-12*abs(A0)+0*m;} D ss=0;for(auto&x:o)ss+=x.G;return ss/o.size();};
  D cur=eval(s,a,true);shapes++;int steps=mode==3?0:mode>=4?(cur>900?0:6000):1500;
  if(mode!=3)for(int z=0;z<steps&&el()<tl;z++){Sh t=s;D sc=pow(10,-2+2.2*ur());if(ur()<.7){int i=R()%V;for(int j=0;j<4;j++)t.w[i][j]=(ur()<.8?1:0)*t.w[i][j]+sc*nr();}else if(!nmove(t,sc*.3))continue;An b;if(!b.geom(t)||!b.vec(t))continue;D nw=eval(t,b,z%50==0);shapes++;D Tm=(mode==0||mode>=4?2.0:mode==1?6.:2.)*(1-z/(D)steps)+.01;if(nw<=cur||ur()<exp((cur-nw)/Tm)){s=t;a=b;cur=nw;}
     if(df&&z%300==299)dump(df,s,"S");}
  if(df)dump(df,s,"S");
 }
 printf("mode %d shapes %ld stars %ld idchecks %ld bad %ld | W checks %ld bad %ld | NEG %ld minG %.6f min(2V^2-12d) %g\n",mode,shapes,st,ids,bad,nW,badW,neg,mn,bestX);
 for(auto&x:mk)printf(" k%d: n %ld minG2 %.4f\n",x.first,ck[x.first],x.second);
}

#undef F
namespace H{
// (H) by exact branch and bound for small degree; own label model from signs of vectors
#include <bits/stdc++.h>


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
struct Pat{int id,rho,m,n;int nd[7][4];vector<Obj> o; int nb[7][4];int nbn[7][4]; // neighbour node by face
 int need[7][4]; // face requirement: 0 none 1 glued 2 border clean ; 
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
 int mp[12];fill(mp,mp+12,-1);int tm[7];fill(tm,tm+7,-1);vector<int> q={i};for(int k=0;k<4;k++)mp[p.nd[i][k]]=T[t].v[(k+2*rot)%4];tm[i]=t;int dm=T[t].dmg;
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

}

long hs=0,htype=0,hpat=0,hocc=0,hdirty=0,hexc=0; map<int,long> occ;
void hook(An&a,int p,int q,vector<U>&W,vector<int>&dam,vector<U>*fan){using namespace H;
 // ring order oriented by g(p q c c' c'')=+ : lam uses glob and sorted orientation; define sgn functions
 auto g=[&](vector<int> t){int s=psgn(t);U S=0;for(int x:t)S|=1u<<x;return s*a.g[S];};
 auto chi=[&](vector<int> t){int s=psgn(t);U S=0;for(int x:t)S|=1u<<x;return s*a.chi[S]*a.glob;};
 int m=W.size();T.assign(m,Tet());hs++;
 for(int i=0;i<m;i++){vector<int> c;for(int v=0;v<a.V;v++)if(W[i]>>v&1)c.push_back(v);
   // cyclic order: first corner, then sort by g(p q c0 x y)>0
   int c0_=c[0];vector<int> r={c[1],c[2],c[3]};sort(r.begin(),r.end(),[&](int x,int y){return x!=y&&g({p,q,c0_,x,y})>0;});vector<int> t={c0_,r[0],r[1],r[2]};
   int s=g({p,t[0],t[1],t[2],t[3]});if(s!=g({q,t[0],t[1],t[2],t[3]}))abort();if(s<0)rotate(t.begin(),t.begin()+1,t.end());
   for(int j=0;j<4;j++)T[i].v[j]=t[j];T[i].dmg=min(3,dam[i]);T[i].dirty=false;}
 for(int i=0;i<m;i++){Tet&X=T[i];int e=0,A=0,B=0;
   auto E=[&](int x,int y){return chi({p,q,X.v[x],X.v[y]})>0;};
   e=E(0,1)|E(1,2)<<1|E(2,3)<<2|E(3,0)<<3|E(0,2)<<4|E(1,3)<<5;
   for(int j=0;j<4;j++){U x=1u<<X.v[j]|1u<<X.v[(j+1)%4]|1u<<p|1u<<q;X.side[j]=a.surf(x)?0:1;}
   for(int f=0;f<4;f++){int x=X.v[(f+1)%4],y=X.v[(f+2)%4],z=X.v[(f+3)%4];int aa=chi({q,x,y,z})>0,bb=!(chi({p,x,y,z})>0);A|=aa<<f;B|=bb<<f;
     U tr=1u<<x|1u<<y|1u<<z;X.nb[f]=-1;for(int j=0;j<m;j++)if(j!=i&&(W[j]&tr)==tr)X.nb[f]=j;
     if(X.nb[f]>=0){X.f[f]={0,0,0,0};continue;}
     int sd=f%2;if(!count(fan[sd].begin(),fan[sd].end(),tr))abort(); // kind check
     int P=sd?q:p,Q=sd?p:q;U S=tr|1u<<p|1u<<q;int ps=a.npos(S);bool cl=false;int pat=0;
     // compare label signs with lambda
     int l[5]={bb?1:-1,aa?1:-1,E((f+2)%4,(f+3)%4)?1:-1,E((f+3)%4,(f+1)%4)?1:-1,E((f+1)%4,(f+2)%4)?1:-1};
     int gg=g({p,q,x,y,z});if(gg<0)abort();
     if(l[0]!=a.lam(S,q)||l[1]!=a.lam(S,p)||l[2]!=a.lam(S,x)||l[3]!=a.lam(S,y)||l[4]!=a.lam(S,z)){printf("LABEL MISMATCH\n");exit(1);}
     if(ps==5)cl=true;else if(ps==1&&a.lam(S,P)<0){cl=true;for(U zz=S&~(1u<<P);zz;zz&=zz-1){int v=__builtin_ctz(zz);if(a.lam(S,v)>0)pat=v==Q?1:v==x?2:v==y?3:4;else if(a.surf(S&~(1u<<v)))cl=false;}}
     X.f[f]={(signed char)(cl?1:2),(signed char)pat,(signed char)a.surf(S&~(1u<<Q)),0};if(!cl)X.dirty=true;}
   if(!X.dirty){if(!tab[e|A<<6|B<<10]){hexc++;if(X.dmg<3)htype++,printf("TYPE VIOLATION\n");}}else hdirty++;}
 for(auto&P_:P)if(P_.m<=m){for(int i=0;i<m;i++)if(!T[i].dirty)for(int r=0;r<2;r++){ // node 0 anchored
    long b=matches;Pat&pp=P_;bool ok=true;for(int f=0;f<4;f++){int FF=(f+2*r)%4;if(pp.need[0][f]==1&&T[i].f[FF].st!=0)ok=false;if(pp.need[0][f]==2&&T[i].f[FF].st!=1)ok=false;}if(!ok)continue;
    bool v=embed(pp,0,i,r);if(matches>b){hocc++;occ[pp.id]++;}if(v){hpat++;printf("PATTERN UNDERPAID %d\n",pp.id);}}}
}
int main(int c,char**v){H::mktab(false);H::rd("patterns.pat");int r=0;main_real(c,v);printf("hook: stars %ld, clean tets of excluded type %ld of which damage<3: %ld; dirty tets %ld; pattern occurrences %ld (of %zu patterns), underpaid %ld\n",hs,hexc,htype,hdirty,hocc,occ.size(),hpat);for(auto&x:occ)printf("%d:%ld ",x.first,x.second);puts("");return r;}
