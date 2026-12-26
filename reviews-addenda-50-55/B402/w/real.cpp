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
long nW=0,badW=0;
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
int main(int c,char**v){ // seed seconds mode Vmin Vmax dumpfile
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
    if(mode==0)return m; if(mode==1){return 2.*V*V-12*abs(A0)+0*m;} D ss=0;for(auto&x:o)ss+=x.G;return ss/o.size();};
  D cur=eval(s,a,true);shapes++;int steps=mode==3?0:1500;
  if(mode!=3)for(int z=0;z<steps&&el()<tl;z++){Sh t=s;D sc=pow(10,-2+2.2*ur());if(ur()<.7){int i=R()%V;for(int j=0;j<4;j++)t.w[i][j]=(ur()<.8?1:0)*t.w[i][j]+sc*nr();}else if(!nmove(t,sc*.3))continue;An b;if(!b.geom(t)||!b.vec(t))continue;D nw=eval(t,b,z%50==0);shapes++;D Tm=(mode==0?1.0:mode==1?6.:2.)*(1-z/(D)steps)+.01;if(nw<=cur||ur()<exp((cur-nw)/Tm)){s=t;a=b;cur=nw;}
     if(df&&z%300==299)dump(df,s,"S");}
  if(df)dump(df,s,"S");
 }
 printf("mode %d shapes %ld stars %ld idchecks %ld bad %ld | W checks %ld bad %ld | NEG %ld minG %.6f min(2V^2-12d) %g\n",mode,shapes,st,ids,bad,nW,badW,neg,mn,bestX);
 for(auto&x:mk)printf(" k%d: n %ld minG2 %.4f\n",x.first,ck[x.first],x.second);
}
