// Theorem A: exact identity checks + search for large degree (hill climbing over vectors AND flips of the sphere)
#include <bits/stdc++.h>
using namespace std; typedef __int128 LL; typedef unsigned U;
int n; mt19937_64 R;
int rnd(int k){return R()%k;}
struct Sph{ vector<U> f; vector<int> o; int V=0;};      // f bitmask, o orientation sign of sorted list
int posin(U t,int v){return __builtin_popcount(t&((1u<<v)-1));}
bool orient(Sph&S){ int F=S.f.size(); unordered_map<U,pair<int,int>> r; r.reserve(F*n);
  for(int i=0;i<F;i++)for(U b=S.f[i];b;b&=b-1){U x=S.f[i]&~(b&-b);auto it=r.find(x);if(it==r.end())r[x]={i,-1};else{if(it->second.second>=0)return false;it->second.second=i;}}
  for(auto&k:r)if(k.second.second<0)return false;
  S.o.assign(F,0);S.o[0]=1;vector<int>q{0};
  for(size_t h=0;h<q.size();h++){int i=q[h];for(U b=S.f[i];b;b&=b-1){int v=__builtin_ctz(b);U x=S.f[i]&~(1u<<v);auto p=r[x];int j=p.first==i?p.second:p.first;int w=__builtin_ctz(S.f[j]&~x);
    int want=-S.o[i]*((posin(S.f[i],v)+posin(S.f[j],w))%2?-1:1);
    if(!S.o[j]){S.o[j]=want;q.push_back(j);}else if(S.o[j]!=want)return false;}}
  return (int)q.size()==F;}
vector<vector<U>> faces(const Sph&S){vector<vector<U>> r(n+1);for(int k=0;k<=n;k++){unordered_set<U>s;for(U t:S.f){for(U a=t;;a=(a-1)&t){if(__builtin_popcount(a)==k)s.insert(a);if(!a)break;}}r[k].assign(s.begin(),s.end());}return r;}
int countG(const Sph&S){unordered_set<U>s;s.reserve(S.f.size()*n*n);for(U t:S.f)for(U b=t;b;b&=b-1)for(U c=b&(b-1);c;c&=c-1)s.insert(t&~(b&-b)&~(c&-c));return s.size();}
typedef vector<array<int,8>> Vec;
// exact: returns false if not general; sg=sign det, pos=mask of vertices with positive coordinate
bool solveX(U t,const Vec&C,const int*u,int&sg,U&pos){LL a[8][9];int vs[8],c=0;for(U b=t;b;b&=b-1)vs[c++]=__builtin_ctz(b);
 for(int i=0;i<n;i++){for(int j=0;j<n;j++)a[i][j]=C[vs[j]][i];a[i][n]=u[i];}
 LL prev=1;int s=1;for(int k=0;k<n;k++){int p=k;while(p<n&&a[p][k]==0)p++;if(p==n)return false;if(p!=k){for(int j=0;j<=n;j++)swap(a[p][j],a[k][j]);s=-s;}
  for(int i=0;i<n;i++)if(i!=k)for(int j=n;j>=0;j--)if(j!=k){if(j<k)continue;a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])/prev;}
  for(int i=0;i<n;i++)if(i!=k)a[i][k]=0;prev=a[k][k];
  for(int i=0;i<k;i++)a[i][i]=prev;}
 int ds=prev>0?1:-1;sg=ds*s;pos=0;for(int i=0;i<n;i++){if(a[i][n]==0)return false;if((a[i][n]>0)==(ds>0))pos|=1u<<vs[i];}return true;}
bool solveD(U t,const Vec&C,const int*u,int&sg,U&pos){double a[8][9];int vs[8],c=0;for(U b=t;b;b&=b-1)vs[c++]=__builtin_ctz(b);
 for(int i=0;i<n;i++){for(int j=0;j<n;j++)a[i][j]=C[vs[j]][i];a[i][n]=u[i];}
 int s=1;for(int k=0;k<n;k++){int p=k;for(int i=k+1;i<n;i++)if(fabs(a[i][k])>fabs(a[p][k]))p=i;if(fabs(a[p][k])<1e-7)return false;if(p!=k){for(int j=k;j<=n;j++)swap(a[p][j],a[k][j]);s=-s;}if(a[k][k]<0)s=-s;
  for(int i=k+1;i<n;i++){double q=a[i][k]/a[k][k];for(int j=k;j<=n;j++)a[i][j]-=q*a[k][j];}}
 pos=0;for(int i=n-1;i>=0;i--){double x=a[i][n];for(int j=i+1;j<n;j++)x-=a[i][j]*a[j][n];x/=a[i][i];a[i][n]=x;if(fabs(x)<1e-9)return false;if(x>0)pos|=1u<<vs[i];}sg=s;return true;}
template<class T> bool degree(const Sph&S,const Vec&C,const int*u,int&d,int&p,T solve){d=p=0;for(size_t i=0;i<S.f.size();i++){int s;U m;if(!solve(S.f[i],C,u,s,m))return false;s*=S.o[i];p+=s>0;if(m==S.f[i])d+=s;}return true;}
double B(){return n==3?1:n==4?2:(n-1)*(n-2)/4.0;}
double bin(int a,int b){if(b<0||a<b)return 0;double r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return r;}
double g(int m){return (bin(m,2)+bin(n-m,2))/2;}
double bnd(const Sph&S){return S.f.size()/2.0-countG(S)/(4*B());}
int nv(const Sph&S){U a=0;for(U t:S.f)a|=t;return __builtin_popcount(a);}
long cnt[12];
void die(const char*m,const Sph&S,const Vec&C){printf("FAIL %s n=%d\n",m,n);for(size_t i=0;i<S.f.size();i++)printf("%x ",S.f[i]);puts("");for(auto&c:C){for(int i=0;i<n;i++)printf("%d ",c[i]);puts("");}fflush(stdout);exit(1);}
// all identities, exact
bool full(const Sph&S,const Vec&C,int&dout,double&slack){
  auto fc=faces(S);int F=S.f.size();vector<vector<int>> sgn,mm;vector<vector<U>>ps;vector<vector<long>>Sm;
  for(int k=0;k<5;k++){int u[8];static int ul[8];for(int i=0;i<n;i++)u[i]=k==1?-ul[i]:rnd(121)-60;if(k==0)memcpy(ul,u,sizeof u);
    vector<int>s(F);vector<U>m(F);vector<long>q(n+1);for(int i=0;i<F;i++){if(!solveX(S.f[i],C,u,s[i],m[i]))return false;s[i]*=S.o[i];q[__builtin_popcount(m[i])]+=s[i];}
    sgn.push_back(s);ps.push_back(m);Sm.push_back(q);}
  for(int k=1;k<5;k++)if(Sm[k]!=Sm[0])die("S_m depends on u",S,C);
  for(int m=0;m<=n;m++)if(Sm[0][m]!=Sm[0][n-m])die("S_m sym",S,C);
  long d=Sm[0][n],p=0,q=0;for(int s:sgn[0])(s>0?p:q)++;
  // every face: W_e(u) independent of u, and formula (1)
  double sumw2=0;for(int i=0;i<=n;i++){long tot=0,rhs=0;for(int m=0;m<=n;m++)rhs+=Sm[0][m]*(long)bin(m,i);
    for(U e:fc[n-i]){long w0=0;int pe=0,qe=0;for(int k=0;k<5;k++){long w=0;for(int t=0;t<F;t++)if((S.f[t]&e)==e){if(((ps[k][t]|e)==S.f[t]))w+=sgn[k][t];if(!k)(sgn[0][t]>0?pe:qe)++;}if(!k)w0=w;else if(w!=w0)die("W_e depends on u",S,C);}
      tot+=w0;if(i==2){sumw2+=w0;if(2*w0>pe-1||-2*w0>qe-1)die("Tool2",S,C);if(2*w0==pe-1)cnt[1]++;if(pe==0)cnt[2]++;if(pe+qe==3)cnt[3]++;cnt[4]++;}}
    if(tot!=rhs)die("(1)",S,C);}
  double mu=1e9,mx=0;for(int m=0;m<=n;m++)mu=min(mu,g(m));for(int m=1;m<n;m++)mx=max(mx,g(m));
  int r=n/2;if(mu!=(n%2?r*r/2.0:r*(r-1)/2.0)||mx!=(n-1)*(n-2)/4.0)die("mu/g",S,C);
  double A=n*(n-1)/4.0-mu,rh=2*A*d;for(int m=1;m<n;m++)rh+=(g(m)-mu)*Sm[0][m];
  if(fabs(sumw2-mu*(p-q)-rh)>1e-9)die("eq before (2)",S,C);
  long G=fc[n-2].size();long D=labs(d);if(d<0)swap(p,q);
  if(2*A*D>A*p+mx*q-G/2.0+1e-9)die("(2)",S,C);if(2*D>p)die("2d<=p",S,C);
  // h numbers
  vector<double>h(n+1);for(int k=0;k<=n;k++)for(int j=0;j<=k;j++)h[k]+=((k-j)%2?-1:1)*bin(n-j,k-j)*fc[j].size();
  double g1=0,g2=0,a3=0,a3h=0;int V=fc[1].size();for(int i=0;i<=n;i++){if(h[i]!=h[n-i]||h[i]<0)die("h",S,C);g1+=h[i]*bin(n-i,2);g2+=h[i]*g(i);int l=min(i,n-i);double H=bin(V-n-1+l,l);if(h[i]>H)die("UBT",S,C);a3+=H*(.5-g(i)/(4*B()));}
  if(g1!=G||g2!=G)die("G=sum h",S,C);
  double kap=n<5?.375:(3*r-2)/(4.0*(2*r-1));double a1=F/2.0-G/(4*B());
  if(a1>kap*F+1e-9)die("A1>A2",S,C);if(a1>a3+1e-9)die("A1>A3",S,C);
  if(D>a1+1e-9)die("A1 violated",S,C);cnt[0]++;dout=d;slack=a1-D;return true;}
Sph cyc(int V){Sph S;S.V=V;for(U t=0;t<(1u<<V);t++)if(__builtin_popcount(t)==n){bool ok=true;for(int i=0;i<V&&ok;i++)if(!(t>>i&1))for(int j=i+1;j<V;j++)if(!(t>>j&1)){if(__builtin_popcount(t&((1u<<j)-1)&~((1u<<i)-1))%2)ok=false;break;}if(ok)S.f.push_back(t);}return S;}
Sph joinsimp(vector<int> k){Sph S;S.f={0};int o=0;for(int a:k){vector<U>nf;for(U t:S.f)for(int i=0;i<=a;i++)nf.push_back(t|((((1u<<(a+1))-1)&~(1u<<i))<<o));o+=a+1;S.f=nf;}S.V=o;return S;}
bool flip(Sph&S,int maxV){int F=S.f.size();U t=S.f[rnd(F)];U a=R()&t;if(!a)return false;if(rnd(4)==0){a=t;}U un=0;int c=0;for(U x:S.f)if((x&a)==a){un|=x;c++;}
  U b=un&~a;int nb=n+1-__builtin_popcount(a);
  if(a==t){if(nv(S)>=maxV)return false;U all=0;for(U x:S.f)all|=x;b=1u<<__builtin_ctz(~all);}
  else{if(__builtin_popcount(b)!=nb||c!=nb)return false;for(U x:S.f)if((x&b)==b)return false;}
  vector<U>nf;for(U x:S.f)if((x&a)!=a)nf.push_back(x);for(U y=a;y;y&=y-1)nf.push_back((a&~(y&-y))|b);
  S.f=nf;if((int)S.f.size()<n+2)return false;return true;}
void rv(array<int,8>&c,int M){for(int i=0;i<n;i++)c[i]=rnd(2*M+1)-M;}
int main(int ac,char**av){n=atoi(av[1]);int mode=atoi(av[2]);double sec=atof(av[3]);R.seed(atoi(av[4]));int maxV=atoi(av[5]);int M=n>=7?60:100;
 auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 map<int,pair<double,int>> best;map<int,pair<double,int>> bestd; map<int,double> bestr;
 auto rec=[&](const Sph&S,const Vec&C){int d;double sl;if(!full(S,C,d,sl))return;int V=nv(S);if(!best.count(V)||sl<best[V].first)best[V]={sl,abs(d)};if(!bestd.count(V)||abs(d)>bestd[V].second)bestd[V]={sl,abs(d)};double rt=abs(d)/(abs(d)+sl);bestr[V]=max(bestr[V],rt);};
 if(mode==0){ // random spheres by flips, random vectors
  while(el()<sec){Sph S=joinsimp({n});int k=rnd(60);while(k--){Sph T=S;if(flip(T,maxV))S=T;}if(!orient(S)){puts("orient fail");return 1;}if(nv(S)>maxV)continue;Vec C(32);for(auto&c:C)rv(c,M);rec(S,C);}}
 else { // climb
  int restarts=0;while(el()<sec){restarts++;Sph S;int V0=n+1+rnd(maxV-n);int ty=rnd(4);if(ty==0){S=joinsimp({n});}else if(ty==1)S=cyc(V0);else if(ty==2){int a=1+rnd(n-1);S=joinsimp({a,n-a});}else{int a=1+rnd(n-2),b=1+rnd(n-a-1);S=joinsimp({a,b,n-a-b});}
   if(nv(S)>maxV)continue;if(!orient(S)){puts("orient fail");return 1;}
   Vec C(32);bool alt=(rnd(2)&&ty==1);for(int i=0;i<32;i++){rv(C[i],M);if(alt){double th=-1+2.0*i/(S.V-1);if(i<S.V){vector<double>P(n);for(int j=0;j<n;j++)P[j]=cos(j*acos(max(-1.,min(1.,th))));for(int j=0;j<n;j++)C[i][j]=(i%2?-1:1)*(int)lround(M*P[j])+rnd(3)-1;}}}
   int u[8];for(int i=0;i<n;i++)u[i]=rnd(2*M+1)-M;int d,p;if(!degree(S,C,u,d,p,solveD))continue;if(d<0){for(auto&x:S.o)x=-x;d=-d;p=S.f.size()-p;}
   double bd=bnd(S);bool flips=rnd(3)>0;int fixV=rnd(2);auto score=[&](double d,double bd,int V,int p,int F){return fixV?d*1.0-0.25*bd+0.02*p:(d+.0-bd)*1.0+0.02*(p-F*.5);};
   double cur=score(d,bd,nv(S),p,S.f.size());double T=1.0;int its=mode==1?30000:8000;double bestsl=1e9;Sph bs;Vec bc;
   for(int it=0;it<its&&el()<sec;it++){T=0.6*(1-it/(double)its)+0.03;Sph S2=S;Vec C2=C;double b2=bd;
     U all=0;for(U x:S.f)all|=x;vector<int>vs;for(U b=all;b;b&=b-1)vs.push_back(__builtin_ctz(b));
     if(flips&&rnd(5)==0){if(!flip(S2,maxV))continue;U a2=0;for(U x:S2.f)a2|=x;U nw=a2&~all;if(nw){int v=__builtin_ctz(nw);if(rnd(2))rv(C2[v],M);}
        if(!orient(S2))continue; // match orientation with S on a common facet
        int sg=0;for(size_t i=0;i<S.f.size()&&!sg;i++)for(size_t j=0;j<S2.f.size();j++)if(S.f[i]==S2.f[j]){sg=S.o[i]*S2.o[j];break;}if(sg<0)for(auto&x:S2.o)x=-x;b2=bnd(S2);}
     else{int v=vs[rnd(vs.size())];int k=rnd(5);if(k==0)rv(C2[v],M);else if(k==1){for(int i=0;i<n;i++)C2[v][i]=-C2[v][i];}else if(k==2){U t=S.f[rnd(S.f.size())];double s[8]={0};double mx=1;for(U b=t;b;b&=b-1){int w=__builtin_ctz(b);if(w==v||rnd(2))continue;double q=rnd(100)/100.;for(int i=0;i<n;i++)s[i]-=q*C[w][i];}for(int i=0;i<n;i++)mx=max(mx,fabs(s[i]));for(int i=0;i<n;i++)C2[v][i]=(int)lround(s[i]*M/mx);}else{int st=k==3?M/3:M/12+1;for(int i=0;i<n;i++)C2[v][i]=max(-M,min(M,C2[v][i]+rnd(2*st+1)-st));}}
     int d2,p2;if(!degree(S2,C2,u,d2,p2,solveD))continue;double s2=score(d2,b2,0,p2,S2.f.size());
     if(s2>=cur||exp((s2-cur)/T)>(R()%1000000)/1e6){S=S2;C=C2;bd=b2;cur=s2;d=d2;if(d>0){int V=nv(S);double sl=bd-d;if(!best.count(V)||sl<best[V].first-1e-9||!bestd.count(V)||d>bestd[V].second||d/bd>bestr[V]+1e-9)rec(S,C);if(sl<-1e-9){puts("double says violation");rec(S,C);}}}
   }
   rec(S,C);}
  printf("restarts %d ",restarts);}
 printf("n=%d mode %d exact-full-checks %ld; Tool2 faces %ld, equality %ld, p_e=0 %ld, link triangle %ld\n",n,mode,cnt[0],cnt[4],cnt[1],cnt[2],cnt[3]);
 for(auto&k:best)printf("  V=%d min slack %.4f (|d|=%d)  max |d|=%d (slack %.4f)  max |d|/bound %.4f\n",k.first,k.second.first,k.second.second,bestd[k.first].second,bestd[k.first].first,bestr[k.first]);
}
