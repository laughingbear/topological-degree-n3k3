// Theorem B: exact checks on random convex 5-polytopes + large degree maps
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef unsigned U; mt19937_64 R; int rnd(int k){return R()%k;}
template<int K> int sgndet(L a[K][K]){L prev=1;int s=1;for(int k=0;k<K;k++){int p=k;while(p<K&&a[p][k]==0)p++;if(p==K)return 0;if(p!=k){for(int j=0;j<K;j++)swap(a[p][j],a[k][j]);s=-s;}for(int i=k+1;i<K;i++)for(int j=k+1;j<K;j++)a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])/prev;prev=a[k][k];}return prev>0?s:-s;}
typedef array<long,5> P5; typedef map<U,int> Hull; // facet -> orientation of sorted list (boundary orientation)
vector<int> bits(U t){vector<int>r;for(;t;t&=t-1)r.push_back(__builtin_ctz(t));return r;}
int V; vector<P5> X,C;
int side(const vector<int>&t,int x){L a[6][6];for(int i=0;i<6;i++){const P5&p=X[i<5?t[i]:x];a[i][0]=1;for(int j=0;j<5;j++)a[i][j+1]=p[j];}return sgndet<6>(a);}
vector<vector<signed char>> sidec; vector<U> five;
bool prep(){five.clear();sidec.clear();for(U t=0;t<(1u<<V);t++)if(__builtin_popcount(t)==5){auto b=bits(t);vector<signed char>s(V);for(int x=0;x<V;x++)if(!(t>>x&1)){s[x]=side(b,x);if(!s[x])return false;}five.push_back(t);sidec.push_back(s);}return true;}
Hull hull(U W){Hull h;for(size_t i=0;i<five.size();i++){U t=five[i];if((t&W)!=t)continue;int s=0;bool ok=true;for(int x=0;x<V&&ok;x++)if((W&~t)>>x&1){if(!s)s=sidec[i][x];else if(s!=sidec[i][x])ok=false;}if(ok&&s)h[t]=s;}return h;}
int dets(const vector<int>&v){L a[5][5];for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=C[v[i]][j];return sgndet<5>(a);}
#define REQ(c) if(!(c)){printf("FAIL line %d: %s V=%d\n",__LINE__,#c,V);for(auto&p:X){for(long z:p)printf("%ld ",z);puts("");}puts("");for(auto&p:C){for(long z:p)printf("%ld ",z);puts("");}exit(1);}
long tested=0,maxM=0,tightI=0;map<int,array<double,3>> rec;map<int,int> maxd;
bool u_in(const vector<int>&v,const P5&u,int s){for(int k=0;k<5;k++){L a[5][5];for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=i==k?u[j]:C[v[i]][j];if(sgndet<5>(a)!=s)return false;}return true;}
double dd(P5*v){double a[5][5];for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=v[i][j];double r=1;for(int k=0;k<5;k++){int p=k;for(int i=k;i<5;i++)if(fabs(a[i][k])>fabs(a[p][k]))p=i;if(fabs(a[p][k])<1e-9)return 0;if(p!=k){for(int j=0;j<5;j++)swap(a[p][j],a[k][j]);r=-r;}r*=a[k][k];for(int i=k+1;i<5;i++){double q=a[i][k]/a[k][k];for(int j=k;j<5;j++)a[i][j]-=q*a[k][j];}}return r;}
bool degree(const Hull&K,const P5&u,int&d,int&p,bool ex){d=p=0;for(auto&f:K){auto b=bits(f.first);int s;bool in=true;if(ex){s=dets(b);if(!s)return false;in=u_in(b,u,s);}else{P5 v[5];for(int i=0;i<5;i++)v[i]=C[b[i]];double D=dd(v);if(fabs(D)<1)return false;s=D>0?1:-1;for(int k=0;k<5&&in;k++){P5 sv=v[k];v[k]=u;double q=dd(v);v[k]=sv;if(q*s<=0)in=false;}}s*=f.second;p+=s>0;if(in)d+=s;}return true;}
bool check(const Hull&K){ // all of theorem B exact
  P5 u;for(auto&z:u)z=rnd(2001)-1000;int d,p;if(!degree(K,u,d,p,true))return true;map<U,int>s;int F=K.size();for(auto&f:K)s[f.first]=f.second*dets(bits(f.first));int q=F-p;
  long S[6]={0};for(auto&f:K){auto b=bits(f.first);int m=0,sg=s[f.first]*f.second;for(int k=0;k<5;k++){L a[5][5];for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=i==k?u[j]:C[b[i]][j];int z=sgndet<5>(a);if(!z)return true;if(z==sg)m++;}S[m]+=s[f.first];}
  long x=S[4],y=S[3];REQ(S[1]==x&&S[2]==y&&S[0]==d&&S[5]==d&&2*(d+x+y)==p-q);
  set<U>E,T3,E0;for(auto&f:K){auto b=bits(f.first);for(int i=0;i<5;i++)for(int j=0;j<i;j++){E.insert(1u<<b[i]|1u<<b[j]);T3.insert(f.first&~(1u<<b[i]|1u<<b[j]));}}
  long e=E.size(),G=T3.size(),M=V*(V-1)/2-e;maxM=max(maxM,M);REQ(F==2*e-6*V+12&&G==2*F+2*V-4);
  int D=abs(d);long X1=d<0?-x:x,p1=d<0?q:p,q1=F-p1;REQ(2*(6*D+2*X1)<=6*p1+4*q1-G);
  U all=(1u<<V)-1;long n[6]={0},N=0,I=0;map<U,int> become;
  for(int v=0;v<V;v++){Hull Q=hull(all&~(1u<<v));U cv=0;for(auto&f:Q)cv|=f.first;REQ(cv==(all&~(1u<<v)));set<U>Eq;for(auto&f:Q){auto b=bits(f.first);for(int i=0;i<5;i++)for(int j=0;j<i;j++)Eq.insert(1u<<b[i]|1u<<b[j]);}
    long iv=0,mv=0,Fv=0;for(U g:Eq)if(!E.count(g)){iv++;become[g]++;}for(U g:E)mv+=g>>v&1;for(auto&f:K){Fv+=f.first>>v&1;if(!(f.first>>v&1))REQ(Q.count(f.first)&&Q[f.first]==f.second);}
    I+=iv;long Nv=0;map<U,vector<int>>w;vector<array<int,2>>dummy;
    for(auto&f:Q)if(!K.count(f.first)){Nv++;auto b=bits(f.first);int a=0;for(int i=0;i<5;i++){U wl=f.first&~(1u<<b[i]);vector<int>z{v};for(int j=0;j<5;j++)if(j!=i)z.push_back(b[j]);int sg=f.second*(i%2?-1:1)*dets(z);if(!sg)return true;w[wl].push_back(sg);a+=sg>0;}n[a]++;}
    REQ(Nv==Fv-2*mv+2*iv+6);N+=Nv;long bw=0;for(auto&k:w){U full=k.first|1u<<v;if(k.second.size()==1){bw++;REQ(K.count(full)&&s[full]==k.second[0]);}else REQ(k.second.size()==2&&!K.count(full)&&k.second[0]==-k.second[1]);}REQ(bw==Fv);}
  for(auto&k:become){REQ(k.second<=5);if(k.second==5)tightI++;}
  REQ(I<=5*M&&N==5L*F-4*e+2*I+6*V);long pq=p-q;REQ(n[5]-n[0]==5*d+x&&n[4]-n[1]==-7*d+x+pq&&n[3]-n[2]==-4*d-8*x+2*pq);
  REQ(8*D-8*X1+(p1-q1)<=N);REQ(16*D<=5*V*V-40*V+76);double b=(5*V*V-40*V+76)/16.;auto&r=rec[V];if(r[2]==0||b-D<r[0])r={b-D,(double)D,1};maxd[V]=max(maxd[V],D);tested++;return true;}
int main(int c,char**a){double sec=atof(a[1]);R.seed(atoi(a[2]));auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 while(el()<sec){V=7+rnd(5);X.assign(V,{});C.assign(V,{});int ty=rnd(4);
  if(ty==0)for(auto&p:X){double r=0,z[5];for(double&q:z){q=0;for(int i=0;i<6;i++)q+=rnd(1000)-499.5;r+=q*q;}for(int j=0;j<5;j++)p[j]=lround(z[j]/sqrt(r)*1000);}
  else if(ty==1)for(int i=0;i<V;i++){double t=-1+2.*i/(V-1);double q[5]={t,2*t*t-1,4*t*t*t-3*t,8*t*t*t*t-8*t*t+1,16*pow(t,5)-20*t*t*t+5*t};for(int j=0;j<5;j++)X[i][j]=lround(1000*q[j]);}
  else if(ty==2){int k=6;for(int i=0;i<V;i++){if(i<k)for(int j=0;j<5;j++)X[i][j]=(i==5?-1000:(i==j?1000*5:0))+rnd(21)-10;else{vector<int>o{0,1,2,3,4,5};shuffle(o.begin(),o.end(),R);int m=2+rnd(4);double f=1.02+rnd(100)/200.;for(int j=0;j<5;j++){double z=0;for(int q=0;q<m;q++)z+=X[o[q]][j];X[i][j]=lround(z/m*f)+rnd(11)-5;}}}}
  else for(int i=0;i<V;i++){int m=V/2;double q[5]={0};if(i<m){double t=6.2831853*i/m;q[0]=cos(t);q[1]=sin(t);}else{double t=6.2831853*(i-m)/(V-m);double ph=(i-m)%3-1;q[2]=cos(t);q[3]=sin(t);q[4]=ph;}for(int j=0;j<5;j++)X[i][j]=lround(1000*q[j])+rnd(31)-15;}
  if(!prep())continue;Hull K=hull((1u<<V)-1);U cv=0;for(auto&f:K)cv|=f.first;if(cv!=(1u<<V)-1)continue;
  int M=100;P5 u;for(auto&z:u)z=rnd(201)-100;for(int i=0;i<V;i++){for(auto&z:C[i])z=rnd(201)-100;if(ty==1&&rnd(3)){double t=-1+2.*i/(V-1);double q[5]={1,t,2*t*t-1,4*t*t*t-3*t,8*t*t*t*t-8*t*t+1};for(int j=0;j<5;j++)C[i][j]=lround(100*q[j]*(i%2?-1:1))+rnd(3)-1;}}
  check(K);int d,p;if(!degree(K,u,d,p,false))continue;int sg=d<0?-1:1;double cur=sg*d+.02*sg*p;int its=6000;int bd=abs(d);
  for(int it=0;it<its;it++){auto sv=C;int v=rnd(V),k=rnd(4);if(k==0)for(auto&z:C[v])z=rnd(201)-100;else if(k==1)for(auto&z:C[v])z=-z;else{int s=k==2?35:9;for(auto&z:C[v])z=max(-100l,min(100l,z+rnd(2*s+1)-s));}
   if(!degree(K,u,d,p,false)){C=sv;continue;}double s=sg*d+.02*sg*p,T=.4*(1-it/(double)its)+.02;if(s>=cur||exp((s-cur)/T)>rnd(1000000)/1e6){cur=s;if(abs(d)>bd){bd=abs(d);check(K);}}else C=sv;}
  check(K);}
 printf("tested %ld exact, all identities ok; max missing edges %ld; missing edges that return for exactly 5 corners: %ld\n",tested,maxM,tightI);for(auto&r:rec)printf(" V=%d min slack to (5V^2-40V+76)/16: %.3f at |d|=%.0f, max|d| %d\n",r.first,r.second[0],r.second[1],maxd[r.first]);}
