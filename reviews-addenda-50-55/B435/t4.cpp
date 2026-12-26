// own exact tests for P742
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef long long ll; mt19937_64 R;
int V; int id5[1<<16>>16]; 
int bin[40][8];
int rk(const int*a,int m){int r=0;for(int i=0;i<m;i++)r+=bin[a[i]][i+1];return r;} // sorted ascending
vector<signed char> chi; // 5-subsets
int sortsgn(int*a,int m){int s=1;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){if(a[i]==a[j])return 0;if(a[i]>a[j]){swap(a[i],a[j]);s=-s;}}return s;}
int X5(int a,int b,int c,int d,int e){int t[5]={a,b,c,d,e};int s=sortsgn(t,5);return s?s*chi[rk(t,5)]:0;}
L det(vector<vector<L>> m){int n=m.size();L p=1;int s=1;for(int k=0;k<n-1;k++){if(m[k][k]==0){int i=k+1;while(i<n&&m[i][k]==0)i++;if(i==n)return 0;swap(m[i],m[k]);s=-s;}
 for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)m[i][j]=(m[i][j]*m[k][k]-m[i][k]*m[k][j])/p;p=m[k][k];}return s*m[n-1][n-1];}
int sg(L x){return x>0?1:x<0?-1:0;}
struct T4{int v[4];unsigned pos,neg,m;int r;};
vector<T4> Q;
bool build(){Q.clear();Q.resize(bin[V][4]);for(int d=0;d<V;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){T4 t;t.v[0]=a;t.v[1]=b;t.v[2]=c;t.v[3]=d;t.r=rk(t.v,4);t.m=1u<<a|1u<<b|1u<<c|1u<<d;t.pos=t.neg=0;for(int e=0;e<V;e++)if(!(t.m>>e&1)){int s=X5(a,b,c,d,e);if(!s)return 0;(s>0?t.pos:t.neg)|=1u<<e;}Q[t.r]=t;}
 return 1;}
unsigned cornersOf(unsigned X){unsigned c=0;for(auto&t:Q)if((t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X)))c|=t.m;return c;}
bool fromPts(vector<vector<ll>>&P){chi.assign(bin[V][5],0);for(int e=0;e<V;e++)for(int d=0;d<e;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int t[5]={a,b,c,d,e};vector<vector<L>>m;for(int i:t){vector<L>r={1};for(ll x:P[i])r.push_back(x);m.push_back(r);}int s=sg(det(m));if(!s)return 0;chi[rk(t,5)]=s;}return 1;}
int facets(unsigned X){int f=0;for(auto&t:Q)if((t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X)))f++;return f;}
// lexicographic growth; returns with V corners
void grow(int n,int tries){V=5;chi.assign(1,1);while(V<n){int V0=V;auto c0=chi;vector<signed char>best;int bf=-1;for(int tr=0;tr<tries||bf<0;tr++){int A[5],S[5];vector<int>p(V0);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int i=0;i<5;i++)A[i]=p[i],S[i]=(i==0||R()%2)?1:-1;
   V=V0;chi=c0;vector<signed char>nw(bin[V0+1][5]);copy(c0.begin(),c0.end(),nw.begin());
   for(int d=0;d<V0;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int s=0;for(int i=0;i<5&&!s;i++)s=S[i]*X5(a,b,c,d,A[i]);int t[5]={a,b,c,d,V0};nw[rk(t,5)]=s;}
   chi=nw;V=V0+1;if(!build())abort();if(cornersOf((1u<<V)-1)!=(1u<<V)-1)continue;int f=facets((1u<<V)-1);if(f>bf){bf=f;best=nw;}}
  chi=best;V=V0+1;}build();}
typedef vector<array<ll,4>> Map;
vector<signed char> s4; 
int det4s(const array<ll,4>&a,const array<ll,4>&b,const array<ll,4>&c,const array<ll,4>&d){vector<vector<L>>m;for(auto*p:{&a,&b,&c,&d}){vector<L>r(p->begin(),p->end());m.push_back(r);}return sg(det(m));}
struct Cov{vector<signed char>c;}; // orientation-free: s4 if q in cone
bool cover(const Map&C,array<ll,4>q,vector<signed char>&cv){vector<signed char>s3(bin[V][3]);for(int c=0;c<V;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int t[3]={a,b,c};s3[rk(t,3)]=det4s(q,C[a],C[b],C[c]);}
 cv.assign(Q.size(),0);for(auto&t:Q){int*v=t.v;int w=s4[t.r];auto g=[&](int i,int j,int k){int u[3]={v[i],v[j],v[k]};return (int)s3[rk(u,3)];};
  // coefficient of v0: det(q,1,2,3)/det ; v1: -det(q,0,2,3); v2: det(q,0,1,3); v3:-det(q,0,1,2)
  int a=g(1,2,3),b=-g(0,2,3),c=g(0,1,3),d=-g(0,1,2);if(!a||!b||!c||!d){ /* zero allowed only when q parallel to a corner of t */ continue;}
  if(a==w&&b==w&&c==w&&d==w)cv[t.r]=w;}return 1;}
map<string,ll> cnt; int maxgap=-99;
struct Info{int k,c,W,Dv,Dw;};

bool isF(const T4&t,unsigned X){return (t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X));}
int ori(const T4&t,unsigned X){return (t.pos&X)?1:-1;}
int main(int ac,char**av){R.seed(atoi(av[1]));int N0=atoi(av[2]);for(int i=0;i<40;i++){bin[i][0]=1;for(int j=1;j<8;j++)bin[i][j]=i?bin[i-1][j-1]+bin[i-1][j]:0;}
 for(int it=0;it<N0;it++){grow(9+R()%4,40);unsigned A=(1u<<V)-1;if(facets(A)!=V*(V-3)/2){cnt["not all edges"]++;continue;}cnt["shapes"]++;
 for(int v=0;v<V;v++){unsigned X=A&~(1u<<v);vector<T4>H;for(auto&t:Q)if(isF(t,X)&&!isF(t,A))H.push_back(t);
  for(auto&t:H){vector<pair<int,int>>nb;for(auto&u:H)if(__builtin_popcount(u.m&t.m)==3){int nw=__builtin_ctz(u.m&~t.m),op=__builtin_ctz(t.m&~u.m);nb.push_back({nw,op});}if(nb.size()<4)continue;cnt["hole tetra with 4 neighbours"]++;
   for(int mir=0;mir<2;mir++)for(int rep=0;rep<10;rep++){Map C(V);auto nz=[&]{return (ll)(R()%41)-20;};for(auto&c:C)for(auto&x:c)x=(ll)(R()%2001)-1000;for(int i=0;i<4;i++){for(int j=0;j<4;j++)C[t.v[i]][j]=(i==j?1000:0)+nz();if(mir)swap(C[t.v[i]][0],C[t.v[i]][1]);}for(int j=0;j<4;j++)C[v][j]=1000+nz();
    for(auto&p:nb){for(int j=0;j<4;j++){ll s=-C[v][j];for(int i=0;i<4;i++)if(t.v[i]!=p.second)s-=C[t.v[i]][j]/2;C[p.first][j]=s+nz();}}
    s4.assign(Q.size(),0);bool g=1;for(auto&q:Q){s4[q.r]=det4s(C[q.v[0]],C[q.v[1]],C[q.v[2]],C[q.v[3]]);if(!s4[q.r])g=0;}if(!g)continue;
    vector<signed char>cp,cm,q1;array<ll,4>m,q;for(int j=0;j<4;j++)m[j]=-C[v][j],q[j]=(ll)(R()%200001)-100000;cover(C,C[v],cp);cover(C,m,cm);cover(C,q,q1);int d=0;for(auto&u:Q){if(isF(u,A))d+=ori(u,A)*q1[u.r];if(isF(u,X))d-=ori(u,X)*q1[u.r];}
    int xp=0,xw=0,mi=0;for(auto&u:H){int o=-ori(u,X);if(cp[u.r])(o*cp[u.r]>0?xp:xw)++;if(o*cm[u.r]<0)mi++;}
    cnt["tests"]++;if(3*d>2*V-7){cnt["claimC without x fails"]++;}if(3*d>2*V-7+xw)cnt["claimC with x = other sign fails"]++;if(3*d>2*V-7+xp-2*mi)cnt["BAD claimC"]++;if(3*d==2*V-7+xp-2*mi)cnt["claimC tight"]++;}
  }}}
 for(auto&p:cnt)printf("%-45s %lld\n",p.first.c_str(),p.second);}
