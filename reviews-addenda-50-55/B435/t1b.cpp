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
int main(int ac,char**av){R.seed(atoi(av[1]));int N=atoi(av[2]);for(int i=0;i<40;i++){bin[i][0]=1;for(int j=1;j<8;j++)bin[i][j]=i?bin[i-1][j-1]+bin[i-1][j]:0;}
 for(int it=0;it<N;it++){int kind=it%5;V=8;string kn;
  if(kind<2){bool ok=0;while(!ok){vector<vector<ll>>P(V,vector<ll>(4));if(kind==0){kn="cyclic";vector<int>t;while((int)t.size()<V){int x=(int)(R()%41)-20;if(!count(t.begin(),t.end(),x))t.push_back(x);}for(int i=0;i<V;i++){ll x=t[i];P[i]={x,x*x,x*x*x,x*x*x*x};}}
    else{kn="sphere";for(auto&p:P){double r=0,g[4];normal_distribution<double>nd;for(auto&x:g)x=nd(R),r+=x*x;for(int j=0;j<4;j++)p[j]=llround(g[j]/sqrt(r)*1000);}}
    ok=fromPts(P)&&build()&&cornersOf((1u<<V)-1)==(1u<<V)-1;}}
  else {kn=kind==2?"grown1":"grownDense";int n=V;grow(n,kind==2?1:60);}
  unsigned A=(1u<<V)-1;int F=facets(A);bool nb=F==V*(V-3)/2;cnt[kn+(nb?" all-edges":" missing")]++;
  for(int mp=0;mp<4;mp++){Map C(V);int typ=mp;array<ll,4>cl[6];for(auto&c:cl)for(auto&x:c)x=(ll)(R()%2001)-1000;
   for(int i=0;i<V;i++)for(int j=0;j<4;j++){ll r=(ll)(R()%2001)-1000;if(typ<=1)C[i][j]=r;else if(typ==2)C[i][j]=cl[i%5][j]*10+r/3;else C[i][j]=cl[R()%1+ (i*7+it)%6][j]*10+r;}
   if(typ==1){double al=2*M_PI*(1+R()%3)/V,be=2*M_PI*(1+R()%4)/V;for(int i=0;i<V;i++){C[i]={llround(1e4*cos(al*i))+(ll)(R()%99),llround(1e4*sin(al*i))+(ll)(R()%99),llround(1e4*cos(be*i))+(ll)(R()%99),llround(1e4*sin(be*i))+(ll)(R()%99)};}}
   s4.assign(Q.size(),0);bool g=1;for(auto&t:Q){s4[t.r]=det4s(C[t.v[0]],C[t.v[1]],C[t.v[2]],C[t.v[3]]);if(!s4[t.r])g=0;}if(!g)continue;
   vector<signed char>q1,q2;array<ll,4>q;for(auto&x:q)x=(ll)(R()%200001)-100000;cover(C,q,q1);for(auto&x:q)x=(ll)(R()%200001)-100000;cover(C,q,q2);
   auto isF=[&](const T4&t,unsigned X){return (t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X));};
   auto ori=[&](const T4&t,unsigned X){return (t.pos&X)?1:-1;};
   auto deg=[&](unsigned X,vector<signed char>&c){int s=0;for(auto&t:Q)if(c[t.r]&&isF(t,X))s+=ori(t,X)*c[t.r];return s;};
   int d=deg(A,q1);cnt["maps"]++;if(d!=deg(A,q2))cnt["BAD degree"]++;
   if(nb)for(int v=0;v<V;v++){unsigned X=A&~(1u<<v);int cost=d-deg(X,q1);vector<signed char>cp,cm;cover(C,C[v],cp);array<ll,4>m;for(int j=0;j<4;j++)m[j]=-C[v][j];cover(C,m,cm);int x=0,xw=0,pl=0,mi=0,hole=0;for(auto&t:Q)if(isF(t,X)&&!isF(t,A)){hole++;int o=-ori(t,X);if(cp[t.r]){(o*cp[t.r]>0?x:xw)++;}if(cm[t.r])(o*cm[t.r]>0?pl:mi)++;}
     if(hole!=V-4)cnt["BAD hole size"]++;if(cost!=pl-mi)cnt["BAD cost=plus-minus"]++;if(3*cost>2*V-7+x-2*mi)cnt["BAD claimC"]++;if(3*cost==2*V-7+x-2*mi)cnt["claimC tight"]++;if(3*cost>2*V-7+xw)cnt["claimC with the other sign fails"]++;if(3*cost>2*V-7)cnt["claimC without x fails"]++;cnt["claimC tests"]++;}
   for(int v=0;v<V;v++)for(int w=0;w<v;w++){unsigned bv=1u<<v,bw=1u<<w;int I=d-deg(A&~bv,q1)-deg(A&~bw,q1)+deg(A&~bv&~bw,q1);
     int k=0,Dv=0,Dw=0,W=0,Z=0;set<unsigned>sv,sw;for(auto&t:Q){bool hv=t.m&bv,hw=t.m&bw;int c=q2[t.r];if(hv&&hw){if(isF(t,A)){k++;Z+=ori(t,A)*c;}}
       else if(hw){if(isF(t,A&~bv)&&!isF(t,A)){Dv++;sv.insert(t.m&~bw);Z-=ori(t,A&~bv)*c;}}
       else if(hv){if(isF(t,A&~bw)&&!isF(t,A)){Dw++;sw.insert(t.m&~bv);Z-=ori(t,A&~bw)*c;}}
       else {unsigned X=A&~bv&~bw;if(isF(t,X)){int o=ori(t,X);unsigned out=o>0?t.neg:t.pos;if((out&bv)&&(out&bw)){W++;Z+=o*c;}}}}
     int cm=0;for(unsigned u:sv)cm+=sw.count(u);string h=nb?"nb ":"miss ";cnt[h+"pairs"]++;
     if(I!=Z)cnt["BAD formula"]++;int a=abs(I);if(a>min(Dv,Dw)+W)cnt["BAD bound1"]++;if(a>cm+W)cnt["BAD stepA"]++;if(a==cm+W&&a>0)cnt[h+"stepA tight, I>0"]++;
     if(nb){if(Dv!=k-2||Dw!=k-2||W!=k-3)cnt["BAD counts"]++;if(k>=4&&cm)cnt["BAD c"]++;if(k>=4&&a==k-3)cnt["nb |I|=k-3 at k="+to_string(k)]++;if(a>max(1,k-3))cnt["BAD sharp"]++;}
     else if(k>=3&&a>k-3&&k>3)cnt["miss |I|>k-3, k>=4"]++;else if(k==3&&a>=2)cnt["edges "+to_string(F+V)+" k=3 I="+to_string(a)]++;
     if(nb)for(int x=0;x<V;x++)if(x!=v&&x!=w){unsigned X=A&~(1u<<x);int K=0,kv=0,kw=0;for(auto&t:Q){if((t.m&bv)&&(t.m&bw)&&isF(t,X))K++;if(isF(t,A)&&(t.m>>x&1)){if(t.m&bv)kv++;if(t.m&bw)kw++;}}cnt["degree growth tests"]++;if(K>k+min(kv,kw)-4&&K>k)cnt["BAD degree growth"]++;}
   }}}
 for(auto&p:cnt)printf("%-45s %lld\n",p.first.c_str(),p.second);}
