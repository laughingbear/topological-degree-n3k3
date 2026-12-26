// B442 own exact test. Integers only, overflow -> abort.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <cstring>
#include <cmath>
using namespace std;
typedef __int128 I; typedef long long ll;
static I mul(I a,I b){I r; if(__builtin_mul_overflow(a,b,&r)){puts("OVERFLOW");exit(9);} return r;}
static I sub(I a,I b){I r; if(__builtin_sub_overflow(a,b,&r)){puts("OVERFLOW");exit(9);} return r;}
static I add(I a,I b){I r; if(__builtin_add_overflow(a,b,&r)){puts("OVERFLOW");exit(9);} return r;}
typedef vector<vector<ll>> Mat;
// phase 1, A x = b (b>=0), x>=0. fraction-free pivoting, Bland. returns feasible; x = X/D ; else dual y (y.A<=0,y.b>0)
struct LP{ vector<I> x,y; I D;
 bool solve(const Mat&A,const vector<ll>&b){int m=A.size(),n=A[0].size();
  vector<vector<I>> T(m+1,vector<I>(n+m+1,0)); vector<int> B(m);
  for(int i=0;i<m;i++){for(int j=0;j<n;j++)T[i][j]=A[i][j];T[i][n+i]=1;T[i][n+m]=b[i];B[i]=n+i;}
  // objective: maximise -(sum art) ; reduced row z_j = sum_i T[i][j] for real columns
  for(int j=0;j<=n+m;j++){I s=0;for(int i=0;i<m;i++)s+=T[i][j]; T[m][j]=(j>=n&&j<n+m)?0:s;}
  D=1;
  while(1){int c=-1;for(int j=0;j<n;j++)if(T[m][j]>0){c=j;break;} if(c<0)break;
   int r=-1;for(int i=0;i<m;i++)if(T[i][c]>0){ if(r<0){r=i;continue;} I u=mul(T[i][n+m],T[r][c]),v=mul(T[r][n+m],T[i][c]); if(u<v||(u==v&&B[i]<B[r]))r=i;}
   if(r<0){puts("UNBOUNDED?");exit(8);}
   I p=T[r][c];
   for(int i=0;i<=m;i++)if(i!=r){I f=T[i][c];for(int j=0;j<=n+m;j++){I v=sub(mul(T[i][j],p),mul(f,T[r][j])); T[i][j]=v/D;}}
   B[r]=c;D=p;}
  if(T[m][n+m]==0){x.assign(n,0);for(int i=0;i<m;i++)if(B[i]<n)x[B[i]]=T[i][n+m];return true;}
  // dual: reduced costs of artificials: z_{art i} = (y_i -1)*D  -> y_i = T/D+1
  y.assign(m,0);for(int i=0;i<m;i++)y[i]=T[m][n+i]+D; return false;}
};
struct Cfg{vector<ll> b,be,c,ga,t;};
struct Mem{int t,j,k;};
typedef array<ll,4> R4;
static R4 rayof(const Cfg&C,const Mem&m,int w){ if(w==0)return {0,0,1,C.t[m.t]}; if(w==1)return {-1,-C.be[m.j],0,C.b[m.j]}; return {1,-C.ga[m.k],C.c[m.k],0};}
static bool shares(const Mem&a,const Mem&b,int w){return w==0?a.t==b.t:w==1?a.j==b.j:a.k==b.k;}
static int nshare(const Mem&a,const Mem&b){return (a.t==b.t)+(a.j==b.j)+(a.k==b.k);}
static LP lp;
// DEFINITION: x1-z2 = x2-z3 = x3-z1, weights >=0, sum of unshared weights = 1
static bool circle_def(const Cfg&C,const Mem&t1,const Mem&t2,const Mem&t3,bool verify=false){
 const Mem*T[3]={&t1,&t2,&t3}; Mat A(9,vector<ll>(18,0)); vector<ll> b(9,0); b[8]=1;
 for(int i=0;i<3;i++)for(int w=0;w<3;w++){R4 r=rayof(C,*T[i],w);
  int cx=3*i+w, cz=9+3*i+w; // x_i in difference i ; z_i in difference i-1
  int di=i, dz=(i+2)%3;
  auto put=[&](int d,int col,int sg){ // eqs: diff0-diff1=0, diff0-diff2=0
   for(int e=0;e<4;e++){ if(d==0){A[e][col]+=sg*r[e];A[4+e][col]+=sg*r[e];} if(d==1)A[e][col]-=sg*r[e]; if(d==2)A[4+e][col]-=sg*r[e];}};
  put(di,cx,1);put(dz,cz,-1);
  if(!shares(*T[i],*T[(i+1)%3],w))A[8][cx]=1;
  if(!shares(*T[i],*T[(i+2)%3],w))A[8][cz]=1; }
 bool f=lp.solve(A,b);
 if(verify){ if(f){for(int r=0;r<9;r++){I s=0;for(int j=0;j<18;j++){s+=lp.x[j]*A[r][j]; if(lp.x[j]<0){puts("BADCERT");exit(7);}} if(s!=lp.D*b[r]){puts("BADCERT");exit(7);}}}
  else {if(lp.y[8]<=0){puts("BADDUAL");exit(7);} for(int j=0;j<18;j++){I s=0;for(int r=0;r<9;r++)s+=lp.y[r]*A[r][j]; if(s>0){puts("BADDUAL");exit(7);}}}}
 return f;}
// SECTION 1 form: rows in (x,eta,zeta,chi) of d12,d23, order given by (t, m). returns true if NO allowed d12,d23
// row a.d >0 (strict) or =0
typedef array<ll,4> Row;
static void rows(const Cfg&C,const Mem&a,const Mem&b,vector<pair<Row,bool>>&o){ // d allowed for a->b
 auto P=[&](int j)->Row{return {C.b[j],-C.be[j],0,0};}; auto Q=[&](int k)->Row{return {0,C.ga[k],0,C.c[k]};};
 Row z={0,0,1,0}; auto s=[&](Row p,Row q){Row r;for(int i=0;i<4;i++)r[i]=p[i]-q[i];return r;};
 bool sj=a.j==b.j,sk=a.k==b.k,st=a.t==b.t;
 o.push_back({s(z,P(a.j)),sj});o.push_back({s(P(b.j),z),sj});
 o.push_back({s(z,Q(b.k)),sk});o.push_back({s(Q(a.k),z),sk});
 o.push_back({Row{-C.t[a.t],0,0,1},st});o.push_back({Row{C.t[b.t],0,0,-1},st});}
static bool circle_sec1(const Cfg&C,const Mem&t1,const Mem&t2,const Mem&t3){
 vector<pair<Row,bool>> r12,r23,r13; rows(C,t1,t2,r12);rows(C,t2,t3,r23);rows(C,t1,t3,r13);
 vector<vector<ll>> cols; vector<int> st;
 auto addc=[&](vector<pair<Row,bool>>&R,int wh){for(auto&p:R){vector<ll> c(9,0);for(int e=0;e<4;e++){if(wh&1)c[e]=p.first[e];if(wh&2)c[4+e]=p.first[e];} if(!p.second)c[8]=1; cols.push_back(c); if(p.second){for(auto&v:c)v=-v;cols.push_back(c);}}};
 addc(r12,1);addc(r23,2);addc(r13,3);
 Mat A(9,vector<ll>(cols.size()));for(size_t j=0;j<cols.size();j++)for(int i=0;i<9;i++)A[i][j]=cols[j][i];
 vector<ll>b(9,0);b[8]=1; return lp.solve(A,b);}
// pair crossing by definition: cones meet outside the common ray : x1=z2 with unshared weight
static bool crossing(const Cfg&C,const Mem&a,const Mem&b){
 Mat A(5,vector<ll>(6,0));vector<ll> v(5,0);v[4]=1;
 for(int w=0;w<3;w++){R4 r=rayof(C,a,w),s=rayof(C,b,w);for(int e=0;e<4;e++){A[e][w]=r[e];A[e][3+w]=-s[e];} if(!shares(a,b,w))A[4][w]=A[4][3+w]=1;}
 return lp.solve(A,v);}
static bool pair_sec1(const Cfg&C,const Mem&a,const Mem&b,vector<I>*d=0){ // allowed d exists for a->b ; d returned
 vector<pair<Row,bool>> r;rows(C,a,b,r);vector<vector<ll>> cols;
 for(auto&p:r){vector<ll> c(5,0);for(int e=0;e<4;e++)c[e]=p.first[e];if(!p.second)c[4]=1;cols.push_back(c);if(p.second){for(auto&v:c)v=-v;cols.push_back(c);}}
 Mat A(5,vector<ll>(cols.size()));for(size_t j=0;j<cols.size();j++)for(int i=0;i<5;i++)A[i][j]=cols[j][i];
 vector<ll>b2(5,0);b2[4]=1;bool f=lp.solve(A,b2);if(!f&&d){d->assign(4,0);for(int e=0;e<4;e++)(*d)[e]=-lp.y[e];}return !f;}
// compare m(j,k;u) and m(j2,k2;u): sign of m1-m2
static int cmpm(const Cfg&C,int j,int k,ll u,int j2,int k2,ll u2){I a=(I)(C.b[j]-C.c[k]*u)*(C.be[j2]+C.ga[k2]),b=(I)(C.b[j2]-C.c[k2]*u2)*(C.be[j]+C.ga[k]);return a<b?-1:a>b;}
