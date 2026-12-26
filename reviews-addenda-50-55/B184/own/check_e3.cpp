// Review B184: independent exact check (whole numbers, 128 bit). No code of the claim used.
// usage: check_all seed shapes climbsteps      or: check_all cyclic Vmax
#include <bits/stdc++.h>
using namespace std; typedef __int128 I; typedef long long ll;
mt19937_64 rng;
int sg(I x){return (x>0)-(x<0);}
I det(vector<vector<I>> m){ // fraction-free elimination would grow; small sizes: expand
  int n=m.size(); if(n==1)return m[0][0]; if(n==2)return m[0][0]*m[1][1]-m[0][1]*m[1][0];
  I r=0; for(int c=0;c<n;c++){ if(m[0][c]==0)continue; vector<vector<I>> k; for(int i=1;i<n;i++){vector<I> w; for(int j=0;j<n;j++)if(j!=c)w.push_back(m[i][j]); k.push_back(w);} I d=det(k); r+= (c%2?-1:1)*m[0][c]*d;} return r;}
typedef array<ll,4> P4;
I d4(const P4&a,const P4&b,const P4&c,const P4&d){ // 2x2 blocks
  auto m=[&](const P4&x,const P4&y,int i,int j){return (I)x[i]*y[j]-(I)x[j]*y[i];};
  return m(a,b,0,1)*m(c,d,2,3)-m(a,b,0,2)*m(c,d,1,3)+m(a,b,0,3)*m(c,d,1,2)+m(a,b,1,2)*m(c,d,0,3)-m(a,b,1,3)*m(c,d,0,2)+m(a,b,2,3)*m(c,d,0,1);}
int side(const vector<P4>&p,const array<int,4>&T,int x){ // sign of 5x5 determinant with a last column of ones
  vector<P4> q; for(int k:T){P4 r; for(int j=0;j<4;j++)r[j]=p[k][j]-p[x][j]; q.push_back(r);} return sg(d4(q[0],q[1],q[2],q[3]));}
struct Tet{array<int,4> t; int eps;}; // eps: outward orientation
struct Shape{int V; vector<Tet> K; vector<vector<Tet>> N; vector<int> m,i,d3; int E; bool ok; string why; int maxcrit;};
typedef map<array<int,3>,int> Chain;
void addb(Chain&c,const Tet&T){for(int o=0;o<4;o++){array<int,3> f;int k=0;for(int j=0;j<4;j++)if(j!=o)f[k++]=T.t[j]; c[f]+=T.eps*(o%2?-1:1);}}
#define FAIL(s) do{S.ok=false;S.why=s;return S;}while(0)
Shape build(const vector<P4>&p){
  Shape S; int V=S.V=p.size(); S.ok=true; S.N.resize(V); S.m.assign(V,0); S.i.assign(V,0);S.d3.assign(V,0);
  for(int a=0;a<V;a++)for(int b=a+1;b<V;b++)for(int c=b+1;c<V;c++)for(int d=c+1;d<V;d++){
    array<int,4>T{a,b,c,d}; int pl=0,mi=0,lp=-1,lm=-1; for(int x=0;x<V;x++){if(x==a||x==b||x==c||x==d)continue; int s=side(p,T,x); if(!s)FAIL("general position"); if(s>0){pl++;lp=x;}else{mi++;lm=x;}}
    if(!mi)S.K.push_back({T,1}); else if(!pl)S.K.push_back({T,-1});
    if(mi==1)S.N[lm].push_back({T,1}); if(pl==1)S.N[lp].push_back({T,-1}); }
  set<array<int,2>> ed; set<int> used; for(auto&t:S.K)for(int i=0;i<4;i++){used.insert(t.t[i]);for(int j=i+1;j<4;j++)ed.insert({t.t[i],t.t[j]});}
  if((int)used.size()!=V)FAIL("not all corners");
  S.E=ed.size(); Chain all; for(auto&t:S.K)addb(all,t); for(auto&x:all)if(x.second){puts("ERROR K not a cycle");exit(1);}
  if((int)S.K.size()!=S.E-V){puts("ERROR F");exit(1);}
  for(auto&e:ed){S.m[e[0]]++;S.m[e[1]]++;}
  map<array<int,2>,int> crit; 
  for(int v=0;v<V;v++){ Chain bs,bn; int st=0; for(auto&t:S.K)if(find(t.t.begin(),t.t.end(),v)!=t.t.end()){addb(bs,t);st++;}
    if(st!=2*S.m[v]-4){puts("ERROR link");exit(1);} map<array<int,3>,int> cnt; for(auto&t:S.N[v]){addb(bn,t); for(int o=0;o<4;o++){array<int,3> f;int k=0;for(int j=0;j<4;j++)if(j!=o)f[k++]=t.t[j]; cnt[f]++;}}
    set<array<int,3>> A,B; for(auto&x:bs)if(x.second)A.insert(x.first); 
    for(auto&x:bn)if(x.second){B.insert(x.first); if(bs[x.first]!=x.second){puts("ERROR orientation");exit(1);}}
    if(A!=B){puts("ERROR boundary of filling is not the link");exit(1);}
    int r=0; for(auto&x:cnt){ if(x.second==2){r++; if(A.count(x.first)){puts("ERROR");exit(1);}} else if(x.second!=1||!A.count(x.first)){puts("ERROR tri");exit(1);} }
    {map<int,int> dd; for(auto&f:A)for(int x:f)dd[x]++; for(auto&x:dd)S.d3[v]+=x.second==3;} set<array<int,2>> le,ne; set<int> lv,nv; for(auto&f:A)for(int i=0;i<3;i++){lv.insert(f[i]);for(int j=i+1;j<3;j++)le.insert({f[i],f[j]});}
    for(auto&t:S.N[v])for(int i=0;i<4;i++){nv.insert(t.t[i]);for(int j=i+1;j<4;j++)ne.insert({t.t[i],t.t[j]});}
    if(lv!=nv){puts("ERROR inner corner");exit(1);} if((int)lv.size()!=S.m[v]){puts("ERROR m");exit(1);}
    int in=0; for(auto&e:ne)if(!le.count(e)){in++; if(ed.count(e)){puts("ERROR inner edge is an edge of K");exit(1);} crit[e]++;}
    S.i[v]=in; int tv=S.N[v].size(); if(tv!=S.m[v]-3+in||r!=S.m[v]-4+2*in){puts("ERROR Euler");exit(1);} }
  S.maxcrit=0; for(auto&c:crit)S.maxcrit=max(S.maxcrit,c.second); if(S.maxcrit>4||(V>=7&&S.maxcrit>3)){puts("ERROR critical corners");exit(1);}
  int si=0;for(int x:S.i)si+=x; if(si>4*(V*(V-1)/2-S.E)){puts("ERROR sum i");exit(1);}
  return S;}
struct Res{int d,p,q,sw,N[5],XY; bool ok; double slack; bool wsharp;};
int coef(const vector<P4>&C,const array<int,4>&t,const P4&u,int*c){ // signs of coefficients of u
  const P4*r[4]={&C[t[0]],&C[t[1]],&C[t[2]],&C[t[3]]}; int D=sg(d4(*r[0],*r[1],*r[2],*r[3])); for(int k=0;k<4;k++){const P4*s=r[k]; r[k]=&u; c[k]=D*sg(d4(*r[0],*r[1],*r[2],*r[3])); r[k]=s; if(!c[k])return 0;} return D;}
P4 rnd(ll R){P4 a; for(auto&x:a)x=(ll)(rng()%(2*R+1))-R; return a;}
bool degree(const Shape&S,const vector<P4>&C,int&d){P4 u=rnd(1000000);d=0;for(auto&t:S.K){int c[4];int D=coef(C,t.t,u,c);if(!D)return false; if(c[0]>0&&c[1]>0&&c[2]>0&&c[3]>0)d+=D*t.eps;}return true;}
long nviol=0,own1=0,own2=0; int maxgap=-999;
Res analyse(const Shape&S,const vector<P4>&C){ Res R; memset(&R,0,sizeof R); int V=S.V; R.ok=degree(S,C,R.d); int d2; if(!R.ok||!degree(S,C,d2)){R.ok=false;return R;}
  auto bad=[&](const char*s){printf("VIOLATION %s V=%d\n",s,V);nviol++;};
  if(d2!=R.d)bad("degree depends on direction");
  vector<int> pv(V,0),qv(V,0),s; for(auto&t:S.K){int D=sg(d4(C[t.t[0]],C[t.t[1]],C[t.t[2]],C[t.t[3]]))*t.eps; s.push_back(D); (D>0?R.p:R.q)++; for(int x:t.t)(D>0?pv:qv)[x]++;}
  int F=S.K.size();
  P4 u=rnd(1000000); int X[2]={0,0},Y[2]={0,0}; vector<int> w(V,0);
  for(size_t k=0;k<S.K.size();k++){int c[4]; if(!coef(C,S.K[k].t,u,c)){R.ok=false;return R;} int neg=0;for(int j=0;j<4;j++)neg+=c[j]<0;
    if(neg==1)(s[k]>0?X:Y)[0]++; if(neg==3)(s[k]>0?X:Y)[1]++;
    for(int j=0;j<4;j++)if(neg==0||(neg==1&&c[j]<0))w[S.K[k].t[j]]+=s[k];} // direct: direction u in link triangle at that corner
  for(int v=0;v<V;v++){R.sw+=w[v]; int n[5]={0,0,0,0,0}, cc=0; for(auto&T:S.N[v]){int a=0; for(int o=0;o<4;o++){int f[3],k=0;for(int j=0;j<4;j++)if(j!=o)f[k++]=T.t[j]; int D=sg(d4(C[v],C[f[0]],C[f[1]],C[f[2]])); if(!D){R.ok=false;return R;} a+= D*T.eps*(o%2?-1:1)>0;} n[a]++; }
    for(int a=0;a<5;a++)R.N[a]+=n[a]; cc=n[4]-n[0];
    if(w[v]!=cc)bad("w_v is not N4-N0"); if(2*w[v]!=S.m[v]-2-qv[v]+n[1]-n[3])bad("identity at corner"); if(3*w[v]>pv[v]+S.i[v]-1)bad("bound w_v"); if(n[1]>S.d3[v]+2*S.i[v]-2+qv[v])bad("own: N1 at corner"); if(R.q==0&&S.E==V*(V-1)/2&&n[1]>=1)own1++; if(n[1]==S.d3[v]+2*S.i[v]-2+qv[v]&&n[1]>0)own2++; if(3*w[v]==pv[v]+S.i[v]-1&&w[v]>=2)R.wsharp=true;}
  for(int h=0;h<2;h++)if(4*R.d!=R.sw-X[h]+Y[h])bad("pointwise 4d identity"); if(Y[0]+Y[1]>R.q)bad("Y<=q/2");
  R.XY=X[0]-Y[0]; if(8*R.d!=2*F-4*R.q+R.N[1]-R.N[3]-2*R.XY)bad("global identity");
  {int e=0,si=0;for(int x:S.d3)e+=x;for(int x:S.i)si+=x; int rhs=2*F+e-2*V+2*si+R.q; if(8*R.d>rhs)bad("own: E3 bound"); maxgap=max(maxgap,8*R.d-rhs);} if(12*abs(R.d)>2*V*V-7*V)bad("final bound"); if(V>=7&&12*abs(R.d)>S.E+3*V*(V-1)/2-5*V)bad("sharper bound with 3");
  R.slack=(2.0*V*V-7*V)/12-abs(R.d); return R;}
double g(){static normal_distribution<double> n;return n(rng);}
double U(){return (rng()>>11)*0x1.0p-53;}
vector<P4> points(int V,int fam){ vector<P4> p; const double R=100000; auto put=[&](double a,double b,double c,double d){p.push_back({(ll)llround(R*a),(ll)llround(R*b),(ll)llround(R*c),(ll)llround(R*d)});};
  if(fam==0||fam==4){int n=fam==4?max(5,V-1-(int)(rng()%3)):V; for(int i=0;i<n;i++){double a=g(),b=g(),c=g(),d=g(),r=sqrt(a*a+b*b+c*c+d*d);put(a/r,b/r,c/r,d/r);} 
    while((int)p.size()<V){Shape S=build(p); if(!S.ok)return {}; auto&T=S.K[rng()%S.K.size()].t; double z[4]={0,0,0,0}; for(int k:T)for(int j=0;j<4;j++)z[j]+=p[k][j]/R/4; double f=1+0.01*U(); put(z[0]*f,z[1]*f,z[2]*f,z[3]*f);} }
  if(fam==1){for(int i=0;i<V;i++){double t=2*M_PI*(i+0.6*U())/V;put(cos(t),sin(t),cos(2*t),sin(2*t));}}
  if(fam==2){int a=3+rng()%(V-5);for(int i=0;i<V;i++){double t=2*M_PI*(i<a?i/(double)a:(i-a)/(double)(V-a)),e=0.02;double c=cos(t),s=sin(t);if(i<a)put(c,s,e*g(),e*g());else put(e*g(),e*g(),c,s);}}
  if(fam==3){for(int i=0;i<V;i++){double a=g(),b=g(),c=g(),d=g();put(a/3,b/3,c/3,d/3);}}
  if(fam==5){for(int i=0;i<V;i++){double t=2*M_PI*(i+0.3*U())/V,e=0.15;put(cos(t)+e*g(),sin(t)+e*g(),cos(2*t)+e*g(),sin(2*t)+e*g());}}
  return p;}
int main(int c,char**v){
  if(string(v[1])=="cyclic"){ rng.seed(5); printf("V d q X | N0 N1 N2 N3 N4 | bound(2V^2-7V)/12\n"); for(int V=7;V<=atoi(v[2]);V+=2){ vector<P4> p,C; for(ll i=0;i<V;i++){ll t=i-V/2;p.push_back({t,t*t,t*t*t,t*t*t*t}); double a=M_PI*i/V,z=(i%2?-1:1)*1e7; C.push_back({llround(z*cos(a)),llround(z*sin(a)),llround(z*cos(3*a)),llround(z*sin(3*a))});}
      Shape S=build(p); if(!S.ok){puts(S.why.c_str());return 1;} Res R=analyse(S,C); if(!R.ok){puts("degenerate");continue;} printf("%d %d %d %d | %d %d %d %d %d | %.2f  (V-1)(V-3)/8=%d\n",V,R.d,R.q,R.XY,R.N[0],R.N[1],R.N[2],R.N[3],R.N[4],(2.*V*V-7*V)/12,(V-1)*(V-3)/8);fflush(stdout);} return nviol>0; }
  rng.seed(atoi(v[1])); int want=atoi(v[2]),steps=atoi(v[3]); map<int,array<int,8>> st; map<int,double> ms; int sharp=0; long maps=0; map<string,int> rej; map<int,int> crit;
  for(int done=0;done<want;){int V=6+rng()%5,fam=rng()%6; auto p=points(V,fam); if(p.empty())continue; Shape S=build(p); if(!S.ok){rej[S.why]++;continue;} done++; crit[S.maxcrit]++;
    auto&a=st[V]; a[0]++; if(S.E==V*(V-1)/2)a[1]++;
    vector<P4> C(V); for(auto&x:C)x=rnd(1000); int cur=-1; Res R;
    auto look=[&](const vector<P4>&D){Res r=analyse(S,D); if(r.ok){maps++; a[2]=max(a[2],r.d);a[3]=min(a[3],r.d);a[4]=max(a[4],r.q); if(r.q&&r.p)a[5]++; if(!ms.count(V)||r.slack<ms[V])ms[V]=r.slack; sharp+=r.wsharp;} return r;};
    look(C); int sgn=rng()%2?1:-1; cur=-99; for(int k=0;k<steps;k++){auto D=C; int j=rng()%V; if(rng()%3)D[j]=rnd(1000); else for(auto&x:D[j])x+=(ll)(rng()%601)-300; int d; if(!degree(S,D,d))continue; if(sgn*d>=cur){if(sgn*d>cur||k%40==0){look(D);} cur=sgn*d;C=D;}}
    look(C);}
  for(auto&x:rej)printf("rejected (%s): %d\n",x.first.c_str(),x.second); puts("V: shapes, all-edges shapes, max d, min d, max q, maps with mixed signs, smallest slack to (2V^2-7V)/12");
  for(auto&x:st)printf("%d: %d %d %d %d %d %d %.3f\n",x.first,x.second[0],x.second[1],x.second[2],x.second[3],x.second[4],x.second[5],ms[x.first]);
  for(auto&x:crit)printf("shapes where a missing edge is inner for at most %d corners: %d\n",x.first,x.second);
  printf("own: all-edges same-sign corners with N1>0: %ld, corner bound sharp %ld, largest 8d-rhs %d\n",own1,own2,maxgap); printf("maps checked %ld, maps with a corner where the w_v bound is sharp and w_v>=2: %d, violations %ld\n",maps,sharp,nviol); return nviol>0;}
