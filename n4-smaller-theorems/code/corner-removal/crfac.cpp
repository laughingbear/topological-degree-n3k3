// cr.cpp -- search for convex shapes in 4-space with all edges present (every two corners joined) and many
// edges that do not lie in exactly 4 tetrahedra (beta = number of such edges).  Brief P761, searches A and B.
//
// A corner is a vector of unit length in 5 coordinates (a point of 4-space with a positive scale factor; the shape is
// the cone over it).  A tetrahedron on the surface has a normal n with n.v > 0 for all other corners.  A new corner x
// "sees" the tetrahedron when n.x < 0.
// One move: take corner x out (the tetrahedra that fill the hole are read off the picture around x), walk once around a
// circle through the old x, and cross the hyperplanes of all tetrahedra one after the other.  At every crossing the set
// of seen tetrahedra changes by one, so the number of missing edges and the count of edges by degree are kept up to
// date.  All cells of the circle that give a shape with all edges are collected; the new place is drawn from them.
//
// Rounded numbers.  Every kept position has all determinants (unit vectors) above TOL.  Finds are checked with whole
// numbers by other programs.
//
// usage:  cr anneal V seconds seed T0 T1 obj outfile [startfile]     search B at fixed V (start: cyclic or file)
//         cr grow   V0 V1 seconds_per_size seed T0 T1 obj outprefix [startfile]   search A + B: add the best new corner,
//                                                            then anneal, size after size
//         cr stat   file                                     counts for every shape in a file
//         cr list12 file n                                   read a list "k: [[a/b,...],...]" and print beta of all
// obj: 0 beta;  1 edges of degree 4 (and half of degree 6) as few as possible;  2 smallest removal cost as large as possible
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <random>
#include <chrono>
#include <map>
#include <string>
using namespace std;
#ifndef REAL
#define REAL double
#endif
#ifdef QUAD
typedef __float128 R;
#else
typedef REAL R;
#endif
#ifndef TOL
#define TOL 2e-13
#endif
const int MX = 100;
typedef array<R,5> Vec;
struct Tet { int a[4]; R n[5]; };
typedef mt19937_64 Rng;
static double now(){ static auto t0=chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }
static R dot(const R*n,const Vec&x){ return n[0]*x[0]+n[1]*x[1]+n[2]*x[2]+n[3]*x[3]+n[4]*x[4]; }
static void unit(Vec&x){ R s=0; for(R c:x) s+=c*c; s=1/sqrtl(s); for(R&c:x) c*=s; }

struct Shape {
  int V=0; vector<Vec> v; vector<Tet> f; int deg[MX][MX];
  // normal of the four corners (sizes of determinants with unit vectors), sign chosen later
  void normal(Tet&t) const {
    const Vec&A=v[t.a[0]],&B=v[t.a[1]],&C=v[t.a[2]],&D=v[t.a[3]];
    R p[5][5],q[5][5];
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){p[i][j]=A[i]*B[j]-A[j]*B[i];q[i][j]=C[i]*D[j]-C[j]*D[i];}
    static const int o[5][4]={{1,2,3,4},{0,2,3,4},{0,1,3,4},{0,1,2,4},{0,1,2,3}};
    for(int k=0;k<5;k++){int a=o[k][0],b=o[k][1],c=o[k][2],d=o[k][3];
      R m=p[a][b]*q[c][d]-p[a][c]*q[b][d]+p[a][d]*q[b][c]+p[b][c]*q[a][d]-p[b][d]*q[a][c]+p[c][d]*q[a][b];
      t.n[k]=(k&1)?-m:m;}
  }
  void orient(Tet&t,int w){ if(dot(t.n,v[w])<0) for(R&c:t.n) c=-c; }
  void degrees(){ for(int i=0;i<V;i++)for(int j=0;j<V;j++)deg[i][j]=0;
    for(auto&t:f)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){deg[t.a[i]][t.a[j]]++;deg[t.a[j]][t.a[i]]++;} }
  // full rebuild from the points, corner by corner; returns false when a determinant is too small
  bool build(){
    f.clear(); if(V<5) return false;
    for(int k=0;k<5;k++){Tet t;int m=0;for(int i=0;i<5;i++)if(i!=k)t.a[m++]=i;normal(t);orient(t,k);if(fabsl(dot(t.n,v[k]))<TOL)return false;f.push_back(t);}
    for(int x=5;x<V;x++) if(!insert_general(x)) return false;
    degrees(); return true;
  }
  bool insert_general(int x){
    map<array<int,3>,pair<int,int>> tri; vector<Tet> keep; int seen=0;
    for(auto&t:f){ R d=dot(t.n,v[x]); if(fabsl(d)<TOL) return false;
      if(d>0){keep.push_back(t);continue;} seen++;
      for(int k=0;k<4;k++){array<int,3>e;int m=0;for(int i=0;i<4;i++)if(i!=k)e[m++]=t.a[i];sort(e.begin(),e.end());auto&r=tri[e];r.first++;r.second=t.a[k];} }
    if(!seen) return true;                 // x inside: caught later by the edge count
    if(keep.empty()) return false;
    // inner corner for orientation: sum of the first five corners
    Vec c={0,0,0,0,0}; for(int i=0;i<5;i++)for(int k=0;k<5;k++)c[k]+=v[i][k];
    for(auto&kv:tri) if(kv.second.first==1){Tet t;t.a[0]=kv.first[0];t.a[1]=kv.first[1];t.a[2]=kv.first[2];t.a[3]=x;normal(t);
      if(dot(t.n,c)<0)for(R&q:t.n)q=-q; keep.push_back(t);}
    f.swap(keep); return true;
  }
  bool full() const { if((int)f.size()!=V*(V-3)/2) return false; for(int i=0;i<V;i++)for(int j=i+1;j<V;j++)if(!deg[i][j])return false; return true; }
  R margin() const { R m=1; for(auto&t:f)for(int i=0;i<V;i++){ if(i==t.a[0]||i==t.a[1]||i==t.a[2]||i==t.a[3])continue; m=min(m,dot(t.n,v[i])); } return m; }
  int beta() const { int b=0; for(int i=0;i<V;i++)for(int j=i+1;j<V;j++)b+=deg[i][j]!=4; return b; }
  // tetrahedra filling the hole when x is taken out: peel corners with three neighbours off the triangulated sphere around x
  bool hole(int x, vector<array<int,4>>&D) const {
    static thread_local bool adj[MX][MX]; int dg[MX]; for(int i=0;i<V;i++){dg[i]=0;for(int j=0;j<V;j++)adj[i][j]=false;}
    for(auto&t:f){int k=-1;for(int i=0;i<4;i++)if(t.a[i]==x)k=i; if(k<0)continue; int b[3],m=0;for(int i=0;i<4;i++)if(i!=k)b[m++]=t.a[i];
      for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(!adj[b[i]][b[j]]){adj[b[i]][b[j]]=adj[b[j]][b[i]]=true;dg[b[i]]++;dg[b[j]]++;}}
    D.clear(); int left=V-1; bool gone[MX]; for(int i=0;i<V;i++)gone[i]=(i==x);
    vector<int> st; for(int i=0;i<V;i++)if(!gone[i]&&dg[i]==3)st.push_back(i);
    while(left>4){ if(st.empty())return false; int u=st.back();st.pop_back(); if(gone[u]||dg[u]!=3)continue;
      array<int,4>q;q[0]=u;int m=1;for(int j=0;j<V;j++)if(adj[u][j]&&!gone[j])q[m++]=j; if(m!=4)return false; D.push_back(q);
      gone[u]=true;left--;for(int k=1;k<4;k++){adj[u][q[k]]=adj[q[k]][u]=false;if(--dg[q[k]]==3)st.push_back(q[k]);} }
    array<int,4>q;int m=0;for(int i=0;i<V;i++)if(!gone[i])q[m++]=i; if(m!=4)return false; D.push_back(q);
    return (int)D.size()==V-4;
  }
  // new normals for the known tetrahedra after a linear change; false if some corner is too close to a hyperplane
  bool refresh(){ for(auto&t:f){ normal(t); R b=0; for(int i=0;i<V;i++){ if(i==t.a[0]||i==t.a[1]||i==t.a[2]||i==t.a[3])continue; R d=dot(t.n,v[i]); if(fabsl(d)>fabsl(b))b=d; } if(b<0)for(R&c:t.n)c=-c; } return margin()>TOL; }
  // change of beta when x is taken out
  int cost(int x) const { vector<array<int,4>>D; if(!hole(x,D))return -999; static thread_local int s[MX][MX]; for(auto&q:D)for(int i=0;i<4;i++)for(int j=0;j<4;j++)s[q[i]][q[j]]=0;
    for(auto&q:D)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)s[q[i]][q[j]]++;
    int c=0; for(int u=0;u<V;u++)if(u!=x)c+=deg[x][u]!=4;
    for(auto&q:D)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){int a=q[i],b=q[j];if(s[a][b]>0){int d=deg[a][b];int e=d-2+s[a][b];c+=(d!=4)-(e!=4);s[a][b]=s[b][a]=0;}}
    return c; }
  // linear change of coordinates that spreads the unit vectors evenly (helps rounding); shape unchanged
  void spread(){
    for(int it=0;it<30;it++){ R M[5][5]={}; for(auto&x:v)for(int i=0;i<5;i++)for(int j=0;j<5;j++)M[i][j]+=x[i]*x[j]*5/V;
      R L[5][5]={}; bool ok=true; for(int i=0;i<5;i++)for(int j=0;j<=i;j++){R s=M[i][j];for(int k=0;k<j;k++)s-=L[i][k]*L[j][k];if(i==j){if(s<1e-14){ok=false;s=1e-14;}L[i][i]=sqrtl(s);}else L[i][j]=s/L[j][j];}
      if(!ok) return;
      for(auto&x:v){Vec y;for(int i=0;i<5;i++){R s=x[i];for(int k=0;k<i;k++)s-=L[i][k]*y[k];y[i]=s/L[i][i];}unit(y);x=y;} }
  }
};

struct Walker {
  Shape Q;                // shape without the moving corner (index V-1 is free)
  int m;                  // corners of Q
  double W[MX+2];         // value of an edge by its degree
  int vdeg[MX];
  vector<R> A,B;          // n.x and n.d
  struct Cell{ R lo,hi; int miss; double val; };
  vector<Cell> cells; vector<pair<R,int>> ev; vector<char> seen;
  int vs[MX]; int es[MX][MX];
  void prepare(){ m=Q.V; Q.degrees(); for(int i=0;i<m;i++)vdeg[i]=0; for(auto&t:Q.f)for(int k=0;k<4;k++)vdeg[t.a[k]]++; }
  inline double wx(int u){ return W[2+vs[u]]; }
  inline double we(int a,int b){ int e=es[a][b],d=Q.deg[a][b]; return e==0?W[d]:(e<d?W[d-e+2]:0); }
  // walk once around the circle cos(th) x + sin(th) d
  void sweep(const Vec&x,const Vec&d,int maxmiss){
    int F=Q.f.size(); ev.clear(); seen.assign(F,0); cells.clear();
    for(int i=0;i<m;i++){vs[i]=0;for(int j=0;j<m;j++)es[i][j]=0;}
    const R PI=acosl(-1.0L);
    for(int i=0;i<F;i++){ R a=dot(Q.f[i].n,x),b=dot(Q.f[i].n,d); if(a<0){seen[i]=1;auto&t=Q.f[i];for(int k=0;k<4;k++){vs[t.a[k]]++;for(int l=0;l<4;l++)if(l!=k)es[t.a[k]][t.a[l]]++;}}
      R th=atan2l(-(long double)a,(long double)b); if(th<0)th+=PI; if(th>=PI)th-=PI; ev.push_back({th,i}); }
    sort(ev.begin(),ev.end());
    int miss=0; double val=0;
    for(int u=0;u<m;u++){ if(vs[u]==0||vs[u]==vdeg[u])miss++; else val+=wx(u); for(int w=u+1;w<m;w++){ if(Q.deg[u][w]&&es[u][w]==Q.deg[u][w])miss++; else val+=we(u,w);} }
    R last=0; int n=ev.size();
    for(int r=0;r<2*n;r++){ R th=ev[r%n].first+(r>=n?PI:0); int i=ev[r%n].second;
      if(miss<=maxmiss&&th>last) cells.push_back({last,th,miss,val});
      last=th; auto&t=Q.f[i]; int s=seen[i]?-1:1; seen[i]^=1;
      for(int k=0;k<4;k++){int u=t.a[k]; if(vs[u]==0||vs[u]==vdeg[u])miss--; else val-=wx(u); vs[u]+=s; if(vs[u]==0||vs[u]==vdeg[u])miss++; else val+=wx(u);}
      for(int k=0;k<4;k++)for(int l=k+1;l<4;l++){int a=t.a[k],b=t.a[l];int D=Q.deg[a][b]; if(es[a][b]==D)miss--; else val-=we(a,b); es[a][b]+=s;es[b][a]+=s; if(es[a][b]==D)miss++; else val+=we(a,b);} }
    if(miss<=maxmiss) cells.push_back({last,2*PI,miss,val});
  }
  bool goodplace(const Vec&x){ for(auto&t:Q.f) if(fabsl(dot(t.n,x))<TOL) return false; return true; }
};
static Vec gauss(Rng&g){ normal_distribution<double> N; Vec d; for(R&c:d)c=N(g); unit(d); return d; }
static double U(Rng&g){ return uniform_real_distribution<double>()(g); }
static Vec direction(const Shape&Q,const Vec&x,Rng&g){
  double r=U(g); if(r<0.4) return gauss(g);
  double eps=pow(10,-6*U(g)); Vec e=gauss(g); int m=Q.V; int i=g()%m,j=g()%m; Vec d;
  if(r<0.7) for(int k=0;k<5;k++)d[k]=Q.v[i][k]+eps*e[k];                       // towards another corner
  else if(r<0.85){ double s=U(g); for(int k=0;k<5;k++)d[k]=s*Q.v[i][k]+(1-s)*Q.v[j][k]+eps*e[k]; }  // towards an edge
  else for(int k=0;k<5;k++)d[k]=Q.v[i][k]-Q.v[j][k]+eps*e[k];                  // parallel to an edge
  unit(d); return d;
}
static bool takeout(const Shape&P,int x,Shape&Q){   // Q = P without x; last corner of P takes the free number
  vector<array<int,4>>D; if(!P.hole(x,D)) return false; int V=P.V; Q.V=V-1; Q.v.assign(P.v.begin(),P.v.end()-1); if(x<V-1)Q.v[x]=P.v[V-1];
  auto nm=[&](int a){return a==V-1?x:a;}; Q.f.clear();
  for(auto&t:P.f){ if(t.a[0]==x||t.a[1]==x||t.a[2]==x||t.a[3]==x)continue; Tet s=t; for(int k=0;k<4;k++)s.a[k]=nm(t.a[k]); Q.f.push_back(s);}
  for(auto&q:D){Tet s;for(int k=0;k<4;k++)s.a[k]=nm(q[k]);Q.normal(s);
    // every corner of Q outside q is on the inner side: use the one with the largest determinant
    R b=0;for(int i=0;i<V-1;i++){ if(i==s.a[0]||i==s.a[1]||i==s.a[2]||i==s.a[3])continue; R d=dot(s.n,Q.v[i]);if(fabsl(d)>fabsl(b))b=d;} if(b<0)for(R&c:s.n)c=-c; if(fabsl(b)<TOL)return false; Q.f.push_back(s);}
  return true;
}
static bool putin(const Shape&Q,const Vec&x,Shape&P){ P.V=Q.V+1; P.v=Q.v; P.v.push_back(x); P.f=Q.f; if(!P.insert_general(P.V-1))return false; P.degrees(); return P.full(); }
static void setW(double*W,int obj){ for(int d=0;d<=MX+1;d++){ if(obj==1) W[d]=(d==4?0:d==6?0.5:1); else W[d]=(d!=4);} }
static double value(const Shape&P,const double*W){ double s=0; for(int i=0;i<P.V;i++)for(int j=i+1;j<P.V;j++)s+=W[P.deg[i][j]]; return s; }

static void writeshape(FILE*o,const Shape&P,const char*tag){ // whole numbers: unit vectors times 2^60
  vector<int> c; for(int x=0;x<P.V;x++)c.push_back(P.cost(x)); sort(c.begin(),c.end());
  int E3=0,E4=0,E6=0,mx=0; for(int i=0;i<P.V;i++)for(int j=i+1;j<P.V;j++){int d=P.deg[i][j];E3+=d==3;E4+=d==4;E6+=d==6;mx=max(mx,d);}
  int b=P.beta(); fprintf(o,"SHAPE V %d beta %d share %.4f c %d %d %d E3 %d E4 %d E6 %d maxdeg %d margin %.2e tag %s\n",P.V,b,b/(P.V*(P.V-1)/2.0),c[0],c[c.size()/2],c.back(),E3,E4,E6,mx,(double)P.margin(),tag);
#ifdef QUAD
  const int BITS=112;
#else
  const int BITS=60;
#endif
  for(auto&x:P.v){ for(int k=0;k<5;k++){ R z=x[k]; for(int b=0;b<BITS;b++)z*=2; __int128 n=(__int128)(z<0?z-(R)0.5:z+(R)0.5); bool neg=n<0; if(neg)n=-n; char buf[64]; int p=63; buf[p]=0; if(!n)buf[--p]='0'; while(n){buf[--p]='0'+(int)(n%10);n/=10;} fprintf(o,"%s%s ",neg?"-":"",buf+p); } fprintf(o,"\n"); } fflush(o); }
static bool parse5(char*q,Vec&x){ for(int k=0;k<5;k++){ while(*q==' ')q++; bool neg=*q=='-'; if(neg)q++; if(!isdigit(*q))return false; R z=0; while(isdigit(*q)){z=z*10+(*q-'0');q++;} x[k]=neg?-z:z; } unit(x); return true; }
static vector<Shape> readshapes(const char*fn){ vector<Shape> out; FILE*i=fopen(fn,"r"); if(!i){fprintf(stderr,"no file %s\n",fn);exit(1);} char line[4096];
  while(fgets(line,4096,i)){ int V; if(sscanf(line,"SHAPE V %d",&V)!=1)continue; Shape P;P.V=V; for(int a=0;a<V;a++){ if(!fgets(line,4096,i))break; Vec x; if(!parse5(line,x))break; P.v.push_back(x);} if((int)P.v.size()==V)out.push_back(P);} fclose(i); return out; }
static Shape cyclic(int V,Rng&g){ Shape P;P.V=V; for(int i=0;i<V;i++){double t=2*M_PI*(i+0.3*U(g))/V;P.v.push_back({(R)1,(R)cos(t),(R)sin(t),(R)cos(2*t),(R)sin(2*t)});unit(P.v.back());} return P; }

// same tetrahedra, better numbers: small moves of one corner that keep every sign and make the small determinants larger
static double thin(const Shape&P){ double s=0; for(auto&t:P.f)for(int i=0;i<P.V;i++){ if(i==t.a[0]||i==t.a[1]||i==t.a[2]||i==t.a[3])continue; double d=dot(t.n,P.v[i]); if(!(d>0))return 1e300; s+=pow(d,-0.25); } return s; }
static void relax(Shape&P,double secs,Rng&g){ double t0=now(); vector<double> step(P.V,1e-2); double cur=thin(P); long it=0; Shape N;
  while(now()-t0<secs){ if(++it%(40*P.V)==0){ N=P; N.spread(); if(N.refresh()){double c=thin(N); if(c<cur*1.0){P=N;cur=c;}} }
    int x=g()%P.V; Vec old=P.v[x]; vector<Tet> keep; Vec e=gauss(g); double h=step[x]*pow(10,-1.0*U(g)); 
    if(U(g)<0.3){int j=g()%P.V;for(int k=0;k<5;k++)e[k]=(g()&1?1:-1)*P.v[j][k]+0.1*e[k];}
    for(int k=0;k<5;k++)P.v[x][k]=old[k]+h*e[k]; unit(P.v[x]); keep=P.f; bool ok=true;
    for(auto&t:P.f){ if(t.a[0]!=x&&t.a[1]!=x&&t.a[2]!=x&&t.a[3]!=x){ if(dot(t.n,P.v[x])<=0){ok=false;break;} continue; } R o[5]; for(int k=0;k<5;k++)o[k]=t.n[k]; P.normal(t); R z=0; for(int k=0;k<5;k++)z+=o[k]*t.n[k]; if(z<0)for(R&c:t.n)c=-c; }
    double c=ok?thin(P):1e300; if(c<cur){cur=c;step[x]=min(1.0,step[x]*1.5);} else {P.v[x]=old;P.f=keep;step[x]=max(1e-9,step[x]*0.85);} } }

struct Stats{ long moves=0,acc=0,bad=0; double cellsum=0,validsum=0; };
// one move on P at temperature T; obj 2 handled by the caller through mincost
// The corner taken out may pass through places with up to MAXM missing edges (weight exp(-MU) for each); the move ends
// at the first place without missing edges, or is given up after SUB circles.
static double MU=1.0; static int MAXM=2, SUB=40;
static bool move(Shape&P,Walker&w,double T,Rng&g,Stats&S,double&cur){
  int V=P.V,x=g()%V; Vec pos=P.v[x]; S.moves++;
  if(!takeout(P,x,w.Q)){S.bad++;return false;} w.prepare(); double val=0; int left=0;
  for(int sub=0;sub<SUB;sub++){
    Vec old=pos; Vec d=direction(w.Q,old,g); R p=0;for(int k=0;k<5;k++)p+=d[k]*old[k]; for(int k=0;k<5;k++)d[k]-=p*old[k]; unit(d);
    w.sweep(old,d,MAXM); S.cellsum+=2*w.Q.f.size(); if(w.cells.empty())continue; S.validsum+=1;
    double mxv=-1e300; auto en=[&](const Walker::Cell&c){return c.val/T-MU*c.miss;}; for(auto&c:w.cells)mxv=max(mxv,en(c)); double tot=0; for(auto&c:w.cells)tot+=exp(en(c)-mxv);
    double r=U(g)*tot; size_t i=0; for(;i+1<w.cells.size();i++){r-=exp(en(w.cells[i])-mxv);if(r<=0)break;}
    auto&c=w.cells[i]; R th=c.lo+(c.hi-c.lo)*(R)(0.25+0.5*U(g)); Vec y; for(int k=0;k<5;k++)y[k]=cosl(th)*old[k]+sinl(th)*d[k]; unit(y);
    if(!w.goodplace(y))continue; pos=y; if(c.miss){left=1;continue;} if(left||sub>=3){val=c.val;left=2;break;} val=c.val; if(sub>=3)break; }
  if(left!=2) { S.bad++; return false; }
  static thread_local Shape N; if(!putin(w.Q,pos,N)){S.bad++;return false;}
  cur=value(N,w.W); P=N; S.acc++; return true;
}
static double mincost(const Shape&P){ vector<int>c; for(int x=0;x<P.V;x++)c.push_back(P.cost(x)); sort(c.begin(),c.end()); return c[0]+0.05*(c[1]+c[2]+c[3]); }

static Shape bestU; static double bestUv=-1;   // best shape seen that has an edge in V-2 tetrahedra (needed to add a corner)
static bool longedge(const Shape&P){ for(int i=0;i<P.V;i++)for(int j=i+1;j<P.V;j++)if(P.deg[i][j]==P.V-2)return true; return false; }
static Shape anneal(Shape P,double secs,Rng&g,double T0,double T1,int obj,Shape&bestbeta,Stats&S){
  Walker w; setW(w.W,obj==1?1:0); double t0=now(); double cur=value(P,w.W); double curC=obj==2?mincost(P):0; Shape best=P; double bv=obj==2?curC:cur; long it=0; double T=T0;
  while(true){ if((it&15)==0){double u=(now()-t0)/secs; if(u>=1)break; T=T0*pow(T1/T0,u);} it++;
    if(it%2000==0){ Shape N=P; N.spread(); if(N.refresh()) P=N; cur=value(P,w.W); if(obj==2)curC=mincost(P);}
    if(obj==2){ static thread_local Shape K; K=P; double z; if(!move(P,w,T*20,g,S,z))continue; double c=mincost(P); if(c>=curC||U(g)<exp((c-curC)/T)){curC=c;} else {P=K;continue;} if(curC>bv){bv=curC;best=P;} }
    else { if(!move(P,w,T,g,S,cur))continue; if(cur>bv){bv=cur;best=P;} }
    if(obj!=2&&cur>bestUv&&longedge(P)){bestUv=cur;bestU=P;}
    if(P.beta()>bestbeta.beta()||bestbeta.V!=P.V) bestbeta=P;
  }
  return best;
}
// first place for one more corner: walk on circles, few missing edges first
static bool addcorner(const Shape&P,Rng&g,double secs,int obj,double T,Shape&out){
  Walker w; setW(w.W,obj==1?1:0); w.Q=P; w.prepare(); double t0=now(); bool got=false; double bv=-1; long placed=0; vector<pair<int,int>> uni; for(int i=0;i<P.V;i++)for(int j=i+1;j<P.V;j++)if(P.deg[i][j]==P.V-2)uni.push_back({i,j});
  while(now()-t0<secs){ Vec x; int i=g()%P.V; Vec e=gauss(g); double eps=pow(10,-5*U(g)); for(int k=0;k<5;k++)x[k]=P.v[i][k]+eps*e[k]; unit(x); int curm=99;
    if(!uni.empty()&&U(g)<0.8){ // place given by P652: next to an edge in V-2 tetrahedra, signs (+, s, -s, t, -t)
      auto e2=uni[g()%uni.size()]; int c1=e2.first,c2=e2.second; if(g()&1)swap(c1,c2); int q[3]; for(int z=0;z<3;z++){bool bad;do{q[z]=g()%P.V;bad=q[z]==c1||q[z]==c2;for(int y=0;y<z;y++)bad|=q[y]==q[z];}while(bad);}
      R dl=pow(10,-0.5-3.0*U(g)); int s1=g()&1?1:-1,s2=g()&1?1:-1; for(int k=0;k<5;k++)x[k]=P.v[c1][k]+s1*dl*P.v[c2][k]-s1*dl*dl*P.v[q[0]][k]+s2*dl*dl*dl*P.v[q[1]][k]-s2*dl*dl*dl*dl*P.v[q[2]][k]; unit(x);
      if(!w.goodplace(x))continue; Shape N; if(putin(P,x,N)){ double z=value(N,w.W); placed++; if(z>bv){bv=z;out=N;got=true;} } }
    for(int it=0;it<200&&now()-t0<secs;it++){ Vec d=direction(w.Q,x,g); R p=0;for(int k=0;k<5;k++)p+=d[k]*x[k]; for(int k=0;k<5;k++)d[k]-=p*x[k]; unit(d); w.sweep(x,d,P.V); if(w.cells.empty())continue;
      int mm=999; for(auto&c:w.cells)mm=min(mm,c.miss); double tot=0,mxv=-1e300; auto en=[&](Walker::Cell&c){return mm==0?(c.miss?-1e9:c.val/T):-(double)c.miss*3;};
      for(auto&c:w.cells)mxv=max(mxv,en(c)); for(auto&c:w.cells)tot+=exp(en(c)-mxv); double r=U(g)*tot; size_t j=0; for(;j+1<w.cells.size();j++){r-=exp(en(w.cells[j])-mxv);if(r<=0)break;}
      auto&c=w.cells[j]; R th=(c.lo+c.hi)/2; Vec y; for(int k=0;k<5;k++)y[k]=cosl(th)*x[k]+sinl(th)*d[k]; unit(y); if(!w.goodplace(y))continue; x=y; curm=c.miss;
      if(curm==0&&c.val>bv){ Shape N; if(putin(P,y,N)){bv=c.val;out=N;got=true;} } } }
  if(getenv("SHOW"))fprintf(stderr,"long edges %d, places from the recipe %ld, best %.0f\n",(int)uni.size(),placed,bv); return got;
}
int main(int argc,char**argv){ if(getenv("MU"))MU=atof(getenv("MU")); if(getenv("MAXM"))MAXM=atoi(getenv("MAXM")); if(getenv("SUB"))SUB=atoi(getenv("SUB"));
  if(argc<3){fprintf(stderr,"see the head of the file\n");return 1;} string mode=argv[1];
  if(mode=="anneal"){ int V=atoi(argv[2]);double secs=atof(argv[3]);Rng g(atoll(argv[4]));double T0=atof(argv[5]),T1=atof(argv[6]);int obj=atoi(argv[7]);
    Shape P; if(argc>9){auto L=readshapes(argv[9]);P=L[g()%L.size()];V=P.V;} else P=cyclic(V,g); if(!P.build()||!P.full()){fprintf(stderr,"start is no shape with all edges\n");return 1;}
    P.spread(); if(!P.build()||!P.full()){fprintf(stderr,"start fails after spreading\n");return 1;} int b0=P.beta(); Shape bb=P; Stats S; Shape B=anneal(P,secs,g,T0,T1,obj,bb,S);
    B.build(); printf("V %d start beta %d best %d (largest beta seen %d) mincost %d moves %ld accepted %ld bad %ld valid cells per circle %.1f of %.0f\n",V,b0,B.beta(),bb.beta(),(int)mincost(B),S.moves,S.acc,S.bad,S.validsum/max(1L,S.moves),S.cellsum/max(1L,S.moves));
    FILE*o=fopen(argv[8],"a"); char tag[200]; snprintf(tag,200,"anneal_obj%d_seed%s",obj,argv[4]); writeshape(o,B,tag); if(obj!=0||bb.beta()>B.beta()){bb.build();writeshape(o,bb,"largest_beta_seen");} fclose(o); }
  else if(mode=="grow"){ int V0=atoi(argv[2]),V1=atoi(argv[3]);double secs=atof(argv[4]);Rng g(atoll(argv[5]));double T0=atof(argv[6]),T1=atof(argv[7]);int obj=atoi(argv[8]); string pre=argv[9];
    Shape P; if(argc>10){auto L=readshapes(argv[10]);P=L[g()%L.size()];V0=P.V;} else P=cyclic(V0,g); if(!P.build()||!P.full())return 1; P.spread();P.build();
    for(int V=V0;V<=V1;V++){ if(V>V0){ Shape N; R m0=P.margin(); relax(P,max(1.0,secs*0.15*(V/20.0)*(V/20.0)),g); if(bestUv>0&&bestU.V==V-1)relax(bestU,max(1.0,secs*0.15*(V/20.0)*(V/20.0)),g); if(getenv("SHOW"))fprintf(stderr,"relax: margin %.1e to %.1e, beta %d\n",(double)m0,(double)P.margin(),P.beta()); bool ok=addcorner(P,g,max(1.0,secs*0.1),obj,T1,N);
        if(bestUv>0&&bestU.V==V-1){ Shape N2; if(addcorner(bestU,g,max(1.0,secs*0.1),obj,T1,N2)&&(!ok||N2.beta()>N.beta())){N=N2;ok=true;} }
        for(int tr=0;tr<5&&!ok;tr++){ Shape bk=P; Stats S0; bestUv=-1; anneal(P,max(1.5,secs*0.3),g,1.0+tr,0.7,obj,bk,S0); if(bestUv>0){ relax(bestU,max(1.0,secs*0.3*(V/20.0)*(V/20.0)),g); ok=addcorner(bestU,g,max(1.0,secs*0.1),obj,T1,N); if(ok)printf("V %d: corner added after moving away to a shape with beta %d\n",V,bestU.beta()); } }
        if(!ok){printf("V %d: no place found for a new corner\n",V);return 0;} P=N; P.spread(); if(!P.refresh())P=N; }
      int b1=P.beta(); bestUv=-1; Shape bb=P; Stats S; double sc=secs*(V/20.0)*(V/20.0); Shape B=anneal(P,sc,g,T0,T1,obj,bb,S); vector<int>c;for(int x=0;x<V;x++)c.push_back(B.cost(x));sort(c.begin(),c.end());
      printf("V %d after adding %d best %d 8V-45 %d share %.3f cheapest %d dearest %d moves %ld acc %ld bad %ld margin %.1e\n",V,b1,B.beta(),8*V-45,B.beta()/(V*(V-1)/2.0),c[0],c.back(),S.moves,S.acc,S.bad,(double)B.margin()); fflush(stdout);
      FILE*o=fopen((pre+".txt").c_str(),"a"); char tag[200]; snprintf(tag,200,"grow_obj%d_seed%s",obj,argv[5]); writeshape(o,B,tag); fclose(o); P=B; } }
  else if(mode=="fac"){ for(auto&P:readshapes(argv[2])){ if(!P.build()||!P.full())continue; printf("%d %d",P.V,(int)P.f.size()); for(auto&t:P.f)for(int k=0;k<4;k++)printf(" %d",t.a[k]); printf("\n"); } }
  else if(mode=="stat"){ for(auto&P:readshapes(argv[2])){ bool ok=P.build()&&P.full(); if(!ok){printf("NOT a shape with all edges (rounded numbers)\n");continue;} writeshape(stdout,P,"stat"); } }
  else if(mode=="list12"){ // rational coordinates; prints: index beta mincost E3 E4 E6
    static char buf[1<<16]; FILE*i=strcmp(argv[2],"-")?fopen(argv[2],"r"):stdin; long n=0; while(fgets(buf,sizeof buf,i)){ char*q=strchr(buf,':'); if(!q)continue; long k=atol(buf); vector<long double> z; q++; while(*q){ while(*q&&!(isdigit(*q)||*q=='-'))q++; if(!*q)break; long double a=strtold(q,&q); if(*q=='/'){q++;long double b=strtold(q,&q);a/=b;} z.push_back(a);} Shape P;P.V=z.size()/4; for(int a=0;a<P.V;a++){Vec x={(R)1,(R)z[4*a],(R)z[4*a+1],(R)z[4*a+2],(R)z[4*a+3]};unit(x);P.v.push_back(x);} n++;
      if(!P.build()||!P.full()){P.spread(); if(!P.build()||!P.full()){printf("%ld FAIL\n",k);continue;}} int E3=0,E4=0,E6=0; for(int a=0;a<P.V;a++)for(int b=a+1;b<P.V;b++){int d=P.deg[a][b];E3+=d==3;E4+=d==4;E6+=d==6;} int mc=999,Mc=-999;for(int x=0;x<P.V;x++){int c=P.cost(x);mc=min(mc,c);Mc=max(Mc,c);} int b=P.beta(); printf("%ld %d %d %d %d %d %d\n",k,b,mc,Mc,E3,E4,E6);
      if(argc>3&&b>=atoi(argv[3])){FILE*o=fopen(argv[4],"a");char tag[60];snprintf(tag,60,"list_%ld",k);writeshape(o,P,tag);fclose(o);} } fprintf(stderr,"%ld shapes\n",n); }
}
