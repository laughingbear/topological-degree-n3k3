// max degree of vertex maps from stacked 2-spheres to the 2-sphere (hill climbing on vectors in R^3, degree counted exactly by sign tests in long double)
// usage: stacked m seconds seed treetype(0 random,1 full 4-ary-like, 2 path)
#include <bits/stdc++.h>
using namespace std; typedef long double ld; mt19937_64 R;
struct V3{ld x,y,z;}; ld det3(V3 a,V3 b,V3 c){return a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x);}
int main(int argc,char**argv){int m=atoi(argv[1]);double T=atof(argv[2]);R.seed(atoi(argv[3]));int tt=atoi(argv[4]);
 normal_distribution<double> N(0,1); auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int bestall=-99; long rounds=0;
 while(el()<T){ rounds++;
  // build stacked sphere: list of oriented triangles; start tetrahedron 0123
  vector<array<int,3>> tri={{0,2,1},{0,1,3},{0,3,2},{1,2,3}}; // outward orientation of a tetrahedron
  vector<int> lastnew; int n=4;
  while(n<m){ int k;
    if(tt==1){ // stack on a triangle with no ear-apex (prefer faces of the newest tetrahedra not containing an apex): full 4-ary like
      vector<int> cand; for(int i=0;i<(int)tri.size();i++){bool ok=true; for(int a: tri[i]) for(int b: lastnew) if(a==b) ok=false; if(ok) cand.push_back(i);} 
      if(cand.empty()) {k=R()%tri.size(); } else k=cand[R()%cand.size()]; }
    else if(tt==2) k=tri.size()-1 - R()%3; else k=R()%tri.size();
    auto t=tri[k]; tri[k]={t[0],t[1],n}; tri.push_back({t[1],t[2],n}); tri.push_back({t[2],t[0],n});
    if(tt==1){ // track apexes of current leaves
      lastnew.push_back(n); vector<int> keep; for(int a: lastnew){int deg=0; for(auto&q:tri) for(int b:q) if(b==a) deg++; if(deg==3) keep.push_back(a);} lastnew=keep; }
    n++; }
  vector<V3> c(m); for(auto&v:c) v={N(R),N(R),N(R)};
  vector<V3> zs(7); for(auto&z:zs) z={N(R),N(R),N(R)};
  auto degree=[&](const vector<V3>&c)->int{ // count with a generic direction; verify with two directions
     int res[2]; for(int r=0;r<2;r++){ V3 z=zs[r]; int d=0; for(auto&q:tri){ V3 a=c[q[0]],b=c[q[1]],e=c[q[2]]; ld D=det3(a,b,e); if(D==0) return -999; ld l1=det3(z,b,e)/D,l2=det3(a,z,e)/D,l3=det3(a,b,z)/D; if(l1>0&&l2>0&&l3>0) d+= D>0?1:-1; } res[r]=d;} if(res[0]!=res[1]) return -999; return res[0];};
  int cur=degree(c); if(cur<-100) continue; 
  for(int it=0;it<20000;it++){ int i=R()%m; V3 old=c[i]; ld s=(R()%3==0)?1.5:0.3; if(R()%4==0) c[i]={-c[i].x,-c[i].y,-c[i].z}; else c[i]={c[i].x+s*N(R),c[i].y+s*N(R),c[i].z+s*N(R)}; int d=degree(c); if(d>=cur){cur=d;} else c[i]=old; }
  if(cur>bestall){bestall=cur;}
 }
 printf("m=%d tree=%d rounds=%ld best degree=%d  (2m-5)/3=%.2f  m/2=%.1f (3m-8)/4=%.2f\n",m,tt,rounds,bestall,(2*m-5)/3.0,m/2.0,(3*m-8)/4.0);}
