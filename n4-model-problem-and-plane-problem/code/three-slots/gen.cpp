// CNF of the sign conditions. usage: gen spec out.cnf   (see README)
// spec: mode(0 straight,1 both sides bent)  nA nB nX  S(slots)  nmem  then a b x slot ;  hubmax (use only GP relations with <= hubmax hubs)  symbreak
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int mode,nA,nB,nX,S,nm,hm,sb,N; int oB,oX,oT,U2,U3;
int type(int e){return e<oB?0:e<oX?1:e<oT?2:3;}      // a b x v
map<V,int> id; vector<V> names; vector<V> cl; 
int dtype(int p,int q){ // sign of 2x2 minor of first two coords; 0 zero, 9 variable
  int a=type(p),b=type(q); if(a==b){ if(a==2||mode==0) return 0; return 9;}
  int s=1; if(a>b){swap(a,b);s=-1;} if(a==0&&b==1)return s; if(a==0&&b==2)return s; return -s;}
int var(V k){auto it=id.find(k); if(it!=id.end())return it->second; names.push_back(k); return id[k]=names.size();}
const int TR=1000000000; // constant true literal; returns 0 for zero, +-TR const, else literal
int lit(V e){ int s=1; for(int i=0;i<5;i++)for(int j=0;j+1<5-i;j++)if(e[j]>e[j+1]){swap(e[j],e[j+1]);s=-s;}
  for(int i=0;i<4;i++)if(e[i]==e[i+1])return 0;
  int nv=0,line=0; for(int x:e)if(x>=oT){nv++; if(x!=U2)line++;} if(line>2||nv>3)return 0;
  int m=5-nv; bool rk=false; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(dtype(e[i],e[j])!=0)rk=true; if(!rk)return 0;
  if(nv==3){ // = minor(p,q)*det3(V part). order: T_i<T_j<U2<U3 all +1
    int d=dtype(e[0],e[1]); if(d!=9)return s*d*TR; return s*var({e[0],e[1]});}
  if(nv==2&&line==2&&e[4]==U3&&type(e[0])==0&&type(e[1])==1&&type(e[2])==2) return s*TR; // uphill direction
  return s*var(e);}
long ngp=0;
void addc(V c){ V o; for(int l:c){ if(l==TR)return; if(l==-TR)continue; o.push_back(l);} sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end());
  for(int l:o)if(binary_search(o.begin(),o.end(),-l))return; cl.push_back(o);}
int main(int c,char**v){ ifstream f(v[1]); f>>mode>>nA>>nB>>nX>>S>>nm; vector<array<int,4>> M(nm); for(auto&m:M)f>>m[0]>>m[1]>>m[2]>>m[3]; f>>hm>>sb;
  oB=nA;oX=oB+nB;oT=oX+nX;U2=oT+S-1;U3=U2+1;N=U3+1;
  // Grassmann-Pluecker, three terms
  V a(4); for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){ V r; int h0=0; for(int x:{i,j,k})h0+=type(x)==2; if(h0>hm)continue;
    for(int x=0;x<N;x++)if(x!=i&&x!=j&&x!=k)r.push_back(x); int n=r.size();
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)for(int s=q+1;s<n;s++)for(int t=s+1;t<n;t++){ int A=r[p],B=r[q],C=r[s],D=r[t];
      if(h0+(type(A)==2)+(type(B)==2)+(type(C)==2)+(type(D)==2)>hm)continue;
      auto L=[&](int x,int y){return lit({i,j,k,x,y});};
      int w[3][2]={{L(A,B),L(C,D)},{-L(A,C),L(B,D)},{L(A,D),L(B,C)}}; vector<array<int,2>> P; for(auto&z:w)if(z[0]&&z[1])P.push_back({z[0],z[1]});
      if(P.empty())continue; if(P.size()==1){fprintf(stderr,"zero pattern error\n");return 1;} ngp++;
      int g=P.size(); for(int sg=0;sg<2;sg++)for(int b=0;b<(1<<g);b++){ V x; for(int u=0;u<g;u++){ int e=(b>>u&1)?1:-1; // P_u = sg: first sign e, second e*sgn
            int z=sg?-1:1; x.push_back(-e*P[u][0]); x.push_back(-e*z*P[u][1]);} addc(x);} } }
  long c1=cl.size();
  for(auto&m:M){ int a=m[0],b=oB+m[1],x=oX+m[2]; vector<pair<int,int>> E; for(int e=0;e<oT;e++)if(e!=a&&e!=b&&e!=x)E.push_back({e,1}); E.push_back({U3,1});
    for(int i=0;i<S-1;i++)E.push_back({oT+i,m[3]>i?1:-1}); int n=E.size();
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){ if(E[i].first>=oT&&E[j].first>=oT&&E[k].first>=oT){}
      auto L=[&](int p,int q){return E[p].second*E[q].second*lit({a,b,x,E[p].first,E[q].first});};
      int p=L(i,j),q=L(j,k),r=L(k,i); if(!p||!q||!r){fprintf(stderr,"zero in member\n");return 1;} addc({p,q,r}); addc({-p,-q,-r}); } }
  if(sb){ // rename labels (a,b)->(a+s,b-s): a0 is the top one in the pencil {x0,T0,U3}
    for(int i=1;i<nA;i++) addc({lit({0,i,oX,oT,U3})}); }
  ofstream o(v[2]); o<<"p cnf "<<names.size()<<" "<<cl.size()<<"\n"; for(auto&x:cl){for(int l:x)o<<l<<' ';o<<"0\n";}
  ofstream mp(string(v[2])+".map"); mp<<N<<" "<<oB<<" "<<oX<<" "<<oT<<" "<<U2<<" "<<U3<<"\n"; for(auto&k:names){for(int z:k)mp<<z<<' ';mp<<"\n";}
  printf("elements %d vars %zu GP relations %ld clauses %zu (member+sym %zu)\n",N,names.size(),ngp,cl.size(),cl.size()-c1);}
