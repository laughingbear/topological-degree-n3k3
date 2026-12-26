// gen.cpp -- writes the clause file for: one corner x (=0) with m degree-5 edges uv, u normal (type A), roles in CORE shared.
// roles: 0 u,1 v,2 p,3 q,4 v2,5 w2.  usage: gen m coremask hom outfile ; hom=1: signs depend only on roles and on the order pattern of the items
// (allowed by Ramsey: from very many items one can choose m with this property)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <string>
using namespace std;
int n; vector<int> id; vector<int> role,item_; int B[32][8]; static int cn(int a,int b){return a<0||b>a?0:B[a][b];}
static int rk(const int*t){int r=0;for(int i=0;i<5;i++)r+=cn(t[i],i+1);return r;}
map<vector<int>,int> reps; vector<int> vr,vs; int nv=0; long nc=0; FILE*o;
static int lit(array<int,5> t){int s=1;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(t[i]>t[j]){swap(t[i],t[j]);s=-s;}int r=rk(t.data());return s*vs[r]*vr[r];}
static void cl(const vector<int>&c){for(int z:c)fprintf(o,"%d ",z);fprintf(o,"0\n");nc++;}
static void same(array<int,4> t,int flip){vector<int> f;for(int y=0;y<n;y++){if(y==t[0]||y==t[1]||y==t[2]||y==t[3])continue;f.push_back((y==flip?-1:1)*lit({t[0],t[1],t[2],t[3],y}));}for(size_t i=1;i<f.size();i++){cl({-f[0],f[i]});cl({f[0],-f[i]});}}
int main(int c,char**a){int m=atoi(a[1]),core=atoi(a[2]),hom=atoi(a[3]);for(int i=0;i<32;i++){B[i][0]=1;for(int j=1;j<8;j++)B[i][j]=i?B[i-1][j-1]+B[i-1][j]:0;}
  // order: x, core, item 1, item 2, ... (inside an item by role); so an order preserving change of items keeps the order of the corners
  role={-1};item_={0};vector<array<int,6>> N(m);for(int r=0;r<6;r++)if(core>>r&1){for(auto&k:N)k[r]=role.size();role.push_back(r);item_.push_back(0);}for(int i=0;i<m;i++)for(int r=0;r<6;r++)if(!(core>>r&1)){N[i][r]=role.size();role.push_back(r);item_.push_back(i+1);}
  n=role.size();int T=cn(n,5);vr.resize(T);vs.assign(T,1);int t[5];
  for(t[0]=0;t[0]<n;t[0]++)for(t[1]=t[0]+1;t[1]<n;t[1]++)for(t[2]=t[1]+1;t[2]<n;t[2]++)for(t[3]=t[2]+1;t[3]<n;t[3]++)for(t[4]=t[3]+1;t[4]<n;t[4]++){int r=rk(t);if(!hom){vr[r]=++nv;continue;}vector<int>k;int last=0,g=0;for(int i=0;i<5;i++){int it=item_[t[i]];if(it&&it!=last){g++;last=it;}k.push_back(role[t[i]]*10+(it?g:0));}auto z=reps.find(k);if(z==reps.end()){reps[k]=++nv;vr[r]=nv;}else vr[r]=z->second;}
  o=fopen(a[4],"w");fprintf(o,"p cnf %-9d %-12d\n",0,0);
  vector<int> S;auto rec=[&](auto&&self,int st,int k,auto&&f)->void{if((int)S.size()==k){f();return;}for(int i=st;i<n;i++){S.push_back(i);self(self,i+1,k,f);S.pop_back();}};
  auto pat=[&](){vector<int>k;int last=0,g=0;for(int s:S){int it=item_[s];if(it&&it!=last){g++;last=it;}k.push_back(role[s]*10+(it?g:0));}return k;}; map<vector<int>,int> seen;
  rec(rec,0,6,[&](){if(hom&&seen[pat()]++)return;int L[6];for(int i=0;i<6;i++){array<int,5>q;int k=0;for(int j=0;j<6;j++)if(j!=i)q[k++]=S[j];L[i]=(i&1?-1:1)*lit(q);}for(int x=0;x<64;x++)if(__builtin_popcount(x)==4){vector<int>p,q;for(int i=0;i<6;i++)if(x>>i&1){p.push_back(L[i]);q.push_back(-L[i]);}cl(p);cl(q);}});
  seen.clear();
  rec(rec,0,7,[&](){if(hom&&seen[pat()]++)return;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){int A=S[i],Bb=S[j],D=S[k];vector<int>R;for(int l=0;l<7;l++)if(l!=i&&l!=j&&l!=k)R.push_back(S[l]);int y[3]={lit({A,Bb,D,R[0],R[1]}),-lit({A,Bb,D,R[0],R[2]}),lit({A,Bb,D,R[0],R[3]})},z[3]={lit({A,Bb,D,R[2],R[3]}),lit({A,Bb,D,R[1],R[3]}),lit({A,Bb,D,R[1],R[2]})};
      for(int sg=-1;sg<2;sg+=2)for(int mm=0;mm<8;mm++){vector<int>c6;bool taut=false;for(int q=0;q<3;q++){int s=mm>>q&1?1:-1;c6.push_back(-s*y[q]);c6.push_back(-s*sg*z[q]);}sort(c6.begin(),c6.end());c6.erase(unique(c6.begin(),c6.end()),c6.end());for(int e:c6)if(binary_search(c6.begin(),c6.end(),-e))taut=true;if(!taut)cl(c6);}}});
  if(!hom)cl({lit({0,1,2,3,4})});
  for(auto&k:N){int x=0,u=k[0],v=k[1],p=k[2],q=k[3],v2=k[4],w2=k[5];array<int,4> F[7]={{x,u,p,v},{x,u,v,q},{x,u,q,v2},{x,u,v2,p},{u,v,q,v2},{u,v,v2,w2},{u,v,w2,p}};for(auto&f:F)same(f,-1);same({p,q,u,v},x);same({p,q,u,v2},x);}
  rewind(o);fprintf(o,"p cnf %-9d %-12ld",nv,nc);fclose(o);printf("%d corners %d variables %ld clauses\n",n,nv,nc);}
