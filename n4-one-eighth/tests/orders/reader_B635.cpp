// own search: does an order family contain Z (or Z with A,B exchanged)?
#include <bits/stdc++.h>
using namespace std; int n; vector<vector<int>> T; // -1 = not a member
long nodes; const char*Zs[16]={"00","01","10","11","02","03","12","13","20","21","30","31","22","23","32","33"}; int pos[4][4];
int as[4],bs[4]; bool good(int na,int nb){vector<pair<int,int>>v;for(int i=0;i<na;i++)for(int j=0;j<nb;j++){int t=T[as[i]][bs[j]];if(t<0)return false;v.push_back({pos[i][j],t});}sort(v.begin(),v.end());for(size_t k=1;k<v.size();k++)if(v[k].second<=v[k-1].second)return false;return true;}
// order of choice a0 b0 b1 a1 b2 b3 a2 a3
const char*pl="abbabbaa"; mt19937 g(1);
bool dfs(int k,int na,int nb){nodes++;if(k==8)return true;vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);for(int c:p){if(pl[k]=='a'){as[na]=c;if(good(na+1,nb)&&dfs(k+1,na+1,nb))return true;}else{bs[nb]=c;if(good(na,nb+1)&&dfs(k+1,na,nb+1))return true;}}return false;}
void norm(vector<vector<double>>&K){vector<array<double,3>>v;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(K[i][j]>=0)v.push_back({K[i][j],(double)i,(double)j});sort(v.begin(),v.end());T.assign(n,vector<int>(n,-1));for(size_t k=0;k<v.size();k++)T[(int)v[k][1]][(int)v[k][2]]=k;}
double U(){return uniform_real_distribution<double>(0,1)(g);}
int maxrow(int pieces){int N=0;for(auto&r:T)for(int t:r)N=max(N,t+1);int best=0;vector<vector<int>>ca(pieces,vector<int>(n)),cb=ca;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(T[i][j]>=0){int c=(long)T[i][j]*pieces/N;best=max({best,++ca[c][i],++cb[c][j]});}return best;}
int main(){for(int i=0;i<16;i++)pos[Zs[i][0]-'0'][Zs[i][1]-'0']=i;
 const char*nm[]={"nested, random halves+random block order each block","same, half of members removed","a+sqrt2 b","xor-like keys (a xor b first)","random order","Round only, random halves","a by a (Cut fails)"};
 for(int ty=0;ty<7;ty++)for(int nn:{8,16,32,64}){if(ty==6&&nn>32)continue;int f=0,R=5,mr=0;long nd=0;string cut="";int to=0;for(int r=0;r<R;r++){n=nn;vector<vector<double>>K(n,vector<double>(n));
  if(ty==0||ty==1||ty==5){long cnt=0;function<void(vector<int>,vector<int>)>go=[&](vector<int>A,vector<int>B){if(A.size()==1){K[A[0]][B[0]]=cnt++;return;}shuffle(A.begin(),A.end(),g);shuffle(B.begin(),B.end(),g);int h=A.size()/2;vector<int>a[2]={{A.begin(),A.begin()+h},{A.begin()+h,A.end()}},b[2]={{B.begin(),B.begin()+h},{B.begin()+h,B.end()}};int o[4]={0,1,2,3};if(ty==5){int q[4]={0,1,3,2};int s=g()%4,d=g()%2?1:3;for(int i=0;i<4;i++)o[i]=q[(s+d*i)%4];}else shuffle(o,o+4,g);for(int q:o)go(a[q>>1],b[q&1]);};vector<int>v(n);iota(v.begin(),v.end(),0);go(v,v);if(ty==1)for(auto&x:K)for(auto&y:x)if(U()<.5)y=-1;}
  else for(int i=0;i<n;i++)for(int j=0;j<n;j++)K[i][j]=ty==2?i+j*sqrt(2.):ty==3?(i^j)*(double)n+i:ty==4?U():i*(double)n+j;
  norm(K);mr=max(mr,maxrow(16));nodes=0;bool ok=dfs(0,0,0);long k1=nodes;if(!ok){auto T2=T;for(int i=0;i<n;i++)for(int j=0;j<n;j++)T[i][j]=T2[j][i];ok=dfs(0,0,0);}
  if(ok){f++; if(!good(4,4))puts("BUG");}nd+=nodes;}
  printf("%-52s n=%3d: Z in %d of %d   nodes %ld  max corner count in 16 pieces %d\n",nm[ty],nn,f,R,nd,mr);fflush(stdout);}}
