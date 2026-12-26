// B381: monotone class only, start = bottom fan, Occ as 4x64 bits (m up to 12). Packing on local indices (<=128 triangles per Occ).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;
int m; int pid[16][16]; int tid[16][16][16]; int ntri; int tc[600][3];
struct Key{u64 T; u64 o[4]; bool operator==(const Key&k)const{return T==k.T&&o[0]==k.o[0]&&o[1]==k.o[1]&&o[2]==k.o[2]&&o[3]==k.o[3];}
  bool operator<(const Key&k)const{ if(T!=k.T) return T<k.T; for(int i=0;i<4;i++) if(o[i]!=k.o[i]) return o[i]<k.o[i]; return false;}};
struct KH{size_t operator()(const Key&k)const{u64 h=k.T*0x9E3779B97F4A7C15ULL; for(int i=0;i<4;i++){h^=(k.o[i]*0xff51afd7ed558ccdULL+(h<<6)+(h>>2)); h*=0xc4ceb9fe1a85ec53ULL;} return h;}};
unordered_set<Key,KH> seen; set<array<u64,4>> finals;
inline bool has(u64 T,int a,int b){ if(a>b) swap(a,b); if(b-a==1||(a==0&&b==m-1)) return true; return (T>>pid[a][b])&1; }
void dfs(Key k){
  if(!seen.insert(k).second) return; u64 T=k.T; bool any=false;
  for(int a=0;a<m;a++) for(int c=a+2;c<m;c++){ if(a==0&&c==m-1) continue; if(!((T>>pid[a][c])&1)) continue;
    int b=-1,d=-1;
    for(int x=a+1;x<c;x++) if(has(T,a,x)&&has(T,x,c)){b=x;break;}
    for(int x=0;x<m;x++){ if(x>=a&&x<=c) continue; if(has(T,a,x)&&has(T,x,c)){d=x;break;} }
    if(d<a) continue; any=true;
    Key k2=k; k2.T=(T&~(1ULL<<pid[a][c]))|(1ULL<<pid[b][d]);
    int x1=tid[a][b][d], x2=tid[b][c][d]; k2.o[x1>>6]|=1ULL<<(x1&63); k2.o[x2>>6]|=1ULL<<(x2&63);
    dfs(k2); }
  if(!any) finals.insert({k.o[0],k.o[1],k.o[2],k.o[3]});
}
int nn; u128 adj[130]; int best;
static inline int pc(u128 x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
void mis(u128 P,int cur){
  if(cur+pc(P)<=best) return; if(!P){best=cur;return;}
  int bv=-1,bd=-1; u128 Q=P;
  while(Q){ int v; u64 lo=(u64)Q; if(lo) v=__builtin_ctzll(lo); else v=64+__builtin_ctzll((u64)(Q>>64)); Q&=~((u128)1<<v);
    int d=pc(adj[v]&P); if(d<=1){ mis(P&~adj[v]&~((u128)1<<v),cur+1); return; } if(d>bd){bd=d;bv=v;} }
  mis(P&~adj[bv]&~((u128)1<<bv),cur+1); mis(P&~((u128)1<<bv),cur);
}
int main(int argc,char**argv){ m=atoi(argv[1]);
  int np=0; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){pid[i][j]=pid[j][i]=np++;}
  ntri=0; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){tc[ntri][0]=i;tc[ntri][1]=j;tc[ntri][2]=k;tid[i][j][k]=ntri++;}
  Key k; k.T=0; for(int i=0;i<4;i++)k.o[i]=0; for(int x=2;x<m-1;x++) k.T|=1ULL<<pid[0][x];
  for(int x=1;x<m-1;x++){int t=tid[0][x][x+1]; k.o[t>>6]|=1ULL<<(t&63);}
  dfs(k); printf("m=%d monotone from bottom fan: states=%zu distinct maximal Occ sets=%zu\n",m,seen.size(),finals.size()); fflush(stdout);
  int g=0; map<int,long> hist;
  for(auto&f:finals){ vector<int> L; for(int t=0;t<ntri;t++) if((f[t>>6]>>(t&63))&1) L.push_back(t);
    nn=L.size(); if(nn>128){fprintf(stderr,"too many\n");return 1;}
    for(int x=0;x<nn;x++){adj[x]=0; for(int y=0;y<nn;y++) if(x!=y){int c=0; for(int p=0;p<3;p++)for(int q=0;q<3;q++) if(tc[L[x]][p]==tc[L[y]][q]) c++; if(c>=2) adj[x]|=(u128)1<<y;}}
    best=0; u128 all=(nn==128)?~(u128)0:(((u128)1<<nn)-1); mis(all,0); hist[best]++; g=max(g,best); }
  printf("MAX FAMILY = %d\n",g); for(auto&h:hist) printf("  family size %d: %ld Occ sets\n",h.first,h.second); }
