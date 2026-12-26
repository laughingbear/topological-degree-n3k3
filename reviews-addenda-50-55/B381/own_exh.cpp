// B381 own exhaustive program. Corners 0..m-1 in cyclic order.
// mode A : all flip sequences in which no diagonal comes back after removal (all starts)
// mode M : monotone sequences (flip {i,k}->{j,l}, i<j<k<l); start = all triangulations (arg "all") or bottom fan only
// Output: number of distinct maximal Occ sets, and max family (triangles pairwise sharing <=1 corner).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;
int m; int pid[16][16]; int tid[16][16][16]; int ntri; int tc[600][3];
struct Key{u64 T,R; u64 o0,o1; bool operator==(const Key&k)const{return T==k.T&&R==k.R&&o0==k.o0&&o1==k.o1;}};
struct KH{size_t operator()(const Key&k)const{u64 h=k.T*0x9E3779B97F4A7C15ULL; h^=(k.R+0x632BE59BD9B4E019ULL+(h<<6)+(h>>2)); h^=(k.o0*0xff51afd7ed558ccdULL+(h<<6)+(h>>2)); h^=(k.o1*0xc4ceb9fe1a85ec53ULL+(h<<7)+(h>>3)); return h;}};
unordered_set<Key,KH> seen; set<pair<u64,u64>> finals; bool mono;
inline bool has(u64 T,int a,int b){ if(a>b) swap(a,b); if(b-a==1||(a==0&&b==m-1)) return true; return (T>>pid[a][b])&1; }
void dfs(u64 T,u64 R,u128 occ){
  Key k{T,R,(u64)occ,(u64)(occ>>64)}; if(!seen.insert(k).second) return;
  bool any=false;
  for(int a=0;a<m;a++) for(int c=a+2;c<m;c++){ if(a==0&&c==m-1) continue; if(!((T>>pid[a][c])&1)) continue;
    int b=-1,d=-1;
    for(int x=a+1;x<c;x++) if(has(T,a,x)&&has(T,x,c)){b=x;break;}
    for(int x=0;x<m;x++){ if(x>=a&&x<=c) continue; if(has(T,a,x)&&has(T,x,c)){d=x;break;} }
    if(b<0||d<0){fprintf(stderr,"bad triangulation\n");exit(1);}
    if(mono && d<a) continue;          // a<b<c<d needed: {a,c}={i,k}
    int lo=min(b,d),hi=max(b,d); int np=pid[lo][hi];
    if(!mono && ((R>>np)&1)) continue;   // new diagonal was removed before: would come back
    any=true;
    u64 T2=(T&~(1ULL<<pid[a][c]))|(1ULL<<np); u64 R2= mono?0:(R|(1ULL<<pid[a][c]));
    int t1[3]={a,b,d},t2[3]={b,c,d}; sort(t1,t1+3); sort(t2,t2+3);
    u128 o2=occ|((u128)1<<tid[t1[0]][t1[1]][t1[2]])|((u128)1<<tid[t2[0]][t2[1]][t2[2]]);
    dfs(T2,R2,o2);
  }
  if(!any) finals.insert({(u64)occ,(u64)(occ>>64)});
}
// all triangulations of polygon corners list
void gen(vector<int>&poly, u64 T, vector<u64>&out); 
void genrec(int lo,int hi,u64 T, vector<pair<int,int>>&stack, vector<u64>&out){ }
vector<u64> tris_of(int i,int j){ // triangulations (diagonal masks) of sub-polygon i..j (edge ij is base)
  vector<u64> r; if(j-i<2){r.push_back(0);return r;}
  for(int k=i+1;k<j;k++){ auto L=tris_of(i,k), Rr=tris_of(k,j);
    u64 add=0; if(k-i>=2) add|=1ULL<<pid[i][k]; if(j-k>=2) add|=1ULL<<pid[k][j];
    for(u64 x:L) for(u64 y:Rr) r.push_back(x|y|add); }
  return r; }
// max independent set
int nn; u128 adj[130]; int best;
static inline int pc(u128 x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
void mis(u128 P,int cur){
  if(cur+pc(P)<=best) return;
  if(!P){best=cur;return;}
  // pick vertex of max degree within P; take degree<=1 vertices greedily
  int bv=-1,bd=-1; u128 Q=P;
  while(Q){ int v; u64 lo=(u64)Q; if(lo) v=__builtin_ctzll(lo); else v=64+__builtin_ctzll((u64)(Q>>64)); Q&=~((u128)1<<v);
    int d=pc(adj[v]&P); if(d<=1){ mis(P&~adj[v]&~((u128)1<<v),cur+1); return; } if(d>bd){bd=d;bv=v;} }
  mis(P&~adj[bv]&~((u128)1<<bv),cur+1);
  mis(P&~((u128)1<<bv),cur);
}
int main(int argc,char**argv){
  m=atoi(argv[1]); mono=(argv[2][0]=='M'); bool allstarts=(argc>3&&string(argv[3])=="all");
  int np=0; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){pid[i][j]=pid[j][i]=np++;}
  ntri=0; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){tc[ntri][0]=i;tc[ntri][1]=j;tc[ntri][2]=k;tid[i][j][k]=ntri++;}
  for(int x=0;x<ntri;x++){adj[x]=0; for(int y=0;y<ntri;y++) if(x!=y){int c=0; for(int p=0;p<3;p++)for(int q=0;q<3;q++) if(tc[x][p]==tc[y][q]) c++; if(c>=2) adj[x]|=(u128)1<<y;}}
  vector<u64> starts;
  if(mono && !allstarts){ u64 T=0; for(int k=2;k<m-1;k++) T|=1ULL<<pid[0][k]; starts.push_back(T);} else starts=tris_of(0,m-1);
  printf("m=%d mode=%s starts=%zu\n",m,mono?"monotone":"A(no diagonal back)",starts.size());
  for(u64 T:starts){ u128 occ=0;
    // triangles of T
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++) if(has(T,i,j)&&has(T,j,k)&&has(T,i,k)) occ|=(u128)1<<tid[i][j][k];
    if(pc(occ)!=m-2){fprintf(stderr,"start not a triangulation\n");return 1;}
    dfs(T,0,occ); }
  printf("states=%zu distinct maximal Occ sets=%zu\n",seen.size(),finals.size());
  int gbest=0; u128 gocc=0; map<int,long> hist;
  for(auto&f:finals){ u128 occ=((u128)f.second<<64)|f.first; best=0; mis(occ,0); hist[best]++; if(best>gbest){gbest=best;gocc=occ;} }
  printf("MAX FAMILY = %d\n",gbest); for(auto&h:hist) printf("  family size %d: %ld Occ sets\n",h.first,h.second);
  return 0; }
