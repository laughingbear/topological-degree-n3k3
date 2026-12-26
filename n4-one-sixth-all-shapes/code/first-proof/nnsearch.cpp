// Search over 4-shapes with ALL edges present ("neighbourly"), built by exact lexicographic extensions (always realizable), for many edges of degree 3.
// New point a = p1 +- eps p2 +- eps^2 p3 ... : side of a with respect to 4 points B = sign_i * side of p_i, i first with p_i not in B.
// usage: nbsearch n seconds seed mode   mode 0: number of degree-3 edges; mode s>=2: largest t with K_{s,t} in the graph of degree-3 edges
#include <bits/stdc++.h>
using namespace std; typedef signed char sc; typedef unsigned long long u64;
static mt19937_64 R; int ALLOW=0; double LAM=1; const int M=26; int bin[M+1][6];
int id5(const int*b){return bin[b[0]][1]+bin[b[1]][2]+bin[b[2]][3]+bin[b[3]][4]+bin[b[4]][5];}
struct St{int n; vector<sc> chi; vector<array<int,4>> F; vector<sc> in; /* side of the inside for sorted facet followed by a point*/ };
int chi4(const St&s,const int*B,int w){ // B sorted, sign of (B,w)
  int b[5],k=0,pos=0; for(int i=0;i<4;i++) if(B[i]<w) pos=i+1; for(int i=0;i<pos;i++)b[k++]=B[i]; b[k++]=w; for(int i=pos;i<4;i++)b[k++]=B[i];
  int sg=((4-pos)&1)?-1:1; return sg*s.chi[id5(b)]; }
struct Ext{int p[5];int s[5];};
int ext4(const St&s,const Ext&e,const int*B){ for(int i=0;i<5;i++){int w=e.p[i]; if(w==B[0]||w==B[1]||w==B[2]||w==B[3])continue; return e.s[i]*chi4(s,B,w);} return 0;}
bool good(const St&s,const Ext&e){ static int cnt[M][M][M]; static int st=0; static int stamp[M][M][M]; st++; int vis=0; int need=s.n-3; 
  int hor=0; u64 vm=0;
  for(size_t f=0;f<s.F.size();f++){ int x=ext4(s,e,s.F[f].data()); if(x!=s.in[f]){ vis++; if(vis>need) return false; auto&B=s.F[f];
     for(int k=0;k<4;k++){int t[3],j=0; for(int i=0;i<4;i++) if(i!=k)t[j++]=B[i]; int&S=stamp[t[0]][t[1]][t[2]]; int&c=cnt[t[0]][t[1]][t[2]]; if(S!=st){S=st;c=0;} c++; if(c==1)hor++; else hor--; vm|=1ull<<t[0]|1ull<<t[1]|1ull<<t[2];}}}
  if(ALLOW) return vis>0 && hor>0; return vis==need && hor==2*s.n-4 && vm==(1ull<<s.n)-1; }
void facets(St&s){ s.F.clear(); s.in.clear(); int n=s.n; int B[4]; for(B[0]=0;B[0]<n;B[0]++)for(B[1]=B[0]+1;B[1]<n;B[1]++)for(B[2]=B[1]+1;B[2]<n;B[2]++)for(B[3]=B[2]+1;B[3]<n;B[3]++){
   int x=0; bool ok=true; for(int w=0;w<n&&ok;w++){ if(w==B[0]||w==B[1]||w==B[2]||w==B[3])continue; int y=chi4(s,B,w); if(!x)x=y; else if(x!=y)ok=false;} if(ok){s.F.push_back({B[0],B[1],B[2],B[3]}); s.in.push_back(x);} } }
St extendBy(const St&s,const Ext&e){ St t; t.n=s.n+1; t.chi.assign(bin[t.n][5],0); copy(s.chi.begin(),s.chi.end(),t.chi.begin()); int n=s.n; int B[5]; B[4]=n;
   for(B[0]=0;B[0]<n;B[0]++)for(B[1]=B[0]+1;B[1]<n;B[1]++)for(B[2]=B[1]+1;B[2]<n;B[2]++)for(B[3]=B[2]+1;B[3]<n;B[3]++) t.chi[id5(B)]=ext4(s,e,B); facets(t); return t;}
St del(const St&s,int v){ St t; t.n=s.n-1; t.chi.assign(bin[t.n][5],0); int n=t.n; int B[5]; auto m=[&](int x){return x<v?x:x+1;};
   for(B[0]=0;B[0]<n;B[0]++)for(B[1]=B[0]+1;B[1]<n;B[1]++)for(B[2]=B[1]+1;B[2]<n;B[2]++)for(B[3]=B[2]+1;B[3]<n;B[3]++)for(B[4]=B[3]+1;B[4]<n;B[4]++){int C[5];for(int i=0;i<5;i++)C[i]=m(B[i]); t.chi[id5(B)]=s.chi[id5(C)];} facets(t); return t;}
void degs(const St&s,int d[M][M]){ memset(d,0,sizeof(int)*M*M); for(auto&f:s.F)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)d[f[i]][f[j]]++,d[f[j]][f[i]]++; }
int bic(const vector<u64>&g,int n,int s,u64 cur,int from){ if(s==0) return __builtin_popcountll(cur); int b=0; for(int i=from;i<n;i++){u64 c=cur&g[i]; if(c) b=max(b,bic(g,n,s-1,c,i+1));} return b;}
int E3; vector<u64> G3(const St&s){int d[M][M];degs(s,d);vector<u64>g(s.n,0);E3=0;for(int i=0;i<s.n;i++)for(int j=0;j<s.n;j++)if(i!=j&&d[i][j]==3){g[i]|=1ull<<j;E3++;}E3/=2;return g;}
double score(const St&s,int mode){ auto g=G3(s); if(mode==0) return E3;
   if(mode==7){ int d[M][M]; degs(s,d); int miss=0, verts=0; for(int i=0;i<s.n;i++){bool any=false; for(int j=0;j<s.n;j++){ if(i!=j&&!d[i][j]) miss++; if(d[i][j]) any=true;} verts+=any;} if(verts<s.n) return -1e9; return E3-LAM*miss/2; }
   if(mode==33){ double tot=0; int mx=0; for(int a=0;a<s.n;a++)for(int b=a+1;b<s.n;b++)for(int c=b+1;c<s.n;c++){ int h[4]={0,0,0,0}; for(int w=0;w<s.n;w++) if(w!=a&&w!=b&&w!=c) h[(g[a]>>w&1)+(g[b]>>w&1)+(g[c]>>w&1)]++; int left=3,x=0; for(int k=3;k>=1;k--){int t=min(left,h[k]); x+=t*k; left-=t;} mx=max(mx,x); if(x>=6) tot+=(x==6?0.05:x==7?0.5:x==8?4:40);} return 30*mx+tot; } int t=bic(g,s.n,mode,~0ull,0); // count of pairs of points weighted
   double extra=0; for(int i=0;i<s.n;i++)for(int j=i+1;j<s.n;j++){int c=__builtin_popcountll(g[i]&g[j]); extra+=c*c;} return 100*t+extra*0.5+0.2*E3; }
St start(){ // cyclic 4-shape on 7 points: all 5-subsets positive
  St s; s.n=7; s.chi.assign(bin[7][5],1); facets(s); return s;}
bool extend(St&s,int tries){ int n=s.n; for(int k=0;k<tries;k++){ Ext e; int perm[M]; iota(perm,perm+n,0); for(int i=0;i<5;i++){int j=i+R()%(n-i); swap(perm[i],perm[j]); e.p[i]=perm[i]; e.s[i]=(R()&1)?1:-1;} e.s[0]=1; if(R()%3) for(int i=1;i<5;i++) e.s[i]=(i&1)?-1:1; if(good(s,e)){ s=extendBy(s,e); return true;} } return false;}
int main(int c,char**v){ int n=atoi(v[1]); double T=atof(v[2]); R.seed(atoi(v[3])); int mode=atoi(v[4]); if(mode==7){ALLOW=1; LAM=atof(v[5]);} for(int i=0;i<=M;i++){bin[i][0]=1;for(int j=1;j<6;j++)bin[i][j]=i?bin[i-1][j-1]+bin[i-1][j]:0;}
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double best=-1; St B; long it=0; while(el()<T){ St s=start(); while(s.n<n) if(!extend(s,200000)) break; if(s.n<n) continue; double cur=score(s,mode); int stale=0;
     while(el()<T&&stale<3000){ it++; St t=s; int k=1+(R()%4==0)+(R()%12==0); for(int i=0;i<k&&t.n>6;i++) t=del(t,R()%t.n); bool ok=true; while(ok&&t.n<n) ok=extend(t,20000); if(!ok) continue; double x=score(t,mode); double temp=(mode?3:0.5); if(x>=cur||exp((x-cur)/temp)>(R()%100000)/1e5){ if(x>cur)stale=0; else stale++; s=t;cur=x;} else stale++; if(x>best){best=x;B=t;} } }
  auto g=G3(B); printf("n=%d mode=%d it=%ld best=%.1f E3=%d E=%d K2t=%d K3t=%d F=%zu\n",n,mode,it,best,E3,n*(n-1)/2,bic(g,n,2,~0ull,0),bic(g,n,3,~0ull,0),B.F.size());
  if(c>6){ for(auto&f:B.F) printf("%d,%d,%d,%d ",f[0],f[1],f[2],f[3]); puts("");
    for(int i=0;i<n;i++){printf("%d:",i);for(int j=0;j<n;j++)if(g[i]>>j&1)printf(" %d",j);puts("");} } }
