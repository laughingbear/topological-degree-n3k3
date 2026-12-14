
/* P417 (own code, integers only): exact decision on ONE chirotope (N <= 10):
     mode D: is there an edge-rule eta with min_l D2_l(eta) >= t ?  (mode E: the same with l = 0 and l = n-1 only; mode S: D2_0 + D2_{n-1} >= t)      mode X: is there one with X(eta) >= t ?
   depth-first search over the positive 4-sets with dynamic ordering: a variable with no admissible sign -> backtrack; a variable
   with one admissible sign is taken first; otherwise variables that occur in the forms first.  Pruning: the cells (<= 2 sign changes on
   the assigned part of every cell) and the bound  partial sum + remaining |coefficients| >= t.
   usage: bb417 D|X t [nodecap [CELLFILE|- [VARFILE|- [FLIPFILE|-]]]]
     CELLFILE: bit masks of the 6-sets whose cells are imposed (default all);  VARFILE: bit masks of the 4-sets kept as variables in
     the cell lists, the others are dropped from every list (subsequence relaxation);  FLIPFILE: bit masks of crossing 4-sets whose
     iota is negated in the objective X (so 'X >= U' forces eta = -iota exactly there and eta = iota on the other crossing pairs).
   stdin: N, then the sign string of chi (triples in lex order).   stdout: YES <eta over positive 4-sets in lex order> | NO | CAP ; nodes */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 10
#define MAXP 128
#define MAXC 210
static int N,P,nl,ncell; static signed char chi[MAXN][MAXN][MAXN];
static int iotaX[MAXP],F[MAXN][MAXP],clen[MAXC],cvar[MAXC][15],nvc[MAXP],vc[MAXP][MAXC];
static int id[MAXN][MAXN][MAXN][MAXN]; static char cellkeep[1<<MAXN], usecf=0, usevf=0, useff=0, varkeep[1<<MAXN], flipm[1<<MAXN];
static int sigma4(int a,int b,int c,int d){ int v0=chi[b][c][d],v1=-chi[a][c][d],v2=chi[a][b][d],v3=-chi[a][b][c];
  if(v0==v1&&v1==v2&&v2==v3) return v0; return 0; }
static void build(void){ P=0; nl=N-1;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){ int s=sigma4(a,b,c,d); id[a][b][c][d]=-1;
    if(s){ int v=P++; if(v>=MAXP){printf("ERR MAXP\n");exit(2);} id[a][b][c][d]=v; int isH=(b==a+1&&d==c+1); iotaX[v]=isH?-s:0;
      if(useff&&flipm[(1<<a)|(1<<b)|(1<<c)|(1<<d)]) iotaX[v]=-iotaX[v];
      for(int l=0;l<nl;l++){ int inm=0;
        if(a!=l&&a!=l+1&&b!=l&&b!=l+1&&c!=l&&c!=l+1&&d!=l&&d!=l+1){ int ra=a<l?a:a-2,rb=b<l?b:b-2,rc=c<l?c:c-2,rd=d<l?d:d-2; inm=(rb==ra+1&&rd==rc+1); }
        F[l][v]=(-s)*(isH-inm); } } }
  ncell=0; for(int v=0;v<P;v++) nvc[v]=0;
  for(int mask=0;mask<(1<<N);mask++){ if(__builtin_popcount(mask)!=6) continue;
    int T[6],k=0; for(int a=0;a<N;a++) if(mask>>a&1) T[k++]=a;
    int mv[15],mx[15],my[15],vm[15],nm=0;
    for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){ int s[4],q=0; for(int a=0;a<6;a++) if(a!=x&&a!=y) s[q++]=T[a];
      int v=id[s[0]][s[1]][s[2]][s[3]]; if(v>=0){mv[nm]=v;mx[nm]=x;my[nm]=y;vm[nm]=mask&~(1<<T[x])&~(1<<T[y]);nm++;} }
    if(nm==0) continue;
    if(usecf&&!cellkeep[mask]) continue;
    int deg[15],nb[15][2];
    for(int i=0;i<nm;i++){deg[i]=0; for(int j=0;j<nm;j++) if(j!=i){ int sh=(mx[i]==mx[j])+(mx[i]==my[j])+(my[i]==mx[j])+(my[i]==my[j]);
        if(sh==1){ if(deg[i]<2) nb[i][deg[i]]=j; deg[i]++; } } if(deg[i]!=2){printf("ERR cell not 2-regular\n");exit(3);} }
    int c=ncell++; int cur=0,prev=-1,len=0,klen=0;
    do{ if(!usevf||varkeep[vm[cur]]) cvar[c][klen++]=mv[cur]; len++; int nx=(nb[cur][0]!=prev)?nb[cur][0]:nb[cur][1]; prev=cur; cur=nx; }while(cur!=0&&len<=nm);
    if(len!=nm){printf("ERR cell not one cycle\n");exit(3);}
    clen[c]=klen; for(int t=0;t<klen;t++){ int v=cvar[c][t]; vc[v][nvc[v]++]=c; } } }
static int act[MAXN]; static int mode,T0,asg[MAXP],eta[MAXP],isform[MAXP],remF[MAXN],remX,s[MAXN],sX,nformleft; static long long nodes=0,cap=-1; static int capped=0;
static int cell_ok(int c){ int first=0,prev=0,ch=0,seen=0;
  for(int t=0;t<clen[c];t++){ int v=cvar[c][t]; if(!asg[v]) continue; int e=eta[v]; if(!seen){first=prev=e;seen=1;} else { if(e!=prev) ch++; prev=e; } }
  if(seen&&prev!=first) ch++;
  return ch<=2; }
static int feas(int v){ int r=0; asg[v]=1;
  for(int k=0;k<2;k++){ eta[v]=k?-1:1; int ok=1; for(int t=0;t<nvc[v];t++) if(!cell_ok(vc[v][t])){ok=0;break;} if(ok) r|=(1<<k); }
  asg[v]=0; return r; }
static int dfs(int depth){ nodes++; if(cap>0&&nodes>cap){capped=1;return 0;}
  if(depth==P) return 1;
  int bv=-1,bm=0,bforced=0;
  for(int v=0;v<P;v++){ if(asg[v]) continue; int m=feas(v); if(m==0) return 0;
    if(m!=3){ bv=v; bm=m; bforced=1; break; }
    if(bv<0 || (nformleft>0 && isform[v] && !isform[bv])){ bv=v; bm=m; } }
  (void)bforced;
  int v=bv, pref=1;
  if(mode=='X'){ if(iotaX[v]) pref=iotaX[v]; } else { int q=0; for(int l=0;l<nl;l++) if(act[l]) q+=F[l][v]; if(q<0) pref=-1; }
  asg[v]=1; if(isform[v]) nformleft--;
  if(mode=='X') remX-=abs(iotaX[v]); else for(int l=0;l<nl;l++) remF[l]-=abs(F[l][v]);
  for(int k=0;k<2;k++){ int e=k?-pref:pref; if(!(bm&(e>0?1:2))) continue; eta[v]=e;
    if(mode=='X'){ sX+=e*iotaX[v]; if(sX+remX>=T0 && dfs(depth+1)) return 1; sX-=e*iotaX[v]; }
    else { int b=1; for(int l=0;l<nl;l++){ s[l]+=e*F[l][v]; if(act[l]&&s[l]+remF[l]<T0) b=0; }
      if(b&&dfs(depth+1)) return 1; for(int l=0;l<nl;l++) s[l]-=e*F[l][v]; }
    if(capped) break; }
  asg[v]=0; if(isform[v]) nformleft++;
  if(mode=='X') remX+=abs(iotaX[v]); else for(int l=0;l<nl;l++) remF[l]+=abs(F[l][v]);
  return 0; }
static void rdmask(const char*fn,char*arr){ FILE*f=fopen(fn,"r"); int m; while(fscanf(f,"%d",&m)==1) arr[m]=1; fclose(f); }
int main(int argc,char**argv){ mode=argv[1][0]; T0=atoi(argv[2]); if(argc>3) cap=atoll(argv[3]);
  static char str[400]; if(scanf("%d %399s",&N,str)!=2) return 1;
  int q=0; for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++) chi[a][b][c]=(str[q++]=='+')?1:-1;
  if(argc>4&&strcmp(argv[4],"-")){ usecf=1; rdmask(argv[4],cellkeep); }
  if(argc>5&&strcmp(argv[5],"-")){ usevf=1; rdmask(argv[5],varkeep); }
  if(argc>6&&strcmp(argv[6],"-")){ useff=1; rdmask(argv[6],flipm); }
  build();
  for(int l=0;l<nl;l++) act[l]=1;
  if(mode=='E'){ for(int l=0;l<nl;l++) act[l]=(l==0||l==nl-1); mode='D'; }
  if(mode=='S'){ for(int v=0;v<P;v++) F[0][v]+=F[nl-1][v]; for(int l=0;l<nl;l++) act[l]=(l==0); mode='D'; }   /* single form D2_0 + D2_{n-1} */
  nformleft=0; remX=0; for(int l=0;l<nl;l++) remF[l]=0;
  for(int v=0;v<P;v++){ isform[v]=0; if(mode=='X') isform[v]=iotaX[v]!=0; else for(int l=0;l<nl;l++) if(act[l]&&F[l][v]) isform[v]=1;
    nformleft+=isform[v]; remX+=abs(iotaX[v]); for(int l=0;l<nl;l++) remF[l]+=abs(F[l][v]); }
  int ok0=1; if(mode=='X') ok0=remX>=T0; else for(int l=0;l<nl;l++) if(act[l]&&remF[l]<T0) ok0=0;
  int r=ok0?dfs(0):0;
  if(r){ printf("YES "); for(int v=0;v<P;v++) putchar(eta[v]>0?'+':'-'); printf("\n"); } else printf(capped?"CAP\n":"NO\n");
  printf("nodes %lld P %d cells %d\n",nodes,P,ncell); return 0; }
