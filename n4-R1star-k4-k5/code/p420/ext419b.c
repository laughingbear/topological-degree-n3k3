/* P420 ext419b: P419 extender rebuilt with a 128-bit mask (validation of the 128-bit core): uniform rank-3 chirotopes by one-element extension, depth-first over the new triples with
   incremental 3-term Grassmann-Pluecker checks.  chi bit mask: triple (a<b<c) has index C(c,3)+C(b,2)+a; bit 1 means chi = -1.
   usage: ext419 validate                      -> counts N = 3..7 and the U histogram at N = 7
          ext419 n8 NPROC R OUTPREFIX           -> N = 8 chirotopes with U >= 10 whose 7-prefix has U >= 5 (and chi(012) = +1),
                                                   part R of NPROC (split by 7-prefix), dumped as 'chi=<hex> U=<u>' */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u64;   /* P420: 128-bit mask (N = 9 needs 84 bits) */
#define MAXN 8
static int tix[MAXN][MAXN][MAXN];
static int C2(int b){return b*(b-1)/2;} static int C3(int c){return c*(c-1)*(c-2)/6;}
static inline int chs(u64 chi,int a,int b,int c){ /* chi of an unsorted triple of distinct labels, as +1/-1 */
  int t[3]={a,b,c},s=1; for(int i=0;i<3;i++)for(int j=0;j<2-i;j++) if(t[j]>t[j+1]){int w=t[j];t[j]=t[j+1];t[j+1]=w;s=-s;}
  return ((chi>>tix[t[0]][t[1]][t[2]])&1)? -s : s; }
/* relations for adding element m: for each 4-subset Y of {0..m-1} and each x in Y u {m}, the 3-term GP relation on x and the other four */
typedef struct { int x,y[4]; int maxpos; } Rel;
static Rel rel[MAXN][400]; static int nrel[MAXN];
static int npos[MAXN]; static int posA[MAXN][32],posB[MAXN][32]; static int order_of[MAXN][MAXN]; /* order_of[m][a*?] */
static int ordidx(int m,int a,int b){ for(int q=0;q<npos[m];q++) if(posA[m][q]==a&&posB[m][q]==b) return q; return -1; }
static int rel_viol(u64 chi,const Rel*r){
  int x=r->x,*y=(int*)r->y;
  int t1=chs(chi,x,y[0],y[1])*chs(chi,x,y[2],y[3]);
  int t2=-chs(chi,x,y[0],y[2])*chs(chi,x,y[1],y[3]);
  int t3=chs(chi,x,y[0],y[3])*chs(chi,x,y[1],y[2]);
  return t1==t2&&t2==t3; }
static void setup(void){
  for(int c=0;c<MAXN;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++) tix[a][b][c]=C3(c)+C2(b)+a;
  for(int m=3;m<MAXN;m++){ npos[m]=0; for(int b=1;b<m;b++)for(int a=0;a<b;a++){posA[m][npos[m]]=a;posB[m][npos[m]]=b;npos[m]++;}
    nrel[m]=0;
    for(int mask=0;mask<(1<<m);mask++){ if(__builtin_popcount(mask)!=4) continue;
      int s[5],k=0; for(int a=0;a<m;a++) if(mask>>a&1) s[k++]=a; s[4]=m;
      for(int xi=0;xi<5;xi++){ Rel*r=&rel[m][nrel[m]++]; r->x=s[xi]; int q=0; for(int a=0;a<5;a++) if(a!=xi) r->y[q++]=s[a];
        /* sort y ascending (already ascending since s sorted and m largest) */
        int mx=-1; int tr[6][3]={{r->x,r->y[0],r->y[1]},{r->x,r->y[2],r->y[3]},{r->x,r->y[0],r->y[2]},{r->x,r->y[1],r->y[3]},{r->x,r->y[0],r->y[3]},{r->x,r->y[1],r->y[2]}};
        for(int t=0;t<6;t++){ int u[3]={tr[t][0],tr[t][1],tr[t][2]}; int hasm=(u[0]==m||u[1]==m||u[2]==m); if(!hasm) continue;
          int a2=-1,b2=-1; for(int z=0;z<3;z++) if(u[z]!=m){ if(a2<0) a2=u[z]; else b2=u[z]; }
          if(a2>b2){int w=a2;a2=b2;b2=w;} int o=ordidx(m,a2,b2); if(o>mx) mx=o; }
        r->maxpos=mx; } } } }
static int U_of(u64 chi,int n){ /* crossing pairs (i,j): S=(i-1,i,j-1,j) positive */
  int U=0; for(int i=1;i<n;i++) for(int j=i+2;j<n;j++){ int a=i-1,b=i,c=j-1,d=j;
    int e0=chs(chi,b,c,d),e1=-chs(chi,a,c,d),e2=chs(chi,a,b,d),e3=-chs(chi,a,b,c);
    if(e0==e1&&e1==e2&&e2==e3) U++; } return U; }
typedef void (*cb_t)(u64,int);
static void pr(FILE*f,u64 chi,int U){ unsigned long long hi=(unsigned long long)(chi>>64), lo=(unsigned long long)chi;
  if(hi) fprintf(f,"chi=%llx%016llx U=%d\n",hi,lo,U); else fprintf(f,"chi=%llx U=%d\n",lo,U); }
static void extend(u64 chi,int m,int q,cb_t cb){   /* assign new triple q of element m */
  if(q==npos[m]){ cb(chi,m+1); return; }
  int idx=tix[posA[m][q]][posB[m][q]][m];
  for(int v=0;v<2;v++){ u64 c2=v? (chi|(((u64)1)<<idx)) : (chi&~(((u64)1)<<idx)); int ok=1;
    for(int r=0;r<nrel[m]&&ok;r++) if(rel[m][r].maxpos==q && rel_viol(c2,&rel[m][r])) ok=0;
    if(ok) extend(c2,m,q+1,cb); } }
static long long cnt[MAXN+1]; static long long hU7[40]; static int TARGET;
static void cb_validate(u64 chi,int n){ cnt[n]++; if(n==7) hU7[U_of(chi,7)]++; if(n<TARGET) extend(chi,n,0,cb_validate); }
static int NPROC,RR; static FILE*fo; static long long nbase7=0,nbase_ok=0,next8=0,ndump=0,hU8[40];
static void cb8(u64 chi,int n){ if(n==8){ next8++; int U=U_of(chi,8); if(U>=10){ ndump++; hU8[U]++; pr(fo,chi,U);} return; }
  if(n==7){ long long b=nbase7++; if(b%NPROC!=RR) return; if(U_of(chi,7)<5) return; nbase_ok++; extend(chi,7,0,cb8); return; }
  extend(chi,n,0,cb8); }
int main(int argc,char**argv){ setup();
  if(!strcmp(argv[1],"validate")){ TARGET=7; for(int s=0;s<2;s++){ u64 chi=s? ((u64)1):((u64)0); cnt[3]++; extend(chi,3,0,cb_validate);} 
    for(int n=3;n<=7;n++) printf("N %d: %lld chirotopes\n",n,cnt[n]);
    printf("U histogram at N = 7:"); for(int u=0;u<40;u++) if(hU7[u]) printf(" %d:%lld",u,hU7[u]); printf("\n"); return 0; }
  NPROC=atoi(argv[2]); RR=atoi(argv[3]); char fn[300]; sprintf(fn,"%s_part%d.dump",argv[4],RR); fo=fopen(fn,"w");
  extend(((u64)0),3,0,cb8);   /* chi(012) = +1 only: the global sign flip gives the same LP value */
  printf("part %d/%d: 7-prefixes (chi012=+) %lld, of this part with U >= 5: %lld, their extensions to 8 %lld, dumped (U >= 10) %lld\nU histogram of dumped:",RR,NPROC,nbase7,nbase_ok,next8,ndump);
  for(int u=0;u<40;u++) if(hU8[u]) printf(" %d:%lld",u,hU8[u]); printf("\n"); fclose(fo); return 0; }
