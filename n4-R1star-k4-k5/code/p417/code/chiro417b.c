
/* P417 task 1 (own code, integers only): all uniform rank-3 chirotopes on N labels by one-element extensions (3-term
   Grassmann-Pluecker), and for each an exact DFS over ALL edge-rule patterns eta (<= 2 sign changes on every cell).
   usage: chiro417 N nproc r outprefix [samplemod]
   chi as a bit mask: triple (a<b<c) has index C(c,3)+C(b,2)+a, bit 1 means chi = -1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 8
#define MAXP 48
#define MAXC 28
typedef uint64_t u64;
static int N, NPROC, RR; static long long SAMPLEMOD = 1000;
static int tidx[MAXN][MAXN][MAXN];
static int C2(int b){return b*(b-1)/2;} static int C3(int c){return c*(c-1)*(c-2)/6;}
static inline int tb(u64 chi,int a,int b,int c){return (int)((chi>>tidx[a][b][c])&1);}
typedef struct {int i[3][2]; int par[3];} Rel;
static Rel rel[MAXN][400]; static int nrel[MAXN];
static int stri(int x,int y,int z,int*par){int t[3]={x,y,z},p=0;for(int i=0;i<3;i++)for(int j=0;j<2-i;j++)if(t[j]>t[j+1]){int w=t[j];t[j]=t[j+1];t[j+1]=w;p^=1;}*par=p;return tidx[t[0]][t[1]][t[2]];}
static void mkrel(void){
  for(int m=4;m<N;m++){ nrel[m]=0;
    for(int mask=0;mask<(1<<m);mask++){ if(__builtin_popcount(mask)!=4) continue;
      int s[5],k=0; for(int a=0;a<m;a++) if(mask>>a&1) s[k++]=a; s[4]=m;
      for(int xi=0;xi<5;xi++){ int x=s[xi],y[4],q=0; for(int a=0;a<5;a++) if(a!=xi) y[q++]=s[a];
        Rel*r=&rel[m][nrel[m]++]; int p1,p2;
        r->i[0][0]=stri(x,y[0],y[1],&p1); r->i[0][1]=stri(x,y[2],y[3],&p2); r->par[0]=p1^p2;
        r->i[1][0]=stri(x,y[0],y[2],&p1); r->i[1][1]=stri(x,y[1],y[3],&p2); r->par[1]=p1^p2^1;
        r->i[2][0]=stri(x,y[0],y[3],&p1); r->i[2][1]=stri(x,y[1],y[2],&p2); r->par[2]=p1^p2; } } } }
static inline int rel_ok(u64 chi,int m){
  for(int q=0;q<nrel[m];q++){ const Rel*r=&rel[m][q];
    int a=r->par[0]^(int)((chi>>r->i[0][0])&1)^(int)((chi>>r->i[0][1])&1);
    int b=r->par[1]^(int)((chi>>r->i[1][0])&1)^(int)((chi>>r->i[1][1])&1);
    int c=r->par[2]^(int)((chi>>r->i[2][0])&1)^(int)((chi>>r->i[2][1])&1);
    if(a==b&&b==c) return 0; }
  return 1; }
typedef struct { int nv,P,nl; int mem[MAXP][4]; int iota[MAXP]; int iotaX[MAXP]; int F[MAXN][MAXP]; int Tc[MAXN][MAXP];
  int ncell; int clen[MAXC]; int cvar[MAXC][15]; int nvc[MAXP]; int vc[MAXP][MAXC]; int U; } Prob;
static long long anomalies=0;
static int sigma4(u64 chi,int a,int b,int c,int d){ /* labels a<b<c<d; returns +1/-1 or 0 */
  int b0=tb(chi,b,c,d), b1=1^tb(chi,a,c,d), b2=tb(chi,a,b,d), b3=1^tb(chi,a,b,c);
  if(b0==b1&&b1==b2&&b2==b3) return b0?-1:1; return 0; }
static void build(u64 chi,const int*vs,int nv,Prob*p,int full){
  static int id[MAXN][MAXN][MAXN][MAXN];
  p->nv=nv; p->P=0; p->nl=nv-1; p->U=0;
  for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++)for(int c=b+1;c<nv;c++)for(int d=c+1;d<nv;d++){
    int s=sigma4(chi,vs[a],vs[b],vs[c],vs[d]); id[a][b][c][d]=-1;
    if(s){ int v=p->P++; if(v>=MAXP){fprintf(stderr,"MAXP\n");exit(2);} id[a][b][c][d]=v; p->mem[v][0]=a;p->mem[v][1]=b;p->mem[v][2]=c;p->mem[v][3]=d;
      p->iota[v]=-s; int isH=(b==a+1&&d==c+1); p->iotaX[v]=isH?-s:0; p->U+=isH;
      if(full) for(int l=0;l<p->nl;l++){ int inm=0;
          if(a!=l&&a!=l+1&&b!=l&&b!=l+1&&c!=l&&c!=l+1&&d!=l&&d!=l+1){
            int ra=a<l?a:a-2, rb=b<l?b:b-2, rc=c<l?c:c-2, rd=d<l?d:d-2; inm=(rb==ra+1&&rd==rc+1); }
          p->F[l][v]=(-s)*(isH-inm);
          p->Tc[l][v]=(isH&&(a==l||a==l+1||b==l||b==l+1||c==l||c==l+1||d==l||d==l+1))?-s:0; } } }
  p->ncell=0; for(int v=0;v<p->P;v++) p->nvc[v]=0;
  if(nv<6) return;
  for(int mask=0;mask<(1<<nv);mask++){ if(__builtin_popcount(mask)!=6) continue;
    int T[6],k=0; for(int a=0;a<nv;a++) if(mask>>a&1) T[k++]=a;
    int mv[15],mx[15],my[15],nm=0;                      /* member var, complement pair (x,y) as indices in T */
    for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){ int s[4],q=0; for(int a=0;a<6;a++) if(a!=x&&a!=y) s[q++]=T[a];
      int v=id[s[0]][s[1]][s[2]][s[3]]; if(v>=0){mv[nm]=v;mx[nm]=x;my[nm]=y;nm++;} }
    if(nm==0) continue;
    int deg[15],nb[15][2]; int bad=0;
    for(int i=0;i<nm;i++){deg[i]=0; for(int j=0;j<nm;j++) if(j!=i){ int sh=(mx[i]==mx[j])+(mx[i]==my[j])+(my[i]==mx[j])+(my[i]==my[j]);
        if(sh==1){ if(deg[i]<2) nb[i][deg[i]]=j; deg[i]++; } } if(deg[i]!=2) bad=1; }
    if(bad||nm<3){anomalies++; continue;}
    int c=p->ncell++; int cur=0,prev=-1,len=0;
    do{ p->cvar[c][len++]=mv[cur]; int nx=(nb[cur][0]!=prev)?nb[cur][0]:nb[cur][1]; prev=cur; cur=nx; }while(cur!=0&&len<=nm);
    if(len!=nm){anomalies++; p->ncell--; continue;}
    p->clen[c]=len;
    for(int t=0;t<len;t++){ int v=p->cvar[c][t]; p->vc[v][p->nvc[v]++]=c; } } }
static int gpair[MAXN][MAXN], gall=-999; static long long cS=0, cA=0; static int curS, curA;
typedef struct { const Prob*pr; int full,budget; int eta[MAXP]; int M2; int wit[MAXP]; int Phi; int bestMinByX[161];
  long long nfeas,fail_end,fail_Aw,fail_As; } Ctx;
static inline int cell_ok(const Prob*p,const int*eta,int c,int d){ int first=0,prev=0,ch=0,seen=0;
  for(int t=0;t<p->clen[c];t++){ int v=p->cvar[c][t]; if(v>d) continue; int e=eta[v];
    if(!seen){first=prev=e;seen=1;} else { if(e!=prev) ch++; prev=e; } }
  if(seen&&prev!=first) ch++; return ch<=2; }
static void dfs(Ctx*c,int d,int sX,const int*sF,const int*sT){ const Prob*p=c->pr;
  if(d==p->P){ c->nfeas++; if(sX>c->Phi) c->Phi=sX;
    if(c->full){ int mn=1000,mnT=1000; { int tot=0; for(int l=0;l<p->nl;l++){ tot+=sF[l]; for(int l2=l;l2<p->nl;l2++){ int q=sF[l]+sF[l2]; if(q>gpair[l][l2]) gpair[l][l2]=q; } }
        if(tot>gall) gall=tot; int q=sF[0]+sF[p->nl-1]; if(q>curS) curS=q; if(sF[0]>curA) curA=sF[0]; } for(int l=0;l<p->nl;l++){ if(sF[l]<mn) mn=sF[l]; if(sT[l]<mnT) mnT=sT[l]; }
      if(mn>c->M2){ c->M2=mn; memcpy(c->wit,c->eta,sizeof(int)*p->P); }
      if(mn>c->bestMinByX[sX+80]) c->bestMinByX[sX+80]=mn;
      int e0=sF[0]<sF[p->nl-1]?sF[0]:sF[p->nl-1]; if(e0>c->budget) c->fail_end++;
      int any=0,all=1; for(int l=0;l<p->nl;l++) if(sT[l]==mnT){ if(sF[l]<=c->budget) any=1; else all=0; }
      if(!any) c->fail_Aw++; if(!all) c->fail_As++; }
    return; }
  for(int e=1;e>=-1;e-=2){ c->eta[d]=e; int ok=1;
    for(int t=0;t<p->nvc[d];t++) if(!cell_ok(p,c->eta,p->vc[d][t],d)){ok=0;break;}
    if(!ok) continue;
    int nF[MAXN],nT[MAXN];
    if(c->full) for(int l=0;l<p->nl;l++){ nF[l]=sF[l]+e*p->F[l][d]; nT[l]=sT[l]+e*p->Tc[l][d]; }
    dfs(c,d+1,sX+e*p->iotaX[d],nF,nT); } }
static void solve(u64 chi,const int*vs,int nv,int full,Prob*p,Ctx*c){ build(chi,vs,nv,p,full);
  c->pr=p; c->full=full; c->budget=nv-3; c->M2=-999; c->Phi=-999; c->nfeas=c->fail_end=c->fail_Aw=c->fail_As=0;
  for(int i=0;i<161;i++) c->bestMinByX[i]=-999;
  int z[MAXN]; memset(z,0,sizeof z); dfs(c,0,0,z,z); }
#define HO 40
static long long hM2[81],hPhi[81],hOpt[81],hMin[81],hU[81],hP[81],ntot=0,nbase=0,tot_feas=0;
static long long chi_fail_end=0,chi_fail_Aw=0,chi_fail_As=0,eta_fail_end=0,eta_fail_Aw=0,eta_fail_As=0;
static FILE*feq,*fsm,*fvi;
static u64 splitmix(u64 x){x+=0x9E3779B97F4A7C15ULL;x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;x=(x^(x>>27))*0x94D049BB133111EBULL;return x^(x>>31);}
static int Bn(int n){int s=0;for(int j=3;j<=n;j++)s+=(j-1)/2;return s;}   /* ceil((j-2)/2) = (j-1)/2 */
static void process(u64 chi){ static Prob p,pm; static Ctx c,cm; int vs[MAXN]; for(int i=0;i<N;i++) vs[i]=i;
  curS=curA=-999; solve(chi,vs,N,1,&p,&c); int n=N-1,bud=n-2,B=Bn(n); cS+=curS>2*bud; cA+=curA>bud;
  int vopt=c.bestMinByX[c.Phi+80]; int vmin=1000;
  for(int l=0;l<n;l++){ int ws[MAXN],k=0; for(int i=0;i<N;i++) if(i!=l&&i!=l+1) ws[k++]=i;
    solve(chi,ws,N-2,0,&pm,&cm); int d=c.Phi-cm.Phi; if(d<vmin) vmin=d; }
  ntot++; tot_feas+=c.nfeas; hM2[c.M2-bud+HO]++; hPhi[c.Phi-B+HO]++; hOpt[vopt-bud+HO]++; hMin[vmin-bud+HO]++; hU[p.U]++; hP[p.P]++;
  eta_fail_end+=c.fail_end; eta_fail_Aw+=c.fail_Aw; eta_fail_As+=c.fail_As;
  chi_fail_end+=c.fail_end>0; chi_fail_Aw+=c.fail_Aw>0; chi_fail_As+=c.fail_As>0;
  int viol=(c.M2>bud)||(c.Phi>B), eq=(c.M2>=bud)||(c.Phi>=B), sm=(splitmix(chi^41717ULL)%(u64)SAMPLEMOD)==0;
  if(viol||eq||sm){ char buf[400]; int o=sprintf(buf,"chi=%llx U=%d P=%d cells=%d phi=%d M2=%d v2opt=%d vmin=%d nfeas=%lld fe=%lld fAw=%lld fAs=%lld wit=",
      (unsigned long long)chi,p.U,p.P,p.ncell,c.Phi,c.M2,vopt,vmin,c.nfeas,c.fail_end,c.fail_Aw,c.fail_As);
    for(int v=0;v<p.P;v++) buf[o++]=c.wit[v]>0?'+':'-'; buf[o++]='\n'; buf[o]=0;
    if(viol){fputs(buf,fvi);fflush(fvi);} if(eq) fputs(buf,feq); if(sm) fputs(buf,fsm); } }
static void enumerate(u64 chi,int m){
  if(m==N){ process(chi); return; }
  if(m==N-1){ nbase++; if((nbase-1)%NPROC!=RR) return; }
  int nb=C2(m),off=C3(m);
  for(u64 x=0;x<(1ULL<<nb);x++){ u64 c2=chi|(x<<off); if(m<4||rel_ok(c2,m)) enumerate(c2,m+1); } }
static void ph(const char*name,long long*h){ printf("%s:",name); for(int i=0;i<81;i++) if(h[i]) printf(" %d:%lld",i-HO,h[i]); printf("\n"); }
int main(int argc,char**argv){ N=atoi(argv[1]); NPROC=atoi(argv[2]); RR=atoi(argv[3]); if(argc>5) SAMPLEMOD=atoll(argv[5]);
  for(int c=0;c<MAXN;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++) tidx[a][b][c]=C3(c)+C2(b)+a;
  mkrel(); char fn[300]; for(int a=0;a<MAXN;a++)for(int b=0;b<MAXN;b++) gpair[a][b]=-999;
  sprintf(fn,"%s.eq",argv[4]); feq=fopen(fn,"w"); sprintf(fn,"%s.sample",argv[4]); fsm=fopen(fn,"w"); sprintf(fn,"%s.viol",argv[4]); fvi=fopen(fn,"w");
  enumerate(0,3); enumerate(1,3);
  int n=N-1; printf("N %d part %d/%d: bases (chirotopes on %d labels) %lld, chirotopes processed %lld, anomalies %lld, edge-rule patterns %lld\n",N,RR,NPROC,N-1,nbase,ntot,anomalies,tot_feas);
  printf("budget n-2 = %d, B(n) = %d\n",n-2,Bn(n));
  ph("hist M2-(n-2)",hM2); ph("hist Phi_edge-B(n)",hPhi); ph("hist V2opt-(n-2)",hOpt); ph("hist Vmin-(n-2)",hMin);
  for(int i=0;i<81;i++){ } printf("hist U:"); for(int i=0;i<81;i++) if(hU[i]) printf(" %d:%lld",i,hU[i]); printf("\nhist P:"); for(int i=0;i<81;i++) if(hP[i]) printf(" %d:%lld",i,hP[i]); printf("\n");
  printf("rule failures (patterns / chirotopes): R-end %lld / %lld ; R-A weak %lld / %lld ; R-A strong %lld / %lld\n",eta_fail_end,chi_fail_end,eta_fail_Aw,chi_fail_Aw,eta_fail_As,chi_fail_As);
  printf("pair maxima of D2_l + D2_l' - 2(n-2) (l <= l'; diagonal = 2 (max D2_l - (n-2))):\n"); for(int l=0;l<n;l++){ for(int l2=0;l2<n;l2++) if(l2<l) printf("   . "); else printf(" %3d ",gpair[l][l2]-2*(n-2)); printf("\n"); }
  printf("max sum_l D2_l - n(n-2) = %d ; chirotopes with max_eta (A+Z) > 2(n-2): %lld ; chirotopes with max_eta A > n-2: %lld\n",gall-n*(n-2),cS,cA);
  fclose(feq);fclose(fsm);fclose(fvi); return 0; }
