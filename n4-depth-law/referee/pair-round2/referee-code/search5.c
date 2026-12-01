// Referee's own search kernel (written from the definitions in CLAIMS.md).
// C(V,4): facets {i,i+1,j,j+1} (mod V, pairs disjoint, blocks included), ordered (i,i+1,j,j+1).
// deg = sum_G s_G [u in open cone(C_G)];  w_T = sum_{G>=T} s_G [u in cone(C_{G\T}) + span(C_T)].
// S = w_x + w_y - w_xy for the pair y=0, x=d.
// modes: A  = general maps in R^4, maximise sg*S
//        B  = maps in R^4 with a free functional l; f = min(sg*S,cap) + 0.4*margin(l); hit = (sg*S>=cap and margin>0)
//        P  = points in R^3 (C_k=(P_k,1), C_x=(-X,-1), C_y=(-Y,-1)); maximise sg*deg  (deg computed directly, S also)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define MV 20
#define MF 200
static int V,nF,F[MF][4];
static unsigned long long rs;
static double rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>11)*(1.0/9007199254740992.0);}
static double gauss(){ double a=rnd(),b=rnd(); if(a<1e-300)a=1e-300; return sqrt(-2*log(a))*cos(6.283185307179586*b);}
static double det4(const double *a,const double *b,const double *c,const double *d){
  double s0=a[0]*b[1]-a[1]*b[0], s1=a[0]*b[2]-a[2]*b[0], s2=a[0]*b[3]-a[3]*b[0], s3=a[1]*b[2]-a[2]*b[1], s4=a[1]*b[3]-a[3]*b[1], s5=a[2]*b[3]-a[3]*b[2];
  double c5=c[2]*d[3]-c[3]*d[2], c4=c[1]*d[3]-c[3]*d[1], c3=c[1]*d[2]-c[2]*d[1], c2=c[0]*d[3]-c[3]*d[0], c1=c[0]*d[2]-c[2]*d[0], c0=c[0]*d[1]-c[1]*d[0];
  return s0*c5-s1*c4+s2*c3+s3*c2-s4*c1+s5*c0; }
static void mkfacets(){ nF=0; for(int i=0;i<V;i++)for(int j=i+2;j<V;j++){ int a=i,b=(i+1)%V,c=j,d=(j+1)%V; if(d==a)continue; F[nF][0]=a;F[nF][1]=b;F[nF][2]=c;F[nF][3]=d;nF++; } }
// returns S; fills deg, wx, wy, wxy
static int eval(double C[][4],const double *u,int x,int y,int *deg,int *wx,int *wy,int *wxy,double *mindet){
  int D=0,WX=0,WY=0,WXY=0; double md=1e300;
  for(int f=0;f<nF;f++){ const double *r[4]={C[F[f][0]],C[F[f][1]],C[F[f][2]],C[F[f][3]]};
    double dt=det4(r[0],r[1],r[2],r[3]); if(fabs(dt)<md)md=fabs(dt); int s=dt>0?1:-1; int pos[4];
    pos[0]=det4(u,r[1],r[2],r[3])*s>0; pos[1]=det4(r[0],u,r[2],r[3])*s>0; pos[2]=det4(r[0],r[1],u,r[3])*s>0; pos[3]=det4(r[0],r[1],r[2],u)*s>0;
    int hx=-1,hy=-1; for(int k=0;k<4;k++){ if(F[f][k]==x)hx=k; if(F[f][k]==y)hy=k; }
    int all=1,ax=1,ay=1,axy=1; for(int k=0;k<4;k++){ if(!pos[k]){ all=0; if(k!=hx)ax=0; if(k!=hy)ay=0; if(k!=hx&&k!=hy)axy=0; } }
    if(all)D+=s; if(hx>=0&&ax)WX+=s; if(hy>=0&&ay)WY+=s; if(hx>=0&&hy>=0&&axy)WXY+=s; }
  *deg=D;*wx=WX;*wy=WY;*wxy=WXY; if(mindet)*mindet=md; return WX+WY-WXY; }
static void norm4(double *v){ double n=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]); for(int k=0;k<4;k++)v[k]/=n; }
static double margin(double C[][4],const double *l,int x,int y){ double m=1e300; for(int k=0;k<V;k++){ double t=l[0]*C[k][0]+l[1]*C[k][1]+l[2]*C[k][2]+l[3]*C[k][3]; if(k!=x&&k!=y)t=-t; if(t<m)m=t; } return m; }
static void lift(double P[][3],double C[][4],int x,int y){ for(int k=0;k<V;k++){ double s=(k==x||k==y)?-1:1; for(int c=0;c<3;c++)C[k][c]=s*P[k][c]; C[k][3]=s; } }
int main(int argc,char**argv){
  if(argc<9){ fprintf(stderr,"usage: V d mode(A|B|P) sg cap seconds seed outfile [steps]\n"); return 1; }
  V=atoi(argv[1]); int d=atoi(argv[2]); char mode=argv[3][0]; int sg=atoi(argv[4]); int cap=atoi(argv[5]); double secs=atof(argv[6]); rs=strtoull(argv[7],0,10)*2654435761ULL+88172645463325252ULL; FILE*out=fopen(argv[8],"a");
  long steps=argc>9?atol(argv[9]):60000; mkfacets(); int y=0,x=d; int b=(V-3)/2;
  double C[MV][4],P[MV][3],l[4],u[4]; long restarts=0,hits=0,unstable=0; int hist[64]; memset(hist,0,sizeof hist); double bestm=-1e9; clock_t t0=clock();
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ restarts++;
    for(int k=0;k<4;k++)u[k]=gauss(); for(int k=0;k<4;k++)l[k]=gauss(); norm4(l);
    for(int k=0;k<V;k++){ for(int c=0;c<4;c++)C[k][c]=gauss(); norm4(C[k]); for(int c=0;c<3;c++)P[k][c]=gauss(); }
    if(mode=='Q')for(int k=0;k<V;k++){ double f=exp(1.2*gauss()); for(int c=0;c<3;c++)P[k][c]*=f; }
    if(mode=='P'||mode=='Q'||mode=='O'||mode=='X')lift(P,C,x,y);
    int dg,wx,wy,wxy; int S=eval(C,u,x,y,&dg,&wx,&wy,&wxy,0); int val=sg*((mode=='P'||mode=='Q')?dg:(mode=='O'||mode=='G')?2*wy-wxy:(mode=='X'||mode=='H')?2*wx-wxy:S);
    double f= mode=='B' ? (val<cap?val:cap)+0.4*margin(C,l,x,y) : mode=='C' ? -abs(val-cap)+0.4*margin(C,l,x,y) : val; int bestval=val; double bm=-1e9; int hit=0;
    for(long it=0;it<steps&&!hit;it++){ double T=0.35*pow(0.02,(double)it/steps); double sc=pow(10.0,-2.5*rnd());
      double sv[4],sp[3],sl[4]; int k=(int)(rnd()*(V+(mode=='B'||mode=='C')));
      if(k==V){ memcpy(sl,l,sizeof sl); for(int c=0;c<4;c++)l[c]+=sc*gauss(); norm4(l); }
      else if(mode!='A'&&mode!='B'&&mode!='C'&&mode!='G'&&mode!='H'){ memcpy(sp,P[k],sizeof sp); memcpy(sv,C[k],sizeof sv); { double nn=mode=='Q'?sqrt(P[k][0]*P[k][0]+P[k][1]*P[k][1]+P[k][2]*P[k][2])+0.05:1; double q[3]; for(int c=0;c<3;c++)q[c]=P[k][c]+nn*sc*gauss(); if(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]<1e6)for(int c=0;c<3;c++)P[k][c]=q[c]; } double s=(k==x||k==y)?-1:1; for(int c=0;c<3;c++)C[k][c]=s*P[k][c]; }
      else { memcpy(sv,C[k],sizeof sv); for(int c=0;c<4;c++)C[k][c]+=sc*gauss(); norm4(C[k]); }
      int dg2,wx2,wy2,wxy2; int S2=eval(C,u,x,y,&dg2,&wx2,&wy2,&wxy2,0); int v2=sg*((mode=='P'||mode=='Q')?dg2:(mode=='O'||mode=='G')?2*wy2-wxy2:(mode=='X'||mode=='H')?2*wx2-wxy2:S2); double m2=(mode=='B'||mode=='C')?margin(C,l,x,y):0;
      double f2= mode=='B' ? (v2<cap?v2:cap)+0.4*m2 : mode=='C' ? -abs(v2-cap)+0.4*m2 : v2;
      if(f2>=f || rnd()<exp((f2-f)/T)){ f=f2; val=v2; dg=dg2;wx=wx2;wy=wy2;wxy=wxy2; if(val>bestval)bestval=val; if(mode=='B'&&val>=cap&&m2>bm)bm=m2; if(mode=='C'&&val==cap&&m2>bm)bm=m2;
        if(mode=='B'){ if(val>=cap&&m2>1e-6)hit=1; } else if(mode=='C'){ if(val==cap&&m2>1e-6)hit=1; } else if(val>=cap)hit=1;
        if(hit){ for(int rep=0;rep<3&&hit;rep++){ double u3[4]; for(int c=0;c<4;c++)u3[c]=gauss(); int a,b2,c2,d2; int S3=eval(C,u3,x,y,&a,&b2,&c2,&d2,0);
            int v3=sg*((mode=='P'||mode=='Q')?a:(mode=='O'||mode=='G')?2*c2-d2:(mode=='X'||mode=='H')?2*b2-d2:S3); if(v3!=val)hit=0; } if(!hit)unstable++; } }
      else { if(k==V)memcpy(l,sl,sizeof sl); else { memcpy(C[k],sv,sizeof sv); if(mode!='A'&&mode!='B'&&mode!='C'&&mode!='G'&&mode!='H')memcpy(P[k],sp,sizeof sp); } }
    }
    if(bm>bestm)bestm=bm; hist[bestval+32<0?0:(bestval+32>63?63:bestval+32)]++;
    if(hit){ hits++; double md; eval(C,u,x,y,&dg,&wx,&wy,&wxy,&md);
      fprintf(out,"HIT V=%d d=%d mode=%c sg=%d cap=%d deg=%d w=%d,%d,%d mindet=%.3g\n",V,d,mode,sg,cap,dg,wx,wy,wxy,md);
      for(int k=0;k<V;k++)fprintf(out,"%.17g %.17g %.17g %.17g\n",C[k][0],C[k][1],C[k][2],C[k][3]);
      if(mode=='B'||mode=='C')fprintf(out,"L %.17g %.17g %.17g %.17g\n",l[0],l[1],l[2],l[3]); fflush(out); }
  }
  printf("V=%2d d=%d mode=%c sg=%+d cap=%2d (2b=%2d) restarts=%5ld hits=%5ld bestval_hist:",V,d,mode,sg,cap,2*b,restarts,hits);
  for(int i=0;i<64;i++)if(hist[i])printf(" %d:%d",i-32,hist[i]); printf(" unstable_rejected=%ld",unstable); if(mode=='B'||mode=='C')printf(" | best margin at val>=cap: %.4g",bestm); printf("\n"); fclose(out); return 0; }
