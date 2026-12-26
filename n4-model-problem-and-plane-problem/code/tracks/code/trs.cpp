// tr.cpp  fast search for the common track K x R (members (k,k+x,x)) in signs (+). Energy = sum over members of max(0, slack+EPS),
// slack = min over points of the member line of the max of all conditions (1D problem, solved exactly). Annealing + pivot moves.
#include <bits/stdc++.h>
using namespace std;typedef double D;static uint64_t S=88172645463325252ULL;static inline uint64_t rn(){S^=S<<13;S^=S>>7;S^=S<<17;return S;}
static inline D U(){return (rn()>>11)*0x1p-53;}static D N01(){return sqrt(-2*log(U()+1e-300))*cos(6.283185307179586*U());}
int SH[8];int K,R,nq,NM,MO=getenv("MO")?1:0;D EPS=0.05;
struct C{D p[8][3],q[14][3],t[8],h[8];D vx[50],vy[50],e[50];};
static void mem(C&c,int m){int k=m%K,x=m/K,j=k+SH[x];const D*p=c.p[k],*q=c.q[j];D t=c.t[x];
 D A=p[0]+t*q[0],B=p[1]+t*q[1],Cc=p[2]+t*q[2]-c.h[x];
 // y is the parameter: x = -(B y + Cc)/A
 D al=-B/A,be=-Cc/A;D a[32],b[32];int n=0;D pa=p[0]*al+p[1],pb=p[0]*be+p[2],qa=q[0]*al+q[1],qb=q[0]*be+q[2];
 for(int i=0;i<K;i++)if(i!=k){a[n]=pa-(c.p[i][0]*al+c.p[i][1]);b[n++]=pb-(c.p[i][0]*be+c.p[i][2]);}
 for(int i=0;i<nq;i++)if(i!=j){a[n]=qa-(c.q[i][0]*al+c.q[i][1]);b[n++]=qb-(c.q[i][0]*be+c.q[i][2]);}
 for(int y=0;y<R;y++)if(y!=x){D cu=1/c.t[y]-1/t;a[n]=cu*pa;b[n++]=cu*pb+c.h[x]/t-c.h[y]/c.t[y];}
 // minimise max a y+b : walk
 int up=-1;D y=c.vy[m];if(!(fabs(y)<1e9))y=0;D best;
 for(int it=0;it<60;it++){int mi=0;D mv=-1e300;for(int i=0;i<n;i++){D v=a[i]*y+b[i];if(v>mv||(v==mv&&0))mv=v,mi=i;}
  best=mv;if(fabs(a[mi])<1e-300)break;D dir=a[mi]>0?-1:1;D st=1e18;int ni=-1;for(int i=0;i<n;i++){D g=(a[i]-a[mi])*dir;if(g>1e-300){D s=(mv-(a[i]*y+b[i]))/g;if(s<st)st=s,ni=i;}}
  if(ni<0){best=-1e18;break;}y+=dir*st;best=a[ni]*y+b[ni];if(a[ni]*dir>=0)break;}
 (void)up;c.vy[m]=y;c.vx[m]=al*y+be;c.e[m]=max(0.,best+EPS);if(MO)c.e[m]=EPS*log1p(c.e[m]/EPS);if(!(c.e[m]<1e12))c.e[m]=1e12;}
static D W=1e4;
static D en(C&c){D s=0;for(int m=0;m<NM;m++){mem(c,m);s+=c.e[m];}return s;}
static int hits(const C&c){int h=0;for(int m=0;m<NM;m++)h+=c.e[m]<EPS*0.999;return h;}
static int full(const C&c){int h=0;for(int m=0;m<NM;m++)h+=c.e[m]<=EPS*(MO?0.68:0.98);return h;}
static bool okv(const C&c){for(int i=0;i<K;i++)if(c.p[i][0]<1e-5||c.p[i][1]<1e-5||c.p[i][0]>1e4||c.p[i][1]>1e4||fabs(c.p[i][2])>1e6)return 0;
 for(int i=0;i<nq;i++)if(c.q[i][0]<1e-5||c.q[i][1]>-1e-5||c.q[i][0]>1e4||c.q[i][1]<-1e4||fabs(c.q[i][2])>1e6)return 0;
 for(int x=0;x<R;x++)if(c.t[x]<1e-6||c.t[x]>1e6||fabs(c.h[x])>1e6||(x&&c.t[x]>=c.t[x-1]))return 0;return 1;}
static void mv(C&c,D s){int w=rn()%(K+nq+R);D z=s*exp(-9*U());int m;
 // focus on failing members half of the time
 if(rn()%2){int f[50],n=0;for(int i=0;i<NM;i++)if(c.e[i]>0)f[n++]=i;if(n){m=f[rn()%n];int r=rn()%3;w=r==0?m%K:r==1?K+m%K+SH[m/K]:K+nq+m/K;}}
 auto con=[&](D&a){if(rn()%2)a+=z*N01()*exp(6*U());else a+=z*N01()*(1+fabs(a));};
 if(w<K+nq){D*g=w<K?c.p[w]:c.q[w-K];int u=rn()%4;if(u==0){con(g[2]);return;}
  int L[50],n=0;for(int i=0;i<NM;i++)if(w<K?i%K==w:i%K+SH[i/K]==w-K)L[n++]=i;int a=L[rn()%n];D v0=g[0]*c.vx[a]+g[1]*c.vy[a]+g[2];
  if(u==1&&n>1){ // rotate about the line through two member points: keep both values
    int b=L[rn()%n];if(b!=a){D v1=g[0]*c.vx[b]+g[1]*c.vy[b]+g[2];D dx=c.vx[b]-c.vx[a],dy=c.vy[b]-c.vy[a];if(fabs(dy)>1e-12){g[0]*=exp(z*N01());g[1]=(v1-v0-g[0]*dx)/dy;g[2]=v0-g[0]*c.vx[a]-g[1]*c.vy[a];return;}}}
  if(rn()%3)g[0]*=exp(z*N01());if(rn()%3)g[1]*=exp(z*N01());if(rn()%4)g[2]=v0-g[0]*c.vx[a]-g[1]*c.vy[a];}
 else{int x=w-K-nq;int u=rn()%3;if(u==0){con(c.h[x]);return;}int a=x*K+rn()%K;const D*p=c.p[a%K],*q=c.q[a%K+SH[x]];D f=p[0]*c.vx[a]+p[1]*c.vy[a]+p[2],g=q[0]*c.vx[a]+q[1]*c.vy[a]+q[2];
  c.t[x]*=exp(z*N01());if(u==1||rn()%2)c.h[x]=f+c.t[x]*g;}}
static void dump(const C&c,const char*fn){FILE*f=fopen(fn,"w");fprintf(f,"%d %d %d\n",K,nq,R);for(int r=0;r<K;r++)fprintf(f,"%.17g %.17g %.17g\n",c.p[r][0],c.p[r][1],c.p[r][2]);for(int r=0;r<nq;r++)fprintf(f,"%.17g %.17g %.17g\n",c.q[r][0],c.q[r][1],c.q[r][2]);for(int r=0;r<R;r++)fprintf(f,"%.17g %.17g\n",c.t[r],c.h[r]);fclose(f);}
int main(int ac,char**av){ // K R seconds seed out [start]
 K=atoi(av[1]);R=atoi(av[2]);for(int i=0;i<R;i++)SH[i]=getenv("SHF")?getenv("SHF")[i]-'0':i;nq=K+R-1;NM=K*R;D TT=atof(av[3]);S^=atoll(av[4])*0x9E3779B97F4A7C15ULL;for(int i=0;i<9;i++)rn();
 C st;int k0=0,q0=0,r0=0;if(ac>6){FILE*f=fopen(av[6],"r");if(fscanf(f,"%d %d %d",&k0,&q0,&r0)!=3)return 1;for(int r=0;r<k0;r++)if(fscanf(f,"%lf %lf %lf",st.p[r],st.p[r]+1,st.p[r]+2)!=3)return 1;for(int r=0;r<q0;r++)if(fscanf(f,"%lf %lf %lf",st.q[r],st.q[r]+1,st.q[r]+2)!=3)return 1;for(int r=0;r<r0;r++)if(fscanf(f,"%lf %lf",st.t+r,st.h+r)!=2)return 1;}
 auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-T0).count();};
 int bh=0;D bE=1e300;long ev=0;int runs=0;long L=K*R*60000L*(getenv("LM")?atof(getenv("LM")):1);D TS=getenv("T1")?atof(getenv("T1")):1;C bc;
 while(el()<TT){runs++;C c;memset(&c,0,sizeof c);
  if(k0&&runs%4!=0&&bh>0&&runs%4!=3)c=bc,c=bc;
  else{ D W0=exp(6*U());for(int i=0;i<K;i++)c.p[i][0]=exp(1.5*N01()),c.p[i][1]=exp(1.5*N01()),c.p[i][2]=W0*N01();for(int i=0;i<nq;i++)c.q[i][0]=exp(1.5*N01()),c.q[i][1]=-exp(1.5*N01()),c.q[i][2]=W0*N01();
   for(int x=0;x<R;x++)c.t[x]=exp(2.5*N01()),c.h[x]=W0*N01();sort(c.t,c.t+R,greater<D>());
   if(k0){int fk=rn()%(K-k0+1),fr=rn()%(R-r0+1);for(int i=0;i<k0;i++)memcpy(c.p[fk+i],st.p[i],24);for(int i=0;i<q0;i++)memcpy(c.q[fk+fr+i],st.q[i],24);for(int i=0;i<r0;i++)c.t[fr+i]=st.t[i],c.h[fr+i]=st.h[i];
    for(int i=fr-1;i>=0;i--)c.t[i]=c.t[i+1]*exp(4*U()),c.h[i]=c.h[i+1]*(1+N01()*.2);for(int i=fr+r0;i<R;i++)c.t[i]=c.t[i-1]*exp(-4*U()),c.h[i]=c.h[i-1]*(1+N01()*.2);
    for(int i=0;i<K;i++)if(i<fk||i>=fk+k0)c.p[i][2]=st.p[rn()%k0][2]*U()*1.5;for(int i=0;i<nq;i++)if(i<fk+fr||i>=fk+fr+q0)c.q[i][2]=st.q[rn()%q0][2]*U()*1.5;}}
  if(!okv(c)){for(int x=1;x<R;x++)if(c.t[x]>=c.t[x-1])c.t[x]=c.t[x-1]*.5;}
  D E=en(c);D T1=TS*(runs%2?1.0:20.0);
  for(long it=0;it<L;it++){if(it%4096==0&&el()>TT)break;D fr=1-(D)it/L;D tmp=T1*exp(-9*(1-fr));C z=c;mv(z,1.5);if(!okv(z))continue;D E2=en(z);ev++;
   if(E2<=E||U()<exp((E-E2)/tmp)){c=z;E=E2;int h=full(c);if(h>bh||(h==bh&&E<bE)){if(h>bh)printf("  hits %d of %d  E %.3g  t %.0f run %d\n",h,NM,E,el(),runs),fflush(stdout);bh=h;bE=E;bc=c;dump(c,av[5]);if(h==NM)goto done;}}}}
 done:printf("K %d R %d best %d of %d  E %.3g runs %d evals %ld time %.0f\n",K,R,bh,NM,bE,runs,ev,el());}
