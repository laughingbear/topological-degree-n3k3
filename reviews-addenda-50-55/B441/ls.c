// largest subset without a bad triple; tabu local search. usage: ls m seconds seed [corner]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
static int b3(int p,int r,int a,int b,int c,int d){
 if(!(p>a&&p>c&&r>b&&r>d))return 0; if(!(a-b<p-r&&p-r<=c-d))return 0;
 int c1=r+a>=c+b,c2=p+d>c+b; return (a<c&&b>d)?(c1||c2):(c1&&c2);}
static int J[4000],K[4000],n; 
static int bad(int x,int y,int z){int t[3]={x,y,z};for(int i=0;i<3;i++)for(int s=0;s<2;s++){int q=t[(i+1+s)%3],w=t[(i+2-s)%3];if(b3(J[t[i]],K[t[i]],J[q],K[q],J[w],K[w]))return 1;}return 0;}
static uint64_t s; static uint32_t rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s>>32;}
int main(int c,char**v){int m=atoi(v[1]);double lim=atof(v[2]);s=atoi(v[3])*7919ULL+88172645463325252ULL;int corner=c>4?atoi(v[4]):0;
 for(int j=1;j<=m;j++)for(int k=1;k<=m;k++)if((j-k)%2==0&&(corner||!(m%2&&j==m&&k==1))){J[n]=j;K[n]=k;n++;}
 int *off=malloc(sizeof(int)*(n+1)),*pr; long tot=0; for(int pass=0;pass<1;pass++){for(int x=0;x<n;x++){for(int y=0;y<n;y++)if(y!=x)for(int z=y+1;z<n;z++)if(z!=x&&bad(x,y,z))tot++;}}
 pr=malloc(sizeof(int)*2*tot);long t=0;for(int x=0;x<n;x++){off[x]=t;for(int y=0;y<n;y++)if(y!=x)for(int z=y+1;z<n;z++)if(z!=x&&bad(x,y,z)){pr[2*t]=y;pr[2*t+1]=z;t++;}}off[n]=t;
 fprintf(stderr,"m %d n %d triples %ld\n",m,n,tot/3);
 int *in=calloc(n,4),*cf=calloc(n,4),*tb=calloc(n,4),*best=calloc(n,4);int sz=0,bs=0;clock_t t0=clock();long it=0,last=0;
 #define FLIP(x) do{int sg=in[x]?-1:1;in[x]^=1;sz+=sg;for(int e=off[x];e<off[x+1];e++){int y=pr[2*e],z=pr[2*e+1];if(in[y])cf[z]+=sg;if(in[z])cf[y]+=sg;}tb[x]=it+(sg<0?7+rn()%10:0);}while(0)
 while(1){it++;if((it&63)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>lim)break;
  int bx=-1,bc=1<<30,cnt=0;for(int x=0;x<n;x++)if(!in[x]&&(tb[x]<=it||cf[x]==0)){if(cf[x]<bc){bc=cf[x];bx=x;cnt=1;}else if(cf[x]==bc&&rn()%++cnt==0)bx=x;}
  if(bx<0)continue; if(bc>0&&rn()%200==0){do bx=rn()%n;while(in[bx]);}
  FLIP(bx);
  while(cf[bx]>0){int w[4000];int q=0;memset(w,0,sizeof(int)*n);for(int e=off[bx];e<off[bx+1];e++){int y=pr[2*e],z=pr[2*e+1];if(in[y]&&in[z]){w[y]++;w[z]++;}}
   int mx=0,ct=0;for(int y=0;y<n;y++)if(w[y]){if(w[y]>mx){mx=w[y];q=y;ct=1;}else if(w[y]==mx&&rn()%++ct==0)q=y;}FLIP(q);}
  if(sz>bs){bs=sz;memcpy(best,in,n*4);last=it;}
  if(it-last>200000){last=it;for(int x=0;x<n;x++)if(in[x]&&rn()%2)FLIP(x);}
 }
 printf("m %d best %d it %ld :",m,bs,it);for(int x=0;x<n;x++)if(best[x])printf(" %d,%d",J[x],K[x]);puts("");}
