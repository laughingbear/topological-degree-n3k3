// find rays X_p in R^5 and functions w_t with w_t.X_p=0 (p in t), >=1 (else): members are faces of one convex shape. LM with dense normal equations.
// input: v e, then e triples, then "ne" extra needed edges (pairs) ; args: seed seconds. Output: X if found
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define D 5
static double rn(){double u=drand48(),w=drand48();return sqrt(-2*log(u+1e-300))*cos(6.283185307*w);}
int v,e,ne,S[400][3],sz[400],F;
int main(int c,char**a){srand48(atoi(a[1]));double lim=atof(a[2]);scanf("%d%d%d",&v,&e,&ne);F=e+ne;
 for(int i=0;i<e;i++){scanf("%d%d%d",S[i],S[i]+1,S[i]+2);sz[i]=3;}for(int i=e;i<F;i++){scanf("%d%d",S[i],S[i]+1);sz[i]=2;}
 int N=D*(v+F);double*x=malloc(N*8),*y=malloc(N*8),*H=malloc((size_t)N*N*8),*L=malloc((size_t)N*N*8),*g=malloc(N*8),*d=malloc(N*8);
 clock_t t0=clock();int tries=0;double best=1e9;
 while((double)(clock()-t0)/CLOCKS_PER_SEC<lim){tries++;
  for(int i=0;i<N;i++)x[i]=rn(); for(int p=0;p<v;p++)x[D*p]=fabs(x[D*p])+1;
  double lam=1,f=-1;int it,stall=0;
  for(it=0;it<400;it++){
   memset(H,0,(size_t)N*N*8);memset(g,0,N*8);double val=0;
   for(int t=0;t<F;t++)for(int p=0;p<v;p++){int in=0;for(int k=0;k<sz[t];k++)in|=S[t][k]==p;
     double*X=x+D*p,*W=x+D*(v+t),s=0;for(int k=0;k<D;k++)s+=X[k]*W[k];double r=in?s*3:s-1;if(!in&&r>=0)continue;double q=in?3:1;val+=r*r;
     int ip=D*p,iw=D*(v+t);
     for(int k=0;k<D;k++){g[ip+k]+=q*r*W[k];g[iw+k]+=q*r*X[k];for(int l=0;l<D;l++){H[(ip+k)*N+ip+l]+=q*q*W[k]*W[l];H[(iw+k)*N+iw+l]+=q*q*X[k]*X[l];H[(iw+k)*N+ip+l]+=q*q*X[k]*W[l];}}}
   double reg=1e-7;for(int i=0;i<N;i++){val+=reg*x[i]*x[i];g[i]+=reg*x[i];H[i*N+i]+=reg;}
   if(f<0)f=val; f=val; if(val<1e-3*0+ (reg*1e9)*0 )break;
   int ok=0;
   for(int tr=0;tr<12;tr++){
     memcpy(L,H,(size_t)N*N*8);for(int i=0;i<N;i++)L[i*N+i]+=lam;int bad=0;
     for(int i=0;i<N&&!bad;i++){double*Li=L+i*N;for(int j=0;j<=i;j++){double*Lj=L+j*N,s=Li[j];for(int k=0;k<j;k++)s-=Li[k]*Lj[k];if(i==j){if(s<=0){bad=1;break;}Li[i]=sqrt(s);}else Li[j]=s/Lj[j];}}
     if(bad){lam*=8;continue;}
     for(int i=0;i<N;i++){double s=-g[i];for(int k=0;k<i;k++)s-=L[i*N+k]*d[k];d[i]=s/L[i*N+i];}
     for(int i=N-1;i>=0;i--){double s=d[i];for(int k=i+1;k<N;k++)s-=L[k*N+i]*d[k];d[i]=s/L[i*N+i];}
     for(int i=0;i<N;i++)y[i]=x[i]+d[i];
     double nv=0;for(int t=0;t<F;t++)for(int p=0;p<v;p++){int in=0;for(int k=0;k<sz[t];k++)in|=S[t][k]==p;double s=0;for(int k=0;k<D;k++)s+=y[D*p+k]*y[D*(v+t)+k];double r=in?s*3:s-1;if(!in&&r>=0)continue;nv+=r*r;}
     for(int i=0;i<N;i++)nv+=reg*y[i]*y[i];
     if(nv<val){if(nv>val*0.9995)stall++;else stall=0;memcpy(x,y,N*8);lam=lam/5+1e-12;ok=1;break;}lam*=6;}
   // success test: exact zero residual
   double mx=0,mn=1e9;for(int t=0;t<F;t++)for(int p=0;p<v;p++){int in=0;for(int k=0;k<sz[t];k++)in|=S[t][k]==p;double s=0;for(int k=0;k<D;k++)s+=x[D*p+k]*x[D*(v+t)+k];if(in){if(fabs(s)>mx)mx=fabs(s);}else if(s<mn)mn=s;}
   if(mx<0.003&&mn>0.5){printf("FOUND tries %d it %d time %.2f mx %.2g mn %.3f\n",tries,it,(double)(clock()-t0)/CLOCKS_PER_SEC,mx,mn);for(int p=0;p<v;p++){for(int k=0;k<D;k++)printf("%.12g ",x[D*p+k]);puts("");}return 0;}
   if(!ok||stall>6)break;}
  if(f<best)best=f;}
 printf("NONE tries %d best %.4g\n",tries,best);return 1;}
