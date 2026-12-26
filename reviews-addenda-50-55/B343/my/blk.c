// own check: all multisets of k zero-masks (<=mz zeros each, exact zeros optional), signed matching counts
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int k,mz,mn,need,share; int masks[128],nm; int pick[8];
long long tested=0,cert=0,nomatch=0; 
static int P[9][128],N[9][128]; // after r rows, by column set
int first=0;
void rec(int r,int from,int zeros){
  if(r==k){ if(zeros<need) return; tested++; int f=(1<<k)-1,p=P[k][f],n=N[k][f];
    if(!p&&!n) nomatch++; else if(!p||!n){cert++; if(first++<3){printf("cert:");for(int i=0;i<k;i++)printf(" %d",pick[i]);printf(" (%d,%d)\n",p,n);}} return;}
  if(zeros+(k-r)*mz<need) return;
  for(int i=from;i<nm;i++){int z=masks[i],ok=1;
    if(share>=0)for(int q=0;q<r;q++) if(__builtin_popcount(pick[q]&z)>share){ok=0;break;}
    if(!ok)continue; pick[r]=z;
    memset(P[r+1],0,sizeof P[0]);memset(N[r+1],0,sizeof N[0]);
    for(int s=0;s<(1<<k);s++) if(P[r][s]|N[r][s]) for(int c=0;c<k;c++) if(!((s|z)>>c&1)){
      int inv=__builtin_popcount(s>>(c+1))&1, t=s|1<<c;
      if(inv){P[r+1][t]+=N[r][s];N[r+1][t]+=P[r][s];}else{P[r+1][t]+=P[r][s];N[r+1][t]+=N[r][s];}}
    rec(r+1,i,zeros+__builtin_popcount(z));}
}
int main(int a,char**v){k=atoi(v[1]);mz=atoi(v[2]);share=atoi(v[3]);need=atoi(v[4]);
 for(int m=0;m<(1<<k);m++)if(__builtin_popcount(m)<=mz)masks[nm++]=m;
 P[0][0]=1;rec(0,0,0);printf("k=%d maxzeros=%d share<=%d need>=%d: tested %lld cert %lld nomatch %lld\n",k,mz,share,need,tested,cert,nomatch);}
