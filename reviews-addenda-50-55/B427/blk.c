#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// k maxzeros family minRowZeros ; signed perfect-matching counts, Laplace over rows
int k,mz,fam,mn; int masks[200],nm; long tested,cert,nomatch; int P[9][512],N[9][512]; int ch[9]; long hist[2]; int shown;
void rec(int d,int s){
 if(d==k){tested++;int p=P[k][(1<<k)-1],n=N[k][(1<<k)-1]; if(!p&&!n)nomatch++; else if(!p||!n){cert++; if(shown<3){shown++;printf("cert masks:");for(int i=0;i<k;i++)printf(" %d",ch[i]);printf(" (%d,%d)\n",p,n);}} return;}
 for(int m=s;m<nm;m++){int z=masks[m]; if(fam){int ok=1;for(int i=0;i<d;i++)if(__builtin_popcount(ch[i]&z)>1){ok=0;break;} if(!ok)continue;}
  ch[d]=z;
  for(int S=0;S<(1<<k);S++) if(__builtin_popcount(S)==d+1){int p=0,n=0; for(int f=S&~z;f;f&=f-1){int c=__builtin_ctz(f);int T=S&~(1<<c); int inv=__builtin_popcount(T>>c)&1; if(inv){p+=N[d][T];n+=P[d][T];}else{p+=P[d][T];n+=N[d][T];}} P[d+1][S]=p;N[d+1][S]=n;}
  rec(d+1,m);}
}
int main(int c,char**v){k=atoi(v[1]);mz=atoi(v[2]);fam=atoi(v[3]);mn=atoi(v[4]);
 for(int m=0;m<(1<<k);m++){int w=__builtin_popcount(m); if(w<=mz&&w>=mn)masks[nm++]=m;}
 P[0][0]=1; rec(0,0); printf("k=%d maxz=%d fam=%d minz=%d: tested %ld certs %ld nomatching %ld\n",k,mz,fam,mn,tested,cert,nomatch);}
