#include <stdio.h>
int main(){int n;while(scanf("%d",&n)==1){static unsigned L[32][32];for(int i=0;i<n;i++)for(int j=0;j<n;j++)scanf("%u",&L[i][j]);
 long long c[8][9]={0};
 for(unsigned m=0;m<(1u<<n);m++){int p=__builtin_popcount(m);if(p<5||p>7)continue;int h=0;
  for(int i=0;i<n;i++)if(m>>i&1)for(int j=0;j<n;j++)if(j!=i&&(m>>j&1)){unsigned r=m&~(1u<<i)&~(1u<<j);if((r&~L[i][j])==0){h++;break;}}
  c[p][h]++;}
 for(int p=5;p<8;p++)for(int h=3;h<=p;h++)printf("%lld ",c[p][h]);puts("");fflush(stdout);}}
