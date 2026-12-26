#include "walk4.hpp"
int main(int c,char**v){int n=atoi(v[1]);double T=atof(v[2]);rng.seed(atoi(v[3]));double tp=atof(v[4]);clock_t t0=clock();int best=99;
 auto un=[&](vector<Tet>&F){auto D=degs(n,F);int u=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)u+=D[i][j]==n-2;return u;};
 auto dump=[&](vector<P4>&p,int u){printf("%d %d",n,u);for(auto&x:p)for(ll y:x)printf(" %lld",y);puts("");fflush(stdout);};
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){auto p=start(n);vector<Tet>F;neigh(p,F);int u=un(F);
  for(int k=0;k<400000&&(clock()-t0)/(double)CLOCKS_PER_SEC<T;k++){auto q=p;vector<Tet>G;if(!step(q,G))continue;int w=un(G);if(w<=u||U()<exp((u-w)/tp)){p=q;F=G;u=w;if(u<best){best=u;dump(p,u);if(!u)return 0;}}if(k%40000==0)dump(p,u);}}}
