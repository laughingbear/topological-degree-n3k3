#include "walk4.hpp"
int main(int c,char**v){int n=atoi(v[1]);double T=atof(v[2]);rng.seed(atoi(v[3]));map<vector<int>,long>vec;map<int,long>mx;set<vector<vector<int>>>fine;
 clock_t t0=clock();long st=0,ac=0;int bestu=99;while((clock()-t0)/(double)CLOCKS_PER_SEC<T){auto p=start(n);vector<Tet>F;neigh(p,F);
  for(int k=0;k<20000&&(clock()-t0)/(double)CLOCKS_PER_SEC<T;k++){st++;if(!step(p,F))continue;ac++;auto D=degs(n,F);vector<int>h(n,0);int u=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){h[D[i][j]]++;u+=D[i][j]==n-2;}
   vec[h]++;mx[u]++;vector<vector<int>>f;for(auto r:D){sort(r.begin(),r.end());f.push_back(r);}sort(f.begin(),f.end());fine.insert(f);
   if(u<bestu){bestu=u;printf("universal edges %d:",u);if(u==0)for(auto&x:p)printf(" (%lld,%lld,%lld,%lld)",x[0],x[1],x[2],x[3]);puts("");fflush(stdout);}}}
 printf("n=%d steps %ld accepted %ld degree-vectors %zu, finer invariants (lower bound for types) %zu\n",n,st,ac,vec.size(),fine.size());
 if(vec.size()<60)for(auto&x:vec){for(int d=3;d<=n-2;d++)printf("%d ",x.first[d]);printf(" x%ld\n",x.second);}
 for(auto&x:mx)printf("univ %d: %ld; ",x.first,x.second);puts("");}
