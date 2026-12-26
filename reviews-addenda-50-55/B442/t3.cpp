#include "coret.h"
#include <ctime>
static mt19937_64 g; static ll R(ll a,ll b){return a+(ll)(g()%(unsigned long long)(b-a+1));}
int main(int ac,char**v){g.seed(atoi(v[1]));double T=atof(v[2]);clock_t t0=clock();long fam=0,uses=0,bad=0,bb=0;double best=0;long hist[12]={};
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){int n=R(4,14);Cfg C;int st=R(0,3);
  for(int i=0;i<n;i++){ll x;do x=st==3?100+R(0,20):R(1,st?40:300);while(find(C.t.begin(),C.t.end(),x)!=C.t.end());C.t.push_back(x);
   ll b,be;bool s;do{b=st==1?R(1,2000):st==2?(1LL<<R(0,14))+R(0,3):R(1,300);be=st==1?R(1,3):R(1,20);s=false;for(int j=0;j<i;j++)s|=C.b[j]==b&&C.be[j]==be;}while(s);C.b.push_back(b);C.be.push_back(be);
   do{b=st==2?(1LL<<R(0,8))+R(0,3):R(1,30);be=R(1,20);s=false;for(int j=0;j<i;j++)s|=C.c[j]==b&&C.ga[j]==be;}while(s);C.c.push_back(b);C.ga.push_back(be);}
  vector<Mem> cand,F;for(int t=0;t<n;t++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)cand.push_back({t,j,k});shuffle(cand.begin(),cand.end(),g);
  try{for(auto&m:cand){bool ok=true;for(auto&f:F)if(nshare(f,m)>1||crossing(C,f,m)){ok=false;break;}if(ok)F.push_back(m);}}catch(int){continue;}
  // I
  ll tl=*min_element(C.t.begin(),C.t.end()),th=*max_element(C.t.begin(),C.t.end());long double lo=1e30,hi=-1e30; // extremes as exact fractions
  ll ln=0,ld=0,hn=0,hd=0;for(int j=0;j<n;j++)for(int k=0;k<n;k++)for(ll u:{tl,th}){ll N=C.b[j]-C.c[k]*u,D=C.be[j]+C.ga[k];if(!ld||(I)N*ld<(I)ln*D){ln=N;ld=D;}if(!hd||(I)N*hd>(I)hn*D){hn=N;hd=D;}}
  auto unclear=[&](int j,int l){ll N=C.b[j]-C.b[l],D=C.be[j]-C.be[l];if(D==0)return N==0;if(D<0){N=-N;D=-D;}return (I)N*ld>=(I)ln*D&&(I)N*hd<=(I)hn*D;};
  int a=0;for(int j=0;j<n;j++){int s=0;for(int l=0;l<n;l++)if(l!=j&&unclear(j,l))s++;a=max(a,s);}
  fam++;double b=2*n+(a+1)*n;if(F.size()>b)bb++;best=max(best,F.size()/b);hist[min(11,a)]++;
  for(auto&x:F){bool l=false,h=false;for(auto&y:F)if(y.j==x.j){l|=C.t[y.t]<C.t[x.t];h|=C.t[y.t]>C.t[x.t];}if(!l||!h)continue;for(auto&y:F)if(y.t==x.t&&y.j!=x.j){uses++;if(!unclear(x.j,y.j)){bad++;puts("THEOREM 3 STEP BROKEN");}}}}
 printf("Theorem 3: families %ld best ratio %.3f bound broken %ld; key step uses %ld broken %ld; a-histogram",fam,best,bb,uses,bad);for(long h:hist)printf(" %ld",h);puts("");}
