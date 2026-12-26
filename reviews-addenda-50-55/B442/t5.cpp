#include "coret.h"
#include <ctime>
// Theorem 5: random (M1) positions, greedy + swaps circle-free families, claim and bound; hill climbing on the position
static mt19937_64 g; static ll R(ll a,ll b){return a+(ll)(g()%(unsigned long long)(b-a+1));} static double U(){return (g()>>11)*0x1p-53;}
static long ntrip=0,ovf=0;
static bool circ(const Cfg&C,const Mem&a,const Mem&b,const Mem&c){ntrip++;try{return circle_def(C,a,b,c);}catch(int){ovf++;return true;}}
static bool cross(const Cfg&C,const Mem&a,const Mem&b){try{return crossing(C,a,b);}catch(int){ovf++;return true;}}
static int depth(const Cfg&C,const Mem&m){int d=0;for(size_t k=0;k<C.c.size();k++)if(C.b[m.j]<C.c[k]*C.t[m.t]&&C.c[k]<=C.c[m.k])d++;return d;}
static vector<Mem> greedy(const Cfg&C,int D,int maxd){vector<Mem> cand,F;for(int t=0;t<(int)C.t.size();t++)for(int j=0;j<(int)C.b.size();j++)for(int k=0;k<(int)C.c.size();k++){Mem m={t,j,k};if(C.b[j]<C.c[k]*C.t[t]&&depth(C,m)<=D)cand.push_back(m);}
 shuffle(cand.begin(),cand.end(),g); if(maxd)stable_sort(cand.begin(),cand.end(),[&](const Mem&a,const Mem&b){return maxd==1?depth(C,a)>depth(C,b):depth(C,a)<depth(C,b);});
 for(auto&m:cand){bool ok=true;for(auto&f:F)if(nshare(f,m)>1){ok=false;break;} if(!ok)continue;for(auto&f:F)if(cross(C,f,m)){ok=false;break;} if(!ok)continue;
  for(size_t i=0;i<F.size()&&ok;i++)for(size_t j=0;j<i;j++)if(circ(C,F[i],F[j],m)){ok=false;break;} if(ok)F.push_back(m);}
 return F;}
int main(int ac,char**v){g.seed(atoi(v[1]));int n=atoi(v[2]);double T=atof(v[3]);clock_t t0=clock();long fam=0,claims=0,cb=0,bb=0;double best=0;int bestF=0;vector<int> bd;long restarts=0;double cntb=0;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){restarts++;int D=R(1,min(n-1,4));int style=R(0,2);double q=1.5+2.5*U();if(style==2)q=1.3;Cfg C;
  auto gen=[&](){C=Cfg();vector<ll> ga;for(int i=0;i<n;i++)ga.push_back(R(1,12)-(style==1?3:0));sort(ga.rbegin(),ga.rend());ll mn=ga.back();
   for(int k=0;k<n;k++){ll c=max((ll)1,(ll)llround(pow(q,2*k)*(1+U())));if(k&&c<=C.c[k-1])c=C.c[k-1]+1;C.c.push_back(c);C.ga.push_back(ga[k]);}
   for(int j=0;j<n;j++){C.b.push_back(max((ll)1,(ll)llround(pow(q,2*j+1)*(0.5+U())*(style==2?3:1))));C.be.push_back(max(R(1,12),1-mn));}
   for(int i=0;i<n;i++){ll t;int tr=0;do{t=llround(pow(q,2*i)*(tr?1+U()*3:1));tr++;}while(find(C.t.begin(),C.t.end(),t)!=C.t.end()||t<1);C.t.push_back(t);}};
  gen();vector<Mem> cur;double cs=-1;
  for(int st=0;st<25&&(clock()-t0)/(double)CLOCKS_PER_SEC<T;st++){Cfg S=C;if(st){int w=R(0,4),i=R(0,n-1);double f=0.6+0.9*U();
    if(w==0)C.b[i]=max((ll)1,(ll)(C.b[i]*f));if(w==1)C.be[i]=max(R(1,12),1-C.ga[n-1]);if(w==2){ll x=max((ll)1,(ll)(C.t[i]*f));if(find(C.t.begin(),C.t.end(),x)==C.t.end())C.t[i]=x;}
    if(w==3){ll x=max((ll)1,(ll)(C.c[i]*f));if((i==0||x>C.c[i-1])&&(i==n-1||x<C.c[i+1]))C.c[i]=x;}
    if(w==4){ll hi=i?C.ga[i-1]:20,lo=i<n-1?C.ga[i+1]:C.ga[i];C.ga[i]=R(lo,max(lo,hi));} bool ok=true;for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(C.be[j]+C.ga[k]<=0)ok=false; for(int j=0;j<n;j++)for(int k=0;k<j;k++)if(C.b[j]==C.b[k]&&C.be[j]==C.be[k])ok=false; if(!ok){C=S;continue;}}
   auto F=greedy(C,D,R(0,2));fam++;double bound=sqrt(2.0*n*n*n)+D*n,s=F.size()/bound; if(F.size()>bound){bb++;puts("BOUND BROKEN");}
   // claim, and the sharper sum: per j star
   for(auto&T1:F){int K=0;for(auto&m:F)if(m.t==T1.t)K=max(K,m.k);if(K-T1.k<D)continue;for(auto&T3:F)if(T3.j==T1.j&&C.t[T3.t]<C.t[T1.t]){claims++;if(!(T3.k>K-D)){cb++;puts("CLAIM BROKEN");}}}
   if(s>best){best=s;bestF=F.size();bd={D};} if(s>=cs)cs=s;else C=S;}}
 printf("n=%d restarts %ld families %ld triples tested %ld overflow(rejected) %ld | best |F|=%d D=%d ratio to bound %.3f | claim uses %ld broken %ld, bound broken %ld\n",n,restarts,fam,ntrip,ovf,bestF,bd.empty()?0:bd[0],best,claims,cb,bb);}
