// quantitative check of the strictness paragraph: slack>0 for n>=4, using full() of a.cpp
#define main main_a
#include "a.cpp"
#undef main
int main(){R.seed(9);for(n=3;n<=8;n++){double m=1e9;long c=0;int maxV=n+6;auto T0=chrono::steady_clock::now();while(chrono::duration<double>(chrono::steady_clock::now()-T0).count()<8){Sph S=joinsimp({n});int k=rnd(50);while(k--){Sph T=S;if(flip(T,maxV))S=T;}if(!orient(S))return 1;Vec C(32);for(auto&x:C)rv(x,60);int u[8];for(int i=0;i<n;i++)u[i]=rnd(121)-60;
 // (2) with the term of one positive facet: for every positive t choose u in pattern m=1 and test sum_{0<m<n}(g(m)-mu)S_m >= (g1-mu)(1-q)
 int d;double sl;if(!full(S,C,d,sl))continue;double mu=g(n/2);vector<int>sg(S.f.size());bool ok=true;int p=0,q=0;for(size_t i=0;i<S.f.size();i++){U ps;if(!solveX(S.f[i],C,u,sg[i],ps)){ok=false;break;}sg[i]*=S.o[i];(sg[i]>0?p:q)++;}if(!ok)continue;if(d<0){for(auto&x:sg)x=-x;swap(p,q);}
 if(p==0){puts("no positive facet although d>=0: FAIL");return 1;}
 vector<long>Sm(n+1);for(size_t i=0;i<S.f.size();i++){int s;U ps;solveX(S.f[i],C,u,s,ps);Sm[__builtin_popcount(ps)]+=sg[i];}double sum=0;for(int j=1;j<n;j++)sum+=(g(j)-mu)*Sm[j];if(sum<(g(1)-mu)*(1-q)-1e-9){puts("strictness FAIL");return 1;}c++;m=min(m,sl);}
 printf("n=%d maps %ld, sum >= (g1-mu)(1-q) always, g1-mu=%.2f, min slack %.4f\n",n,c,g(1)-g(n/2),m);}}
